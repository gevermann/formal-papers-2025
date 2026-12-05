module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Xu, Wenhai Lai, Kaiming Shen,
   "Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC", arXiv:2501.15536
   (v1), https://arxiv.org/abs/2501.15536v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_15536.GeometricSolver

/-!
# Simulation Network Topology, Channel Model, and Benchmark Formulations

This module formalizes the 3D simulation geometry, log-distance path-loss model, array phase
parameterization, benchmark objectives (exhaustive search and max-inner), and intended-domain
non-vacuity instantiation from Section V of `arXiv:2501.15536v1`, proved in Lean with standard
axioms.

## Main declarations

- `simPoint3D`, `dist_simPoint3D`, `simDFBSPos`, `simUserPos`, `simISPos`, `simISPosY`,
  `simISPosX`: 3D Euclidean coordinates for the DFBS `(10, 20, 0)`, user `(5, -5, 0)`, and IS
  `(0, 0, 0)` (along with 1D sweep positions `(0, y, 0)` and `(x, 0, 0)`).
- `logDistancePathLoss`, `logDistancePathLoss_pos`: log-distance path-loss amplitude
  `10 ^ (-(30 + 22 * log₁₀ d) / 20)`.
- `simXi₁` .. `simXi₅`, `isUnitModulus_simXi₁` .. `isUnitModulus_simXi₅`: unit-modulus reference
  channel phase factors incorporating transmit/receive array offsets.
- `simLoSParams`, `isRegularLoSParams_simLoSParams`: concrete 4-antenna DFBS / 300-element UPA IS
  channel instantiation (`Ny = 30`, `Nz = 10`, `λ = 0.06`, `εR = εI = 0.03`).
- `nuFeasibleSet_nonempty_iff`, `zero_mem_nuFeasibleSet_of_le_directSNR`,
  `sim_intended_domain_nonvacuous`: exact feasibility threshold characterization and concrete
  intended-domain non-vacuity verification for `algorithm1PhaseShift`.
- `exhaustiveAoADistortion`, `maxInnerObjectiveNu`, `maxInnerCenter`, `maxInnerObjectiveNu_eq`:
  exhaustive-search and max-inner benchmark formulations.

## Source correspondence

Corresponds to Section V of
`IS_edited.tex`:
- Simulation topology, path-loss model, phase exponentials, and default system parameters:
  `simPoint3D`, `simDFBSPos`, `simUserPos`, `simISPos`, `logDistancePathLoss`, `simXi₁` ..
  `simXi₅`, and `simLoSParams`.
- Benchmark methods (exhaustive AoA distortion and max-inner objective): `exhaustiveAoADistortion`,
  `maxInnerObjectiveNu`, `maxInnerCenter`, and `maxInnerObjectiveNu_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_15536

section SimulationTopologyAndPathLoss

/-- 3D Euclidean position vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def simPoint3D (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

/-- Definitional unfolding of `simPoint3D`. -/
theorem simPoint3D_def (x y z : ℝ) :
    simPoint3D x y z = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z] :=
  rfl

/-- Squared Euclidean distance formula between two 3D points `simPoint3D x₁ y₁ z₁` and
`simPoint3D x₂ y₂ z₂`. -/
theorem dist_simPoint3D_sq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (simPoint3D x₁ y₁ z₁) (simPoint3D x₂ y₂ z₂) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [simPoint3D_def, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- Euclidean distance formula between two 3D points `simPoint3D x₁ y₁ z₁` and
`simPoint3D x₂ y₂ z₂`. -/
theorem dist_simPoint3D (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (simPoint3D x₁ y₁ z₁) (simPoint3D x₂ y₂ z₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_simPoint3D_sq]

/-- Default simulation position `(10, 20, 0)` of the DFBS. -/
def simDFBSPos : EuclideanSpace ℝ (Fin 3) :=
  simPoint3D 10 20 0

/-- Default simulation position `(5, -5, 0)` of the user terminal. -/
def simUserPos : EuclideanSpace ℝ (Fin 3) :=
  simPoint3D 5 (-5) 0

/-- Default simulation position `(0, 0, 0)` of the intelligent surface. -/
def simISPos : EuclideanSpace ℝ (Fin 3) :=
  simPoint3D 0 0 0

/-- Parametric IS position `(0, y, 0)` along the `y`-axis sweep. -/
def simISPosY (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  simPoint3D 0 y 0

/-- Parametric IS position `(x, 0, 0)` along the `x`-axis sweep. -/
def simISPosX (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  simPoint3D x 0 0

/-- Exact distance `√650` between `simDFBSPos` and `simUserPos`. -/
theorem sim_dist_DFBS_user : dist simDFBSPos simUserPos = Real.sqrt 650 := by
  rw [simDFBSPos, simUserPos, dist_simPoint3D]
  norm_num

/-- Exact distance `√500` between `simDFBSPos` and `simISPos`. -/
theorem sim_dist_DFBS_IS : dist simDFBSPos simISPos = Real.sqrt 500 := by
  rw [simDFBSPos, simISPos, dist_simPoint3D]
  norm_num

/-- Exact distance `√50` between `simISPos` and `simUserPos`. -/
theorem sim_dist_IS_user : dist simISPos simUserPos = Real.sqrt 50 := by
  rw [simISPos, simUserPos, dist_simPoint3D]
  norm_num

/-- Log-distance path-loss amplitude `10 ^ (-(30 + 22 * log₁₀ d) / 20)` at link distance `d`. -/
def logDistancePathLoss (d : ℝ) : ℝ :=
  (10 : ℝ) ^ (-(30 + 22 * Real.logb 10 d) / 20)

/-- Definitional unfolding of `logDistancePathLoss`. -/
theorem logDistancePathLoss_def (d : ℝ) :
    logDistancePathLoss d = (10 : ℝ) ^ (-(30 + 22 * Real.logb 10 d) / 20) :=
  rfl

/-- `logDistancePathLoss d` is strictly positive for every `d : ℝ`. -/
theorem logDistancePathLoss_pos (d : ℝ) : 0 < logDistancePathLoss d := by
  rw [logDistancePathLoss_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Propagation phase factor `exp(-I * (2 * π / λ * d))` over distance `d` at wavelength `λ`. -/
def simPathPhase (lam d : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ↑(2 * Real.pi / lam * d))

/-- Array reference offset phase factor `exp(I * (2 * π / λ * εR * cos ψ))`. -/
def simArrayPhase (lam epsR ψ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(2 * Real.pi / lam * epsR * Real.cos ψ))

/-- TA-to-user reference phase `ξ₁ = exp(-I * 2π/λ * d₁) * exp(I * 2π/λ * εR * cos ψ₄AoA)`. -/
def simXi₁ (lam epsR d₁ ψ₄AoA : ℝ) : ℂ :=
  simPathPhase lam d₁ * simArrayPhase lam epsR ψ₄AoA

/-- TA-to-IS reference phase `ξ₂ = exp(-I * 2π/λ * d₂) * exp(I * 2π/λ * εR * cos ψ₅AoA)`. -/
def simXi₂ (lam epsR d₂ ψ₅AoA : ℝ) : ℂ :=
  simPathPhase lam d₂ * simArrayPhase lam epsR ψ₅AoA

/-- IS-to-user reference phase `ξ₃ = exp(-I * 2π/λ * d₃)`. -/
def simXi₃ (lam d₃ : ℝ) : ℂ :=
  simPathPhase lam d₃

/-- User-to-RA reference phase `ξ₄ = exp(-I * 2π/λ * d₄)`. -/
def simXi₄ (lam d₄ : ℝ) : ℂ :=
  simPathPhase lam d₄

/-- IS-to-RA reference phase `ξ₅ = exp(-I * 2π/λ * d₅)`. -/
def simXi₅ (lam d₅ : ℝ) : ℂ :=
  simPathPhase lam d₅

private lemma isUnitModulus_simPathPhase (lam d : ℝ) : IsUnitModulus (simPathPhase lam d) :=
  isUnitModulus_exp_neg_I_mul (2 * Real.pi / lam * d)

private lemma isUnitModulus_simArrayPhase (lam epsR ψ : ℝ) :
    IsUnitModulus (simArrayPhase lam epsR ψ) := by
  rw [simArrayPhase, isUnitModulus_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- `simXi₁` has unit modulus. -/
theorem isUnitModulus_simXi₁ (lam epsR d₁ ψ₄AoA : ℝ) :
    IsUnitModulus (simXi₁ lam epsR d₁ ψ₄AoA) :=
  isUnitModulus_mul (isUnitModulus_simPathPhase lam d₁) (isUnitModulus_simArrayPhase lam epsR ψ₄AoA)

/-- `simXi₂` has unit modulus. -/
theorem isUnitModulus_simXi₂ (lam epsR d₂ ψ₅AoA : ℝ) :
    IsUnitModulus (simXi₂ lam epsR d₂ ψ₅AoA) :=
  isUnitModulus_mul (isUnitModulus_simPathPhase lam d₂) (isUnitModulus_simArrayPhase lam epsR ψ₅AoA)

/-- `simXi₃` has unit modulus. -/
theorem isUnitModulus_simXi₃ (lam d₃ : ℝ) : IsUnitModulus (simXi₃ lam d₃) :=
  isUnitModulus_simPathPhase lam d₃

/-- `simXi₄` has unit modulus. -/
theorem isUnitModulus_simXi₄ (lam d₄ : ℝ) : IsUnitModulus (simXi₄ lam d₄) :=
  isUnitModulus_simPathPhase lam d₄

/-- `simXi₅` has unit modulus. -/
theorem isUnitModulus_simXi₅ (lam d₅ : ℝ) : IsUnitModulus (simXi₅ lam d₅) :=
  isUnitModulus_simPathPhase lam d₅

end SimulationTopologyAndPathLoss

section SimulationInstantiationAndNonVacuity

/-- Default simulation number of radar receive antennas `M = 4`. -/
def simNumRA : ℕ := 4

/-- Default simulation number of IS elements per row along the `y`-axis `Ny = 30`. -/
def simNumISCol : ℕ := 30

/-- Default simulation number of IS rows along the `z`-axis `Nz = 10`. -/
def simNumISRow : ℕ := 10

/-- Default simulation transmission block length `L = 1000`. -/
def simBlockLen : ℕ := 1000

/-- Default simulation carrier wavelength `λ = 0.06` meters. -/
def simWavelength : ℝ := 0.06

/-- Default simulation antenna and IS element spacing `εR = εI = 0.03` meters. -/
def simSpacing : ℝ := 0.03

/-- Default simulation transmit power `P = 10 dBm = 10 ^ (-2) W`. -/
def simTransmitPower : ℝ := (10 : ℝ) ^ ((10 - 30 : ℝ) / 10)

/-- Default simulation receiver noise variance `σ² = -110 dBm = 10 ^ (-14) W`. -/
def simNoiseVariance : ℝ := (10 : ℝ) ^ ((-110 - 30 : ℝ) / 10)

/-- `simTransmitPower` is strictly positive. -/
theorem simTransmitPower_pos : 0 < simTransmitPower := by
  rw [simTransmitPower]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- `simNoiseVariance` is strictly positive. -/
theorem simNoiseVariance_pos : 0 < simNoiseVariance := by
  rw [simNoiseVariance]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Concrete simulation `LoSChannelParams` for a given IS position `isPos` and channel angles
`ψ₂AoA, ψ₃AoD, ψ₄AoA, ψ₅AoA`, using `M = 4`, `Ny = 30`, `Nz = 10`, half-wavelength spacing
`0.03 / 0.06`, and log-distance path loss. -/
def simLoSParams (isPos : EuclideanSpace ℝ (Fin 3))
    (ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ) : LoSChannelParams 4 (10 * 30) :=
  let d₁ := dist simDFBSPos isPos
  let d₂ := dist isPos simUserPos
  let d₀ := dist simDFBSPos simUserPos
  ulaUpaLoSChannelParams 4 30 10
    (logDistancePathLoss d₀) (logDistancePathLoss d₁) (logDistancePathLoss d₂)
    (simSpacing / simWavelength) (simSpacing / simWavelength)
    (simXi₁ simWavelength simSpacing d₀ ψ₄AoA)
    (simXi₂ simWavelength simSpacing d₁ ψ₅AoA)
    (simXi₃ simWavelength d₂)
    (simXi₄ simWavelength d₀)
    (simXi₅ simWavelength d₁)
    ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA

/-- `simLoSParams` satisfies `IsRegularLoSParams` for every IS placement and angle tuple. -/
theorem isRegularLoSParams_simLoSParams (isPos : EuclideanSpace ℝ (Fin 3))
    (ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ) :
    IsRegularLoSParams (simLoSParams isPos ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA) := by
  dsimp [simLoSParams]
  exact isRegularLoSParams_ulaUpa
    (logDistancePathLoss_pos _).le (logDistancePathLoss_pos _).le (logDistancePathLoss_pos _).le
    (isUnitModulus_simXi₁ _ _ _ _) (isUnitModulus_simXi₂ _ _ _ _)
    (isUnitModulus_simXi₃ _ _) (isUnitModulus_simXi₄ _ _) (isUnitModulus_simXi₅ _ _)

/-- Exact feasibility threshold for `nuFeasibleSet p P σSq η`: under regularity and positive `P`,
`σSq`, `η ≥ 0`, the feasible set is nonempty if and only if
`η ≤ (P / σSq) * (p.α₁ + N * p.α₂ * p.α₃) ^ 2`. -/
theorem nuFeasibleSet_nonempty_iff {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) :
    (nuFeasibleSet p P σSq η).Nonempty ↔
      η ≤ (P / σSq) * (p.α₁ + (N : ℝ) * p.α₂ * p.α₃) ^ 2 := by
  constructor
  · rintro ⟨ν, hν⟩
    rw [mem_nuFeasibleSet_iff] at hν
    have htri : ‖p.h₁ + p.ξ₂ * ν‖ ≤ p.α₁ + (N : ℝ) * p.α₂ * p.α₃ := by
      calc
        ‖p.h₁ + p.ξ₂ * ν‖ ≤ ‖p.h₁‖ + ‖p.ξ₂ * ν‖ := norm_add_le _ _
        _ = p.α₁ + 1 * ‖ν‖ := by
          rw [p.norm_h₁ hp, norm_mul, norm_eq_one_of_isUnitModulus hp.xi₂_unit]
        _ ≤ p.α₁ + (N : ℝ) * p.α₂ * p.α₃ := by linarith [hν.2]
    have hsq : ‖p.h₁ + p.ξ₂ * ν‖ ^ 2 ≤ (p.α₁ + (N : ℝ) * p.α₂ * p.α₃) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (p.h₁ + p.ξ₂ * ν)]) htri
    have hps : 0 ≤ P / σSq := by positivity
    calc
      η ≤ (P / σSq) * ‖p.h₁ + p.ξ₂ * ν‖ ^ 2 := hν.1
      _ ≤ (P / σSq) * (p.α₁ + (N : ℝ) * p.α₂ * p.α₃) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hps
  · intro hle
    let e : ℂ := Complex.exp (↑(p.h₁ * star p.ξ₂).arg * Complex.I)
    have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hprod_norm : ‖p.h₁ * star p.ξ₂‖ = p.α₁ := by
      rw [norm_mul, p.norm_h₁ hp, norm_star,
        norm_eq_one_of_isUnitModulus hp.xi₂_unit, mul_one]
    have hprod_eq : p.h₁ * star p.ξ₂ = ↑p.α₁ * e := by
      have h := (Complex.norm_mul_exp_arg_mul_I (p.h₁ * star p.ξ₂)).symm
      rwa [hprod_norm] at h
    let R₁ : ℝ := (N : ℝ) * p.α₂ * p.α₃
    have hR₁_nonneg : 0 ≤ R₁ := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact mul_nonneg (mul_nonneg hN hp.alpha₂_nonneg) hp.alpha₃_nonneg
    refine ⟨↑R₁ * e, ?_⟩
    rw [mem_nuFeasibleSet_iff]
    refine ⟨?_, ?_⟩
    · have hunit2 : p.ξ₂ * star p.ξ₂ = 1 := mul_star_of_isUnitModulus hp.xi₂_unit
      have hsum_eq : p.h₁ + p.ξ₂ * (↑R₁ * e) = p.ξ₂ * (↑(p.α₁ + R₁) * e) := by
        calc
          p.h₁ + p.ξ₂ * (↑R₁ * e) = p.ξ₂ * (p.h₁ * star p.ξ₂ + ↑R₁ * e) := by
            calc
              p.h₁ + p.ξ₂ * (↑R₁ * e) = (p.ξ₂ * star p.ξ₂) * p.h₁ + p.ξ₂ * (↑R₁ * e) := by
                rw [hunit2, one_mul]
              _ = p.ξ₂ * (p.h₁ * star p.ξ₂ + ↑R₁ * e) := by ring
          _ = p.ξ₂ * (↑(p.α₁ + R₁) * e) := by
            rw [hprod_eq]
            push_cast
            ring
      have hsum_norm : ‖p.h₁ + p.ξ₂ * (↑R₁ * e)‖ = p.α₁ + R₁ := by
        rw [hsum_eq, norm_mul, norm_mul, norm_eq_one_of_isUnitModulus hp.xi₂_unit, one_mul,
          Complex.norm_of_nonneg (by linarith [hp.alpha₁_nonneg]), he_norm, mul_one]
      rw [hsum_norm]
      exact hle
    · rw [norm_mul, Complex.norm_of_nonneg hR₁_nonneg, he_norm, mul_one]

/-- Whenever `η` does not exceed the baseline direct-link SNR `(P / σSq) * p.α₁ ^ 2`, `0` belongs
to `nuFeasibleSet p P σSq η`. -/
theorem zero_mem_nuFeasibleSet_of_le_directSNR {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq : ℝ} (η : ℝ) (hη : η ≤ (P / σSq) * p.α₁ ^ 2) :
    (0 : ℂ) ∈ nuFeasibleSet p P σSq η := by
  rw [mem_nuFeasibleSet_iff, mul_zero, add_zero, p.norm_h₁ hp, norm_zero]
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact ⟨hη, mul_nonneg (mul_nonneg hN hp.alpha₂_nonneg) hp.alpha₃_nonneg⟩

private lemma ula_four_inner_pi_div_two_arccos :
    ‖∑ m : Fin 4,
        star (ulaSteering 4 (1 / 2) (Real.arccos (1 / 3)) m) *
          ulaSteering 4 (1 / 2) (Real.pi / 2) m‖ ^ 2 = 3 := by
  let z : ℂ := Complex.exp (↑(Real.pi / 3) * Complex.I)
  have hcos4 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hcos5 : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hterm : ∀ m : Fin 4,
      star (ulaSteering 4 (1 / 2) (Real.arccos (1 / 3)) m) *
        ulaSteering 4 (1 / 2) (Real.pi / 2) m = z ^ (m : ℕ) := by
    intro m
    simp only [ulaSteering_apply, hcos4, hcos5, mul_zero, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm, Fin.sum_univ_four]
  have hz_re : z.re = 1 / 2 := by
    dsimp [z]
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have hz_im : z.im = Real.sqrt 3 / 2 := by
    dsimp [z]
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have hpow0 : (z ^ ((0 : Fin 4) : ℕ)) = 1 := by simp
  have hpow1 : (z ^ ((1 : Fin 4) : ℕ)) = z := by simp
  have hpow2 : (z ^ ((2 : Fin 4) : ℕ)) = z * z := by simp [sq]
  have hpow3 : (z ^ ((3 : Fin 4) : ℕ)) = z * z * z := by
    change z ^ 3 = z * z * z
    ring
  rw [hpow0, hpow1, hpow2, hpow3]
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_re : (1 + z + z * z + z * z * z).re = 0 := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, hz_re, hz_im]
    linear_combination -(5 / 8 : ℝ) * hsqrt
  have hsum_im : (1 + z + z * z + z * z * z).im = Real.sqrt 3 := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_re, Complex.mul_im, hz_re, hz_im]
    linear_combination -(Real.sqrt 3 / 8) * hsqrt
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsum_re, hsum_im]
  nlinarith

/-- Concrete intended-domain non-vacuity and global optimality check on the simulation network:
for `M = 4` DFBS antennas, `N = 300` IS elements (`Ny = 30, Nz = 10`), default simulation
coordinates, log-distance path losses, transmit power `P = 10 dBm`, noise variance `σ² = -110 dBm`,
and baseline SNR threshold `η = (P / σ²) α₁²`, `p` is regular, `quadCoeffA p = 3 > 0`, the
feasible set is nonempty, and `algorithm1PhaseShift` produces a feasible globally optimal
phase-shift configuration. -/
theorem sim_intended_domain_nonvacuous :
    let p := simLoSParams simISPos 0 (Real.pi / 4) (Real.pi / 2) (Real.arccos (1 / 3))
    let η := (simTransmitPower / simNoiseVariance) * p.α₁ ^ 2
    IsRegularLoSParams p ∧
      quadCoeffA p = 3 ∧
      (nuFeasibleSet p simTransmitPower simNoiseVariance η).Nonempty ∧
      IsFeasiblePhaseShift simTransmitPower simNoiseVariance η p.h₁ p.h₂ p.h₃
        (algorithm1PhaseShift p simTransmitPower simNoiseVariance η) ∧
      IsMinOn (innerProductUtility p.h₄ p.H₅ p.h₃ p.ξR p.ψ₄AoA)
        {θ | IsFeasiblePhaseShift simTransmitPower simNoiseVariance η p.h₁ p.h₂ p.h₃ θ}
        (algorithm1PhaseShift p simTransmitPower simNoiseVariance η) := by
  intro p η
  have hp : IsRegularLoSParams p :=
    isRegularLoSParams_simLoSParams simISPos 0 (Real.pi / 4) (Real.pi / 2) (Real.arccos (1 / 3))
  have hA : quadCoeffA p = 3 := by
    rw [quadCoeffA_def]
    have hspacing : simSpacing / simWavelength = (1 / 2 : ℝ) := by
      rw [simSpacing, simWavelength]
      norm_num
    simpa only [p, simLoSParams, ulaUpaLoSChannelParams_ξR, ulaUpaLoSChannelParams_ψ₄AoA,
      ulaUpaLoSChannelParams_ψ₅AoA, hspacing] using ula_four_inner_pi_div_two_arccos
  have hne : (nuFeasibleSet p simTransmitPower simNoiseVariance η).Nonempty :=
    ⟨0, zero_mem_nuFeasibleSet_of_le_directSNR hp η le_rfl⟩
  have hη_nonneg : 0 ≤ η := by
    have hP := simTransmitPower_pos.le
    have hσ := simNoiseVariance_pos.le
    positivity
  have hfeas : ∃ θ : Fin (10 * 30) → ℂ,
      IsFeasiblePhaseShift simTransmitPower simNoiseVariance η p.h₁ p.h₂ p.h₃ θ :=
    ⟨synthesizePhaseShift p 0,
      synthesizePhaseShift_isFeasible (by norm_num) hp
        (zero_mem_nuFeasibleSet_of_le_directSNR hp η le_rfl)⟩
  obtain ⟨hopt_feas, hopt_min⟩ :=
    algorithm1_phaseShift_optimal (by norm_num) hp simTransmitPower_pos simNoiseVariance_pos
      hη_nonneg hfeas
  exact ⟨hp, hA, hne, hopt_feas, hopt_min⟩

end SimulationInstantiationAndNonVacuity

section BenchmarkMethods

/-- Exhaustive-search AoA distortion metric `|ψEst ν - p.ψ₄AoA|` for an AoA estimator
`ψEst : ℂ → ℝ` maximizing the echo steering-vector correlation over candidate angles. -/
noncomputable def exhaustiveAoADistortion {M N : ℕ} (p : LoSChannelParams M N)
    (ψEst : ℂ → ℝ) (ν : ℂ) : ℝ :=
  |ψEst ν - p.ψ₄AoA|

/-- Definitional unfolding of `exhaustiveAoADistortion`. -/
theorem exhaustiveAoADistortion_def {M N : ℕ} (p : LoSChannelParams M N)
    (ψEst : ℂ → ℝ) (ν : ℂ) :
    exhaustiveAoADistortion p ψEst ν = |ψEst ν - p.ψ₄AoA| :=
  rfl

/-- Max-inner benchmark objective `|(h₄ᴴ + ξ₅* ξR(ψ₅AoA)ᴴ ν*) ξR(ψ₅AoA)| ^ 2` evaluated at the
IS angle of arrival `ψ₅AoA`. -/
noncomputable def maxInnerObjectiveNu {M N : ℕ} (p : LoSChannelParams M N) (ν : ℂ) : ℝ :=
  ‖∑ m : Fin M, star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₅AoA m‖ ^ 2

/-- Definitional unfolding of `maxInnerObjectiveNu`. -/
theorem maxInnerObjectiveNu_def {M N : ℕ} (p : LoSChannelParams M N) (ν : ℂ) :
    maxInnerObjectiveNu p ν =
      ‖∑ m : Fin M, star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₅AoA m‖ ^ 2 :=
  rfl

/-- Reference center `c_MI = -(ξ₅* (ξR(ψ₅AoA)ᴴ h₄)) / M` for the max-inner benchmark
objective. -/
noncomputable def maxInnerCenter {M N : ℕ} (p : LoSChannelParams M N) : ℂ :=
  -(star p.ξ₅ * ∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.h₄ m) / (M : ℂ)

/-- Definitional unfolding of `maxInnerCenter`. -/
theorem maxInnerCenter_def {M N : ℕ} (p : LoSChannelParams M N) :
    maxInnerCenter p =
      -(star p.ξ₅ * ∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.h₄ m) / (M : ℂ) :=
  rfl

/-- Under regularity and `0 < M`, the max-inner benchmark objective equals
`M ^ 2 * ‖ν - maxInnerCenter p‖ ^ 2`. -/
theorem maxInnerObjectiveNu_eq {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (hM : 0 < M) (ν : ℂ) :
    maxInnerObjectiveNu p ν = (M : ℝ) ^ 2 * ‖ν - maxInnerCenter p‖ ^ 2 := by
  rw [maxInnerObjectiveNu_def, maxInnerCenter_def]
  let s₀ : ℂ := ∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.h₄ m
  have hsum :
      (∑ m : Fin M, star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₅AoA m) =
        star s₀ + star p.ξ₅ * (M : ℂ) * star ν := by
    have hterm : ∀ m : Fin M,
        star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₅AoA m =
          star (star (p.ξR p.ψ₅AoA m) * p.h₄ m) + star p.ξ₅ * star ν := by
      intro m
      have hunit5 : star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₅AoA m = 1 :=
        star_mul_of_isUnitModulus (hp.ξR_unit p.ψ₅AoA m)
      simp only [star_add, star_mul, star_star]
      calc
        (star (p.h₄ m) + star ν * (star (p.ξR p.ψ₅AoA m) * star p.ξ₅)) * p.ξR p.ψ₅AoA m
            = star (p.h₄ m) * p.ξR p.ψ₅AoA m +
                star p.ξ₅ * star ν * (star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₅AoA m) := by ring
        _ = star (p.h₄ m) * p.ξR p.ψ₅AoA m + star p.ξ₅ * star ν := by
            rw [hunit5, mul_one]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← star_sum]
    dsimp [s₀]
    ring
  rw [hsum]
  have hconj_norm :
      ‖star s₀ + star p.ξ₅ * (M : ℂ) * star ν‖ = ‖s₀ + p.ξ₅ * (M : ℂ) * ν‖ := by
    have hstar :
        star (s₀ + p.ξ₅ * (M : ℂ) * ν) = star s₀ + star p.ξ₅ * (M : ℂ) * star ν := by
      simp only [star_add, star_mul]
      have hMc : star (M : ℂ) = (M : ℂ) := by
        rw [Complex.star_def, Complex.conj_natCast]
      rw [hMc]
      ring
    rw [← hstar, norm_star]
  rw [hconj_norm]
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hunit5 : p.ξ₅ * star p.ξ₅ = 1 := mul_star_of_isUnitModulus hp.xi₅_unit
  have hfac :
      s₀ + p.ξ₅ * (M : ℂ) * ν =
        p.ξ₅ * (M : ℂ) * (ν - -(star p.ξ₅ * s₀) / (M : ℂ)) := by
    calc
      s₀ + p.ξ₅ * (M : ℂ) * ν
          = (p.ξ₅ * star p.ξ₅) * s₀ + p.ξ₅ * (M : ℂ) * ν := by rw [hunit5, one_mul]
      _ = p.ξ₅ * (M : ℂ) * (ν + star p.ξ₅ * s₀ / (M : ℂ)) := by
          field_simp
          ring
      _ = p.ξ₅ * (M : ℂ) * (ν - -(star p.ξ₅ * s₀) / (M : ℂ)) := by ring
  rw [hfac, norm_mul, norm_mul, norm_eq_one_of_isUnitModulus hp.xi₅_unit, one_mul,
    Complex.norm_natCast, mul_pow]

end BenchmarkMethods

end Papers.arxiv_2501_15536
