module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuji Watanabe, "The BCS-Bogoliubov gap
   equation with external magnetic field and the first-order phase transition",
   arXiv:2501.12609, https://arxiv.org/abs/2501.12609, DOI:
   https://doi.org/10.1088/1751-8121/ada743. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# BCS-Bogoliubov Model Parameters, Fock-Space Diagonalization, and Grand Potential

Foundational definitions and algebraic/analytic identities for the BCS-Bogoliubov superconductor
in a constant external magnetic field $H > 0$ along the $z$-axis.

## Main declarations

1. **Physical parameters and positivity predicates**: `GapParams`,
   `GapParams.IsPositive`, `GrandPotentialParams`,
   `GrandPotentialParams.IsPositive`, together with the concrete intended-domain
   witnesses `sampleGapParams` and `sampleGPParams`.
2. **Symmetric-gauge vector potential, Bogoliubov coefficients, and 4D fermionic Fock space**:
   `vectorPotential`, `curl_vectorPotential`,
   `div_vectorPotential`, `shiftXi`, `quasiEnergy`,
   `bogoliubovU`, `bogoliubovV`, `fermionCUp`,
   `fermionCDown`, `fermion_car`, `bogoGammaUp`,
   `bogoGammaDown`, `fermion_eq_bogo`, `bogo_car`,
   `meanFieldBCSMode`, `meanFieldBCSMode_eq_diagonal`, and the
   hyperbolic-to-Fermi-Dirac identity `sinh_div_cosh_add_cosh_eq`.
3. **Spin-split dispersions, FFLO-like shell bounds, integration intervals, and grand potential**:
   `spinUpDispersion`, `spinDownDispersion`,
   `kFUpSq`, `kFDownSq`, `kFUpSq_lt_kFDownSq`,
   `kMinUpSq`, `kMaxDownSq`,
   `kMinUpSq_lt_kDownSq`, `kUpSq_lt_kMaxDownSq`,
   `spinUpLeft`, `spinUpRight`,
   `spinDownLeft`, `spinDownRight`,
   `stripLeftLower`, `stripLeftUpper`,
   `stripRightLower`, `stripRightUpper`,
   `upIntegrand`, `downIntegrand`,
   `grandPotentialEnergyForm`, `grandPotential`,
   `grandPotentialEnergyForm_eq_grandPotential`,
   `normalGrandPotential`, `superGrandPotential`,
   `grandPotentialDiff`.

## Source correspondence

Corresponds to `shuji-watanabe.TEX` (`arXiv:2501.12609`):
* Section 2 (`lines 78–174`, `\label{eqn:ap-one}`–`\label{eqn:gapeqtwo}`): `vectorPotential`,
  `curl_vectorPotential`, `div_vectorPotential`, `shiftXi`, `quasiEnergy`, `bogoliubovU`,
  `bogoliubovV`, `fermionCUp`, `fermionCDown`, `fermion_car`, `bogoGammaUp`, `bogoGammaDown`,
  `fermion_eq_bogo`, `bogo_car`, `meanFieldBCSMode`, `meanFieldBCSMode_eq_diagonal`,
  `sinh_div_cosh_add_cosh_eq`.
* Section 3 (`lines 212–346`, Remark `lines 235–250`, Remark `\label{rmk:FFLO}`):
  `spinUpDispersion`, `spinDownDispersion`, `kFUpSq`, `kFDownSq`, `kFUpSq_lt_kFDownSq`,
  `kMinUpSq`, `kMaxDownSq`, `kMinUpSq_lt_kDownSq`, `kUpSq_lt_kMaxDownSq`, `spinUpLeft`,
  `spinUpRight`, `spinDownLeft`, `spinDownRight`, `upIntegrand`, `downIntegrand`,
  `grandPotentialEnergyForm`, `grandPotential`, `grandPotentialEnergyForm_eq_grandPotential`,
  `normalGrandPotential`, `superGrandPotential`, `grandPotentialDiff`.
* Section 5 (`lines 698–708`): strip interval endpoints `stripLeftLower`, `stripLeftUpper`,
  `stripRightLower`, `stripRightUpper` for $I_1$ and $I_2$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Real Set

namespace Papers.arxiv_2501_12609

/-! ### 1. Parameter structures, positivity predicates, and concrete witnesses -/

/-- Physical parameters for the BCS-Bogoliubov gap equation with constant external magnetic field.
-/
@[ext]
structure GapParams where
  /-- Reduced Planck constant $\hbar$. -/
  hbar : ℝ
  /-- Debye angular frequency $\omega_D$. -/
  omegaD : ℝ
  /-- Effective positive BCS pairing coupling constant $U_1$. -/
  u1 : ℝ
  /-- Bohr magneton $\mu_B$. -/
  muB : ℝ
  /-- Linear orbital diamagnetic coefficient $a$. -/
  a : ℝ
  /-- Quadratic diamagnetic coefficient $b$. -/
  b : ℝ

/-- Positivity condition for `GapParams`: all six physical parameters are strictly positive. -/
def GapParams.IsPositive (p : GapParams) : Prop :=
  0 < p.hbar ∧ 0 < p.omegaD ∧ 0 < p.u1 ∧ 0 < p.muB ∧ 0 < p.a ∧ 0 < p.b

/-- Unfolding identity for `GapParams.IsPositive`. -/
theorem GapParams.isPositive_def (p : GapParams) :
    p.IsPositive ↔ 0 < p.hbar ∧ 0 < p.omegaD ∧ 0 < p.u1 ∧ 0 < p.muB ∧ 0 < p.a ∧ 0 < p.b :=
  Iff.rfl

namespace GapParams.IsPositive

/-- Strict positivity of `p.hbar`. -/
theorem hbar_pos {p : GapParams} (hp : p.IsPositive) : 0 < p.hbar := hp.1
/-- Strict positivity of `p.omegaD`. -/
theorem omegaD_pos {p : GapParams} (hp : p.IsPositive) : 0 < p.omegaD := hp.2.1
/-- Strict positivity of `p.u1`. -/
theorem u1_pos {p : GapParams} (hp : p.IsPositive) : 0 < p.u1 := hp.2.2.1
/-- Strict positivity of `p.muB`. -/
theorem muB_pos {p : GapParams} (hp : p.IsPositive) : 0 < p.muB := hp.2.2.2.1
/-- Strict positivity of `p.a`. -/
theorem a_pos {p : GapParams} (hp : p.IsPositive) : 0 < p.a := hp.2.2.2.2.1
/-- Strict positivity of `p.b`. -/
theorem b_pos {p : GapParams} (hp : p.IsPositive) : 0 < p.b := hp.2.2.2.2.2
/-- Strict positivity of the Debye energy scale `p.hbar * p.omegaD`. -/
theorem debye_pos {p : GapParams} (hp : p.IsPositive) : 0 < p.hbar * p.omegaD :=
  mul_pos hp.hbar_pos hp.omegaD_pos

end GapParams.IsPositive

/-- Extended parameters for the grand potential, adding chemical potential $\mu$, effective electron
mass $m$, and density of states $D$. -/
@[ext]
structure GrandPotentialParams extends GapParams where
  /-- Chemical potential (Fermi energy) $\mu = \varepsilon_F$. -/
  mu : ℝ
  /-- Effective electron mass $m$. -/
  mass : ℝ
  /-- Density of states function $D$. -/
  dos : ℝ → ℝ

/-- Positivity condition for `GrandPotentialParams`: `p.toGapParams.IsPositive` and `0 < p.mass`.
-/
def GrandPotentialParams.IsPositive (p : GrandPotentialParams) : Prop :=
  p.toGapParams.IsPositive ∧ 0 < p.mass

/-- Unfolding identity for `GrandPotentialParams.IsPositive`. -/
theorem GrandPotentialParams.isPositive_def (p : GrandPotentialParams) :
    p.IsPositive ↔ p.toGapParams.IsPositive ∧ 0 < p.mass :=
  Iff.rfl

namespace GrandPotentialParams.IsPositive

/-- Positivity of the underlying `GapParams`. -/
theorem toGapParams_isPositive {p : GrandPotentialParams} (hp : p.IsPositive) :
    p.toGapParams.IsPositive := hp.1
/-- Strict positivity of the effective electron mass `p.mass`. -/
theorem mass_pos {p : GrandPotentialParams} (hp : p.IsPositive) : 0 < p.mass := hp.2
/-- Strict positivity of `p.hbar`. -/
theorem hbar_pos {p : GrandPotentialParams} (hp : p.IsPositive) : 0 < p.hbar := hp.1.hbar_pos
/-- Strict positivity of `p.omegaD`. -/
theorem omegaD_pos {p : GrandPotentialParams} (hp : p.IsPositive) : 0 < p.omegaD := hp.1.omegaD_pos
/-- Strict positivity of `p.u1`. -/
theorem u1_pos {p : GrandPotentialParams} (hp : p.IsPositive) : 0 < p.u1 := hp.1.u1_pos
/-- Strict positivity of `p.muB`. -/
theorem muB_pos {p : GrandPotentialParams} (hp : p.IsPositive) : 0 < p.muB := hp.1.muB_pos
/-- Strict positivity of `p.a`. -/
theorem a_pos {p : GrandPotentialParams} (hp : p.IsPositive) : 0 < p.a := hp.1.a_pos
/-- Strict positivity of `p.b`. -/
theorem b_pos {p : GrandPotentialParams} (hp : p.IsPositive) : 0 < p.b := hp.1.b_pos

end GrandPotentialParams.IsPositive

/-- Concrete positive witness for `GapParams` with $\hbar = 1$, $\omega_D = 1$, $U_1 = 5/8$,
$\mu_B = 1$, and $a = b = 1/10$. -/
def sampleGapParams : GapParams :=
  ⟨1, 1, 5 / 8, 1, 1 / 10, 1 / 10⟩

/-- Definitional unfolding of `sampleGapParams`. -/
theorem sampleGapParams_def :
    sampleGapParams = ⟨1, 1, 5 / 8, 1, 1 / 10, 1 / 10⟩ := (rfl)

@[simp] theorem sampleGapParams_hbar : sampleGapParams.hbar = 1 := (rfl)
@[simp] theorem sampleGapParams_omegaD : sampleGapParams.omegaD = 1 := (rfl)
@[simp] theorem sampleGapParams_u1 : sampleGapParams.u1 = 5 / 8 := (rfl)
@[simp] theorem sampleGapParams_muB : sampleGapParams.muB = 1 := (rfl)
@[simp] theorem sampleGapParams_a : sampleGapParams.a = 1 / 10 := (rfl)
@[simp] theorem sampleGapParams_b : sampleGapParams.b = 1 / 10 := (rfl)

/-- `sampleGapParams` satisfies `GapParams.IsPositive`. -/
theorem sampleGapParams_isPositive : sampleGapParams.IsPositive := by
  rw [GapParams.isPositive_def]
  norm_num

/-- Concrete positive witness for `GrandPotentialParams` extending `sampleGapParams` with
$\mu = 5$, $m = 1$, and strictly increasing continuous density of states
$D(\varepsilon) = 1 + \varepsilon / 10$. -/
def sampleGPParams : GrandPotentialParams :=
  ⟨sampleGapParams, 5, 1, fun ε ↦ 1 + ε / 10⟩

/-- Definitional unfolding of `sampleGPParams`. -/
theorem sampleGPParams_def :
    sampleGPParams = ⟨sampleGapParams, 5, 1, fun ε ↦ 1 + ε / 10⟩ := (rfl)

@[simp] theorem sampleGPParams_toGapParams : sampleGPParams.toGapParams = sampleGapParams := (rfl)
@[simp] theorem sampleGPParams_mu : sampleGPParams.mu = 5 := (rfl)
@[simp] theorem sampleGPParams_mass : sampleGPParams.mass = 1 := (rfl)
@[simp] theorem sampleGPParams_dos (ε : ℝ) : sampleGPParams.dos ε = 1 + ε / 10 := (rfl)

/-- `sampleGPParams` satisfies `GrandPotentialParams.IsPositive`. -/
theorem sampleGPParams_isPositive : sampleGPParams.IsPositive :=
  ⟨sampleGapParams_isPositive, by norm_num⟩

/-- The density of states of `sampleGPParams` is continuous. -/
theorem continuous_sampleGPParams_dos : Continuous sampleGPParams.dos := by
  have h : sampleGPParams.dos = fun ε : ℝ ↦ 1 + ε / 10 := funext sampleGPParams_dos
  rw [h]
  exact continuous_const.add (continuous_id.div_const 10)

/-- The density of states of `sampleGPParams` is strictly increasing. -/
theorem strictMono_sampleGPParams_dos : StrictMono sampleGPParams.dos := by
  intro x y hxy
  simp only [sampleGPParams_dos]
  linarith

/-! ### 2. Vector potential, Bogoliubov transformation, and 4D fermionic Fock space -/

/-- Symmetric-gauge vector potential $\mathbf{A}(x, y, z) = \frac{H}{2}(-y, x, 0)$ for a constant
magnetic field $H \mathbf{e}_z$. -/
def vectorPotential (H : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
    | 0 => -(H / 2) * r 1
    | 1 => (H / 2) * r 0
    | 2 => 0

/-- Definitional unfolding of `vectorPotential`. -/
theorem vectorPotential_def (H : ℝ) (r : Fin 3 → ℝ) :
    vectorPotential H r = fun i ↦ match i with
      | 0 => -(H / 2) * r 1
      | 1 => (H / 2) * r 0
      | 2 => 0 := (rfl)

@[simp] theorem vectorPotential_zero (H : ℝ) (r : Fin 3 → ℝ) :
    vectorPotential H r 0 = -(H / 2) * r 1 := (rfl)
@[simp] theorem vectorPotential_one (H : ℝ) (r : Fin 3 → ℝ) :
    vectorPotential H r 1 = (H / 2) * r 0 := (rfl)
@[simp] theorem vectorPotential_two (H : ℝ) (r : Fin 3 → ℝ) :
    vectorPotential H r 2 = 0 := (rfl)

private lemma deriv_const_mul_id_linear (c x : ℝ) : deriv (fun t : ℝ ↦ c * t) x = c := by
  have h : (fun t : ℝ ↦ c * t) = ⇑(c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    ext t
    simp [smul_eq_mul]
  rw [h, LinearMap.deriv]
  simp

/-- The curl of `vectorPotential H` equals `(0, 0, H)`. -/
theorem curl_vectorPotential (H : ℝ) (r : Fin 3 → ℝ) :
    (fun i : Fin 3 ↦ match i with
      | 0 => deriv (fun t ↦ vectorPotential H (Function.update r 1 t) 2) (r 1) -
             deriv (fun t ↦ vectorPotential H (Function.update r 2 t) 1) (r 2)
      | 1 => deriv (fun t ↦ vectorPotential H (Function.update r 2 t) 0) (r 2) -
             deriv (fun t ↦ vectorPotential H (Function.update r 0 t) 2) (r 0)
      | 2 => deriv (fun t ↦ vectorPotential H (Function.update r 0 t) 1) (r 0) -
             deriv (fun t ↦ vectorPotential H (Function.update r 1 t) 0) (r 1)) =
      fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => 0 | 2 => H := by
  funext i
  fin_cases i
  · simp
  · simp
  · have h0 : (fun t ↦ vectorPotential H (Function.update r 0 t) 1) = fun t ↦ (H / 2) * t := by
      ext t; simp
    have h1 : (fun t ↦ vectorPotential H (Function.update r 1 t) 0) = fun t ↦ (-(H / 2)) * t := by
      ext t; simp
    rw [h0, h1, deriv_const_mul_id_linear, deriv_const_mul_id_linear]
    ring

/-- The divergence of `vectorPotential H` is zero (Coulomb gauge). -/
theorem div_vectorPotential (H : ℝ) (r : Fin 3 → ℝ) :
    deriv (fun t ↦ vectorPotential H (Function.update r 0 t) 0) (r 0) +
    deriv (fun t ↦ vectorPotential H (Function.update r 1 t) 1) (r 1) +
    deriv (fun t ↦ vectorPotential H (Function.update r 2 t) 2) (r 2) = 0 := by
  simp

/-- Diamagnetically shifted kinetic energy $\xi + aH + bH^2$. -/
def shiftXi (p : GapParams) (H ξ : ℝ) : ℝ :=
  ξ + p.a * H + p.b * H ^ 2

/-- Definitional unfolding of `shiftXi`. -/
theorem shiftXi_def (p : GapParams) (H ξ : ℝ) :
    shiftXi p H ξ = ξ + p.a * H + p.b * H ^ 2 := (rfl)

/-- BCS quasiparticle energy $E_\xi = \sqrt{(\xi + aH + bH^2)^2 + \Delta^2}$. -/
def quasiEnergy (p : GapParams) (H Δ ξ : ℝ) : ℝ :=
  √((shiftXi p H ξ) ^ 2 + Δ ^ 2)

/-- Definitional unfolding of `quasiEnergy`. -/
theorem quasiEnergy_def (p : GapParams) (H Δ ξ : ℝ) :
    quasiEnergy p H Δ ξ = √((shiftXi p H ξ) ^ 2 + Δ ^ 2) := (rfl)

/-- `quasiEnergy` is nonnegative. -/
theorem quasiEnergy_nonneg (p : GapParams) (H Δ ξ : ℝ) : 0 ≤ quasiEnergy p H Δ ξ :=
  Real.sqrt_nonneg _

/-- Squaring `quasiEnergy` gives `(shiftXi p H ξ) ^ 2 + Δ ^ 2`. -/
theorem quasiEnergy_sq (p : GapParams) (H Δ ξ : ℝ) :
    quasiEnergy p H Δ ξ ^ 2 = (shiftXi p H ξ) ^ 2 + Δ ^ 2 := by
  rw [quasiEnergy_def, Real.sq_sqrt (by positivity)]

/-- `quasiEnergy` is strictly positive whenever `shiftXi p H ξ ≠ 0 ∨ Δ ≠ 0`. -/
theorem quasiEnergy_pos {p : GapParams} {H Δ ξ : ℝ} (h : shiftXi p H ξ ≠ 0 ∨ Δ ≠ 0) :
    0 < quasiEnergy p H Δ ξ := by
  rw [quasiEnergy_def, Real.sqrt_pos]
  rcases h with hs | hΔ
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg Δ)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hΔ)

/-- `quasiEnergy` is strictly positive when `0 < Δ`. -/
theorem quasiEnergy_pos_of_pos {p : GapParams} {H Δ ξ : ℝ} (hΔ : 0 < Δ) :
    0 < quasiEnergy p H Δ ξ :=
  quasiEnergy_pos (Or.inr hΔ.ne')

/-- Bogoliubov coherence factor $u(s, \Delta) = \frac{1}{\sqrt{2}}\sqrt{1 + s/\sqrt{s^2+\Delta^2}}$.
-/
def bogoliubovU (s Δ : ℝ) : ℝ :=
  (1 / √2) * √(1 + s / √(s ^ 2 + Δ ^ 2))

/-- Definitional unfolding of `bogoliubovU`. -/
theorem bogoliubovU_def (s Δ : ℝ) :
    bogoliubovU s Δ = (1 / √2) * √(1 + s / √(s ^ 2 + Δ ^ 2)) := (rfl)

/-- Bogoliubov coherence factor $v(s, \Delta) = \frac{1}{\sqrt{2}}\sqrt{1 - s/\sqrt{s^2+\Delta^2}}$.
-/
def bogoliubovV (s Δ : ℝ) : ℝ :=
  (1 / √2) * √(1 - s / √(s ^ 2 + Δ ^ 2))

/-- Definitional unfolding of `bogoliubovV`. -/
theorem bogoliubovV_def (s Δ : ℝ) :
    bogoliubovV s Δ = (1 / √2) * √(1 - s / √(s ^ 2 + Δ ^ 2)) := (rfl)

private lemma abs_div_sqrt_sum_sq_le_one (s Δ : ℝ) : |s / √(s ^ 2 + Δ ^ 2)| ≤ 1 := by
  by_cases h : √(s ^ 2 + Δ ^ 2) = 0
  · simp [h]
  · have hpos : 0 < √(s ^ 2 + Δ ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    calc
      |s| = √(s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ √(s ^ 2 + Δ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg Δ))

private lemma one_add_div_sqrt_nonneg (s Δ : ℝ) : 0 ≤ 1 + s / √(s ^ 2 + Δ ^ 2) := by
  have h := abs_le.mp (abs_div_sqrt_sum_sq_le_one s Δ)
  linarith

private lemma one_sub_div_sqrt_nonneg (s Δ : ℝ) : 0 ≤ 1 - s / √(s ^ 2 + Δ ^ 2) := by
  have h := abs_le.mp (abs_div_sqrt_sum_sq_le_one s Δ)
  linarith

private lemma sqrt_div_sqrt_two_mem_Icc {x : ℝ} (hx2 : x ≤ 2) :
    (1 / √2) * √x ∈ Set.Icc 0 1 := by
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by positivity, ?_⟩
  calc
    (1 / √2) * √x = √x / √2 := by ring
    _ ≤ √2 / √2 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hx2) hs2.le
    _ = 1 := div_self hs2.ne'

/-- `bogoliubovU s Δ` lies in `[0, 1]`. -/
theorem bogoliubovU_mem_Icc (s Δ : ℝ) : bogoliubovU s Δ ∈ Set.Icc 0 1 := by
  rw [bogoliubovU_def]
  have h := abs_le.mp (abs_div_sqrt_sum_sq_le_one s Δ)
  exact sqrt_div_sqrt_two_mem_Icc (by linarith)

/-- `bogoliubovV s Δ` lies in `[0, 1]`. -/
theorem bogoliubovV_mem_Icc (s Δ : ℝ) : bogoliubovV s Δ ∈ Set.Icc 0 1 := by
  rw [bogoliubovV_def]
  have h := abs_le.mp (abs_div_sqrt_sum_sq_le_one s Δ)
  exact sqrt_div_sqrt_two_mem_Icc (by linarith)

/-- Normalization identity `bogoliubovU s Δ ^ 2 + bogoliubovV s Δ ^ 2 = 1`. -/
theorem bogoliubovU_sq_add_bogoliubovV_sq (s Δ : ℝ) :
    bogoliubovU s Δ ^ 2 + bogoliubovV s Δ ^ 2 = 1 := by
  rw [bogoliubovU_def, bogoliubovV_def, mul_pow, mul_pow,
    Real.sq_sqrt (one_add_div_sqrt_nonneg s Δ), Real.sq_sqrt (one_sub_div_sqrt_nonneg s Δ)]
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [h2]
  ring

private lemma sum_sq_pos_of_ne_zero {s Δ : ℝ} (h : s ≠ 0 ∨ Δ ≠ 0) : 0 < s ^ 2 + Δ ^ 2 := by
  rcases h with hs | hΔ
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg Δ)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero hΔ)

/-- Difference of squares identity
`bogoliubovU s Δ ^ 2 - bogoliubovV s Δ ^ 2 = s / √(s ^ 2 + Δ ^ 2)` when `s ≠ 0 ∨ Δ ≠ 0`. -/
theorem bogoliubovU_sq_sub_bogoliubovV_sq {s Δ : ℝ} (h : s ≠ 0 ∨ Δ ≠ 0) :
    bogoliubovU s Δ ^ 2 - bogoliubovV s Δ ^ 2 = s / √(s ^ 2 + Δ ^ 2) := by
  have hrad : 0 < √(s ^ 2 + Δ ^ 2) := Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero h)
  rw [bogoliubovU_def, bogoliubovV_def, mul_pow, mul_pow,
    Real.sq_sqrt (one_add_div_sqrt_nonneg s Δ), Real.sq_sqrt (one_sub_div_sqrt_nonneg s Δ)]
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [h2]
  field_simp [hrad.ne']
  ring

/-- Product identity `2 * bogoliubovU s Δ * bogoliubovV s Δ = |Δ| / √(s ^ 2 + Δ ^ 2)` when
`s ≠ 0 ∨ Δ ≠ 0`. -/
theorem two_mul_bogoliubovU_mul_bogoliubovV {s Δ : ℝ} (h : s ≠ 0 ∨ Δ ≠ 0) :
    2 * bogoliubovU s Δ * bogoliubovV s Δ = |Δ| / √(s ^ 2 + Δ ^ 2) := by
  have hpos : 0 < s ^ 2 + Δ ^ 2 := sum_sq_pos_of_ne_zero h
  rw [bogoliubovU_def, bogoliubovV_def]
  have hprod :
      2 * ((1 / √2) * √(1 + s / √(s ^ 2 + Δ ^ 2))) *
          ((1 / √2) * √(1 - s / √(s ^ 2 + Δ ^ 2))) =
        √((1 + s / √(s ^ 2 + Δ ^ 2)) * (1 - s / √(s ^ 2 + Δ ^ 2))) := by
    have hmul :
        2 * ((1 / √2) * √(1 + s / √(s ^ 2 + Δ ^ 2))) *
            ((1 / √2) * √(1 - s / √(s ^ 2 + Δ ^ 2))) =
          (2 * (1 / √2) * (1 / √2)) *
            (√(1 + s / √(s ^ 2 + Δ ^ 2)) * √(1 - s / √(s ^ 2 + Δ ^ 2))) := by ring
    have hcoeff : 2 * (1 / √2) * (1 / √2) = 1 := by
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hs2]
      rw [Real.sq_sqrt (by norm_num)]
    rw [hmul, hcoeff, one_mul, ← Real.sqrt_mul (one_add_div_sqrt_nonneg s Δ)]
  rw [hprod]
  have halg :
      (1 + s / √(s ^ 2 + Δ ^ 2)) * (1 - s / √(s ^ 2 + Δ ^ 2)) =
        Δ ^ 2 / (s ^ 2 + Δ ^ 2) := by
    calc
      (1 + s / √(s ^ 2 + Δ ^ 2)) * (1 - s / √(s ^ 2 + Δ ^ 2)) =
          1 - s ^ 2 / √(s ^ 2 + Δ ^ 2) ^ 2 := by ring
      _ = 1 - s ^ 2 / (s ^ 2 + Δ ^ 2) := by rw [Real.sq_sqrt hpos.le]
      _ = Δ ^ 2 / (s ^ 2 + Δ ^ 2) := by field_simp [hpos.ne']; ring
  rw [halg, Real.sqrt_div (sq_nonneg Δ), Real.sqrt_sq_eq_abs]

/-- Spin-up fermionic annihilation operator $c_\uparrow$ on the 4D single-mode Fock space with
basis $|00\rangle, |\uparrow\rangle, |\downarrow\rangle, |\uparrow\downarrow\rangle$. -/
def fermionCUp : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 2, 3 => 1
    | _, _ => 0

/-- Definitional unfolding of `fermionCUp`. -/
theorem fermionCUp_def :
    fermionCUp =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 0, 1 => 1
        | 2, 3 => 1
        | _, _ => 0 := (rfl)

/-- Spin-down fermionic annihilation operator $c_\downarrow$ on the 4D single-mode Fock space
with basis $|00\rangle, |\uparrow\rangle, |\downarrow\rangle, |\uparrow\downarrow\rangle$. -/
def fermionCDown : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 3 => -1
    | _, _ => 0

/-- Definitional unfolding of `fermionCDown`. -/
theorem fermionCDown_def :
    fermionCDown =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 0, 2 => 1
        | 1, 3 => -1
        | _, _ => 0 := (rfl)

private lemma fermionCUp_apply (i j : Fin 4) :
    fermionCUp i j = if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0 := by
  rw [fermionCUp_def]
  fin_cases i <;> fin_cases j <;> rfl

private lemma fermionCDown_apply (i j : Fin 4) :
    fermionCDown i j = if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then -1 else 0 := by
  rw [fermionCDown_def]
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact canonical anticommutation relations (CAR) for `fermionCUp` and `fermionCDown`. -/
theorem fermion_car :
    fermionCUp * fermionCUp = 0 ∧
    fermionCDown * fermionCDown = 0 ∧
    fermionCUp * fermionCDown + fermionCDown * fermionCUp = 0 ∧
    fermionCUp * fermionCUpᵀ + fermionCUpᵀ * fermionCUp = 1 ∧
    fermionCDown * fermionCDownᵀ + fermionCDownᵀ * fermionCDown = 1 ∧
    fermionCUp * fermionCDownᵀ + fermionCDownᵀ * fermionCUp = 0 ∧
    fermionCDown * fermionCUpᵀ + fermionCUpᵀ * fermionCDown = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.one_apply,
        Matrix.transpose_apply, Fin.sum_univ_four, fermionCUp_apply, fermionCDown_apply] <;>
      norm_num

/-- Spin-up Bogoliubov quasiparticle annihilation operator
$\gamma_\uparrow = u c_\uparrow - v c_\downarrow^\dagger$. -/
def bogoGammaUp (u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  u • fermionCUp - v • fermionCDownᵀ

/-- Definitional unfolding of `bogoGammaUp`. -/
theorem bogoGammaUp_def (u v : ℝ) :
    bogoGammaUp u v = u • fermionCUp - v • fermionCDownᵀ := (rfl)

/-- Spin-down Bogoliubov quasiparticle annihilation operator
$\gamma_\downarrow = u c_\downarrow + v c_\uparrow^\dagger$. -/
def bogoGammaDown (u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  u • fermionCDown + v • fermionCUpᵀ

/-- Definitional unfolding of `bogoGammaDown`. -/
theorem bogoGammaDown_def (u v : ℝ) :
    bogoGammaDown u v = u • fermionCDown + v • fermionCUpᵀ := (rfl)

/-- Inverse Bogoliubov transformation expressing $c_\uparrow, c_\downarrow$ in terms of
$\gamma_\uparrow, \gamma_\downarrow$ when $u^2 + v^2 = 1$. -/
theorem fermion_eq_bogo {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    fermionCUp = u • bogoGammaUp u v + v • (bogoGammaDown u v)ᵀ ∧
    fermionCDown = u • bogoGammaDown u v - v • (bogoGammaUp u v)ᵀ := by
  constructor
  · have h :
        u • bogoGammaUp u v + v • (bogoGammaDown u v)ᵀ = (u ^ 2 + v ^ 2) • fermionCUp := by
      rw [bogoGammaUp_def, bogoGammaDown_def, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_smul, Matrix.transpose_transpose]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h, huv, one_smul]
  · have h :
        u • bogoGammaDown u v - v • (bogoGammaUp u v)ᵀ = (u ^ 2 + v ^ 2) • fermionCDown := by
      rw [bogoGammaUp_def, bogoGammaDown_def, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_smul, Matrix.transpose_transpose]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h, huv, one_smul]

/-- Canonical anticommutation relations for the Bogoliubov quasiparticle operators when
$u^2 + v^2 = 1$. -/
theorem bogo_car {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    bogoGammaUp u v * bogoGammaUp u v = 0 ∧
    bogoGammaDown u v * bogoGammaDown u v = 0 ∧
    bogoGammaUp u v * bogoGammaDown u v + bogoGammaDown u v * bogoGammaUp u v = 0 ∧
    bogoGammaUp u v * (bogoGammaUp u v)ᵀ + (bogoGammaUp u v)ᵀ * bogoGammaUp u v = 1 ∧
    bogoGammaDown u v * (bogoGammaDown u v)ᵀ + (bogoGammaDown u v)ᵀ * bogoGammaDown u v = 1 ∧
    bogoGammaUp u v * (bogoGammaDown u v)ᵀ + (bogoGammaDown u v)ᵀ * bogoGammaUp u v = 0 ∧
    bogoGammaDown u v * (bogoGammaUp u v)ᵀ + (bogoGammaUp u v)ᵀ * bogoGammaDown u v = 0 := by
  rcases fermion_car with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have h1t : fermionCUpᵀ * fermionCUpᵀ = 0 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_zero]
  have h2t : fermionCDownᵀ * fermionCDownᵀ = 0 := by
    rw [← Matrix.transpose_mul, h2, Matrix.transpose_zero]
  have h3t : fermionCUpᵀ * fermionCDownᵀ + fermionCDownᵀ * fermionCUpᵀ = 0 := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add, add_comm, h3,
      Matrix.transpose_zero]
  rw [bogoGammaUp_def, bogoGammaDown_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (u • fermionCUp - v • fermionCDownᵀ) * (u • fermionCUp - v • fermionCDownᵀ)
          = (u * u) • (fermionCUp * fermionCUp) -
              (u * v) • (fermionCUp * fermionCDownᵀ + fermionCDownᵀ * fermionCUp) +
              (v * v) • (fermionCDownᵀ * fermionCDownᵀ) := by
            simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 0 := by
        rw [h1, h6, h2t]
        simp only [smul_zero, sub_zero, add_zero]
  · calc
      (u • fermionCDown + v • fermionCUpᵀ) * (u • fermionCDown + v • fermionCUpᵀ)
          = (u * u) • (fermionCDown * fermionCDown) +
              (u * v) • (fermionCDown * fermionCUpᵀ + fermionCUpᵀ * fermionCDown) +
              (v * v) • (fermionCUpᵀ * fermionCUpᵀ) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 0 := by
        rw [h2, h7, h1t]
        simp only [smul_zero, add_zero]
  · calc
      (u • fermionCUp - v • fermionCDownᵀ) * (u • fermionCDown + v • fermionCUpᵀ) +
          (u • fermionCDown + v • fermionCUpᵀ) * (u • fermionCUp - v • fermionCDownᵀ)
          = (u * u) • (fermionCUp * fermionCDown + fermionCDown * fermionCUp) +
              (u * v) • (fermionCUp * fermionCUpᵀ + fermionCUpᵀ * fermionCUp -
                (fermionCDown * fermionCDownᵀ + fermionCDownᵀ * fermionCDown)) -
              (v * v) • (fermionCUpᵀ * fermionCDownᵀ + fermionCDownᵀ * fermionCUpᵀ) := by
            simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 0 := by
        rw [h3, h4, h5, sub_self, h3t]
        simp only [smul_zero, add_zero, sub_zero]
  · calc
      (u • fermionCUp - v • fermionCDownᵀ) * (u • fermionCUp - v • fermionCDownᵀ)ᵀ +
          (u • fermionCUp - v • fermionCDownᵀ)ᵀ * (u • fermionCUp - v • fermionCDownᵀ)
          = (u ^ 2) • (fermionCUp * fermionCUpᵀ + fermionCUpᵀ * fermionCUp) -
              (u * v) • (fermionCUp * fermionCDown + fermionCDown * fermionCUp) -
              (u * v) • (fermionCUpᵀ * fermionCDownᵀ + fermionCDownᵀ * fermionCUpᵀ) +
              (v ^ 2) • (fermionCDown * fermionCDownᵀ + fermionCDownᵀ * fermionCDown) := by
            rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
              Matrix.transpose_transpose]
            simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 1 := by
        rw [h4, h3, h3t, h5]
        simp only [smul_zero, sub_zero, ← add_smul, huv, one_smul]
  · calc
      (u • fermionCDown + v • fermionCUpᵀ) * (u • fermionCDown + v • fermionCUpᵀ)ᵀ +
          (u • fermionCDown + v • fermionCUpᵀ)ᵀ * (u • fermionCDown + v • fermionCUpᵀ)
          = (u ^ 2) • (fermionCDown * fermionCDownᵀ + fermionCDownᵀ * fermionCDown) +
              (u * v) • (fermionCUp * fermionCDown + fermionCDown * fermionCUp) +
              (u * v) • (fermionCUpᵀ * fermionCDownᵀ + fermionCDownᵀ * fermionCUpᵀ) +
              (v ^ 2) • (fermionCUp * fermionCUpᵀ + fermionCUpᵀ * fermionCUp) := by
            rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
              Matrix.transpose_transpose]
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 1 := by
        rw [h5, h3, h3t, h4]
        simp only [smul_zero, add_zero, ← add_smul, huv, one_smul]
  · calc
      (u • fermionCUp - v • fermionCDownᵀ) * (u • fermionCDown + v • fermionCUpᵀ)ᵀ +
          (u • fermionCDown + v • fermionCUpᵀ)ᵀ * (u • fermionCUp - v • fermionCDownᵀ)
          = (u ^ 2) • (fermionCUp * fermionCDownᵀ + fermionCDownᵀ * fermionCUp) +
              (2 * u * v) • (fermionCUp * fermionCUp - fermionCDownᵀ * fermionCDownᵀ) -
              (v ^ 2) • (fermionCDownᵀ * fermionCUp + fermionCUp * fermionCDownᵀ) := by
            rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
              Matrix.transpose_transpose]
            simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 0 := by
        rw [h6, h1, h2t, sub_self, add_comm (fermionCDownᵀ * fermionCUp), h6]
        simp only [smul_zero, add_zero, sub_zero]
  · calc
      (u • fermionCDown + v • fermionCUpᵀ) * (u • fermionCUp - v • fermionCDownᵀ)ᵀ +
          (u • fermionCUp - v • fermionCDownᵀ)ᵀ * (u • fermionCDown + v • fermionCUpᵀ)
          = (u ^ 2) • (fermionCDown * fermionCUpᵀ + fermionCUpᵀ * fermionCDown) -
              (2 * u * v) • (fermionCDown * fermionCDown - fermionCUpᵀ * fermionCUpᵀ) -
              (v ^ 2) • (fermionCUpᵀ * fermionCDown + fermionCDown * fermionCUpᵀ) := by
            rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
              Matrix.transpose_transpose]
            simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 0 := by
        rw [h7, h2, h1t, sub_self, add_comm (fermionCUpᵀ * fermionCDown), h7]
        simp only [smul_zero, sub_zero]

/-- Single-mode mean-field BCS Hamiltonian matrix on the 4D fermionic Fock space. -/
def meanFieldBCSMode (p : GapParams) (H Δ ξ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (shiftXi p H ξ + p.muB * H) • (fermionCUpᵀ * fermionCUp) +
    (shiftXi p H ξ - p.muB * H) • (fermionCDownᵀ * fermionCDown) -
    Δ • (fermionCUpᵀ * fermionCDownᵀ + fermionCDown * fermionCUp)

/-- Definitional unfolding of `meanFieldBCSMode`. -/
theorem meanFieldBCSMode_def (p : GapParams) (H Δ ξ : ℝ) :
    meanFieldBCSMode p H Δ ξ =
      (shiftXi p H ξ + p.muB * H) • (fermionCUpᵀ * fermionCUp) +
        (shiftXi p H ξ - p.muB * H) • (fermionCDownᵀ * fermionCDown) -
        Δ • (fermionCUpᵀ * fermionCDownᵀ + fermionCDown * fermionCUp) := (rfl)

private lemma quasiEnergy_mul_bogo_sq_sub (p : GapParams) (H Δ ξ : ℝ) :
    quasiEnergy p H Δ ξ *
        (bogoliubovU (shiftXi p H ξ) Δ ^ 2 - bogoliubovV (shiftXi p H ξ) Δ ^ 2) =
      shiftXi p H ξ := by
  let s := shiftXi p H ξ
  by_cases h : s ≠ 0 ∨ Δ ≠ 0
  · rw [bogoliubovU_sq_sub_bogoliubovV_sq h, quasiEnergy_def]
    have hrad : √(s ^ 2 + Δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero h)).ne'
    exact mul_div_cancel₀ s hrad
  · push Not at h
    rcases h with ⟨hs, hΔ⟩
    have hE : quasiEnergy p H Δ ξ = 0 := by
      rw [quasiEnergy_def]
      change √(s ^ 2 + Δ ^ 2) = 0
      rw [hs, hΔ]
      simp
    rw [hE, zero_mul, ← hs]

private lemma quasiEnergy_mul_two_bogo (p : GapParams) (H Δ ξ : ℝ) (hΔ : 0 ≤ Δ) :
    quasiEnergy p H Δ ξ * (2 * bogoliubovU (shiftXi p H ξ) Δ * bogoliubovV (shiftXi p H ξ) Δ) =
      Δ := by
  let s := shiftXi p H ξ
  by_cases h : s ≠ 0 ∨ Δ ≠ 0
  · rw [two_mul_bogoliubovU_mul_bogoliubovV h, quasiEnergy_def]
    have hrad : √(s ^ 2 + Δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero h)).ne'
    rw [mul_div_cancel₀ |Δ| hrad, abs_of_nonneg hΔ]
  · push Not at h
    rcases h with ⟨hs, hΔ0⟩
    have hE : quasiEnergy p H Δ ξ = 0 := by
      rw [quasiEnergy_def]
      change √(s ^ 2 + Δ ^ 2) = 0
      rw [hs, hΔ0]
      simp
    rw [hE, zero_mul, hΔ0]

/-- Mean-field Bogoliubov diagonalization identity on the 4D single-mode fermionic Fock space
for nonnegative gap parameter `0 ≤ Δ`. -/
theorem meanFieldBCSMode_eq_diagonal (p : GapParams) (H Δ ξ : ℝ) (hΔ : 0 ≤ Δ) :
    let s := shiftXi p H ξ
    let u := bogoliubovU s Δ
    let v := bogoliubovV s Δ
    let E := quasiEnergy p H Δ ξ
    let gUp := bogoGammaUp u v
    let gDown := bogoGammaDown u v
    meanFieldBCSMode p H Δ ξ =
      (E + p.muB * H) • (gUpᵀ * gUp) +
        (E - p.muB * H) • (gDownᵀ * gDown) +
        (s - E) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  intro s u v E gUp gDown
  have huv : u ^ 2 + v ^ 2 = 1 := bogoliubovU_sq_add_bogoliubovV_sq s Δ
  have hsub : E * (u ^ 2 - v ^ 2) = s := quasiEnergy_mul_bogo_sq_sub p H Δ ξ
  have hprod : E * (2 * u * v) = Δ := quasiEnergy_mul_two_bogo p H Δ ξ hΔ
  have h2v : 2 * E * v ^ 2 = E - s := by
    have he1 : E * (u ^ 2 + v ^ 2) = E := by rw [huv, mul_one]
    linarith
  rcases fermion_car with ⟨_, _, h3, h4, h5, _, _⟩
  have hc11 : fermionCUp * fermionCUpᵀ = 1 - fermionCUpᵀ * fermionCUp :=
    eq_sub_of_add_eq h4
  have hc22 : fermionCDown * fermionCDownᵀ = 1 - fermionCDownᵀ * fermionCDown :=
    eq_sub_of_add_eq h5
  have h3t : fermionCDownᵀ * fermionCUpᵀ = -(fermionCUpᵀ * fermionCDownᵀ) := by
    have ht : fermionCUpᵀ * fermionCDownᵀ + fermionCDownᵀ * fermionCUpᵀ = 0 := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add, add_comm, h3,
        Matrix.transpose_zero]
    exact eq_neg_of_add_eq_zero_right ht
  have h3c : fermionCUp * fermionCDown = -(fermionCDown * fermionCUp) :=
    eq_neg_of_add_eq_zero_left h3
  have hgUp :
      gUpᵀ * gUp =
        (u ^ 2) • (fermionCUpᵀ * fermionCUp) -
          (v ^ 2) • (fermionCDownᵀ * fermionCDown) +
          (v ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (u * v) • (fermionCUpᵀ * fermionCDownᵀ + fermionCDown * fermionCUp) := by
    dsimp [gUp]
    rw [bogoGammaUp_def, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_transpose]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc22]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hgDown :
      gDownᵀ * gDown =
        -(v ^ 2) • (fermionCUpᵀ * fermionCUp) +
          (u ^ 2) • (fermionCDownᵀ * fermionCDown) +
          (v ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (u * v) • (fermionCUpᵀ * fermionCDownᵀ + fermionCDown * fermionCUp) := by
    dsimp [gDown]
    rw [bogoGammaDown_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_transpose]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc11, h3t, h3c]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h1 : shiftXi p H ξ + p.muB * H =
      E * (u ^ 2 - v ^ 2) + p.muB * H * (u ^ 2 + v ^ 2) := by
    rw [huv, mul_one, hsub]
  have h2 : shiftXi p H ξ - p.muB * H =
      E * (u ^ 2 - v ^ 2) - p.muB * H * (u ^ 2 + v ^ 2) := by
    rw [huv, mul_one, hsub]
  have h3' : Δ = E * (2 * u * v) := hprod.symm
  have h4' : s - E = -(2 * E * v ^ 2) := by linarith
  rw [hgUp, hgDown, meanFieldBCSMode_def, h1, h2, h3', h4']
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact hyperbolic-to-Fermi-Dirac identity appearing in the BCS gap equation with external
magnetic field. -/
theorem sinh_div_cosh_add_cosh_eq (β E muB H : ℝ) :
    Real.sinh (β * E) / (Real.cosh (β * E) + Real.cosh (β * muB * H)) =
      1 - 1 / (Real.exp (β * (E + muB * H)) + 1) - 1 / (Real.exp (β * (E - muB * H)) + 1) := by
  have hcosh_pos : 0 < Real.cosh (β * E) + Real.cosh (β * muB * H) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hexp1_pos : 0 < Real.exp (β * (E + muB * H)) + 1 := add_pos (Real.exp_pos _) one_pos
  have hexp2_pos : 0 < Real.exp (β * (E - muB * H)) + 1 := add_pos (Real.exp_pos _) one_pos
  have hexp_pos : 0 < Real.exp (β * E) := Real.exp_pos _
  have hm_pos : 0 < Real.exp (β * muB * H) := Real.exp_pos _
  have hp1 : Real.exp (β * (E + muB * H)) = Real.exp (β * E) * Real.exp (β * muB * H) := by
    rw [mul_add, ← mul_assoc, Real.exp_add]
  have hp2 : Real.exp (β * (E - muB * H)) = Real.exp (β * E) * (Real.exp (β * muB * H))⁻¹ := by
    rw [mul_sub, ← mul_assoc, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  rw [hp1] at hexp1_pos
  rw [hp2] at hexp2_pos
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hcosh_pos
  rw [Real.sinh_eq, Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, hp1, hp2]
  field_simp [hcosh_pos.ne', hexp1_pos.ne', hexp2_pos.ne', hexp_pos.ne', hm_pos.ne']
  ring

/-! ### 3. Dispersions, FFLO-like shell bounds, intervals, and grand potential -/

/-- Spin-up single-particle dispersion
$\varepsilon_\uparrow(k^2) = \frac{\hbar^2 k^2}{2m} + aH + bH^2 + \mu_B H$. -/
def spinUpDispersion (p : GrandPotentialParams) (H kSq : ℝ) : ℝ :=
  p.hbar ^ 2 * kSq / (2 * p.mass) + p.a * H + p.b * H ^ 2 + p.muB * H

/-- Definitional unfolding of `spinUpDispersion`. -/
theorem spinUpDispersion_def (p : GrandPotentialParams) (H kSq : ℝ) :
    spinUpDispersion p H kSq =
      p.hbar ^ 2 * kSq / (2 * p.mass) + p.a * H + p.b * H ^ 2 + p.muB * H := (rfl)

/-- Spin-down single-particle dispersion
$\varepsilon_\downarrow(k^2) = \frac{\hbar^2 k^2}{2m} + aH + bH^2 - \mu_B H$. -/
def spinDownDispersion (p : GrandPotentialParams) (H kSq : ℝ) : ℝ :=
  p.hbar ^ 2 * kSq / (2 * p.mass) + p.a * H + p.b * H ^ 2 - p.muB * H

/-- Definitional unfolding of `spinDownDispersion`. -/
theorem spinDownDispersion_def (p : GrandPotentialParams) (H kSq : ℝ) :
    spinDownDispersion p H kSq =
      p.hbar ^ 2 * kSq / (2 * p.mass) + p.a * H + p.b * H ^ 2 - p.muB * H := (rfl)

/-- Squared Fermi wave vector $k_{F\uparrow}^2 = \frac{2m}{\hbar^2}(\mu - aH - bH^2 - \mu_B H)$
for spin-up electrons. -/
def kFUpSq (p : GrandPotentialParams) (H : ℝ) : ℝ :=
  2 * p.mass / p.hbar ^ 2 * (p.mu - p.a * H - p.b * H ^ 2 - p.muB * H)

/-- Definitional unfolding of `kFUpSq`. -/
theorem kFUpSq_def (p : GrandPotentialParams) (H : ℝ) :
    kFUpSq p H = 2 * p.mass / p.hbar ^ 2 * (p.mu - p.a * H - p.b * H ^ 2 - p.muB * H) := (rfl)

/-- Squared Fermi wave vector $k_{F\downarrow}^2 = \frac{2m}{\hbar^2}(\mu - aH - bH^2 + \mu_B H)$
for spin-down electrons. -/
def kFDownSq (p : GrandPotentialParams) (H : ℝ) : ℝ :=
  2 * p.mass / p.hbar ^ 2 * (p.mu - p.a * H - p.b * H ^ 2 + p.muB * H)

/-- Definitional unfolding of `kFDownSq`. -/
theorem kFDownSq_def (p : GrandPotentialParams) (H : ℝ) :
    kFDownSq p H = 2 * p.mass / p.hbar ^ 2 * (p.mu - p.a * H - p.b * H ^ 2 + p.muB * H) := (rfl)

/-- Evaluating `spinUpDispersion` at `kFUpSq p H` recovers the chemical potential `p.mu`. -/
theorem spinUpDispersion_kFUpSq {p : GrandPotentialParams} (hp : p.IsPositive) (H : ℝ) :
    spinUpDispersion p H (kFUpSq p H) = p.mu := by
  rw [spinUpDispersion_def, kFUpSq_def]
  field_simp [hp.mass_pos.ne', hp.hbar_pos.ne']
  ring

/-- Evaluating `spinDownDispersion` at `kFDownSq p H` recovers the chemical potential `p.mu`. -/
theorem spinDownDispersion_kFDownSq {p : GrandPotentialParams} (hp : p.IsPositive) (H : ℝ) :
    spinDownDispersion p H (kFDownSq p H) = p.mu := by
  rw [spinDownDispersion_def, kFDownSq_def]
  field_simp [hp.mass_pos.ne', hp.hbar_pos.ne']
  ring

/-- Spin-up squared Fermi wave vector is strictly smaller than spin-down for `0 < H`. -/
theorem kFUpSq_lt_kFDownSq {p : GrandPotentialParams} (hp : p.IsPositive) {H : ℝ} (hH : 0 < H) :
    kFUpSq p H < kFDownSq p H := by
  rw [kFUpSq_def, kFDownSq_def]
  have hscale : 0 < 2 * p.mass / p.hbar ^ 2 :=
    div_pos (mul_pos two_pos hp.mass_pos) (sq_pos_of_pos hp.hbar_pos)
  apply mul_lt_mul_of_pos_left _ hscale
  have hzeeman : 0 < p.muB * H := mul_pos hp.muB_pos hH
  linarith

/-- Minimum spin-up squared wave vector $k_{\min\uparrow}^2$ corresponding to
$\varepsilon_F - \hbar\omega_D$. -/
def kMinUpSq (p : GrandPotentialParams) (H : ℝ) : ℝ :=
  2 * p.mass / p.hbar ^ 2 * (p.mu - p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 - p.muB * H)

/-- Definitional unfolding of `kMinUpSq`. -/
theorem kMinUpSq_def (p : GrandPotentialParams) (H : ℝ) :
    kMinUpSq p H =
      2 * p.mass / p.hbar ^ 2 *
        (p.mu - p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 - p.muB * H) := (rfl)

/-- Maximum spin-down squared wave vector $k_{\max\downarrow}^2$ corresponding to
$\varepsilon_F + \hbar\omega_D$. -/
def kMaxDownSq (p : GrandPotentialParams) (H : ℝ) : ℝ :=
  2 * p.mass / p.hbar ^ 2 * (p.mu + p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 + p.muB * H)

/-- Definitional unfolding of `kMaxDownSq`. -/
theorem kMaxDownSq_def (p : GrandPotentialParams) (H : ℝ) :
    kMaxDownSq p H =
      2 * p.mass / p.hbar ^ 2 *
        (p.mu + p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 + p.muB * H) := (rfl)

/-- For `0 < H`, `kMinUpSq p H` is strictly smaller than every spin-down squared wave vector
`kDownSq` in the Debye shell `p.mu - p.hbar * p.omegaD ≤ spinDownDispersion p H kDownSq`. -/
theorem kMinUpSq_lt_kDownSq {p : GrandPotentialParams} (hp : p.IsPositive) {H kDownSq : ℝ}
    (hH : 0 < H) (hk : p.mu - p.hbar * p.omegaD ≤ spinDownDispersion p H kDownSq) :
    kMinUpSq p H < kDownSq := by
  rw [kMinUpSq_def]
  rw [spinDownDispersion_def] at hk
  have hscale : 0 < 2 * p.mass / p.hbar ^ 2 :=
    div_pos (mul_pos two_pos hp.mass_pos) (sq_pos_of_pos hp.hbar_pos)
  have hzeeman : 0 < p.muB * H := mul_pos hp.muB_pos hH
  have hdiff :
      p.mu - p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 - p.muB * H <
        p.hbar ^ 2 * kDownSq / (2 * p.mass) := by linarith
  calc
    2 * p.mass / p.hbar ^ 2 * (p.mu - p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 - p.muB * H)
        < 2 * p.mass / p.hbar ^ 2 * (p.hbar ^ 2 * kDownSq / (2 * p.mass)) :=
          mul_lt_mul_of_pos_left hdiff hscale
    _ = kDownSq := by
      field_simp [hp.mass_pos.ne', hp.hbar_pos.ne']

/-- For `0 < H`, every spin-up squared wave vector `kUpSq` in the Debye shell
`spinUpDispersion p H kUpSq ≤ p.mu + p.hbar * p.omegaD` is strictly smaller than
`kMaxDownSq p H`. -/
theorem kUpSq_lt_kMaxDownSq {p : GrandPotentialParams} (hp : p.IsPositive) {H kUpSq : ℝ}
    (hH : 0 < H) (hk : spinUpDispersion p H kUpSq ≤ p.mu + p.hbar * p.omegaD) :
    kUpSq < kMaxDownSq p H := by
  rw [kMaxDownSq_def]
  rw [spinUpDispersion_def] at hk
  have hscale : 0 < 2 * p.mass / p.hbar ^ 2 :=
    div_pos (mul_pos two_pos hp.mass_pos) (sq_pos_of_pos hp.hbar_pos)
  have hzeeman : 0 < p.muB * H := mul_pos hp.muB_pos hH
  have hdiff :
      p.hbar ^ 2 * kUpSq / (2 * p.mass) <
        p.mu + p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 + p.muB * H := by linarith
  calc
    kUpSq = 2 * p.mass / p.hbar ^ 2 * (p.hbar ^ 2 * kUpSq / (2 * p.mass)) := by
      field_simp [hp.mass_pos.ne', hp.hbar_pos.ne']
    _ < 2 * p.mass / p.hbar ^ 2 *
          (p.mu + p.hbar * p.omegaD - p.a * H - p.b * H ^ 2 + p.muB * H) :=
          mul_lt_mul_of_pos_left hdiff hscale

/-- Left endpoint of the spin-up $\xi$-integration interval $I_\uparrow$. -/
def spinUpLeft (p : GapParams) (H : ℝ) : ℝ :=
  -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H

/-- Definitional unfolding of `spinUpLeft`. -/
theorem spinUpLeft_def (p : GapParams) (H : ℝ) :
    spinUpLeft p H = -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H := (rfl)

/-- Right endpoint of the spin-up $\xi$-integration interval $I_\uparrow$. -/
def spinUpRight (p : GapParams) (H : ℝ) : ℝ :=
  p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H

/-- Definitional unfolding of `spinUpRight`. -/
theorem spinUpRight_def (p : GapParams) (H : ℝ) :
    spinUpRight p H = p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H := (rfl)

/-- Left endpoint of the spin-down $\xi$-integration interval $I_\downarrow$. -/
def spinDownLeft (p : GapParams) (H : ℝ) : ℝ :=
  -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H

/-- Definitional unfolding of `spinDownLeft`. -/
theorem spinDownLeft_def (p : GapParams) (H : ℝ) :
    spinDownLeft p H = -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H := (rfl)

/-- Right endpoint of the spin-down $\xi$-integration interval $I_\downarrow$. -/
def spinDownRight (p : GapParams) (H : ℝ) : ℝ :=
  p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H

/-- Definitional unfolding of `spinDownRight`. -/
theorem spinDownRight_def (p : GapParams) (H : ℝ) :
    spinDownRight p H = p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H := (rfl)

/-- Lower endpoint of the left strip interval $I_1$. -/
def stripLeftLower (p : GapParams) (H : ℝ) : ℝ :=
  -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H

/-- Definitional unfolding of `stripLeftLower`. -/
theorem stripLeftLower_def (p : GapParams) (H : ℝ) :
    stripLeftLower p H = -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H := (rfl)

/-- Upper endpoint of the left strip interval $I_1$. -/
def stripLeftUpper (p : GapParams) (H : ℝ) : ℝ :=
  -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H

/-- Definitional unfolding of `stripLeftUpper`. -/
theorem stripLeftUpper_def (p : GapParams) (H : ℝ) :
    stripLeftUpper p H = -p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H := (rfl)

/-- Lower endpoint of the right strip interval $I_2$. -/
def stripRightLower (p : GapParams) (H : ℝ) : ℝ :=
  p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H

/-- Definitional unfolding of `stripRightLower`. -/
theorem stripRightLower_def (p : GapParams) (H : ℝ) :
    stripRightLower p H = p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) - p.muB * H := (rfl)

/-- Upper endpoint of the right strip interval $I_2$. -/
def stripRightUpper (p : GapParams) (H : ℝ) : ℝ :=
  p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H

/-- Definitional unfolding of `stripRightUpper`. -/
theorem stripRightUpper_def (p : GapParams) (H : ℝ) :
    stripRightUpper p H = p.hbar * p.omegaD - (p.a * H + p.b * H ^ 2) + p.muB * H := (rfl)

/-- `stripLeftLower p H` coincides with `spinUpLeft p H`. -/
theorem stripLeftLower_eq_spinUpLeft (p : GapParams) (H : ℝ) :
    stripLeftLower p H = spinUpLeft p H := (rfl)

/-- `stripLeftUpper p H` coincides with `spinDownLeft p H`. -/
theorem stripLeftUpper_eq_spinDownLeft (p : GapParams) (H : ℝ) :
    stripLeftUpper p H = spinDownLeft p H := (rfl)

/-- `stripRightLower p H` coincides with `spinUpRight p H`. -/
theorem stripRightLower_eq_spinUpRight (p : GapParams) (H : ℝ) :
    stripRightLower p H = spinUpRight p H := (rfl)

/-- `stripRightUpper p H` coincides with `spinDownRight p H`. -/
theorem stripRightUpper_eq_spinDownRight (p : GapParams) (H : ℝ) :
    stripRightUpper p H = spinDownRight p H := (rfl)

/-- For positive `GapParams`, the spin-up $\xi$-interval has `spinUpLeft p H < spinUpRight p H`.
-/
theorem spinUpLeft_lt_spinUpRight {p : GapParams} (hp : p.IsPositive) (H : ℝ) :
    spinUpLeft p H < spinUpRight p H := by
  rw [spinUpLeft_def, spinUpRight_def]
  linarith [hp.debye_pos]

/-- For positive `GapParams`, the spin-down $\xi$-interval has
`spinDownLeft p H < spinDownRight p H`. -/
theorem spinDownLeft_lt_spinDownRight {p : GapParams} (hp : p.IsPositive) (H : ℝ) :
    spinDownLeft p H < spinDownRight p H := by
  rw [spinDownLeft_def, spinDownRight_def]
  linarith [hp.debye_pos]

/-- For positive `GapParams` and `0 < H`, `stripLeftLower p H < stripLeftUpper p H`. -/
theorem stripLeftLower_lt_stripLeftUpper {p : GapParams} (hp : p.IsPositive) {H : ℝ}
    (hH : 0 < H) : stripLeftLower p H < stripLeftUpper p H := by
  rw [stripLeftLower_def, stripLeftUpper_def]
  linarith [mul_pos hp.muB_pos hH]

/-- For positive `GapParams` and `0 < H`, `stripRightLower p H < stripRightUpper p H`. -/
theorem stripRightLower_lt_stripRightUpper {p : GapParams} (hp : p.IsPositive) {H : ℝ}
    (hH : 0 < H) : stripRightLower p H < stripRightUpper p H := by
  rw [stripRightLower_def, stripRightUpper_def]
  linarith [mul_pos hp.muB_pos hH]

/-- Spin-up integrand in the $\xi$-formulation of the grand potential $\Omega(T, H)$. -/
def upIntegrand (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  let s := shiftXi p.toGapParams H ξ
  let E := quasiEnergy p.toGapParams H (Δ ξ) ξ
  let β := 1 / T
  p.dos (ξ + p.mu) *
    (s - s ^ 2 / E -
      (Δ ξ) ^ 2 / E * (1 / (1 + Real.exp (β * (E + p.muB * H)))) -
      2 * T * Real.log (1 + Real.exp (-β * (E + p.muB * H))))

/-- Definitional unfolding of `upIntegrand`. -/
theorem upIntegrand_def (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) (ξ : ℝ) :
    upIntegrand p T H Δ ξ =
      let s := shiftXi p.toGapParams H ξ
      let E := quasiEnergy p.toGapParams H (Δ ξ) ξ
      let β := 1 / T
      p.dos (ξ + p.mu) *
        (s - s ^ 2 / E -
          (Δ ξ) ^ 2 / E * (1 / (1 + Real.exp (β * (E + p.muB * H)))) -
          2 * T * Real.log (1 + Real.exp (-β * (E + p.muB * H)))) := (rfl)

/-- Spin-down integrand in the $\xi$-formulation of the grand potential $\Omega(T, H)$. -/
def downIntegrand (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  let s := shiftXi p.toGapParams H ξ
  let E := quasiEnergy p.toGapParams H (Δ ξ) ξ
  let β := 1 / T
  p.dos (ξ + p.mu) *
    (s - (s ^ 2 + 2 * (Δ ξ) ^ 2) / E +
      (Δ ξ) ^ 2 / E * (1 / (1 + Real.exp (-β * (E - p.muB * H)))) -
      2 * T * Real.log (1 + Real.exp (-β * (E - p.muB * H))))

/-- Definitional unfolding of `downIntegrand`. -/
theorem downIntegrand_def (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) (ξ : ℝ) :
    downIntegrand p T H Δ ξ =
      let s := shiftXi p.toGapParams H ξ
      let E := quasiEnergy p.toGapParams H (Δ ξ) ξ
      let β := 1 / T
      p.dos (ξ + p.mu) *
        (s - (s ^ 2 + 2 * (Δ ξ) ^ 2) / E +
          (Δ ξ) ^ 2 / E * (1 / (1 + Real.exp (-β * (E - p.muB * H)))) -
          2 * T * Real.log (1 + Real.exp (-β * (E - p.muB * H)))) := (rfl)

/-- Grand potential $\Omega(T, H)$ written as an integral over energy
$\varepsilon \in [\mu - \hbar\omega_D, \mu + \hbar\omega_D]$. -/
def grandPotentialEnergyForm (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ ε in (p.mu - p.hbar * p.omegaD)..(p.mu + p.hbar * p.omegaD),
    upIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 - p.muB * H)) +
  (1 / 2) * (∫ ε in (p.mu - p.hbar * p.omegaD)..(p.mu + p.hbar * p.omegaD),
    downIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 + p.muB * H))

/-- Definitional unfolding of `grandPotentialEnergyForm`. -/
theorem grandPotentialEnergyForm_def (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) :
    grandPotentialEnergyForm p T H Δ =
      (1 / 2) * (∫ ε in (p.mu - p.hbar * p.omegaD)..(p.mu + p.hbar * p.omegaD),
        upIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 - p.muB * H)) +
      (1 / 2) * (∫ ε in (p.mu - p.hbar * p.omegaD)..(p.mu + p.hbar * p.omegaD),
        downIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 + p.muB * H)) := (rfl)

/-- Grand potential $\Omega(T, H)$ in the shifted variable $\xi$ over $I_\uparrow$ and
$I_\downarrow$. -/
def grandPotential (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ ξ in spinUpLeft p.toGapParams H..spinUpRight p.toGapParams H,
    upIntegrand p T H Δ ξ) +
  (1 / 2) * (∫ ξ in spinDownLeft p.toGapParams H..spinDownRight p.toGapParams H,
    downIntegrand p T H Δ ξ)

/-- Definitional unfolding of `grandPotential`. -/
theorem grandPotential_def (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) :
    grandPotential p T H Δ =
      (1 / 2) * (∫ ξ in spinUpLeft p.toGapParams H..spinUpRight p.toGapParams H,
        upIntegrand p T H Δ ξ) +
      (1 / 2) * (∫ ξ in spinDownLeft p.toGapParams H..spinDownRight p.toGapParams H,
        downIntegrand p T H Δ ξ) := (rfl)

/-- Equivalence between the energy-variable grand potential `grandPotentialEnergyForm` and the
shifted-variable grand potential `grandPotential`. -/
theorem grandPotentialEnergyForm_eq_grandPotential (p : GrandPotentialParams) (T H : ℝ)
    (Δ : ℝ → ℝ) :
    grandPotentialEnergyForm p T H Δ = grandPotential p T H Δ := by
  rw [grandPotentialEnergyForm_def, grandPotential_def]
  have hup_int :
      (∫ ε in (p.mu - p.hbar * p.omegaD)..(p.mu + p.hbar * p.omegaD),
        upIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 - p.muB * H)) =
      ∫ ξ in spinUpLeft p.toGapParams H..spinUpRight p.toGapParams H, upIntegrand p T H Δ ξ := by
    have hup_arg (ε : ℝ) :
        upIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 - p.muB * H) =
          upIntegrand p T H Δ (ε - (p.mu + p.a * H + p.b * H ^ 2 + p.muB * H)) := by
      congr 1; ring
    simp_rw [hup_arg]
    rw [intervalIntegral.integral_comp_sub_right (fun ξ ↦ upIntegrand p T H Δ ξ)
      (p.mu + p.a * H + p.b * H ^ 2 + p.muB * H)]
    have h1 : (p.mu - p.hbar * p.omegaD) - (p.mu + p.a * H + p.b * H ^ 2 + p.muB * H) =
        spinUpLeft p.toGapParams H := by rw [spinUpLeft_def]; ring
    have h2 : (p.mu + p.hbar * p.omegaD) - (p.mu + p.a * H + p.b * H ^ 2 + p.muB * H) =
        spinUpRight p.toGapParams H := by rw [spinUpRight_def]; ring
    rw [h1, h2]
  have hdown_int :
      (∫ ε in (p.mu - p.hbar * p.omegaD)..(p.mu + p.hbar * p.omegaD),
        downIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 + p.muB * H)) =
      ∫ ξ in spinDownLeft p.toGapParams H..spinDownRight p.toGapParams H,
        downIntegrand p T H Δ ξ := by
    have hdown_arg (ε : ℝ) :
        downIntegrand p T H Δ (ε - p.mu - p.a * H - p.b * H ^ 2 + p.muB * H) =
          downIntegrand p T H Δ (ε - (p.mu + p.a * H + p.b * H ^ 2 - p.muB * H)) := by
      congr 1; ring
    simp_rw [hdown_arg]
    rw [intervalIntegral.integral_comp_sub_right (fun ξ ↦ downIntegrand p T H Δ ξ)
      (p.mu + p.a * H + p.b * H ^ 2 - p.muB * H)]
    have h3 : (p.mu - p.hbar * p.omegaD) - (p.mu + p.a * H + p.b * H ^ 2 - p.muB * H) =
        spinDownLeft p.toGapParams H := by rw [spinDownLeft_def]; ring
    have h4 : (p.mu + p.hbar * p.omegaD) - (p.mu + p.a * H + p.b * H ^ 2 - p.muB * H) =
        spinDownRight p.toGapParams H := by rw [spinDownRight_def]; ring
    rw [h3, h4]
  exact congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) hup_int)
    (congrArg ((1 / 2 : ℝ) * ·) hdown_int)

/-- Normal-state grand potential $\Omega_N(T, H) = \Omega(T, H)|_{\Delta_\xi = 0}$. -/
def normalGrandPotential (p : GrandPotentialParams) (T H : ℝ) : ℝ :=
  grandPotential p T H (fun _ ↦ 0)

/-- Definitional unfolding of `normalGrandPotential`. -/
theorem normalGrandPotential_def (p : GrandPotentialParams) (T H : ℝ) :
    normalGrandPotential p T H = grandPotential p T H (fun _ ↦ 0) := (rfl)

/-- Superconducting-state grand potential $\Omega_S(T, H) = \Omega(T, H)$. -/
def superGrandPotential (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) : ℝ :=
  grandPotential p T H Δ

/-- Definitional unfolding of `superGrandPotential`. -/
theorem superGrandPotential_def (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) :
    superGrandPotential p T H Δ = grandPotential p T H Δ := (rfl)

/-- Grand potential difference $\Psi(T, H) = \Omega_S(T, H) - \Omega_N(T, H)$. -/
def grandPotentialDiff (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) : ℝ :=
  superGrandPotential p T H Δ - normalGrandPotential p T H

/-- Definitional unfolding of `grandPotentialDiff`. -/
theorem grandPotentialDiff_def (p : GrandPotentialParams) (T H : ℝ) (Δ : ℝ → ℝ) :
    grandPotentialDiff p T H Δ = superGrandPotential p T H Δ - normalGrandPotential p T H := (rfl)

/-- At zero gap function, the grand potential difference `grandPotentialDiff` vanishes. -/
theorem grandPotentialDiff_zero (p : GrandPotentialParams) (T H : ℝ) :
    grandPotentialDiff p T H (fun _ ↦ 0) = 0 := by
  rw [grandPotentialDiff_def, superGrandPotential_def, normalGrandPotential_def, sub_self]

end Papers.arxiv_2501_12609

end

end
