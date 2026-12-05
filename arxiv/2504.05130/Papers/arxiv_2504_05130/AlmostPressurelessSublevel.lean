module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.AlmostPressurelessThetaxx

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Almost-Pressureless Navier–Stokes–Fourier Flow: Sublevel-Uniform Constants & Bounds

Explicit sublevel-uniform upper and lower bounds on all Lagrangian and higher-regularity constants
across bounded initial-data sublevel sets, used to prove `thm_almost_pressureless_uniform`
(**Theorem 2**) with constants quantified uniformly before
the solution and initial energies $(\mathfrak{E}_0, \mathfrak{E}_1)$.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccTh {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceTh {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

/-! ### 4. Sublevel-Uniform Constants & Monotonicity Bounds for Theorem 2 -/

private lemma mul_mono_th {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  mul_le_mul hab hcd hc (ha.trans hab)

private lemma div_mono_th {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hac : a ≤ c) (hdb : d ≤ b) :
    a / b ≤ c / d :=
  (div_le_div_of_nonneg_right hac (hd.le.trans hdb)).trans
    (div_le_div_of_nonneg_left (ha.trans hac) hd hdb)

/-- Sublevel upper bound on `nsfJacobianBound` over $\rho_0 \le \rho_{\max}$ and
$\mathfrak{E}_0, \mathfrak{E}_1 \le E_{\max}$. -/
@[expose] def nsfSublevelJacBound (μ ρ_max E_max : ℝ) : ℝ :=
  Real.exp (2 * Real.sqrt (8 * ρ_max * E_max) / μ) + 1

theorem one_lt_nsfSublevelJacBound (μ ρ_max E_max : ℝ) :
    1 < nsfSublevelJacBound μ ρ_max E_max := by
  dsimp only [nsfSublevelJacBound]
  linarith [Real.exp_pos (2 * Real.sqrt (8 * ρ_max * E_max) / μ)]

/-- Sublevel positive lower bound on `nsfDecayRate` over $\rho_0 \le \rho_{\max}$ and
$\mathfrak{E}_0, \mathfrak{E}_1 \le E_{\max}$. -/
@[expose] def nsfSublevelDecayMin (μ κ ρ_max E_max : ℝ) : ℝ :=
  let c₃ := nsfSublevelJacBound μ ρ_max E_max
  min (min (μ / (4 * c₃ * (4 * ρ_max))) (μ / (4 * c₃)))
    (min (κ / (16 * c₃ * ρ_max)) (κ / (4 * c₃)))

theorem nsfSublevelDecayMin_pos {μ κ ρ_max E_max : ℝ} (hμ : 0 < μ) (hκ : 0 < κ)
    (hρ_max : 0 < ρ_max) :
    0 < nsfSublevelDecayMin μ κ ρ_max E_max := by
  dsimp only [nsfSublevelDecayMin]
  have hc₃ : 0 < nsfSublevelJacBound μ ρ_max E_max :=
    zero_lt_one.trans (one_lt_nsfSublevelJacBound μ ρ_max E_max)
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))

/-- Sublevel upper bound on `vxSupCoeff`. -/
@[expose] def nsfSublevelVxSupCoeff (μ ρ_max E_max : ℝ) : ℝ :=
  let c₃ := nsfSublevelJacBound μ ρ_max E_max
  4 * c₃ ^ 2 * max (4 * ρ_max / μ ^ 2) (4 * c₃ ^ 2 * ρ_max ^ 2 / μ ^ 2)

theorem nsfSublevelVxSupCoeff_pos {μ ρ_max E_max : ℝ} (hμ : 0 < μ) (hρ_max : 0 < ρ_max) :
    0 < nsfSublevelVxSupCoeff μ ρ_max E_max := by
  dsimp only [nsfSublevelVxSupCoeff]
  have hc₃ : 0 < nsfSublevelJacBound μ ρ_max E_max :=
    zero_lt_one.trans (one_lt_nsfSublevelJacBound μ ρ_max E_max)
  have hm : 0 < max (4 * ρ_max / μ ^ 2)
      (4 * nsfSublevelJacBound μ ρ_max E_max ^ 2 * ρ_max ^ 2 / μ ^ 2) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  positivity

/-- Sublevel upper bound on `nsfSourceConst`. -/
@[expose] def nsfSublevelSourceBound (μ κ ρ_max E_max : ℝ) : ℝ :=
  let c₃ := nsfSublevelJacBound μ ρ_max E_max
  let Cvx := nsfSublevelVxSupCoeff μ ρ_max E_max
  let c₅ := 2 * c₃ ^ 3 * ρ_max / μ
  let c₆_raw := max (4 * c₃ ^ 5 * μ)
    (max (8 * c₃ ^ 3 * ρ_max / μ) (16 * c₃ ^ 5 * ρ_max ^ 2 / μ))
  let c₆ := max (c₆_raw * Cvx) c₆_raw
  let c₈ := max (16 * c₃ ^ 3 * μ ^ 2 / κ) (64 * c₃ ^ 3 * ρ_max ^ 2 / κ)
  let c₉ := max (max (4 * c₃ ^ 5 * κ)
        (max (320 * c₃ ^ 3 * μ ^ 2 / κ) (80 * c₃ ^ 5 * μ ^ 2 / κ)))
    (max (80 * c₃ ^ 3 * ρ_max / κ)
      (max (160 * c₃ ^ 3 * ρ_max ^ 2 / κ) (160 * c₃ ^ 5 * ρ_max ^ 2 / κ)))
  max (max c₅ c₆) (max c₈ c₉)

/-- Sublevel upper bound on `nsfMasterBaseCoeff`. -/
@[expose] def nsfSublevelMasterBase (μ κ ρ_max E_max M_uy0 M_θy0 : ℝ) : ℝ :=
  let c₁ := nsfSublevelDecayMin μ κ ρ_max E_max
  let c₂ := nsfSublevelSourceBound μ κ ρ_max E_max
  let Cvx := nsfSublevelVxSupCoeff μ ρ_max E_max
  let E_init := (3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2) * (2 * E_max)
  let A₀ := Real.exp ((c₂ / c₁) * E_init)
  let C₂₈ := 1 + c₂ * Cvx * A₀ / (2 * c₁) + 2 * c₂ ^ 2 * Cvx ^ 2 * A₀ ^ 2 / c₁ ^ 2 +
    c₂ * Cvx * A₀ ^ 2 / (2 * c₁) + c₂ * Cvx ^ 2 * A₀ ^ 2 / c₁
  (2 + A₀ + c₂ * Cvx * A₀ / c₁ + C₂₈) / min 1 c₁

/-- Sublevel upper bound on `nsfEnergyPolyConst` (independent of initial energies). -/
@[expose] def nsfSublevelPolyConst (μ κ ρ_max E_max M_uy0 M_θy0 : ℝ) : ℝ :=
  let K_init : ℝ := 3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2
  2 * nsfSublevelMasterBase μ κ ρ_max E_max M_uy0 M_θy0 * (K_init + 4 * K_init ^ 3)

theorem nsfSublevelPolyConst_pos {μ κ ρ_max E_max M_uy0 M_θy0 : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ) (hρ_max : 0 < ρ_max) :
    0 < nsfSublevelPolyConst μ κ ρ_max E_max M_uy0 M_θy0 := by
  dsimp only [nsfSublevelPolyConst, nsfSublevelMasterBase]
  have hc₁ := nsfSublevelDecayMin_pos (E_max := E_max) hμ hκ hρ_max
  have hmin : 0 < min 1 (nsfSublevelDecayMin μ κ ρ_max E_max) := lt_min zero_lt_one hc₁
  have hCvx := nsfSublevelVxSupCoeff_pos (E_max := E_max) hμ hρ_max
  have hc₃ : 0 < nsfSublevelJacBound μ ρ_max E_max :=
    zero_lt_one.trans (one_lt_nsfSublevelJacBound μ ρ_max E_max)
  have hc₂ : 0 ≤ nsfSublevelSourceBound μ κ ρ_max E_max := by
    dsimp only [nsfSublevelSourceBound]
    exact le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  positivity

/-- Sublevel ceiling on `nsfEnergyBound` over $\mathfrak{E}_0, \mathfrak{E}_1 \le E_{\max}$. -/
@[expose] def nsfSublevelEnergyMax (μ κ ρ_max E_max M_uy0 M_θy0 : ℝ) : ℝ :=
  nsfSublevelPolyConst μ κ ρ_max E_max M_uy0 M_θy0 * (2 * E_max + 2 * E_max ^ 3)

theorem nsfSublevelEnergyMax_nonneg {μ κ ρ_max E_max M_uy0 M_θy0 : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ) (hρ_max : 0 < ρ_max) (hE_max : 0 ≤ E_max) :
    0 ≤ nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0 := by
  dsimp only [nsfSublevelEnergyMax]
  have := nsfSublevelPolyConst_pos (E_max := E_max) (M_uy0 := M_uy0) (M_θy0 := M_θy0) hμ hκ hρ_max
  positivity

/-- Sublevel uniform threshold $M_0(\mu, \kappa, \rho_{\max}, E_{\max}, M_{u_y}, M_{\theta_y})$
($\ge 1$) valid simultaneously for all initial data in the bounded sublevel class. -/
@[expose] def nsfSublevelThresholdM (μ κ ρ_max E_max M_uy0 M_θy0 : ℝ) : ℝ :=
  let c₁ := nsfSublevelDecayMin μ κ ρ_max E_max
  let c₂ := nsfSublevelSourceBound μ κ ρ_max E_max
  let Cvx := nsfSublevelVxSupCoeff μ ρ_max E_max
  let E_init := (3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2) * (2 * E_max)
  let A₀ := Real.exp ((c₂ / c₁) * E_init)
  let β := 4 * c₂ ^ 2 * ρ_max / c₁
  let B := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  let B_Θx := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B
  let Q₂₄ := A₀ * Real.exp (β * B) * (β * E_init + 2 * c₂ * (B_Θx + 2 * ρ_max))
  let R := Cvx * (B * Q₂₄) + Cvx * B_Θx
  let V₀ := Cvx * A₀ * E_init
  let Q₂₇ := c₂ * (2 * V₀ * (4 * c₂ * ρ_max / c₁) + 2 * R + B_Θx)
  let B₂₇' := 1 + (2 * c₂ * Cvx * A₀ / c₁) * E_init
  let rem₁ := (V₀ * Q₂₇ + R * B₂₇' + R * Q₂₇) / c₁
  let rem₂ := (V₀ * Q₂₄ + R * A₀ + R * Q₂₄) / c₁
  let rem₃ := (V₀ ^ 2 * (4 * c₂ * ρ_max) +
    (2 * V₀ * R + R ^ 2) + (2 * V₀ * R + R ^ 2) * (4 * c₂ * ρ_max)) / c₁
  let rem₄ := (V₀ + R) * (2 * ρ_max) + B_Θx * (1 + V₀ + R)
  let Q₂₈ := c₂ * (rem₁ + rem₂ + rem₃ + rem₄)
  let Q_fac := (4 * c₂ * ρ_max + Q₂₄ + Q₂₇ + Q₂₈) / min 1 c₁
  max 1 (max (4 * Q_fac) (4 * ρ_max * Real.sqrt (2 * B_Θx) / (μ * c₁)))

theorem one_le_nsfSublevelThresholdM (μ κ ρ_max E_max M_uy0 M_θy0 : ℝ) :
    1 ≤ nsfSublevelThresholdM μ κ ρ_max E_max M_uy0 M_θy0 :=
  le_max_left _ _

/-- Sublevel upper bound on `etaxxBoundConstNSF`. -/
@[expose] def nsfSublevelEtaxxConst (μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ) : ℝ :=
  let c₃ := nsfSublevelJacBound μ ρ_max E_max
  let c₁ := nsfSublevelDecayMin μ κ ρ_max E_max
  let Cvx := nsfSublevelVxSupCoeff μ ρ_max E_max
  let B := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  let K_Θx := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B
  let K_vx := Cvx * (B + K_Θx)
  let C_α := c₃ * (μ * Real.sqrt K_vx + ρ_max * Real.sqrt (2 * K_Θx))
  let C_β := 2 * (2 * c₃ * Real.sqrt (ρ_max * B) +
    M_ρy0 * Real.sqrt (4 * K_Θx) + ρ_max * Real.sqrt K_Θx)
  ((1 / μ) * (C_β * (2 / c₁))) * Real.exp ((1 / μ) * (C_α * (2 / c₁)))

/-- Sublevel upper bound on `vxxDecayConstNSF`. -/
@[expose] def nsfSublevelVxxConst (μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ) : ℝ :=
  let c₃ := nsfSublevelJacBound μ ρ_max E_max
  let Cvx := nsfSublevelVxSupCoeff μ ρ_max E_max
  let B := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  let K_Θx := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B
  let K_vx := Cvx * (B + K_Θx)
  let C_α := c₃ * (μ * Real.sqrt K_vx + ρ_max * Real.sqrt (2 * K_Θx))
  let C_eta := nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0
  (3 * C_α ^ 2 * C_eta ^ 2 + 12 * c₃ ^ 2 * ρ_max * B +
    24 * M_ρy0 ^ 2 * K_Θx + 6 * ρ_max ^ 2 * K_Θx) / μ ^ 2

/-- Sublevel upper bound on `thetaxSupConstNSF`. -/
@[expose] def nsfSublevelThetaxSupConst (μ κ ρ_max E_max M_uy0 M_θy0 : ℝ) : ℝ :=
  let c₃ := nsfSublevelJacBound μ ρ_max E_max
  let Cvx := nsfSublevelVxSupCoeff μ ρ_max E_max
  let B := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  let K_Θx := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B
  let K_vx := Cvx * (B + K_Θx)
  (2 * c₃ / κ) * (Real.sqrt (2 * ρ_max * B) +
    2 * ρ_max * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
    2 * μ * c₃ * K_vx)

/-- Sublevel upper bound on `ThetaxxDecayConstNSF`. -/
@[expose] def nsfSublevelThetaxxConst (μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ) : ℝ :=
  let c₃ := nsfSublevelJacBound μ ρ_max E_max
  let Cvx := nsfSublevelVxSupCoeff μ ρ_max E_max
  let B := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  let K_Θx := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B
  let K_vx := Cvx * (B + K_Θx)
  let C_eta := nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0
  let C_Θx_sup := nsfSublevelThetaxSupConst μ κ ρ_max E_max M_uy0 M_θy0
  (2 * (κ * c₃ * C_Θx_sup) ^ 2 * C_eta ^ 2 +
    24 * c₃ ^ 2 * ρ_max * B +
    48 * c₃ ^ 2 * (ρ_max * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
    48 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) / κ ^ 2

theorem nsfSublevelEtaxxConst_nonneg {μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ) (hρ_max : 0 < ρ_max) (hMρy0 : 0 ≤ M_ρy0) :
    0 ≤ nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 := by
  dsimp only [nsfSublevelEtaxxConst]
  have hc₃ : 0 < nsfSublevelJacBound μ ρ_max E_max :=
    zero_lt_one.trans (one_lt_nsfSublevelJacBound μ ρ_max E_max)
  have hc₁ := nsfSublevelDecayMin_pos (E_max := E_max) hμ hκ hρ_max
  positivity

theorem nsfSublevelVxxConst_nonneg {μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ) (hρ_max : 0 < ρ_max) (hE_max : 0 ≤ E_max) :
    0 ≤ nsfSublevelVxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 := by
  dsimp only [nsfSublevelVxxConst]
  have hB := nsfSublevelEnergyMax_nonneg (M_uy0 := M_uy0) (M_θy0 := M_θy0) hμ hκ hρ_max hE_max
  positivity

theorem nsfSublevelThetaxSupConst_nonneg {μ κ ρ_max E_max M_uy0 M_θy0 : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ) (hρ_max : 0 < ρ_max) (hE_max : 0 ≤ E_max) :
    0 ≤ nsfSublevelThetaxSupConst μ κ ρ_max E_max M_uy0 M_θy0 := by
  dsimp only [nsfSublevelThetaxSupConst]
  have hc₃ : 0 < nsfSublevelJacBound μ ρ_max E_max :=
    zero_lt_one.trans (one_lt_nsfSublevelJacBound μ ρ_max E_max)
  have hCvx := nsfSublevelVxSupCoeff_pos (E_max := E_max) hμ hρ_max
  have hB := nsfSublevelEnergyMax_nonneg (M_uy0 := M_uy0) (M_θy0 := M_θy0) hμ hκ hρ_max hE_max
  positivity

theorem nsfSublevelThetaxxConst_nonneg {μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ) (hρ_max : 0 < ρ_max) (hE_max : 0 ≤ E_max) :
    0 ≤ nsfSublevelThetaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 := by
  dsimp only [nsfSublevelThetaxxConst]
  have hB := nsfSublevelEnergyMax_nonneg (M_uy0 := M_uy0) (M_θy0 := M_θy0) hμ hκ hρ_max hE_max
  positivity

namespace NSFLagrangianTrajectoryMap

variable {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
  {sol : EulerianNSFSol μ κ M a b ρ u θ} (tr : NSFLagrangianTrajectoryMap sol)

/-- Sublevel monotonicity of the base Lagrangian constants, energy ceiling, and threshold $M_0$. -/
theorem nsfSublevel_base_bounds (hμ : 0 < μ) (hκ : 0 < κ)
    {ρ_max E_max M_uy0 M_θy0 : ℝ} (hρ_max : 0 < ρ_max) (_hE_max : 0 ≤ E_max)
    (hMuy0_nn : 0 ≤ M_uy0) (hMθy0_nn : 0 ≤ M_θy0)
    (hρ_ub : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ x 0 ≤ ρ_max)
    (hMuy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.uy x 0| ≤ M_uy0)
    (hMθy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.θy x 0| ≤ M_θy0)
    {E₀ E₁ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀)
    (hE₀_max : E₀ ≤ E_max)
    (hE₁ : (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2) ≤ E₁)
    (hE₁_max : E₁ ≤ E_max) :
    let lsol := tr.toLagrangianNSFSol hμ
    lsol.nsfJacobianBound μ ≤ nsfSublevelJacBound μ ρ_max E_max ∧
    nsfSublevelDecayMin μ κ ρ_max E_max ≤ lsol.nsfDecayRate μ κ ∧
    lsol.nsfDecayRate μ κ ≤ μ / 4 ∧
    lsol.vxSupCoeff μ ≤ nsfSublevelVxSupCoeff μ ρ_max E_max ∧
    lsol.initialTempGradEnergy ≤ 2 * M_θy0 ^ 2 ∧
    tr.nsfEnergyPolyConst hμ κ M_uy0 M_θy0 ≤
      nsfSublevelPolyConst μ κ ρ_max E_max M_uy0 M_θy0 ∧
    lsol.nsfThresholdM μ κ ≤ nsfSublevelThresholdM μ κ ρ_max E_max M_uy0 M_θy0 := by
  intro lsol
  obtain ⟨hE₀_nn, hE₁_nn, hbas_le, hEinit_le⟩ :=
    tr.nsfInitialEnergy_and_basic_le hμ hMuy0_bd hMθy0_bd hE₀ hE₁
  have hEmax_nn : 0 ≤ E_max := hE₀_nn.trans hE₀_max
  have hmass_le : lsol.totalMass ≤ 2 * ρ_max := by
    change ∫ x in (-1 : ℝ)..1, ρ x 0 ≤ 2 * ρ_max
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intIccTh (by norm_num) lsol.ρ₀_cont)
      (intervalIntegrable_const (μ := volume) (c := ρ_max)) hρ_ub
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hmd_le : lsol.maxDensity ≤ ρ_max := lsol.maxDensity_le hρ_ub
  have hmd_pos : 0 < lsol.maxDensity := lsol.maxDensity_pos
  have hc₃_pos : 0 < lsol.nsfJacobianBound μ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < lsol.nsfDecayRate μ κ := lsol.nsfDecayRate_pos hμ hκ
  have hE0_nn : 0 ≤ lsol.nsfInitialEnergy := lsol.nsfInitialEnergy_nonneg
  have hc₃_gt1 : 1 < lsol.nsfJacobianBound μ := lsol.one_lt_nsfJacobianBound hμ
  have hc₃_le : lsol.nsfJacobianBound μ ≤ nsfSublevelJacBound μ ρ_max E_max := by
    have hbas_max : lsol.basicInitialEnergy ≤ 2 * E_max := by linarith
    have hprod : 2 * lsol.totalMass * lsol.basicInitialEnergy ≤ 8 * ρ_max * E_max := by
      have hm := mul_mono_th (by have := lsol.totalMass_pos; positivity)
        lsol.basicInitialEnergy_nonneg (show 2 * lsol.totalMass ≤ 4 * ρ_max by linarith) hbas_max
      linarith [show 4 * ρ_max * (2 * E_max) = 8 * ρ_max * E_max by ring]
    change Real.exp (2 * Real.sqrt (2 * lsol.totalMass * lsol.basicInitialEnergy) / μ) + 1 ≤
      Real.exp (2 * Real.sqrt (8 * ρ_max * E_max) / μ) + 1
    exact add_le_add (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) zero_le_two) hμ.le)) le_rfl
  set c₃_bar := nsfSublevelJacBound μ ρ_max E_max
  have hc₁_ge : nsfSublevelDecayMin μ κ ρ_max E_max ≤ lsol.nsfDecayRate μ κ := by
    change min (min (μ / (4 * c₃_bar * (4 * ρ_max))) (μ / (4 * c₃_bar)))
        (min (κ / (16 * c₃_bar * ρ_max)) (κ / (4 * c₃_bar))) ≤
      min (min (μ / (4 * lsol.nsfJacobianBound μ * (2 * lsol.totalMass)))
        (μ / (4 * lsol.nsfJacobianBound μ)))
        (min (κ / (16 * lsol.nsfJacobianBound μ * lsol.maxDensity))
          (κ / (4 * lsol.nsfJacobianBound μ)))
    refine min_le_min (min_le_min ?_ ?_) (min_le_min ?_ ?_)
    · apply div_le_div_of_nonneg_left hμ.le (by have := lsol.totalMass_pos; positivity)
      exact mul_mono_th (by positivity) (by have := lsol.totalMass_pos; positivity)
        (by linarith [hc₃_le]) (by linarith [hmass_le])
    · exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith [hc₃_le])
    · apply div_le_div_of_nonneg_left hκ.le (by positivity)
      exact mul_mono_th (by positivity) hmd_pos.le (by linarith [hc₃_le]) hmd_le
    · exact div_le_div_of_nonneg_left hκ.le (by positivity) (by linarith [hc₃_le])
  have hc₁_ub : lsol.nsfDecayRate μ κ ≤ μ / 4 :=
    (lsol.nsfDecayRate_le_velDecayRate μ κ).trans
      ((min_le_right _ _).trans
        (div_le_div_of_nonneg_left hμ.le (by norm_num) (by linarith [hc₃_gt1])))
  set c₁_min := nsfSublevelDecayMin μ κ ρ_max E_max
  have hc₁_min_pos : 0 < c₁_min := nsfSublevelDecayMin_pos hμ hκ hρ_max
  have hmin1_pos : 0 < min 1 c₁_min := lt_min zero_lt_one hc₁_min_pos
  have hmin1_le : min 1 c₁_min ≤ min 1 (lsol.nsfDecayRate μ κ) := min_le_min le_rfl hc₁_ge
  have hc₃_2 : lsol.nsfJacobianBound μ ^ 2 ≤ c₃_bar ^ 2 := pow_le_pow_left₀ hc₃_pos.le hc₃_le 2
  have hc₃_3 : lsol.nsfJacobianBound μ ^ 3 ≤ c₃_bar ^ 3 := pow_le_pow_left₀ hc₃_pos.le hc₃_le 3
  have hc₃_5 : lsol.nsfJacobianBound μ ^ 5 ≤ c₃_bar ^ 5 := pow_le_pow_left₀ hc₃_pos.le hc₃_le 5
  have hmd_2 : lsol.maxDensity ^ 2 ≤ ρ_max ^ 2 := pow_le_pow_left₀ hmd_pos.le hmd_le 2
  have hCvx_le : lsol.vxSupCoeff μ ≤ nsfSublevelVxSupCoeff μ ρ_max E_max := by
    change 4 * lsol.nsfJacobianBound μ ^ 2 *
        max (2 * lsol.totalMass / μ ^ 2)
          (4 * lsol.nsfJacobianBound μ ^ 2 * lsol.maxDensity ^ 2 / μ ^ 2) ≤
      4 * c₃_bar ^ 2 * max (4 * ρ_max / μ ^ 2) (4 * c₃_bar ^ 2 * ρ_max ^ 2 / μ ^ 2)
    refine mul_mono_th (by positivity)
      (le_trans (by have := lsol.totalMass_pos; positivity) (le_max_left _ _))
      (mul_le_mul_of_nonneg_left hc₃_2 (by norm_num)) (max_le_max ?_ ?_)
    · exact div_le_div_of_nonneg_right (by linarith [hmass_le]) (sq_nonneg μ)
    · exact div_le_div_of_nonneg_right
        (mul_mono_th (by positivity) (sq_nonneg _)
          (mul_le_mul_of_nonneg_left hc₃_2 (by norm_num)) hmd_2) (sq_nonneg μ)
  set Cvx_bar := nsfSublevelVxSupCoeff μ ρ_max E_max
  have hCvx_pos : 0 < lsol.vxSupCoeff μ := lsol.vxSupCoeff_pos hμ
  have hc₂_le : lsol.nsfSourceConst μ κ ≤ nsfSublevelSourceBound μ κ ρ_max E_max := by
    have hc₅ : lsol.velSourceConst μ ≤ 2 * c₃_bar ^ 3 * ρ_max / μ :=
      div_le_div_of_nonneg_right
        (mul_mono_th (by positivity) hmd_pos.le
          (mul_le_mul_of_nonneg_left hc₃_3 zero_le_two) hmd_le) hμ.le
    have hc₆_raw : lsol.vtRawConst μ ≤ max (4 * c₃_bar ^ 5 * μ)
        (max (8 * c₃_bar ^ 3 * ρ_max / μ) (16 * c₃_bar ^ 5 * ρ_max ^ 2 / μ)) := by
      change max (4 * lsol.nsfJacobianBound μ ^ 5 * μ)
          (max (8 * lsol.nsfJacobianBound μ ^ 3 * lsol.maxDensity / μ)
            (16 * lsol.nsfJacobianBound μ ^ 5 * lsol.maxDensity ^ 2 / μ)) ≤ _
      refine max_le_max (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_5 (by norm_num))
        hμ.le) (max_le_max ?_ ?_)
      · exact div_le_div_of_nonneg_right
          (mul_mono_th (by positivity) hmd_pos.le
            (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) hmd_le) hμ.le
      · exact div_le_div_of_nonneg_right
          (mul_mono_th (by positivity) (sq_nonneg _)
            (mul_le_mul_of_nonneg_left hc₃_5 (by norm_num)) hmd_2) hμ.le
    have hc₆ : lsol.vtSourceConst μ ≤
        max (max (4 * c₃_bar ^ 5 * μ)
          (max (8 * c₃_bar ^ 3 * ρ_max / μ) (16 * c₃_bar ^ 5 * ρ_max ^ 2 / μ)) * Cvx_bar)
          (max (4 * c₃_bar ^ 5 * μ)
            (max (8 * c₃_bar ^ 3 * ρ_max / μ) (16 * c₃_bar ^ 5 * ρ_max ^ 2 / μ))) :=
      max_le_max (mul_mono_th (lsol.vtRawConst_pos hμ).le hCvx_pos.le hc₆_raw hCvx_le) hc₆_raw
    have hc₈ : lsol.tempSourceConst μ κ ≤
        max (16 * c₃_bar ^ 3 * μ ^ 2 / κ) (64 * c₃_bar ^ 3 * ρ_max ^ 2 / κ) :=
      max_le_max
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) (sq_nonneg μ))
          hκ.le)
        (div_le_div_of_nonneg_right
          (mul_mono_th (by positivity) (sq_nonneg _)
            (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) hmd_2) hκ.le)
    have hc₉ : lsol.thetatSourceConst μ κ ≤
        max (max (4 * c₃_bar ^ 5 * κ)
              (max (320 * c₃_bar ^ 3 * μ ^ 2 / κ) (80 * c₃_bar ^ 5 * μ ^ 2 / κ)))
          (max (80 * c₃_bar ^ 3 * ρ_max / κ)
            (max (160 * c₃_bar ^ 3 * ρ_max ^ 2 / κ) (160 * c₃_bar ^ 5 * ρ_max ^ 2 / κ))) := by
      change max (max (4 * lsol.nsfJacobianBound μ ^ 5 * κ)
            (max (320 * lsol.nsfJacobianBound μ ^ 3 * μ ^ 2 / κ)
              (80 * lsol.nsfJacobianBound μ ^ 5 * μ ^ 2 / κ)))
        (max (80 * lsol.nsfJacobianBound μ ^ 3 * lsol.maxDensity / κ)
          (max (160 * lsol.nsfJacobianBound μ ^ 3 * lsol.maxDensity ^ 2 / κ)
            (160 * lsol.nsfJacobianBound μ ^ 5 * lsol.maxDensity ^ 2 / κ))) ≤ _
      refine max_le_max (max_le_max ?_ (max_le_max ?_ ?_)) (max_le_max ?_ (max_le_max ?_ ?_))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_5 (by norm_num)) hκ.le
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) (sq_nonneg μ))
          hκ.le
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_5 (by norm_num)) (sq_nonneg μ))
          hκ.le
      · exact div_le_div_of_nonneg_right
          (mul_mono_th (by positivity) hmd_pos.le
            (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) hmd_le) hκ.le
      · exact div_le_div_of_nonneg_right
          (mul_mono_th (by positivity) (sq_nonneg _)
            (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) hmd_2) hκ.le
      · exact div_le_div_of_nonneg_right
          (mul_mono_th (by positivity) (sq_nonneg _)
            (mul_le_mul_of_nonneg_left hc₃_5 (by norm_num)) hmd_2) hκ.le
    exact max_le_max (max_le_max hc₅ hc₆) (max_le_max hc₈ hc₉)
  set c₂_bar := nsfSublevelSourceBound μ κ ρ_max E_max
  have hc₂_pos : 0 < lsol.nsfSourceConst μ κ := lsol.nsfSourceConst_pos hμ hκ
  have hG₀_le : lsol.initialTempGradEnergy ≤ 2 * M_θy0 ^ 2 := by
    change ∫ x in (-1 : ℝ)..1, lsol.Θx x 0 ^ 2 ≤ 2 * M_θy0 ^ 2
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intIccTh (by norm_num) ((sliceTh lsol.Θx_cont le_rfl).pow 2))
      (intervalIntegrable_const (μ := volume) (c := M_θy0 ^ 2))
      fun x hx ↦ by
        change (sol.θy (tr.η x 0) 0 * tr.ηx x 0) ^ 2 ≤ M_θy0 ^ 2
        rw [tr.η_init hx, tr.ηx_init x, mul_one, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMθy0_bd x hx) 2
    simp only [Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  set K_init : ℝ := 3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2
  set E_init_bar : ℝ := K_init * (2 * E_max)
  have hEinit_max : lsol.nsfInitialEnergy ≤ E_init_bar :=
    hEinit_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  set A₀_bar : ℝ := Real.exp ((c₂_bar / c₁_min) * E_init_bar)
  have hA₀_le : lsol.accelExpBase μ κ ≤ A₀_bar :=
    Real.exp_le_exp.mpr (mul_mono_th (by positivity) lsol.nsfInitialEnergy_nonneg
      (div_mono_th hc₂_pos.le hc₁_min_pos hc₂_le hc₁_ge) hEinit_max)
  have hA₀_pos : 0 < lsol.accelExpBase μ κ := lsol.accelExpBase_pos μ κ
  have hprod_cCA : lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ ≤
      c₂_bar * Cvx_bar * A₀_bar :=
    mul_mono_th (by positivity) hA₀_pos.le
      (mul_mono_th hc₂_pos.le hCvx_pos.le hc₂_le hCvx_le) hA₀_le
  have hC₂₈_le : lsol.thetatCubicBaseCoeff μ κ ≤
      1 + c₂_bar * Cvx_bar * A₀_bar / (2 * c₁_min) +
        2 * c₂_bar ^ 2 * Cvx_bar ^ 2 * A₀_bar ^ 2 / c₁_min ^ 2 +
        c₂_bar * Cvx_bar * A₀_bar ^ 2 / (2 * c₁_min) +
        c₂_bar * Cvx_bar ^ 2 * A₀_bar ^ 2 / c₁_min := by
    change 1 + lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ /
          (2 * lsol.nsfDecayRate μ κ) +
        2 * lsol.nsfSourceConst μ κ ^ 2 * lsol.vxSupCoeff μ ^ 2 * lsol.accelExpBase μ κ ^ 2 /
          lsol.nsfDecayRate μ κ ^ 2 +
        lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ ^ 2 /
          (2 * lsol.nsfDecayRate μ κ) +
        lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ ^ 2 * lsol.accelExpBase μ κ ^ 2 /
          lsol.nsfDecayRate μ κ ≤ _
    have hA2 : lsol.accelExpBase μ κ ^ 2 ≤ A₀_bar ^ 2 := pow_le_pow_left₀ hA₀_pos.le hA₀_le 2
    have hCvx2 : lsol.vxSupCoeff μ ^ 2 ≤ Cvx_bar ^ 2 := pow_le_pow_left₀ hCvx_pos.le hCvx_le 2
    have hc₂_2 : lsol.nsfSourceConst μ κ ^ 2 ≤ c₂_bar ^ 2 := pow_le_pow_left₀ hc₂_pos.le hc₂_le 2
    have hc₁_2 : c₁_min ^ 2 ≤ lsol.nsfDecayRate μ κ ^ 2 := pow_le_pow_left₀ hc₁_min_pos.le hc₁_ge 2
    have t1 : lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ /
        (2 * lsol.nsfDecayRate μ κ) ≤ c₂_bar * Cvx_bar * A₀_bar / (2 * c₁_min) :=
      div_mono_th (by positivity) (by positivity) hprod_cCA (by linarith [hc₁_ge])
    have t2 : 2 * lsol.nsfSourceConst μ κ ^ 2 * lsol.vxSupCoeff μ ^ 2 * lsol.accelExpBase μ κ ^ 2 /
        lsol.nsfDecayRate μ κ ^ 2 ≤ 2 * c₂_bar ^ 2 * Cvx_bar ^ 2 * A₀_bar ^ 2 / c₁_min ^ 2 :=
      div_mono_th (by positivity) (by positivity)
        (mul_mono_th (by positivity) (by positivity)
          (mul_mono_th (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hc₂_2 zero_le_two) hCvx2) hA2) hc₁_2
    have t3 : lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ ^ 2 /
        (2 * lsol.nsfDecayRate μ κ) ≤ c₂_bar * Cvx_bar * A₀_bar ^ 2 / (2 * c₁_min) :=
      div_mono_th (by positivity) (by positivity)
        (mul_mono_th (by positivity) (by positivity)
          (mul_mono_th hc₂_pos.le hCvx_pos.le hc₂_le hCvx_le) hA2) (by linarith [hc₁_ge])
    have t4 : lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ ^ 2 * lsol.accelExpBase μ κ ^ 2 /
        lsol.nsfDecayRate μ κ ≤ c₂_bar * Cvx_bar ^ 2 * A₀_bar ^ 2 / c₁_min :=
      div_mono_th (by positivity) hc₁_min_pos
        (mul_mono_th (by positivity) (by positivity)
          (mul_mono_th hc₂_pos.le (by positivity) hc₂_le hCvx2) hA2) hc₁_ge
    exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl t1) t2) t3) t4
  have hCm_le : lsol.nsfMasterBaseCoeff μ κ ≤
      nsfSublevelMasterBase μ κ ρ_max E_max M_uy0 M_θy0 := by
    change (2 + lsol.accelExpBase μ κ +
        lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ /
          lsol.nsfDecayRate μ κ + lsol.thetatCubicBaseCoeff μ κ) /
        min 1 (lsol.nsfDecayRate μ κ) ≤
      (2 + A₀_bar + c₂_bar * Cvx_bar * A₀_bar / c₁_min +
        (1 + c₂_bar * Cvx_bar * A₀_bar / (2 * c₁_min) +
          2 * c₂_bar ^ 2 * Cvx_bar ^ 2 * A₀_bar ^ 2 / c₁_min ^ 2 +
          c₂_bar * Cvx_bar * A₀_bar ^ 2 / (2 * c₁_min) +
          c₂_bar * Cvx_bar ^ 2 * A₀_bar ^ 2 / c₁_min)) / min 1 c₁_min
    exact div_mono_th
      (by have := lsol.thetatCubicBaseCoeff_pos hμ hκ; positivity) hmin1_pos
      (add_le_add (add_le_add (add_le_add le_rfl hA₀_le)
        (div_mono_th (by positivity) hc₁_min_pos hprod_cCA hc₁_ge)) hC₂₈_le)
      hmin1_le
  have hCB_le : tr.nsfEnergyPolyConst hμ κ M_uy0 M_θy0 ≤
      nsfSublevelPolyConst μ κ ρ_max E_max M_uy0 M_θy0 := by
    change 2 * lsol.nsfMasterBaseCoeff μ κ * (K_init + 4 * K_init ^ 3) ≤
      2 * nsfSublevelMasterBase μ κ ρ_max E_max M_uy0 M_θy0 * (K_init + 4 * K_init ^ 3)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_le zero_le_two) (by positivity)
  set B := lsol.nsfEnergyBound μ κ
  set B_bar := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  have hB_nn : 0 ≤ B := lsol.nsfEnergyBound_nonneg hμ hκ
  have hB_le : B ≤ B_bar := by
    have hpoly := tr.nsfEnergyBound_le_initial_poly_of_grad_le hμ hκ
      hMuy0_nn hMθy0_nn hMuy0_bd hMθy0_bd hE₀ hE₁
    have hsum_max : E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3 ≤ 2 * E_max + 2 * E_max ^ 3 := by
      have hc0 := pow_le_pow_left₀ hE₀_nn hE₀_max 3
      have hc1 := pow_le_pow_left₀ hE₁_nn hE₁_max 3
      linarith
    have hCB_pos : 0 < tr.nsfEnergyPolyConst hμ κ M_uy0 M_θy0 := by
      change 0 < 2 * lsol.nsfMasterBaseCoeff μ κ * (K_init + 4 * K_init ^ 3)
      have := lsol.nsfMasterBaseCoeff_pos hμ hκ; positivity
    exact hpoly.trans (mul_mono_th hCB_pos.le (by positivity) hCB_le hsum_max)
  have hM₀_le : lsol.nsfThresholdM μ κ ≤
      nsfSublevelThresholdM μ κ ρ_max E_max M_uy0 M_θy0 := by
    set β_bar := 4 * c₂_bar ^ 2 * ρ_max / c₁_min
    have hβ_le : lsol.accelCouplingRate μ κ ≤ β_bar :=
      div_mono_th (by positivity) hc₁_min_pos
        (mul_mono_th (by positivity) hmd_pos.le
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₂_pos.le hc₂_le 2) (by norm_num)) hmd_le)
        hc₁_ge
    set B_Θx_bar := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B_bar
    have hB_Θx_le : lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B ≤ B_Θx_bar :=
      add_le_add hG₀_le (mul_mono_th (by have := lsol.nsfDecayRate_pos hμ hκ; positivity)
        hB_nn (by linarith [hc₁_ub]) hB_le)
    set Q₂₄_bar := A₀_bar * Real.exp (β_bar * B_bar) *
      (β_bar * E_init_bar + 2 * c₂_bar * (B_Θx_bar + 2 * ρ_max))
    have hQ₂₄_le : lsol.accelRemainderFactor μ κ B ≤ Q₂₄_bar := by
      rw [LagrangianNSFSol.accelRemainderFactor_def]
      have hβ_pos := lsol.accelCouplingRate_pos hμ hκ
      have hG0_nn := lsol.initialTempGradEnergy_nonneg
      have hc₁_pos := lsol.nsfDecayRate_pos hμ hκ
      exact mul_mono_th (by positivity) (by positivity)
        (mul_mono_th hA₀_pos.le (Real.exp_pos _).le hA₀_le
          (Real.exp_le_exp.mpr (mul_mono_th hβ_pos.le hB_nn hβ_le hB_le)))
        (add_le_add (mul_mono_th hβ_pos.le lsol.nsfInitialEnergy_nonneg hβ_le hEinit_max)
          (mul_mono_th (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hc₂_le zero_le_two)
            (add_le_add hB_Θx_le (mul_le_mul_of_nonneg_left hmd_le zero_le_two))))
    set R_bar := Cvx_bar * (B_bar * Q₂₄_bar) + Cvx_bar * B_Θx_bar
    have hR_le : lsol.vxSupRemainder μ κ B ≤ R_bar := by
      rw [LagrangianNSFSol.vxSupRemainder_def]
      have hQ₂₄_nn := lsol.accelRemainderFactor_nonneg hμ hκ hB_nn
      have hG0_nn := lsol.initialTempGradEnergy_nonneg
      have hc₁_pos := lsol.nsfDecayRate_pos hμ hκ
      exact add_le_add
        (mul_mono_th hCvx_pos.le (by positivity) hCvx_le (mul_mono_th hB_nn hQ₂₄_nn hB_le hQ₂₄_le))
        (mul_mono_th hCvx_pos.le (by positivity) hCvx_le hB_Θx_le)
    set V₀_bar := Cvx_bar * A₀_bar * E_init_bar
    have hV₀_le : lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy ≤ V₀_bar :=
      mul_mono_th (by positivity) lsol.nsfInitialEnergy_nonneg
        (mul_mono_th hCvx_pos.le hA₀_pos.le hCvx_le hA₀_le) hEinit_max
    set Q₂₇_bar := c₂_bar * (2 * V₀_bar * (4 * c₂_bar * ρ_max / c₁_min) + 2 * R_bar + B_Θx_bar)
    have hQ₂₇_le : lsol.thetaRemainderFactor μ κ B ≤ Q₂₇_bar := by
      rw [LagrangianNSFSol.thetaRemainderFactor_def]
      have hR_nn := lsol.vxSupRemainder_nonneg hμ hκ hB_nn
      have hG0_nn := lsol.initialTempGradEnergy_nonneg
      have hc₁_pos := lsol.nsfDecayRate_pos hμ hκ
      have hE0_nn := lsol.nsfInitialEnergy_nonneg
      exact mul_mono_th hc₂_pos.le (by positivity) hc₂_le
        (add_le_add (add_le_add
          (mul_mono_th (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hV₀_le zero_le_two)
            (div_mono_th (by positivity) hc₁_min_pos
              (mul_mono_th (by positivity) hmd_pos.le
                (mul_le_mul_of_nonneg_left hc₂_le (by norm_num)) hmd_le) hc₁_ge))
          (mul_le_mul_of_nonneg_left hR_le zero_le_two)) hB_Θx_le)
    set B₂₇'_bar := 1 + (2 * c₂_bar * Cvx_bar * A₀_bar / c₁_min) * E_init_bar
    have hB₂₇'_le : 1 + (2 * lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ *
        lsol.accelExpBase μ κ / lsol.nsfDecayRate μ κ) * lsol.nsfInitialEnergy ≤ B₂₇'_bar := by
      have hc₁_pos := lsol.nsfDecayRate_pos hμ hκ
      exact add_le_add le_rfl (mul_mono_th (by positivity) lsol.nsfInitialEnergy_nonneg
        (div_mono_th (by positivity) hc₁_min_pos
          (by linarith [hprod_cCA]) hc₁_ge) hEinit_max)
    set Q₂₈_bar := c₂_bar *
      (((V₀_bar * Q₂₇_bar + R_bar * B₂₇'_bar + R_bar * Q₂₇_bar) / c₁_min) +
        ((V₀_bar * Q₂₄_bar + R_bar * A₀_bar + R_bar * Q₂₄_bar) / c₁_min) +
        ((V₀_bar ^ 2 * (4 * c₂_bar * ρ_max) + (2 * V₀_bar * R_bar + R_bar ^ 2) +
          (2 * V₀_bar * R_bar + R_bar ^ 2) * (4 * c₂_bar * ρ_max)) / c₁_min) +
        ((V₀_bar + R_bar) * (2 * ρ_max) + B_Θx_bar * (1 + V₀_bar + R_bar)))
    have hQ₂₈_le : lsol.thetatRemainderFactorCoeff μ κ B ≤ Q₂₈_bar := by
      change lsol.nsfSourceConst μ κ * _ ≤ Q₂₈_bar
      have hE0_nn := lsol.nsfInitialEnergy_nonneg
      have hG0_nn := lsol.initialTempGradEnergy_nonneg
      have hc₁_pos := lsol.nsfDecayRate_pos hμ hκ
      have hR_nn := lsol.vxSupRemainder_nonneg hμ hκ hB_nn
      have hQ₂₄_nn := lsol.accelRemainderFactor_nonneg hμ hκ hB_nn
      have hQ₂₇_nn := lsol.thetaRemainderFactor_nonneg hμ hκ hB_nn
      have h4cρ : 4 * lsol.nsfSourceConst μ κ * lsol.maxDensity ≤ 4 * c₂_bar * ρ_max :=
        mul_mono_th (by positivity) hmd_pos.le
          (mul_le_mul_of_nonneg_left hc₂_le (by norm_num)) hmd_le
      have hVR : 2 * (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy) *
          lsol.vxSupRemainder μ κ B + lsol.vxSupRemainder μ κ B ^ 2 ≤
          2 * V₀_bar * R_bar + R_bar ^ 2 :=
        add_le_add (mul_mono_th (by positivity) hR_nn
          (mul_le_mul_of_nonneg_left hV₀_le zero_le_two) hR_le)
          (pow_le_pow_left₀ hR_nn hR_le 2)
      have hr1 : (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy *
          lsol.thetaRemainderFactor μ κ B + lsol.vxSupRemainder μ κ B *
          (1 + 2 * lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ /
            lsol.nsfDecayRate μ κ * lsol.nsfInitialEnergy) +
          lsol.vxSupRemainder μ κ B * lsol.thetaRemainderFactor μ κ B) /
          lsol.nsfDecayRate μ κ ≤
          (V₀_bar * Q₂₇_bar + R_bar * B₂₇'_bar + R_bar * Q₂₇_bar) / c₁_min :=
        div_mono_th (by positivity) hc₁_min_pos
          (add_le_add (add_le_add (mul_mono_th (by positivity) hQ₂₇_nn hV₀_le hQ₂₇_le)
            (mul_mono_th hR_nn (by positivity) hR_le hB₂₇'_le))
            (mul_mono_th hR_nn hQ₂₇_nn hR_le hQ₂₇_le)) hc₁_ge
      have hr2 : (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy *
          lsol.accelRemainderFactor μ κ B + lsol.vxSupRemainder μ κ B * lsol.accelExpBase μ κ +
          lsol.vxSupRemainder μ κ B * lsol.accelRemainderFactor μ κ B) /
          lsol.nsfDecayRate μ κ ≤
          (V₀_bar * Q₂₄_bar + R_bar * A₀_bar + R_bar * Q₂₄_bar) / c₁_min :=
        div_mono_th (by positivity) hc₁_min_pos
          (add_le_add (add_le_add (mul_mono_th (by positivity) hQ₂₄_nn hV₀_le hQ₂₄_le)
            (mul_mono_th hR_nn hA₀_pos.le hR_le hA₀_le))
            (mul_mono_th hR_nn hQ₂₄_nn hR_le hQ₂₄_le)) hc₁_ge
      have hr3 : ((lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy) ^ 2 *
          (4 * lsol.nsfSourceConst μ κ * lsol.maxDensity) +
          (2 * (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy) *
            lsol.vxSupRemainder μ κ B + lsol.vxSupRemainder μ κ B ^ 2) +
          (2 * (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy) *
            lsol.vxSupRemainder μ κ B + lsol.vxSupRemainder μ κ B ^ 2) *
            (4 * lsol.nsfSourceConst μ κ * lsol.maxDensity)) / lsol.nsfDecayRate μ κ ≤
          (V₀_bar ^ 2 * (4 * c₂_bar * ρ_max) + (2 * V₀_bar * R_bar + R_bar ^ 2) +
            (2 * V₀_bar * R_bar + R_bar ^ 2) * (4 * c₂_bar * ρ_max)) / c₁_min :=
        div_mono_th (by positivity) hc₁_min_pos
          (add_le_add (add_le_add
            (mul_mono_th (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hV₀_le 2) h4cρ) hVR)
            (mul_mono_th (by positivity) (by positivity) hVR h4cρ)) hc₁_ge
      have hr4 : (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy +
          lsol.vxSupRemainder μ κ B) * (2 * lsol.maxDensity) +
          (lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B) *
          (1 + lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy +
            lsol.vxSupRemainder μ κ B) ≤
          (V₀_bar + R_bar) * (2 * ρ_max) + B_Θx_bar * (1 + V₀_bar + R_bar) :=
        add_le_add
          (mul_mono_th (by positivity) (by positivity) (add_le_add hV₀_le hR_le)
            (mul_le_mul_of_nonneg_left hmd_le zero_le_two))
          (mul_mono_th (by positivity) (by positivity) hB_Θx_le
            (add_le_add (add_le_add le_rfl hV₀_le) hR_le))
      exact mul_mono_th hc₂_pos.le (by positivity) hc₂_le
        (add_le_add (add_le_add (add_le_add hr1 hr2) hr3) hr4)
    have hQfac_le : lsol.nsfMasterRemainderFactor μ κ B ≤
        (4 * c₂_bar * ρ_max + Q₂₄_bar + Q₂₇_bar + Q₂₈_bar) / min 1 c₁_min := by
      change (4 * lsol.nsfSourceConst μ κ * lsol.maxDensity +
          lsol.accelRemainderFactor μ κ B + lsol.thetaRemainderFactor μ κ B +
          lsol.thetatRemainderFactorCoeff μ κ B) / min 1 (lsol.nsfDecayRate μ κ) ≤ _
      have hQ₂₄_nn := lsol.accelRemainderFactor_nonneg hμ hκ hB_nn
      have hQ₂₇_nn := lsol.thetaRemainderFactor_nonneg hμ hκ hB_nn
      have hQ₂₈_nn : 0 ≤ lsol.thetatRemainderFactorCoeff μ κ B := by
        change 0 ≤ lsol.nsfSourceConst μ κ *
          (((lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy *
              lsol.thetaRemainderFactor μ κ B + lsol.vxSupRemainder μ κ B *
              (1 + (2 * lsol.nsfSourceConst μ κ * lsol.vxSupCoeff μ * lsol.accelExpBase μ κ /
                lsol.nsfDecayRate μ κ) * lsol.nsfInitialEnergy) +
              lsol.vxSupRemainder μ κ B * lsol.thetaRemainderFactor μ κ B) /
              lsol.nsfDecayRate μ κ) +
            ((lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy *
              lsol.accelRemainderFactor μ κ B +
              lsol.vxSupRemainder μ κ B * lsol.accelExpBase μ κ +
              lsol.vxSupRemainder μ κ B * lsol.accelRemainderFactor μ κ B) /
              lsol.nsfDecayRate μ κ) +
            (((lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy) ^ 2 *
              (4 * lsol.nsfSourceConst μ κ * lsol.maxDensity) +
              (2 * (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy) *
                lsol.vxSupRemainder μ κ B + lsol.vxSupRemainder μ κ B ^ 2) +
              (2 * (lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy) *
                lsol.vxSupRemainder μ κ B + lsol.vxSupRemainder μ κ B ^ 2) *
                (4 * lsol.nsfSourceConst μ κ * lsol.maxDensity)) / lsol.nsfDecayRate μ κ) +
            ((lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy +
              lsol.vxSupRemainder μ κ B) * (2 * lsol.maxDensity) +
              (lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B) *
              (1 + lsol.vxSupCoeff μ * lsol.accelExpBase μ κ * lsol.nsfInitialEnergy +
                lsol.vxSupRemainder μ κ B)))
        have := lsol.nsfDecayRate_pos hμ hκ; have := lsol.nsfInitialEnergy_nonneg
        have := lsol.initialTempGradEnergy_nonneg; have := lsol.vxSupRemainder_nonneg hμ hκ hB_nn
        positivity
      exact div_mono_th (by positivity) hmin1_pos
        (add_le_add (add_le_add (add_le_add
          (mul_mono_th (by positivity) hmd_pos.le
            (mul_le_mul_of_nonneg_left hc₂_le (by norm_num)) hmd_le)
          hQ₂₄_le) hQ₂₇_le) hQ₂₈_le) hmin1_le
    change max 1 (max (4 * lsol.nsfMasterRemainderFactor μ κ B)
      (4 * lsol.maxDensity *
        Real.sqrt (2 * (lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B)) /
        (μ * lsol.nsfDecayRate μ κ))) ≤
      max 1 (max (4 * ((4 * c₂_bar * ρ_max + Q₂₄_bar + Q₂₇_bar + Q₂₈_bar) / min 1 c₁_min))
        (4 * ρ_max * Real.sqrt (2 * B_Θx_bar) / (μ * c₁_min)))
    refine max_le_max le_rfl (max_le_max (mul_le_mul_of_nonneg_left hQfac_le (by norm_num)) ?_)
    exact div_mono_th (by positivity) (by positivity)
      (mul_mono_th (by positivity) (Real.sqrt_nonneg _)
        (mul_le_mul_of_nonneg_left hmd_le (by norm_num))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_Θx_le zero_le_two)))
      (mul_le_mul_of_nonneg_left hc₁_ge hμ.le)
  exact ⟨hc₃_le, hc₁_ge, hc₁_ub, hCvx_le, hG₀_le, hCB_le, hM₀_le⟩

/-- Sublevel monotonicity of the higher-regularity constants for $\eta_{xx}, v_{xx}, \Theta_x,
\Theta_{xx}$. -/
theorem nsfSublevel_higher_bounds (hμ : 0 < μ) (hκ : 0 < κ)
    {ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ} (hρ_max : 0 < ρ_max) (hE_max : 0 ≤ E_max)
    (hMρy0_nn : 0 ≤ M_ρy0) (hMuy0_nn : 0 ≤ M_uy0) (hMθy0_nn : 0 ≤ M_θy0)
    (hρ_ub : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ x 0 ≤ ρ_max)
    (hMuy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.uy x 0| ≤ M_uy0)
    (hMθy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.θy x 0| ≤ M_θy0)
    {E₀ E₁ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀)
    (hE₀_max : E₀ ≤ E_max)
    (hE₁ : (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2) ≤ E₁)
    (hE₁_max : E₁ ≤ E_max) :
    let B := (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ
    tr.etaxxBoundConstNSF hμ κ B M_ρy0 ≤
      nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 ∧
    tr.vxxDecayConstNSF hμ κ B M_ρy0 ≤
      nsfSublevelVxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 ∧
    tr.thetaxSupConstNSF hμ κ B ≤
      nsfSublevelThetaxSupConst μ κ ρ_max E_max M_uy0 M_θy0 ∧
    tr.ThetaxxDecayConstNSF hμ κ B M_ρy0 ≤
      nsfSublevelThetaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 := by
  intro B
  let lsol := tr.toLagrangianNSFSol hμ
  obtain ⟨hc₃_le, hc₁_ge, hc₁_ub, hCvx_le, hG₀_le, hCB_le, _⟩ :=
    tr.nsfSublevel_base_bounds hμ hκ hρ_max hE_max hMuy0_nn hMθy0_nn
      hρ_ub hMuy0_bd hMθy0_bd hE₀ hE₀_max hE₁ hE₁_max
  obtain ⟨hE₀_nn, hE₁_nn, _, _⟩ :=
    tr.nsfInitialEnergy_and_basic_le hμ hMuy0_bd hMθy0_bd hE₀ hE₁
  have hmd_le : lsol.maxDensity ≤ ρ_max := lsol.maxDensity_le hρ_ub
  have hmd_pos : 0 < lsol.maxDensity := lsol.maxDensity_pos
  have hc₃_pos : 0 < lsol.nsfJacobianBound μ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < lsol.nsfDecayRate μ κ := lsol.nsfDecayRate_pos hμ hκ
  have hc₁_min_pos : 0 < nsfSublevelDecayMin μ κ ρ_max E_max :=
    nsfSublevelDecayMin_pos hμ hκ hρ_max
  have hCvx_pos : 0 < lsol.vxSupCoeff μ := lsol.vxSupCoeff_pos hμ
  have hG₀_nn : 0 ≤ lsol.initialTempGradEnergy := lsol.initialTempGradEnergy_nonneg
  have hB_nn : 0 ≤ B := lsol.nsfEnergyBound_nonneg hμ hκ
  set B_bar := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  have hB_le : B ≤ B_bar := by
    have hpoly := tr.nsfEnergyBound_le_initial_poly_of_grad_le hμ hκ
      hMuy0_nn hMθy0_nn hMuy0_bd hMθy0_bd hE₀ hE₁
    have hsum_max : E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3 ≤ 2 * E_max + 2 * E_max ^ 3 := by
      have hc0 := pow_le_pow_left₀ hE₀_nn hE₀_max 3
      have hc1 := pow_le_pow_left₀ hE₁_nn hE₁_max 3
      linarith
    have hCB_pos : 0 < tr.nsfEnergyPolyConst hμ κ M_uy0 M_θy0 := by
      let K0 : ℝ := 3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2
      change 0 < 2 * lsol.nsfMasterBaseCoeff μ κ * (K0 + 4 * K0 ^ 3)
      have := lsol.nsfMasterBaseCoeff_pos hμ hκ; positivity
    exact hpoly.trans (mul_mono_th hCB_pos.le (by positivity) hCB_le hsum_max)
  set c₃_bar := nsfSublevelJacBound μ ρ_max E_max
  set c₁_min := nsfSublevelDecayMin μ κ ρ_max E_max
  set Cvx_bar := nsfSublevelVxSupCoeff μ ρ_max E_max
  set K_Θx := lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B
  set K_Θx_bar := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B_bar
  have hK_Θx_nn : 0 ≤ K_Θx := by positivity
  have hK_Θx_le : K_Θx ≤ K_Θx_bar :=
    add_le_add hG₀_le (mul_mono_th (by positivity) hB_nn (by linarith [hc₁_ub]) hB_le)
  set K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
  set K_vx_bar := Cvx_bar * (B_bar + K_Θx_bar)
  have hK_vx_nn : 0 ≤ K_vx := by positivity
  have hK_vx_le : K_vx ≤ K_vx_bar :=
    mul_mono_th hCvx_pos.le (by positivity) hCvx_le (add_le_add hB_le hK_Θx_le)
  set C_α := lsol.nsfJacobianBound μ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx))
  set C_α_bar := c₃_bar * (μ * Real.sqrt K_vx_bar + ρ_max * Real.sqrt (2 * K_Θx_bar))
  have hC_α_nn : 0 ≤ C_α := by positivity
  have hC_α_le : C_α ≤ C_α_bar :=
    mul_mono_th hc₃_pos.le (by positivity) hc₃_le
      (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK_vx_le) hμ.le)
        (mul_mono_th hmd_pos.le (Real.sqrt_nonneg _) hmd_le
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK_Θx_le zero_le_two))))
  set C_β := 2 * (2 * lsol.nsfJacobianBound μ * Real.sqrt (lsol.maxDensity * B) +
    M_ρy0 * Real.sqrt (4 * K_Θx) + lsol.maxDensity * Real.sqrt K_Θx)
  set C_β_bar := 2 * (2 * c₃_bar * Real.sqrt (ρ_max * B_bar) +
    M_ρy0 * Real.sqrt (4 * K_Θx_bar) + ρ_max * Real.sqrt K_Θx_bar)
  have hC_β_nn : 0 ≤ C_β := by positivity
  have hC_β_le : C_β ≤ C_β_bar :=
    mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add
        (mul_mono_th (by positivity) (Real.sqrt_nonneg _)
          (mul_le_mul_of_nonneg_left hc₃_le zero_le_two)
          (Real.sqrt_le_sqrt (mul_mono_th hmd_pos.le hB_nn hmd_le hB_le)))
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK_Θx_le (by norm_num))) hMρy0_nn))
        (mul_mono_th hmd_pos.le (Real.sqrt_nonneg _) hmd_le (Real.sqrt_le_sqrt hK_Θx_le)))
      zero_le_two
  have h2c₁ : 2 / lsol.nsfDecayRate μ κ ≤ 2 / c₁_min :=
    div_le_div_of_nonneg_left zero_le_two hc₁_min_pos hc₁_ge
  have hC_eta_nn : 0 ≤ tr.etaxxBoundConstNSF hμ κ B M_ρy0 := by
    change 0 ≤ ((1 / μ) * (C_β * (2 / lsol.nsfDecayRate μ κ))) *
      Real.exp ((1 / μ) * (C_α * (2 / lsol.nsfDecayRate μ κ)))
    positivity
  have hC_eta_le : tr.etaxxBoundConstNSF hμ κ B M_ρy0 ≤
      nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 := by
    change ((1 / μ) * (C_β * (2 / lsol.nsfDecayRate μ κ))) *
        Real.exp ((1 / μ) * (C_α * (2 / lsol.nsfDecayRate μ κ))) ≤
      ((1 / μ) * (C_β_bar * (2 / c₁_min))) * Real.exp ((1 / μ) * (C_α_bar * (2 / c₁_min)))
    exact mul_mono_th (by positivity) (Real.exp_pos _).le
      (mul_le_mul_of_nonneg_left (mul_mono_th hC_β_nn (by positivity) hC_β_le h2c₁) (by positivity))
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mul_mono_th hC_α_nn (by positivity) hC_α_le h2c₁)
          (by positivity)))
  have hc₃_2 : lsol.nsfJacobianBound μ ^ 2 ≤ c₃_bar ^ 2 := pow_le_pow_left₀ hc₃_pos.le hc₃_le 2
  have hmd_2 : lsol.maxDensity ^ 2 ≤ ρ_max ^ 2 := pow_le_pow_left₀ hmd_pos.le hmd_le 2
  have hC_vxx_le : tr.vxxDecayConstNSF hμ κ B M_ρy0 ≤
      nsfSublevelVxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 := by
    change (3 * C_α ^ 2 * tr.etaxxBoundConstNSF hμ κ B M_ρy0 ^ 2 +
        12 * lsol.nsfJacobianBound μ ^ 2 * lsol.maxDensity * B +
        24 * M_ρy0 ^ 2 * K_Θx + 6 * lsol.maxDensity ^ 2 * K_Θx) / μ ^ 2 ≤
      (3 * C_α_bar ^ 2 * nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 ^ 2 +
        12 * c₃_bar ^ 2 * ρ_max * B_bar +
        24 * M_ρy0 ^ 2 * K_Θx_bar + 6 * ρ_max ^ 2 * K_Θx_bar) / μ ^ 2
    exact div_le_div_of_nonneg_right
      (add_le_add (add_le_add (add_le_add
        (mul_mono_th (by positivity) (sq_nonneg _)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC_α_nn hC_α_le 2) (by norm_num))
          (pow_le_pow_left₀ hC_eta_nn hC_eta_le 2))
        (mul_mono_th (by positivity) hB_nn
          (mul_mono_th (by positivity) hmd_pos.le
            (mul_le_mul_of_nonneg_left hc₃_2 (by norm_num)) hmd_le) hB_le))
        (mul_le_mul_of_nonneg_left hK_Θx_le (by positivity)))
        (mul_mono_th (by positivity) hK_Θx_nn
          (mul_le_mul_of_nonneg_left hmd_2 (by norm_num)) hK_Θx_le))
      (sq_nonneg μ)
  have hC_Θx_nn : 0 ≤ tr.thetaxSupConstNSF hμ κ B := by
    change 0 ≤ (2 * lsol.nsfJacobianBound μ / κ) * (Real.sqrt (2 * lsol.maxDensity * B) +
      2 * lsol.maxDensity * lsol.nsfJacobianBound μ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
      2 * μ * lsol.nsfJacobianBound μ * K_vx)
    positivity
  have hC_Θx_le : tr.thetaxSupConstNSF hμ κ B ≤
      nsfSublevelThetaxSupConst μ κ ρ_max E_max M_uy0 M_θy0 := by
    change (2 * lsol.nsfJacobianBound μ / κ) * (Real.sqrt (2 * lsol.maxDensity * B) +
        2 * lsol.maxDensity * lsol.nsfJacobianBound μ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
        2 * μ * lsol.nsfJacobianBound μ * K_vx) ≤
      (2 * c₃_bar / κ) * (Real.sqrt (2 * ρ_max * B_bar) +
        2 * ρ_max * c₃_bar * Real.sqrt (2 * K_Θx_bar) * Real.sqrt K_vx_bar +
        2 * μ * c₃_bar * K_vx_bar)
    exact mul_mono_th (by positivity) (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_le zero_le_two) hκ.le)
      (add_le_add (add_le_add
        (Real.sqrt_le_sqrt (mul_mono_th (by positivity) hB_nn
          (mul_le_mul_of_nonneg_left hmd_le zero_le_two) hB_le))
        (mul_mono_th (by positivity) (Real.sqrt_nonneg _)
          (mul_mono_th (by positivity) (Real.sqrt_nonneg _)
            (mul_mono_th (by positivity) hc₃_pos.le
              (mul_le_mul_of_nonneg_left hmd_le zero_le_two) hc₃_le)
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK_Θx_le zero_le_two)))
          (Real.sqrt_le_sqrt hK_vx_le)))
        (mul_mono_th (by positivity) hK_vx_nn
          (mul_le_mul_of_nonneg_left hc₃_le (by positivity)) hK_vx_le))
  have hC_Thetaxx_le : tr.ThetaxxDecayConstNSF hμ κ B M_ρy0 ≤
      nsfSublevelThetaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 := by
    change (2 * (κ * lsol.nsfJacobianBound μ * tr.thetaxSupConstNSF hμ κ B) ^ 2 *
          tr.etaxxBoundConstNSF hμ κ B M_ρy0 ^ 2 +
        24 * lsol.nsfJacobianBound μ ^ 2 * lsol.maxDensity * B +
        48 * lsol.nsfJacobianBound μ ^ 2 *
          (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * lsol.nsfJacobianBound μ) ^ 2 +
        48 * lsol.nsfJacobianBound μ ^ 2 * (μ * K_vx * lsol.nsfJacobianBound μ) ^ 2) / κ ^ 2 ≤
      (2 * (κ * c₃_bar * nsfSublevelThetaxSupConst μ κ ρ_max E_max M_uy0 M_θy0) ^ 2 *
          nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0 ^ 2 +
        24 * c₃_bar ^ 2 * ρ_max * B_bar +
        48 * c₃_bar ^ 2 * (ρ_max * Real.sqrt (2 * K_Θx_bar) * Real.sqrt K_vx_bar * c₃_bar) ^ 2 +
        48 * c₃_bar ^ 2 * (μ * K_vx_bar * c₃_bar) ^ 2) / κ ^ 2
    exact div_le_div_of_nonneg_right
      (add_le_add (add_le_add (add_le_add
        (mul_mono_th (by positivity) (sq_nonneg _)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity)
              (mul_mono_th (by positivity) hC_Θx_nn
                (mul_le_mul_of_nonneg_left hc₃_le hκ.le) hC_Θx_le) 2) zero_le_two)
          (pow_le_pow_left₀ hC_eta_nn hC_eta_le 2))
        (mul_mono_th (by positivity) hB_nn
          (mul_mono_th (by positivity) hmd_pos.le
            (mul_le_mul_of_nonneg_left hc₃_2 (by norm_num)) hmd_le) hB_le))
        (mul_mono_th (by positivity) (sq_nonneg _)
          (mul_le_mul_of_nonneg_left hc₃_2 (by norm_num))
          (pow_le_pow_left₀ (by positivity)
            (mul_mono_th (by positivity) hc₃_pos.le
              (mul_mono_th (by positivity) (Real.sqrt_nonneg _)
                (mul_mono_th hmd_pos.le (Real.sqrt_nonneg _) hmd_le
                  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK_Θx_le zero_le_two)))
                (Real.sqrt_le_sqrt hK_vx_le)) hc₃_le) 2)))
        (mul_mono_th (by positivity) (sq_nonneg _)
          (mul_le_mul_of_nonneg_left hc₃_2 (by norm_num))
          (pow_le_pow_left₀ (by positivity)
            (mul_mono_th (by positivity) hc₃_pos.le
              (mul_le_mul_of_nonneg_left hK_vx_le hμ.le) hc₃_le) 2)))
      (sq_nonneg κ)
  exact ⟨hC_eta_le, hC_vxx_le, hC_Θx_le, hC_Thetaxx_le⟩

end NSFLagrangianTrajectoryMap

end
end

end Papers.arxiv_2504_05130
