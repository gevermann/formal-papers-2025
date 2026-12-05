module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Shocks
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Quasi-Equilibria, Finite-Volume Conservation, and Analytical Benchmarks

Formalization of Section 2.3.4 (`_main.tex:816-1056`, Table 1 discrete quasi-equilibrium moment
specifications and trace fix), Section 3.1 (`_main.tex:1061-1123`, finite-volume conservation and
NND generalized van Leer limiter), Section 3.4 (`_main.tex:1271-1321`, linear shear/thermal modes
and longitudinal effective viscosity with Section 2.2 `_main.tex:651-700`), and Section 3.6
(`_main.tex:1408-1430`, shifted from Sec. 3.5: stationary Rankine--Hugoniot jump relations and
isentropic vortex) of `arXiv:2510.04197v2`.

## Source correspondence

- `_main.tex` (`arXiv:2510.04197v2`):
  - Sec. 2.3.4 (`816-1056`): `\label{eq:disc_QE_Pr<1_conserved}` through
    `\label{eq:disc_QE_Pr>1_conserved2}` (`834-922`), Table 1 (`932-1044`), and Split-II `Pr > 1`
    trace-fix (`885-890, 1025-1026`): `HasDiscTable1Moments`, `symmRank3Repair`. Prose writes
    `Pr ≤ 1, Pr ≥ 1` (`613-614`) while Table 1 (`831, 874`) retains `< 1 / = 1 / > 1`.
  - Sec. 3.1 (`1061-1123`): `\label{eq:finalDiscretePDE}` (`1068-1075`, `v2` sequential collision
    rewriting equivalent to `discFVCollisionOp`), `fvStep1D`, `fvStep2D`; NND / generalized van
    Leer (`1103-1122`): `genVanLeerPhi`, `nndInterfaceState`.
  - Sec. 2.2 (`651-700`) & Sec. 3.4 (`1271-1321`): `shearWaveMode` (`1274-1283`),
    `thermalPerturbMode` (`1312-1318`), `effViscD`, `bulkViscCE` (`653, 680, 694`).
  - Sec. 3.6 (`1408-1430`): Rankine--Hugoniot (`1414-1418`, `rhDensity`, `rhPressure`,
    `rhVelocity`) and isentropic vortex (`1422-1427`, `vortexVelocity`, `vortexDensity`,
    `vortexPressure`).

## Source notes

- Sec. 2.3.4 (`_main.tex:859-868, 912-921`) and Table 1 (`_main.tex:1015, 1027-1031`) impose
  uncontracted asymmetric rank-3 conditions `M_3(f*) = M_3(f_base) ± 2 u ⊗ Δ` (in `v2`, only
  these uncontracted rank-3 forms remain; `:922` cites `\eqref{eq:disc_QE_Pr>1_quasiconserved}`
  for the Split-II trace-fix). Because `M_3(f*)` is totally symmetric, no `f*` exists whenever
  `u ⊗ Δ` fails `(0,1,1) ↔ (1,0,1)` symmetry (`uncontracted_rank3_pr_lt_one_false`,
  `uncontracted_rank3_pr_gt_one_false`). The isotropic symmetrized repair `symmRank3Repair` is
  totally symmetric and contracts to the exact rank-3 heat-flux moment identity.
- Sec. 3.4.2 (`_main.tex:1301`) writes `ν_e = (4/3) ν + ζ` (3D coefficient `2 - 2/3`), whereas
  in `d` dimensions Sec. 2.2 (`_main.tex:653, 680, 694`) gives `ν_e = (2 - 2/d) ν + ζ`
  (`= (2 - R/Cᵥ) ν`); these agree iff `d = 3` (`effVisc3D_eq_effViscD_iff`,
  `effVisc3D_ne_effVisc2D`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04197

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Discrete velocity moments and contractions -/

/-- Discrete zeroth-order mass moment `M_0(f) = ∑_i f_i`. -/
def discM0 {Q : ℕ} (f : Fin Q → ℝ) : ℝ := ∑ i : Fin Q, f i
theorem discM0_def {Q : ℕ} (f : Fin Q → ℝ) : discM0 f = ∑ i : Fin Q, f i := discM0.eq_1 f

/-- Discrete first-order momentum vector `M_1(f) = ∑_i f_i v_i`. -/
def discM1 {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ i : Fin Q, f i • v i
theorem discM1_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) :
    discM1 v f = ∑ i : Fin Q, f i • v i := discM1.eq_1 v f

@[simp, grind =]
theorem discM1_apply {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α : Fin d) : discM1 v f α = ∑ i : Fin Q, v i α * f i := by
  rw [discM1_def, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.smul_apply, mul_comm]

/-- Discrete second-order moment tensor `M_2(f)_{αβ} = ∑_i v_{iα} v_{iβ} f_i`. -/
def discM2 {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) (α β : Fin d) : ℝ :=
  ∑ i : Fin Q, v i α * v i β * f i
theorem discM2_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β : Fin d) : discM2 v f α β = ∑ i : Fin Q, v i α * v i β * f i := discM2.eq_1 v f α β
theorem discM2_comm {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β : Fin d) : discM2 v f α β = discM2 v f β α := by
  rw [discM2_def, discM2_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Discrete third-order moment tensor `M_3(f)_{αβγ} = ∑_i v_{iα} v_{iβ} v_{iγ} f_i`. -/
def discM3 {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β γ : Fin d) : ℝ := ∑ i : Fin Q, v i α * v i β * v i γ * f i
theorem discM3_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β γ : Fin d) :
    discM3 v f α β γ = ∑ i : Fin Q, v i α * v i β * v i γ * f i := discM3.eq_1 v f α β γ
theorem discM3_swap_left {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β γ : Fin d) : discM3 v f α β γ = discM3 v f β α γ := by
  rw [discM3_def, discM3_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring
theorem discM3_swap_right {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β γ : Fin d) : discM3 v f α β γ = discM3 v f α γ β := by
  rw [discM3_def, discM3_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Contracted discrete third-order moment `∑_i v_{iα} ‖v_i‖² f_i`. -/
def discM3Contracted {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α : Fin d) : ℝ := ∑ i : Fin Q, v i α * ‖v i‖ ^ 2 * f i
theorem discM3Contracted_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α : Fin d) :
    discM3Contracted v f α = ∑ i : Fin Q, v i α * ‖v i‖ ^ 2 * f i := discM3Contracted.eq_1 v f α

theorem discM3Contracted_eq_sum_diag {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f : Fin Q → ℝ) (α : Fin d) :
    discM3Contracted v f α = ∑ β : Fin d, discM3 v f α β β := by
  rw [discM3Contracted_def]; simp_rw [discM3_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring

/-- Discrete fourth-order moment tensor `M_4(f)_{αβγδ}`. -/
def discM4 {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β γ δ : Fin d) : ℝ := ∑ i : Fin Q, v i α * v i β * v i γ * v i δ * f i
theorem discM4_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β γ δ : Fin d) :
    discM4 v f α β γ δ = ∑ i : Fin Q, v i α * v i β * v i γ * v i δ * f i :=
  discM4.eq_1 v f α β γ δ

/-- Trace of the discrete second-order moment tensor `tr M_2(f) = ∑_α M_2(f)_{αα}`. -/
def discTraceM2 {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) : ℝ :=
  ∑ α : Fin d, discM2 v f α α
theorem discTraceM2_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) :
    discTraceM2 v f = ∑ α : Fin d, discM2 v f α α := discTraceM2.eq_1 v f

theorem discTraceM2_eq_sum_norm_sq {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f : Fin Q → ℝ) : discTraceM2 v f = ∑ i : Fin Q, ‖v i‖ ^ 2 * f i := by
  rw [discTraceM2_def]; simp_rw [discM2_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq, ← Finset.sum_mul]

/-- Traceless part of the discrete second-order moment tensor. -/
def discTracelessM2 {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β : Fin d) : ℝ :=
  discM2 v f α β - (if α = β then (1 : ℝ) else 0) / (d : ℝ) * discTraceM2 v f
theorem discTracelessM2_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ)
    (α β : Fin d) : discTracelessM2 v f α β =
      discM2 v f α β - (if α = β then (1 : ℝ) else 0) / (d : ℝ) * discTraceM2 v f :=
  discTracelessM2.eq_1 v f α β

theorem sum_diag_discTracelessM2 {d Q : ℕ} (hd : 0 < d)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) :
    ∑ α : Fin d, discTracelessM2 v f α α = 0 := by
  simp only [discTracelessM2_def, eq_self, ↓reduceIte, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← discTraceM2_def]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]; ring

/-- Discrete total energy under split `I` (`∑_i g_i`) or `II` (`∑_i (g_i + ‖v_i‖²/2 * f_i)`). -/
def discEnergy {d Q : ℕ} (split : EnergySplit) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g : Fin Q → ℝ) : ℝ := match split with
  | .totalEnergy => discM0 g
  | .internalNonTranslational => discM0 g + (1 / 2 : ℝ) * discTraceM2 v f

@[simp, grind =]
theorem discEnergy_totalEnergy {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g : Fin Q → ℝ) : discEnergy .totalEnergy v f g = discM0 g := discEnergy.eq_1 v f g
@[simp, grind =]
theorem discEnergy_internalNonTranslational {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g : Fin Q → ℝ) :
    discEnergy .internalNonTranslational v f g = discM0 g + (1 / 2 : ℝ) * discTraceM2 v f :=
  discEnergy.eq_2 v f g
theorem discEnergy_def {d Q : ℕ} (split : EnergySplit) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g : Fin Q → ℝ) : discEnergy split v f g = match split with
      | .totalEnergy => discM0 g
      | .internalNonTranslational => discM0 g + (1 / 2 : ℝ) * discTraceM2 v f := by
  cases split <;> [exact discEnergy_totalEnergy v f g;
    exact discEnergy_internalNonTranslational v f g]

theorem discEnergy_internalNonTranslational_eq_sum {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) :
    discEnergy .internalNonTranslational v f g =
      ∑ i : Fin Q, (g i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f i) := by
  rw [discEnergy_internalNonTranslational, discM0_def, discTraceM2_eq_sum_norm_sq,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Discrete total energy flux vector under split `I` or `II`. -/
def discEnergyFlux {d Q : ℕ} (split : EnergySplit) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g : Fin Q → ℝ) : EuclideanSpace ℝ (Fin d) := match split with
  | .totalEnergy => ∑ i : Fin Q, g i • v i
  | .internalNonTranslational => ∑ i : Fin Q, (g i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f i) • v i

theorem discEnergyFlux_totalEnergy {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g : Fin Q → ℝ) :
    discEnergyFlux .totalEnergy v f g = ∑ i : Fin Q, g i • v i := discEnergyFlux.eq_1 v f g
theorem discEnergyFlux_internalNonTranslational {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) :
    discEnergyFlux .internalNonTranslational v f g =
      ∑ i : Fin Q, (g i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f i) • v i := discEnergyFlux.eq_2 v f g
theorem discEnergyFlux_def {d Q : ℕ} (split : EnergySplit)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) :
    discEnergyFlux split v f g = match split with
      | .totalEnergy => ∑ i : Fin Q, g i • v i
      | .internalNonTranslational =>
          ∑ i : Fin Q, (g i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f i) • v i := by
  cases split <;> [exact discEnergyFlux_totalEnergy v f g;
    exact discEnergyFlux_internalNonTranslational v f g]

@[simp, grind =]
theorem discEnergyFlux_totalEnergy_apply {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g : Fin Q → ℝ) (α : Fin d) : discEnergyFlux .totalEnergy v f g α = discM1 v g α := by
  rw [discEnergyFlux_totalEnergy, ← discM1_def]
@[simp, grind =]
theorem discEnergyFlux_internalNonTranslational_apply {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) (α : Fin d) :
    discEnergyFlux .internalNonTranslational v f g α =
      discM1 v g α + (1 / 2 : ℝ) * discM3Contracted v f α := by
  rw [discEnergyFlux_internalNonTranslational, discM1_apply, discM3Contracted_def,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.smul_apply]; ring

/-- Discrete heat flux `q_α(f, g) = (discEnergyFlux split v f g)_α - ∑_β u_β M_2(f)_{βα}`. -/
def discHeatFlux {d Q : ℕ} (split : EnergySplit) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) (α : Fin d) : ℝ :=
  discEnergyFlux split v f g α - ∑ β : Fin d, u β * discM2 v f β α
theorem discHeatFlux_def {d Q : ℕ} (split : EnergySplit) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) (α : Fin d) :
    discHeatFlux split v u f g α =
      discEnergyFlux split v f g α - ∑ β : Fin d, u β * discM2 v f β α :=
  discHeatFlux.eq_1 split v u f g α

/-! ### 2. Table 1 discrete QE specifications, trace fix, and rank-3 discrepancy -/

/-- Discrete conserved moment constraints for `(f, g)`, `(f^{eq}, g^{eq})`, and `(f*, g*)`. -/
def HasDiscConservedMoments {d Q : ℕ} (split : EnergySplit) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (E : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ) : Prop :=
  (discM0 fStar = ρ ∧ discM0 f = ρ ∧ discM0 fEquil = ρ) ∧
  (discM1 v fStar = ρ • u ∧ discM1 v f = ρ • u ∧ discM1 v fEquil = ρ • u) ∧
  (discEnergy split v fStar gStar = E ∧
   discEnergy split v f g = E ∧ discEnergy split v fEquil gEquil = E)

theorem hasDiscConservedMoments_def {d Q : ℕ} (split : EnergySplit) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (E : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ) :
    HasDiscConservedMoments split ρ u E v f g fEquil gEquil fStar gStar ↔
      (discM0 fStar = ρ ∧ discM0 f = ρ ∧ discM0 fEquil = ρ) ∧
      (discM1 v fStar = ρ • u ∧ discM1 v f = ρ • u ∧ discM1 v fEquil = ρ • u) ∧
      (discEnergy split v fStar gStar = E ∧
       discEnergy split v f g = E ∧ discEnergy split v fEquil gEquil = E) := by
  rw [HasDiscConservedMoments.eq_1]

/-- Table 1 discrete quasi-equilibrium moment specifications (`_main.tex:834-922, 932-1044`) for
both energy splits and all Prandtl regimes (`Pr < 1 / = 1 / > 1` in Table 1; prose uses
`Pr ≤ 1, Pr ≥ 1`), using the contracted rank-3 heat-flux moment condition (rather than the
uncontracted prose forms) and the Split-II `Pr > 1` trace-fix (`_main.tex:885-890, 1025-1026`). -/
def HasDiscTable1Moments {d Q : ℕ} (split : EnergySplit) (Pr : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ) : Prop := match split with
  | .totalEnergy => if Pr < 1 then
      (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
       (∀ α β, discM2 v fStar α β = discM2 v fEquil α β) ∧
       (∀ α β γ, discM3 v fStar α β γ = discM3 v fEquil α β γ)) ∧
      (discM0 gStar = discM0 gEquil ∧ (∀ α, discM1 v gStar α =
         discM1 v g α - ∑ β, u β * (discM2 v f β α - discM2 v fEquil β α)) ∧
       (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
    else if 1 < Pr then
      (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
       (∀ α β, discM2 v fStar α β = discM2 v f α β) ∧
       (∀ α β γ, discM3 v fStar α β γ = discM3 v fEquil α β γ)) ∧
      (discM0 gStar = discM0 gEquil ∧ (∀ α, discM1 v gStar α =
         discM1 v gEquil α + ∑ β, u β * (discM2 v f β α - discM2 v fEquil β α)) ∧
       (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
    else fStar = fEquil ∧ gStar = gEquil
  | .internalNonTranslational => if Pr < 1 then
      (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
       (∀ α β, discM2 v fStar α β = discM2 v fEquil α β) ∧
       (∀ α, discM3Contracted v fStar α = discM3Contracted v f α -
         2 * ∑ β, u β * (discM2 v f β α - discM2 v fEquil β α)) ∧
       (∀ α β γ δ, discM4 v fStar α β γ δ = discM4 v fEquil α β γ δ)) ∧
      (discM0 gStar = discM0 gEquil ∧ discM1 v gStar = discM1 v g ∧
       (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
    else if 1 < Pr then
      (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
       (∀ α β, discM2 v fStar α β = discM2 v f α β -
         (if α = β then (1 : ℝ) else 0) / (d : ℝ) * (discTraceM2 v f - discTraceM2 v fEquil)) ∧
       (∀ α, discM3Contracted v fStar α = discM3Contracted v fEquil α + 2 * ∑ β, u β *
         ((discM2 v f β α - discM2 v fEquil β α) -
           (if β = α then (1 : ℝ) else 0) / (d : ℝ) *
             (discTraceM2 v f - discTraceM2 v fEquil))) ∧
       (∀ α β γ δ, discM4 v fStar α β γ δ = discM4 v fEquil α β γ δ)) ∧
      (discM0 gStar = discM0 gEquil ∧ discM1 v gStar = discM1 v gEquil ∧
       (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
    else fStar = fEquil ∧ gStar = gEquil

theorem hasDiscTable1Moments_def {d Q : ℕ} (split : EnergySplit) (Pr : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ) :
    HasDiscTable1Moments split Pr v u f g fEquil gEquil fStar gStar ↔ match split with
      | .totalEnergy => if Pr < 1 then
          (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
           (∀ α β, discM2 v fStar α β = discM2 v fEquil α β) ∧
           (∀ α β γ, discM3 v fStar α β γ = discM3 v fEquil α β γ)) ∧
          (discM0 gStar = discM0 gEquil ∧ (∀ α, discM1 v gStar α =
             discM1 v g α - ∑ β, u β * (discM2 v f β α - discM2 v fEquil β α)) ∧
           (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
        else if 1 < Pr then
          (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
           (∀ α β, discM2 v fStar α β = discM2 v f α β) ∧
           (∀ α β γ, discM3 v fStar α β γ = discM3 v fEquil α β γ)) ∧
          (discM0 gStar = discM0 gEquil ∧ (∀ α, discM1 v gStar α =
             discM1 v gEquil α + ∑ β, u β * (discM2 v f β α - discM2 v fEquil β α)) ∧
           (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
        else fStar = fEquil ∧ gStar = gEquil
      | .internalNonTranslational => if Pr < 1 then
          (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
           (∀ α β, discM2 v fStar α β = discM2 v fEquil α β) ∧
           (∀ α, discM3Contracted v fStar α = discM3Contracted v f α -
             2 * ∑ β, u β * (discM2 v f β α - discM2 v fEquil β α)) ∧
           (∀ α β γ δ, discM4 v fStar α β γ δ = discM4 v fEquil α β γ δ)) ∧
          (discM0 gStar = discM0 gEquil ∧ discM1 v gStar = discM1 v g ∧
           (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
        else if 1 < Pr then
          (discM0 fStar = discM0 fEquil ∧ discM1 v fStar = discM1 v fEquil ∧
           (∀ α β, discM2 v fStar α β = discM2 v f α β -
             (if α = β then (1 : ℝ) else 0) / (d : ℝ) *
               (discTraceM2 v f - discTraceM2 v fEquil)) ∧
           (∀ α, discM3Contracted v fStar α = discM3Contracted v fEquil α + 2 * ∑ β, u β *
             ((discM2 v f β α - discM2 v fEquil β α) -
               (if β = α then (1 : ℝ) else 0) / (d : ℝ) *
                 (discTraceM2 v f - discTraceM2 v fEquil))) ∧
           (∀ α β γ δ, discM4 v fStar α β γ δ = discM4 v fEquil α β γ δ)) ∧
          (discM0 gStar = discM0 gEquil ∧ discM1 v gStar = discM1 v gEquil ∧
           (∀ α β, discM2 v gStar α β = discM2 v gEquil α β))
        else fStar = fEquil ∧ gStar = gEquil := by
  cases split <;> [rw [HasDiscTable1Moments.eq_1]; rw [HasDiscTable1Moments.eq_2]]

/-- Non-vacuity of `HasDiscTable1Moments` at equilibrium for all `(split, Pr)`. -/
theorem hasDiscTable1Moments_of_eq {d Q : ℕ} (split : EnergySplit) (Pr : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (fEquil gEquil : Fin Q → ℝ) :
    HasDiscTable1Moments split Pr v u fEquil gEquil fEquil gEquil fEquil gEquil := by
  rw [hasDiscTable1Moments_def]; cases split <;> dsimp <;> split_ifs <;> simp

/-- Split-II `Pr > 1` trace-fix restores `tr M_2(f*) = tr M_2(f^{eq})` while preserving
the traceless stress tensor `discTracelessM2 v f* = discTracelessM2 v f` for every `d ≥ 1`. -/
theorem splitII_traceFix_trace_and_traceless {d Q : ℕ} (hd : 0 < d)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f fEquil fStar : Fin Q → ℝ)
    (hfix : ∀ α β, discM2 v fStar α β = discM2 v f α β -
      (if α = β then (1 : ℝ) else 0) / (d : ℝ) * (discTraceM2 v f - discTraceM2 v fEquil)) :
    discTraceM2 v fStar = discTraceM2 v fEquil ∧
    ∀ α β, discTracelessM2 v fStar α β = discTracelessM2 v f α β := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have htr : discTraceM2 v fStar = discTraceM2 v fEquil := by
    rw [discTraceM2_def]
    simp only [hfix, eq_self, ↓reduceIte, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← discTraceM2_def]
    field_simp [hd0]; ring
  refine ⟨htr, fun α β ↦ ?_⟩
  rw [discTracelessM2_def, discTracelessM2_def, hfix α β, htr]; ring

/-- Conservation of mass, momentum, and total energy across all 6 `(split, Pr)` regimes of
Table 1 (`HasDiscTable1Moments`). -/
theorem hasDiscTable1Moments_conserved {d Q : ℕ} (hd : 0 < d) (split : EnergySplit) (Pr : ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (E : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ)
    (hf0 : discM0 f = ρ) (heq0 : discM0 fEquil = ρ)
    (hf1 : discM1 v f = ρ • u) (heq1 : discM1 v fEquil = ρ • u)
    (hfE : discEnergy split v f g = E) (heqE : discEnergy split v fEquil gEquil = E)
    (htab : HasDiscTable1Moments split Pr v u f g fEquil gEquil fStar gStar) :
    HasDiscConservedMoments split ρ u E v f g fEquil gEquil fStar gStar := by
  rw [hasDiscConservedMoments_def]; rw [hasDiscTable1Moments_def] at htab
  cases split <;> dsimp at htab <;> split_ifs at htab
  · rcases htab with ⟨⟨hm0, hm1, _⟩, ⟨hg0, _⟩⟩
    exact ⟨⟨hm0.trans heq0, hf0, heq0⟩, ⟨hm1.trans heq1, hf1, heq1⟩,
      ⟨by rw [discEnergy_totalEnergy, hg0, ← discEnergy_totalEnergy]; exact heqE, hfE, heqE⟩⟩
  · rcases htab with ⟨⟨hm0, hm1, _⟩, ⟨hg0, _⟩⟩
    exact ⟨⟨hm0.trans heq0, hf0, heq0⟩, ⟨hm1.trans heq1, hf1, heq1⟩,
      ⟨by rw [discEnergy_totalEnergy, hg0, ← discEnergy_totalEnergy]; exact heqE, hfE, heqE⟩⟩
  · rcases htab with ⟨rfl, rfl⟩
    exact ⟨⟨heq0, hf0, heq0⟩, ⟨heq1, hf1, heq1⟩, ⟨heqE, hfE, heqE⟩⟩
  · rcases htab with ⟨⟨hm0, hm1, hm2, _⟩, ⟨hg0, _⟩⟩
    have htr : discTraceM2 v fStar = discTraceM2 v fEquil := by
      rw [discTraceM2_def, discTraceM2_def]; exact Finset.sum_congr rfl fun α _ ↦ hm2 α α
    exact ⟨⟨hm0.trans heq0, hf0, heq0⟩, ⟨hm1.trans heq1, hf1, heq1⟩,
      ⟨by rw [discEnergy_internalNonTranslational, hg0, htr,
        ← discEnergy_internalNonTranslational]; exact heqE, hfE, heqE⟩⟩
  · rcases htab with ⟨⟨hm0, hm1, hm2, _⟩, ⟨hg0, _⟩⟩
    have htr := (splitII_traceFix_trace_and_traceless hd v f fEquil fStar hm2).1
    exact ⟨⟨hm0.trans heq0, hf0, heq0⟩, ⟨hm1.trans heq1, hf1, heq1⟩,
      ⟨by rw [discEnergy_internalNonTranslational, hg0, htr,
        ← discEnergy_internalNonTranslational]; exact heqE, hfE, heqE⟩⟩
  · rcases htab with ⟨rfl, rfl⟩
    exact ⟨⟨heq0, hf0, heq0⟩, ⟨heq1, hf1, heq1⟩, ⟨heqE, hfE, heqE⟩⟩

/-- Pressure tensor conservation across all 6 `(split, Pr)` regimes of Table 1. -/
theorem hasDiscTable1Moments_pressure_tensor {d Q : ℕ} (hd : 0 < d) (split : EnergySplit)
    (Pr : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ)
    (htab : HasDiscTable1Moments split Pr v u f g fEquil gEquil fStar gStar) :
    (Pr ≤ 1 → ∀ α β, discM2 v fStar α β = discM2 v fEquil α β) ∧
    (1 < Pr → ∀ α β, discTracelessM2 v fStar α β = discTracelessM2 v f α β) ∧
    (split = .totalEnergy → 1 < Pr → ∀ α β, discM2 v fStar α β = discM2 v f α β) := by
  rw [hasDiscTable1Moments_def] at htab
  refine ⟨fun hPr α β ↦ ?_, fun hPr α β ↦ ?_, fun hsp hPr α β ↦ ?_⟩
  · by_cases h1 : Pr < 1
    · cases split <;> dsimp at htab <;>
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at htab <;> exact htab.1.2.2.1 α β
    · have h2 : ¬ 1 < Pr := not_lt.mpr hPr
      cases split <;> dsimp at htab <;>
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at htab <;> rw [htab.1]
  · have h1 : ¬ Pr < 1 := not_lt.mpr hPr.le
    cases split <;> dsimp at htab <;>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hPr h)] at htab
    · have hm2 := htab.1.2.2.1
      rw [discTracelessM2_def, discTracelessM2_def, hm2 α β]
      congr 2; rw [discTraceM2_def, discTraceM2_def]; exact Finset.sum_congr rfl fun γ _ ↦ hm2 γ γ
    · exact (splitII_traceFix_trace_and_traceless hd v f fEquil fStar htab.1.2.2.1).2 α β
  · subst hsp; dsimp at htab
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hPr.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hPr h)] at htab
    exact htab.1.2.2.1 α β

/-- Heat flux vector quasi-conservation across all 6 `(split, Pr)` regimes of Table 1. -/
theorem hasDiscTable1Moments_heatFlux {d Q : ℕ} (split : EnergySplit) (Pr : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ)
    (htab : HasDiscTable1Moments split Pr v u f g fEquil gEquil fStar gStar) :
    (Pr < 1 → ∀ α, discHeatFlux split v u fStar gStar α = discHeatFlux split v u f g α) ∧
    (1 ≤ Pr → ∀ α, discHeatFlux split v u fStar gStar α =
      discHeatFlux split v u fEquil gEquil α) := by
  rw [hasDiscTable1Moments_def] at htab
  refine ⟨fun hPr α ↦ ?_, fun hPr α ↦ ?_⟩
  · cases split <;> dsimp at htab <;> rw [ite_eq_left_iff.mpr (fun h ↦ absurd hPr h)] at htab
    · rcases htab with ⟨⟨_, _, hm2, _⟩, ⟨_, hg1, _⟩⟩
      rw [discHeatFlux_def, discHeatFlux_def, discEnergyFlux_totalEnergy_apply,
        discEnergyFlux_totalEnergy_apply, hg1 α]
      have hs : ∑ β, u β * discM2 v fStar β α = ∑ β, u β * discM2 v fEquil β α :=
        Finset.sum_congr rfl fun β _ ↦ by rw [hm2 β α]
      rw [hs]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    · rcases htab with ⟨⟨_, _, hm2, hm3c, _⟩, ⟨_, hg1, _⟩⟩
      rw [discHeatFlux_def, discHeatFlux_def, discEnergyFlux_internalNonTranslational_apply,
        discEnergyFlux_internalNonTranslational_apply, hg1, hm3c α]
      have hs : ∑ β, u β * discM2 v fStar β α = ∑ β, u β * discM2 v fEquil β α :=
        Finset.sum_congr rfl fun β _ ↦ by rw [hm2 β α]
      rw [hs]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  · rcases eq_or_lt_of_le hPr with rfl | hgt
    · cases split <;> dsimp at htab <;>
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))] at htab <;>
        rcases htab with ⟨rfl, rfl⟩ <;> rfl
    · have h1 : ¬ Pr < 1 := not_lt.mpr hgt.le
      cases split <;> dsimp at htab <;>
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)] at htab
      · rcases htab with ⟨⟨_, _, hm2, _⟩, ⟨_, hg1, _⟩⟩
        rw [discHeatFlux_def, discHeatFlux_def, discEnergyFlux_totalEnergy_apply,
          discEnergyFlux_totalEnergy_apply, hg1 α]
        have hs : ∑ β, u β * discM2 v fStar β α = ∑ β, u β * discM2 v f β α :=
          Finset.sum_congr rfl fun β _ ↦ by rw [hm2 β α]
        rw [hs]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      · rcases htab with ⟨⟨_, _, hm2, hm3c, _⟩, ⟨_, hg1, _⟩⟩
        rw [discHeatFlux_def, discHeatFlux_def, discEnergyFlux_internalNonTranslational_apply,
          discEnergyFlux_internalNonTranslational_apply, hg1, hm3c α]
        have hs : ∑ β, u β * discM2 v fStar β α =
            ∑ β, u β * (discM2 v f β α - (if β = α then (1 : ℝ) else 0) / (d : ℝ) *
              (discTraceM2 v f - discTraceM2 v fEquil)) :=
          Finset.sum_congr rfl fun β _ ↦ by rw [hm2 β α]
        rw [hs]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

/-- Rank-3 symmetry obstruction: `discM3 v fStar` is `(α, β)`-symmetric, so
`discM3 v fBase + c * u ⊗ Δ` is realizable only if `c * u ⊗ Δ` is `(α, β)`-symmetric. -/
theorem uncontracted_rank3_impossible_of_nonSym {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fBase : Fin Q → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Δ : Fin d → Fin d → ℝ) (c : ℝ)
    (hex : ∃ fStar : Fin Q → ℝ,
      ∀ α β γ, discM3 v fStar α β γ = discM3 v fBase α β γ + c * u α * Δ β γ) :
    ∀ α β γ, c * u α * Δ β γ = c * u β * Δ α γ := by
  rcases hex with ⟨fStar, hfStar⟩; intro α β γ
  have h1 := discM3_swap_left v fStar α β γ; have h0 := discM3_swap_left v fBase α β γ
  rw [hfStar α β γ, hfStar β α γ, h0] at h1; linarith

/-- Source-discrepancy disproof (`_main.tex:859-868, 1015`): no `f*` satisfies the uncontracted
`Pr < 1` rank-3 equation on a concrete 2D 4-velocity state with matching `M_0, M_1, tr M_2`. -/
theorem uncontracted_rank3_pr_lt_one_false :
    let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 0], !₂[1, 1], !₂[1, -1]]
    let fEquil : Fin 4 → ℝ := ![1, 1, 1, 1]
    let f : Fin 4 → ℝ := ![3 / 2, 3 / 2, 1 / 2, 1 / 2]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    (∀ i, 0 < f i) ∧ (∀ i, 0 < fEquil i) ∧
    discM0 f = discM0 fEquil ∧ discM1 v f = discM1 v fEquil ∧
    discTraceM2 v f = discTraceM2 v fEquil ∧
    ¬ ∃ fStar : Fin 4 → ℝ, ∀ α β γ : Fin 2,
      discM3 v fStar α β γ =
        discM3 v f α β γ - 2 * u α * (discM2 v f β γ - discM2 v fEquil β γ) := by
  intro v fEquil f u
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [f], fun i ↦ by fin_cases i <;> norm_num [fEquil],
    ?_, ?_, ?_, fun ⟨fStar, hfs⟩ ↦ ?_⟩
  · simp [discM0_def, Fin.sum_univ_four, f, fEquil]; norm_num
  · ext α; fin_cases α
    · simp [discM1_apply, Fin.sum_univ_four, v, f, fEquil]; norm_num
    · simp [discM1_apply, Fin.sum_univ_four, v, f, fEquil]
  · simp [discTraceM2_def, discM2_def, Fin.sum_univ_two, Fin.sum_univ_four, v, f, fEquil]
    norm_num
  · have hsym := uncontracted_rank3_impossible_of_nonSym v f u
      (fun β γ ↦ discM2 v f β γ - discM2 v fEquil β γ) (-2)
      ⟨fStar, fun α β γ ↦ by rw [hfs α β γ]; ring⟩ 0 1 1
    simp [discM2_def, Fin.sum_univ_four, v, f, fEquil, u] at hsym; norm_num at hsym

/-- Source-discrepancy disproof (`_main.tex:912-921, 1027-1031`): no `f*` satisfies the uncontracted
Split-II `Pr > 1` rank-3 equation on the same 2D 4-velocity state. -/
theorem uncontracted_rank3_pr_gt_one_false :
    let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 0], !₂[1, 1], !₂[1, -1]]
    let fEquil : Fin 4 → ℝ := ![1, 1, 1, 1]
    let f : Fin 4 → ℝ := ![3 / 2, 3 / 2, 1 / 2, 1 / 2]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ¬ ∃ fStar : Fin 4 → ℝ, ∀ α β γ : Fin 2,
      discM3 v fStar α β γ = discM3 v fEquil α β γ + 2 * u α *
        ((discM2 v f β γ - discM2 v fEquil β γ) -
          (if β = γ then (1 : ℝ) else 0) / 2 * (discTraceM2 v f - discTraceM2 v fEquil)) := by
  intro v fEquil f u hex
  have hsym := uncontracted_rank3_impossible_of_nonSym v fEquil u
    (fun β γ ↦ (discM2 v f β γ - discM2 v fEquil β γ) -
      (if β = γ then (1 : ℝ) else 0) / 2 * (discTraceM2 v f - discTraceM2 v fEquil)) 2 hex 0 1 1
  simp [discM2_def, discTraceM2_def, Fin.sum_univ_two, Fin.sum_univ_four, v, f, fEquil, u] at hsym
  norm_num at hsym

/-- Totally symmetric isotropic rank-3 tensor `w_α δ_{βγ} + w_β δ_{αγ} + w_γ δ_{αβ}`. -/
def symmDelta3 {d : ℕ} (w : Fin d → ℝ) (α β γ : Fin d) : ℝ :=
  w α * (if β = γ then 1 else 0) + w β * (if α = γ then 1 else 0) + w γ * (if α = β then 1 else 0)
theorem symmDelta3_def {d : ℕ} (w : Fin d → ℝ) (α β γ : Fin d) :
    symmDelta3 w α β γ = w α * (if β = γ then 1 else 0) +
      w β * (if α = γ then 1 else 0) + w γ * (if α = β then 1 else 0) :=
  symmDelta3.eq_1 w α β γ

/-- Contraction `u · Δ` of a vector `u` with a rank-2 tensor `Δ`. -/
def uDotTensor {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (Δ : Fin d → Fin d → ℝ) (γ : Fin d) : ℝ :=
  ∑ β : Fin d, u β * Δ β γ
theorem uDotTensor_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (Δ : Fin d → Fin d → ℝ)
    (γ : Fin d) : uDotTensor u Δ γ = ∑ β : Fin d, u β * Δ β γ := uDotTensor.eq_1 u Δ γ

/-- Isotropic symmetrized rank-3 repair `M_3(f_{base}) + s * (2 / (d + 2)) * symmDelta3 (u · Δ)`. -/
def symmRank3Repair {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fBase : Fin Q → ℝ)
    (s : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Δ : Fin d → Fin d → ℝ) (α β γ : Fin d) : ℝ :=
  discM3 v fBase α β γ + s * (2 / ((d : ℝ) + 2)) * symmDelta3 (uDotTensor u Δ) α β γ
theorem symmRank3Repair_def {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fBase : Fin Q → ℝ)
    (s : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Δ : Fin d → Fin d → ℝ) (α β γ : Fin d) :
    symmRank3Repair v fBase s u Δ α β γ =
      discM3 v fBase α β γ + s * (2 / ((d : ℝ) + 2)) * symmDelta3 (uDotTensor u Δ) α β γ :=
  symmRank3Repair.eq_1 v fBase s u Δ α β γ

/-- `symmRank3Repair` is totally symmetric in all three tensor indices `(α, β, γ)`. -/
theorem symmRank3Repair_totallySymmetric {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (fBase : Fin Q → ℝ) (s : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Δ : Fin d → Fin d → ℝ)
    (α β γ : Fin d) :
    symmRank3Repair v fBase s u Δ α β γ = symmRank3Repair v fBase s u Δ β α γ ∧
    symmRank3Repair v fBase s u Δ α β γ = symmRank3Repair v fBase s u Δ α γ β := by
  constructor
  · rw [symmRank3Repair_def, symmRank3Repair_def, discM3_swap_left v fBase α β γ,
      symmDelta3_def, symmDelta3_def]; simp only [eq_comm (a := β) (b := α)]; ring
  · rw [symmRank3Repair_def, symmRank3Repair_def, discM3_swap_right v fBase α β γ,
      symmDelta3_def, symmDelta3_def]; simp only [eq_comm (a := γ) (b := β)]; ring

/-- Contraction of `symmRank3Repair` over the last two indices reproduces the exact contracted
heat-flux identity `discM3Contracted v fBase α + s * 2 * (u · Δ)_α` for every dimension `d`. -/
theorem symmRank3Repair_contraction {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (fBase : Fin Q → ℝ) (s : ℝ) (u : EuclideanSpace ℝ (Fin d)) (Δ : Fin d → Fin d → ℝ)
    (α : Fin d) :
    ∑ β : Fin d, symmRank3Repair v fBase s u Δ α β β =
      discM3Contracted v fBase α + s * 2 * uDotTensor u Δ α := by
  simp only [symmRank3Repair_def, symmDelta3_def, eq_self, ↓reduceIte, mul_one]
  rw [Finset.sum_add_distrib, ← discM3Contracted_eq_sum_diag, ← Finset.mul_sum]
  have hs : ∑ β : Fin d, (uDotTensor u Δ α + uDotTensor u Δ β * (if α = β then (1 : ℝ) else 0) +
      uDotTensor u Δ β * (if α = β then 1 else 0)) = ((d : ℝ) + 2) * uDotTensor u Δ α := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hs]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hd2]

theorem symmRank3Repair_pr_lt_one_contraction {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f fEquil : Fin Q → ℝ) (u : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    ∑ β : Fin d, symmRank3Repair v f (-1) u
        (fun a b ↦ discM2 v f a b - discM2 v fEquil a b) α β β =
      discM3Contracted v f α - 2 * ∑ β : Fin d, u β * (discM2 v f β α - discM2 v fEquil β α) := by
  rw [symmRank3Repair_contraction, uDotTensor_def]; ring

theorem symmRank3Repair_pr_gt_one_contraction {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f fEquil : Fin Q → ℝ) (u : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    ∑ β : Fin d, symmRank3Repair v fEquil 1 u
        (fun a b ↦ (discM2 v f a b - discM2 v fEquil a b) -
          (if a = b then (1 : ℝ) else 0) / (d : ℝ) * (discTraceM2 v f - discTraceM2 v fEquil))
        α β β =
      discM3Contracted v fEquil α + 2 * ∑ β : Fin d, u β *
        ((discM2 v f β α - discM2 v fEquil β α) -
          (if β = α then (1 : ℝ) else 0) / (d : ℝ) *
            (discTraceM2 v f - discTraceM2 v fEquil)) := by
  rw [symmRank3Repair_contraction, uDotTensor_def]; ring

/-! ### 3. Time-explicit finite-volume step and periodic global conservation -/

/-- Discrete two-step quasi-equilibrium BGK collision operator. -/
def discQECollisionOp {Q : ℕ} (τ₁ τ₂ : ℝ) (fEquil fStar f : Fin Q → ℝ) (i : Fin Q) : ℝ :=
  (1 / τ₁) * (fStar i - f i) + (1 / τ₂) * (fEquil i - fStar i)
theorem discQECollisionOp_def {Q : ℕ} (τ₁ τ₂ : ℝ) (fEquil fStar f : Fin Q → ℝ) (i : Fin Q) :
    discQECollisionOp τ₁ τ₂ fEquil fStar f i =
      (1 / τ₁) * (fStar i - f i) + (1 / τ₂) * (fEquil i - fStar i) :=
  discQECollisionOp.eq_1 τ₁ τ₂ fEquil fStar f i

/-- Finite-volume time-step collision increment (`_main.tex:1068-1075`, algebraically equivalent
to the `v2` sequential rewriting `-(dt/τ₁)(f - f*) - (dt/τ₂)(f* - f^{eq})`). -/
def discFVCollisionOp {Q : ℕ} (dt τ₁ τ₂ : ℝ) (fEquil fStar f : Fin Q → ℝ) (i : Fin Q) : ℝ :=
  (dt / τ₁) * (fEquil i - f i) + (dt / τ₁ - dt / τ₂) * (fStar i - fEquil i)
theorem discFVCollisionOp_def {Q : ℕ} (dt τ₁ τ₂ : ℝ) (fEquil fStar f : Fin Q → ℝ)
    (i : Fin Q) : discFVCollisionOp dt τ₁ τ₂ fEquil fStar f i =
      (dt / τ₁) * (fEquil i - f i) + (dt / τ₁ - dt / τ₂) * (fStar i - fEquil i) :=
  discFVCollisionOp.eq_1 dt τ₁ τ₂ fEquil fStar f i

theorem discFVCollisionOp_eq_mul_qeCollisionOp {Q : ℕ} (dt τ₁ τ₂ : ℝ)
    (fEquil fStar f : Fin Q → ℝ) (i : Fin Q) :
    discFVCollisionOp dt τ₁ τ₂ fEquil fStar f i =
      dt * discQECollisionOp τ₁ τ₂ fEquil fStar f i := by
  rw [discFVCollisionOp_def, discQECollisionOp_def]; ring

private lemma discM0_linear {Q : ℕ} (a b : ℝ) (f₁ f₂ : Fin Q → ℝ) :
    discM0 (fun i ↦ a * f₁ i + b * f₂ i) = a * discM0 f₁ + b * discM0 f₂ := by
  simp [discM0_def, Finset.sum_add_distrib, Finset.mul_sum]

private lemma discM1_linear {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (a b : ℝ)
    (f₁ f₂ : Fin Q → ℝ) :
    discM1 v (fun i ↦ a * f₁ i + b * f₂ i) = a • discM1 v f₁ + b • discM1 v f₂ := by
  ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, discM1_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma discEnergy_linear {d Q : ℕ} (split : EnergySplit)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (f₁ f₂ g₁ g₂ : Fin Q → ℝ) :
    discEnergy split v (fun i ↦ a * f₁ i + b * f₂ i) (fun i ↦ a * g₁ i + b * g₂ i) =
      a * discEnergy split v f₁ g₁ + b * discEnergy split v f₂ g₂ := by
  cases split
  · simp [discM0_linear]
  · simp only [discEnergy_internalNonTranslational_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma discM0_sum {Q : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Fin Q → ℝ) :
    ∑ k ∈ s, discM0 (F k) = discM0 (fun i ↦ ∑ k ∈ s, F k i) := by
  simp_rw [discM0_def]; exact Finset.sum_comm

private lemma discM1_sum {d Q : ℕ} {ι : Type*} (s : Finset ι)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (F : ι → Fin Q → ℝ) :
    ∑ k ∈ s, discM1 v (F k) = discM1 v (fun i ↦ ∑ k ∈ s, F k i) := by
  ext α; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [discM1_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma discEnergy_sum {d Q : ℕ} {ι : Type*} (s : Finset ι) (split : EnergySplit)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (F G : ι → Fin Q → ℝ) :
    ∑ k ∈ s, discEnergy split v (F k) (G k) =
      discEnergy split v (fun i ↦ ∑ k ∈ s, F k i) (fun i ↦ ∑ k ∈ s, G k i) := by
  cases split
  · simp [discM0_sum]
  · simp only [discEnergy_internalNonTranslational_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma sum_sub_pred_eq_zero {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M]
    (F : Fin N → M) : ∑ ix : Fin N, (F ix - F (ix - 1)) = 0 := by
  rw [Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) (fun x ↦ F (x - 1)) F (fun _ ↦ rfl),
    sub_self]

/-- Cellwise collision conservation: under `HasDiscConservedMoments`, the discrete QE collision
increment has zero mass, momentum, and total energy moments for both splits. -/
theorem cell_collision_conserves {d Q : ℕ} (split : EnergySplit) (dt τ₁ τ₂ ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (E : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : Fin Q → ℝ)
    (hcons : HasDiscConservedMoments split ρ u E v f g fEquil gEquil fStar gStar) :
    discM0 (discFVCollisionOp dt τ₁ τ₂ fEquil fStar f) = 0 ∧
    discM1 v (discFVCollisionOp dt τ₁ τ₂ fEquil fStar f) = 0 ∧
    discEnergy split v (discFVCollisionOp dt τ₁ τ₂ fEquil fStar f)
      (discFVCollisionOp dt τ₁ τ₂ gEquil gStar g) = 0 := by
  rw [hasDiscConservedMoments_def] at hcons
  rcases hcons with ⟨⟨hs0, hf0, he0⟩, ⟨hs1, hf1, he1⟩, ⟨hsE, hfE, heE⟩⟩
  have hdec : ∀ (a b c : Fin Q → ℝ), discFVCollisionOp dt τ₁ τ₂ a b c =
      fun i ↦ (dt / τ₂) * a i + 1 * ((dt / τ₁ - dt / τ₂) * b i + (-(dt / τ₁)) * c i) :=
    fun a b c ↦ funext fun i ↦ by rw [discFVCollisionOp_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdec, discM0_linear, discM0_linear, he0, hs0, hf0]; ring
  · rw [hdec, discM1_linear, discM1_linear, he1, hs1, hf1]; simp only [one_smul]; module
  · rw [hdec, hdec, discEnergy_linear, discEnergy_linear, heE, hsE, hfE]; ring

private lemma fv_grid_conserves {ι : Type*} [Fintype ι] {d Q : ℕ} (split : EnergySplit)
    (c : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g df dg cf cg fNext gNext : ι → Fin Q → ℝ)
    (hsum_df : (fun i ↦ ∑ k : ι, df k i) = fun _ ↦ 0)
    (hsum_dg : (fun i ↦ ∑ k : ι, dg k i) = fun _ ↦ 0)
    (hcell : ∀ k, discM0 (cf k) = 0 ∧ discM1 v (cf k) = 0 ∧ discEnergy split v (cf k) (cg k) = 0)
    (hf : ∀ k, fNext k = fun i ↦ 1 * f k i + 1 * (c * df k i + 1 * cf k i))
    (hg : ∀ k, gNext k = fun i ↦ 1 * g k i + 1 * (c * dg k i + 1 * cg k i)) :
    (∑ k, discM0 (fNext k) = ∑ k, discM0 (f k)) ∧
    (∑ k, discM1 v (fNext k) = ∑ k, discM1 v (f k)) ∧
    (∑ k, discEnergy split v (fNext k) (gNext k) = ∑ k, discEnergy split v (f k) (g k)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hf, discM0_linear, (hcell _).1, mul_zero, add_zero, one_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, discM0_sum, hsum_df]; simp [discM0_def]
  · simp_rw [hf, discM1_linear, (hcell _).2.1, smul_zero, add_zero, one_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, discM1_sum, hsum_df]; simp [discM1_def]
  · simp_rw [hf, hg, discEnergy_linear, (hcell _).2.2, mul_zero, add_zero, one_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, discEnergy_sum, hsum_df, hsum_dg]
    cases split <;> simp [discM0_def, discTraceM2_eq_sum_norm_sq]

/-- Time-explicit 1D periodic finite-volume update (`_main.tex:1068-1075`) on `Fin Nx` cells. -/
def fvStep1D {d Nx Q : ℕ} (hd : 0 < d) [NeZero Nx] (dt dx τ₁ τ₂ : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f fEquil fStar : Fin Nx → Fin Q → ℝ)
    (fFace : Fin Nx → Fin Q → ℝ) (ix : Fin Nx) (i : Fin Q) : ℝ :=
  let v0 := v i ⟨0, hd⟩
  f ix i - (dt / dx) * (v0 * fFace ix i - v0 * fFace (ix - 1) i) +
    discFVCollisionOp dt τ₁ τ₂ (fEquil ix) (fStar ix) (f ix) i

theorem fvStep1D_def {d Nx Q : ℕ} (hd : 0 < d) [NeZero Nx] (dt dx τ₁ τ₂ : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f fEquil fStar : Fin Nx → Fin Q → ℝ)
    (fFace : Fin Nx → Fin Q → ℝ) (ix : Fin Nx) (i : Fin Q) :
    fvStep1D hd dt dx τ₁ τ₂ v f fEquil fStar fFace ix i =
      f ix i - (dt / dx) * (v i ⟨0, hd⟩ * fFace ix i - v i ⟨0, hd⟩ * fFace (ix - 1) i) +
        discFVCollisionOp dt τ₁ τ₂ (fEquil ix) (fStar ix) (f ix) i :=
  fvStep1D.eq_1 hd dt dx τ₁ τ₂ v f fEquil fStar fFace ix i

/-- Global 1D periodic conservation of discrete mass, momentum, and total energy. -/
theorem fvStep1D_conserves {d Nx Q : ℕ} (hd : 0 < d) [NeZero Nx] (split : EnergySplit)
    (dt dx τ₁ τ₂ : ℝ) (ρ : Fin Nx → ℝ) (u : Fin Nx → EuclideanSpace ℝ (Fin d)) (E : Fin Nx → ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar fFace gFace : Fin Nx → Fin Q → ℝ)
    (hcons : ∀ ix, HasDiscConservedMoments split (ρ ix) (u ix) (E ix) v
      (f ix) (g ix) (fEquil ix) (gEquil ix) (fStar ix) (gStar ix)) :
    let fNext := fvStep1D hd dt dx τ₁ τ₂ v f fEquil fStar fFace
    let gNext := fvStep1D hd dt dx τ₁ τ₂ v g gEquil gStar gFace
    (∑ ix, discM0 (fNext ix) = ∑ ix, discM0 (f ix)) ∧
    (∑ ix, discM1 v (fNext ix) = ∑ ix, discM1 v (f ix)) ∧
    (∑ ix, discEnergy split v (fNext ix) (gNext ix) = ∑ ix, discEnergy split v (f ix) (g ix)) :=
  fv_grid_conserves split (-(dt / dx)) v f g
    (fun ix i ↦ v i ⟨0, hd⟩ * fFace ix i - v i ⟨0, hd⟩ * fFace (ix - 1) i)
    (fun ix i ↦ v i ⟨0, hd⟩ * gFace ix i - v i ⟨0, hd⟩ * gFace (ix - 1) i)
    (fun ix ↦ discFVCollisionOp dt τ₁ τ₂ (fEquil ix) (fStar ix) (f ix))
    (fun ix ↦ discFVCollisionOp dt τ₁ τ₂ (gEquil ix) (gStar ix) (g ix)) _ _
    (funext fun i ↦ sum_sub_pred_eq_zero fun ix ↦ v i ⟨0, hd⟩ * fFace ix i)
    (funext fun i ↦ sum_sub_pred_eq_zero fun ix ↦ v i ⟨0, hd⟩ * gFace ix i)
    (fun ix ↦ cell_collision_conserves split dt τ₁ τ₂ (ρ ix) (u ix) (E ix) v
      (f ix) (g ix) (fEquil ix) (gEquil ix) (fStar ix) (gStar ix) (hcons ix))
    (fun ix ↦ funext fun i ↦ by rw [fvStep1D_def]; ring)
    (fun ix ↦ funext fun i ↦ by rw [fvStep1D_def]; ring)

/-- Time-explicit 2D periodic finite-volume update (`_main.tex:1068-1075`) on `Fin Nx × Fin Ny`. -/
def fvStep2D {Nx Ny Q : ℕ} [NeZero Nx] [NeZero Ny] (dt dx dy τ₁ τ₂ : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin 2)) (f fEquil fStar : Fin Nx → Fin Ny → Fin Q → ℝ)
    (fFaceX fFaceY : Fin Nx → Fin Ny → Fin Q → ℝ) (ix : Fin Nx) (iy : Fin Ny) (i : Fin Q) : ℝ :=
  f ix iy i - (dt / (dx * dy)) *
    (((v i 0 * fFaceX ix iy i) * dy - (v i 0 * fFaceX (ix - 1) iy i) * dy) +
     ((v i 1 * fFaceY ix iy i) * dx - (v i 1 * fFaceY ix (iy - 1) i) * dx)) +
    discFVCollisionOp dt τ₁ τ₂ (fEquil ix iy) (fStar ix iy) (f ix iy) i

theorem fvStep2D_def {Nx Ny Q : ℕ} [NeZero Nx] [NeZero Ny] (dt dx dy τ₁ τ₂ : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin 2)) (f fEquil fStar : Fin Nx → Fin Ny → Fin Q → ℝ)
    (fFaceX fFaceY : Fin Nx → Fin Ny → Fin Q → ℝ) (ix : Fin Nx) (iy : Fin Ny) (i : Fin Q) :
    fvStep2D dt dx dy τ₁ τ₂ v f fEquil fStar fFaceX fFaceY ix iy i =
      f ix iy i - (dt / (dx * dy)) *
        (((v i 0 * fFaceX ix iy i) * dy - (v i 0 * fFaceX (ix - 1) iy i) * dy) +
         ((v i 1 * fFaceY ix iy i) * dx - (v i 1 * fFaceY ix (iy - 1) i) * dx)) +
        discFVCollisionOp dt τ₁ τ₂ (fEquil ix iy) (fStar ix iy) (f ix iy) i :=
  fvStep2D.eq_1 dt dx dy τ₁ τ₂ v f fEquil fStar fFaceX fFaceY ix iy i

/-- Global 2D periodic conservation of discrete mass, momentum, and total energy. -/
theorem fvStep2D_conserves {Nx Ny Q : ℕ} [NeZero Nx] [NeZero Ny] (split : EnergySplit)
    (dt dx dy τ₁ τ₂ : ℝ) (ρ : Fin Nx → Fin Ny → ℝ)
    (u : Fin Nx → Fin Ny → EuclideanSpace ℝ (Fin 2)) (E : Fin Nx → Fin Ny → ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin 2))
    (f g fEquil gEquil fStar gStar fFaceX fFaceY gFaceX gFaceY : Fin Nx → Fin Ny → Fin Q → ℝ)
    (hcons : ∀ ix iy, HasDiscConservedMoments split (ρ ix iy) (u ix iy) (E ix iy) v
      (f ix iy) (g ix iy) (fEquil ix iy) (gEquil ix iy) (fStar ix iy) (gStar ix iy)) :
    let fNext := fvStep2D dt dx dy τ₁ τ₂ v f fEquil fStar fFaceX fFaceY
    let gNext := fvStep2D dt dx dy τ₁ τ₂ v g gEquil gStar gFaceX gFaceY
    (∑ ix, ∑ iy, discM0 (fNext ix iy) = ∑ ix, ∑ iy, discM0 (f ix iy)) ∧
    (∑ ix, ∑ iy, discM1 v (fNext ix iy) = ∑ ix, ∑ iy, discM1 v (f ix iy)) ∧
    (∑ ix, ∑ iy, discEnergy split v (fNext ix iy) (gNext ix iy) =
      ∑ ix, ∑ iy, discEnergy split v (f ix iy) (g ix iy)) := by
  have hflux0 : ∀ (fx fy : Fin Nx → Fin Ny → ℝ),
      ∑ p : Fin Nx × Fin Ny, ((fx p.1 p.2 - fx (p.1 - 1) p.2) +
        (fy p.1 p.2 - fy p.1 (p.2 - 1))) = 0 := fun fx fy ↦ by
    rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_add_distrib]
    have hx : ∑ x, ∑ y, (fx x y - fx (x - 1) y) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun y _ ↦ sum_sub_pred_eq_zero fun x ↦ fx x y
    have hy : ∑ x, ∑ y, (fy x y - fy x (y - 1)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ sum_sub_pred_eq_zero fun y ↦ fy x y
    rw [hx, hy, add_zero]
  have hres := fv_grid_conserves split (-(dt / (dx * dy))) v
    (fun p : Fin Nx × Fin Ny ↦ f p.1 p.2) (fun p ↦ g p.1 p.2)
    (fun p i ↦ ((v i 0 * fFaceX p.1 p.2 i) * dy - (v i 0 * fFaceX (p.1 - 1) p.2 i) * dy) +
      ((v i 1 * fFaceY p.1 p.2 i) * dx - (v i 1 * fFaceY p.1 (p.2 - 1) i) * dx))
    (fun p i ↦ ((v i 0 * gFaceX p.1 p.2 i) * dy - (v i 0 * gFaceX (p.1 - 1) p.2 i) * dy) +
      ((v i 1 * gFaceY p.1 p.2 i) * dx - (v i 1 * gFaceY p.1 (p.2 - 1) i) * dx))
    (fun p ↦ discFVCollisionOp dt τ₁ τ₂ (fEquil p.1 p.2) (fStar p.1 p.2) (f p.1 p.2))
    (fun p ↦ discFVCollisionOp dt τ₁ τ₂ (gEquil p.1 p.2) (gStar p.1 p.2) (g p.1 p.2))
    (fun p ↦ fvStep2D dt dx dy τ₁ τ₂ v f fEquil fStar fFaceX fFaceY p.1 p.2)
    (fun p ↦ fvStep2D dt dx dy τ₁ τ₂ v g gEquil gStar gFaceX gFaceY p.1 p.2)
    (funext fun i ↦ hflux0 (fun x y ↦ (v i 0 * fFaceX x y i) * dy)
      (fun x y ↦ (v i 1 * fFaceY x y i) * dx))
    (funext fun i ↦ hflux0 (fun x y ↦ (v i 0 * gFaceX x y i) * dy)
      (fun x y ↦ (v i 1 * gFaceY x y i) * dx))
    (fun p ↦ cell_collision_conserves split dt τ₁ τ₂ (ρ p.1 p.2) (u p.1 p.2) (E p.1 p.2) v
      (f p.1 p.2) (g p.1 p.2) (fEquil p.1 p.2) (gEquil p.1 p.2) (fStar p.1 p.2) (gStar p.1 p.2)
      (hcons p.1 p.2))
    (fun p ↦ funext fun i ↦ by rw [fvStep2D_def]; ring)
    (fun p ↦ funext fun i ↦ by rw [fvStep2D_def]; ring)
  simpa only [← Fintype.sum_prod_type'] using hres

/-! ### 4. NND interface reconstruction and generalized van Leer limiter -/

/-- Generalized van Leer slope limiter (`_main.tex:1118`), guarded to `0` at `b = 0`. -/
def genVanLeerPhi (β a b : ℝ) : ℝ :=
  if b = 0 then 0 else max 0 (min (β * (a / b)) (min ((1 + a / b) / 2) β))
theorem genVanLeerPhi_def (β a b : ℝ) : genVanLeerPhi β a b =
    if b = 0 then 0 else max 0 (min (β * (a / b)) (min ((1 + a / b) / 2) β)) :=
  genVanLeerPhi.eq_1 β a b

@[simp, grind =]
theorem genVanLeerPhi_zero_right (β a : ℝ) : genVanLeerPhi β a 0 = 0 := by
  rw [genVanLeerPhi_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem genVanLeerPhi_of_ne_zero (β a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    genVanLeerPhi β a b = max 0 (min (β * (a / b)) (min ((1 + a / b) / 2) β)) := by
  rw [genVanLeerPhi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]

private lemma genVanLeerPhi_neg (β a b : ℝ) : genVanLeerPhi β (-a) (-b) = genVanLeerPhi β a b := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [genVanLeerPhi_of_ne_zero β _ (neg_ne_zero.mpr hb), genVanLeerPhi_of_ne_zero β a hb,
      neg_div_neg_eq]

/-- NND slope correction `(b / 2) * genVanLeerPhi β a b`. -/
def nndSlopeCorr (β a b : ℝ) : ℝ := (b / 2) * genVanLeerPhi β a b
theorem nndSlopeCorr_def (β a b : ℝ) : nndSlopeCorr β a b = (b / 2) * genVanLeerPhi β a b :=
  nndSlopeCorr.eq_1 β a b

/-- NND interface state reconstruction at `x - δx / 2` (`_main.tex:1103-1114`). -/
def nndInterfaceState (β vx uLL uL uR uRR : ℝ) : ℝ :=
  if 0 ≤ vx then uL + nndSlopeCorr β (uL - uLL) (uR - uL)
  else uR + nndSlopeCorr β (uR - uRR) (uL - uR)
theorem nndInterfaceState_def (β vx uLL uL uR uRR : ℝ) :
    nndInterfaceState β vx uLL uL uR uRR =
      if 0 ≤ vx then uL + nndSlopeCorr β (uL - uLL) (uR - uL)
      else uR + nndSlopeCorr β (uR - uRR) (uL - uR) := nndInterfaceState.eq_1 β vx uLL uL uR uRR

@[simp, grind =]
theorem nndInterfaceState_of_nonneg (β : ℝ) {vx : ℝ} (hvx : 0 ≤ vx) (uLL uL uR uRR : ℝ) :
    nndInterfaceState β vx uLL uL uR uRR = uL + nndSlopeCorr β (uL - uLL) (uR - uL) := by
  rw [nndInterfaceState_def, ite_eq_left_iff.mpr (fun h ↦ absurd hvx h)]
@[simp, grind =]
theorem nndInterfaceState_of_neg (β : ℝ) {vx : ℝ} (hvx : vx < 0) (uLL uL uR uRR : ℝ) :
    nndInterfaceState β vx uLL uL uR uRR = uR + nndSlopeCorr β (uR - uRR) (uL - uR) := by
  rw [nndInterfaceState_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hvx))]

private lemma genVanLeerPhi_one_mul_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    b * genVanLeerPhi 1 a b = NumericalAnalysis.FiniteVolume.minmod a b := by
  rw [genVanLeerPhi_of_ne_zero 1 a hb.ne', NumericalAnalysis.FiniteVolume.minmod_def]
  rcases le_or_gt a 0 with ha | ha
  · have hr : a / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hb.le
    have hmin : min (1 * (a / b)) (min ((1 + a / b) / 2) 1) ≤ 0 :=
      (min_le_left _ _).trans (by linarith)
    rw [max_eq_left hmin, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr ha)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt.mpr hb.le))]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hb⟩ h)]
    rcases le_total a b with hab | hba
    · have hr1 : a / b ≤ 1 := (div_le_one hb).mpr hab
      have hr0 : 0 < a / b := div_pos ha hb
      have hmin : min (1 * (a / b)) (min ((1 + a / b) / 2) 1) = a / b := by
        rw [one_mul]; exact min_eq_left (le_min (by linarith) hr1)
      rw [hmin, max_eq_right hr0.le, mul_div_cancel₀ _ hb.ne', min_eq_left hab]
    · have hr1 : 1 ≤ a / b := (one_le_div hb).mpr hba
      have hmin : min (1 * (a / b)) (min ((1 + a / b) / 2) 1) = 1 := by
        rw [one_mul, min_eq_right (by linarith : (1 : ℝ) ≤ (1 + a / b) / 2), min_eq_right hr1]
      rw [hmin, max_eq_right (by norm_num), mul_one, min_eq_right hba]

/-- Reduction of `genVanLeerPhi` at `β = 1` to `NumericalAnalysis.FiniteVolume.minmod`. -/
theorem genVanLeerPhi_one_mul_eq_minmod (a b : ℝ) :
    b * genVanLeerPhi 1 a b = NumericalAnalysis.FiniteVolume.minmod a b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have h := genVanLeerPhi_one_mul_pos (-a) (neg_pos.mpr hb)
    rw [genVanLeerPhi_neg, NumericalAnalysis.FiniteVolume.minmod_neg] at h; linarith
  · simp
  · exact genVanLeerPhi_one_mul_pos a hb

theorem nndInterfaceState_one_of_nonneg {vx : ℝ} (hvx : 0 ≤ vx) (uLL uL uR uRR : ℝ) :
    nndInterfaceState 1 vx uLL uL uR uRR =
      NumericalAnalysis.FiniteVolume.musclRightMinus uLL uL uR := by
  rw [nndInterfaceState_of_nonneg 1 hvx, nndSlopeCorr_def,
    NumericalAnalysis.FiniteVolume.musclRightMinus_def]
  linarith [genVanLeerPhi_one_mul_eq_minmod (uL - uLL) (uR - uL)]

theorem nndInterfaceState_one_of_neg {vx : ℝ} (hvx : vx < 0) (uLL uL uR uRR : ℝ) :
    nndInterfaceState 1 vx uLL uL uR uRR =
      NumericalAnalysis.FiniteVolume.musclLeftPlus uL uR uRR := by
  rw [nndInterfaceState_of_neg 1 hvx, nndSlopeCorr_def,
    NumericalAnalysis.FiniteVolume.musclLeftPlus_def]
  have hm := genVanLeerPhi_one_mul_eq_minmod (uR - uRR) (uL - uR)
  have hmin : NumericalAnalysis.FiniteVolume.minmod (uR - uRR) (uL - uR) =
      -NumericalAnalysis.FiniteVolume.minmod (uR - uL) (uRR - uR) := by
    rw [NumericalAnalysis.FiniteVolume.minmod_comm (uR - uL) (uRR - uR),
      ← NumericalAnalysis.FiniteVolume.minmod_neg]; ring_nf
  rw [hmin] at hm; linarith

theorem genVanLeerPhi_nonneg (β a b : ℝ) : 0 ≤ genVanLeerPhi β a b := by
  rw [genVanLeerPhi_def]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]

theorem genVanLeerPhi_le_beta {β : ℝ} (hβ : 0 ≤ β) (a b : ℝ) : genVanLeerPhi β a b ≤ β := by
  rw [genVanLeerPhi_def]
  split_ifs <;> [exact hβ; exact max_le hβ ((min_le_right _ _).trans (min_le_right _ _))]

theorem genVanLeerPhi_eq_zero_of_mul_nonpos {β : ℝ} (hβ : 0 ≤ β) {a b : ℝ} (hab : a * b ≤ 0) :
    genVanLeerPhi β a b = 0 := by
  by_cases hb : b = 0
  · rw [hb, genVanLeerPhi_zero_right]
  · rw [genVanLeerPhi_of_ne_zero β a hb]
    have hdiv : a / b ≤ 0 := (show a / b = (a * b) / b ^ 2 by field_simp [hb]) ▸
      div_nonpos_of_nonpos_of_nonneg hab (sq_nonneg b)
    exact max_eq_left ((min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hβ hdiv))

theorem genVanLeerPhi_self {β : ℝ} (hβ : 1 ≤ β) {a : ℝ} (ha : a ≠ 0) :
    genVanLeerPhi β a a = 1 := by
  rw [genVanLeerPhi_of_ne_zero β a ha, div_self ha, show (1 + 1 : ℝ) / 2 = 1 by norm_num,
    mul_one, min_eq_left hβ, min_eq_right hβ, max_eq_right (by norm_num)]

theorem abs_nndSlopeCorr_le {β : ℝ} (hβ : 0 ≤ β) (a b : ℝ) :
    |nndSlopeCorr β a b| ≤ (β / 2) * min |a| |b| := by
  rw [nndSlopeCorr_def, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (genVanLeerPhi_nonneg β a b)]
  rcases le_or_gt (a * b) 0 with hab | hab
  · rw [genVanLeerPhi_eq_zero_of_mul_nonpos hβ hab, mul_zero]; positivity
  · have hb : b ≠ 0 := fun h ↦ by simp [h] at hab
    have hpos : 0 < a / b :=
      (show a / b = (a * b) / b ^ 2 by field_simp [hb]) ▸ div_pos hab (sq_pos_of_ne_zero hb)
    have hratio : |a| / |b| = a / b := by rw [← abs_div, abs_of_pos hpos]
    have hle1 : (|b| / 2) * genVanLeerPhi β a b ≤ (β / 2) * |b| := by
      nlinarith [genVanLeerPhi_le_beta hβ a b, abs_nonneg b]
    have hle_phi : genVanLeerPhi β a b ≤ β * (|a| / |b|) := by
      rw [genVanLeerPhi_of_ne_zero β a hb, hratio]
      exact max_le (mul_nonneg hβ hpos.le) (min_le_left _ _)
    have hle2 : (|b| / 2) * genVanLeerPhi β a b ≤ (β / 2) * |a| := calc
      (|b| / 2) * genVanLeerPhi β a b ≤ (|b| / 2) * (β * (|a| / |b|)) := by gcongr
      _ = (β / 2) * |a| := by field_simp [(abs_pos.mpr hb).ne']
    rw [mul_min_of_nonneg _ _ (by positivity)]; exact le_min hle2 hle1

/-- Sweby TVD bounds for `1 ≤ β ≤ 2`: `0 ≤ φ ≤ β ≤ 2`, `φ(a, a) = 1` for `a ≠ 0`, and bounded
slope correction. -/
theorem genVanLeerPhi_tvd_bounds {β : ℝ} (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2) (a b : ℝ) :
    0 ≤ genVanLeerPhi β a b ∧ genVanLeerPhi β a b ≤ β ∧ genVanLeerPhi β a b ≤ 2 ∧
    (a = b → a ≠ 0 → genVanLeerPhi β a b = 1) ∧
    |nndSlopeCorr β a b| ≤ (β / 2) * min |a| |b| := by
  have hβ0 : 0 ≤ β := by linarith
  exact ⟨genVanLeerPhi_nonneg β a b, genVanLeerPhi_le_beta hβ0 a b,
    (genVanLeerPhi_le_beta hβ0 a b).trans hβ2,
    fun hab ha ↦ hab ▸ genVanLeerPhi_self hβ1 ha, abs_nndSlopeCorr_le hβ0 a b⟩

/-- Range preservation for `nndInterfaceState` when `0 ≤ β ≤ 2`. -/
theorem nndInterfaceState_mem_range {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (vx uLL uL uR uRR : ℝ) :
    min uL uR ≤ nndInterfaceState β vx uLL uL uR uRR ∧
    nndInterfaceState β vx uLL uL uR uRR ≤ max uL uR := by
  have hmem : ∀ (x y φ : ℝ), 0 ≤ φ → φ ≤ 2 →
      min x y ≤ x + ((y - x) / 2) * φ ∧ x + ((y - x) / 2) * φ ≤ max x y := fun x y φ h0 h2 ↦ by
    rw [show x + ((y - x) / 2) * φ = (1 - φ / 2) * x + (φ / 2) * y by ring]
    have h0' : 0 ≤ φ / 2 := by linarith
    have h1' : 0 ≤ 1 - φ / 2 := by linarith
    refine ⟨?_, ?_⟩
    · calc min x y = (1 - φ / 2) * min x y + (φ / 2) * min x y := by ring
        _ ≤ (1 - φ / 2) * x + (φ / 2) * y := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) h1')
          (mul_le_mul_of_nonneg_left (min_le_right _ _) h0')
    · calc (1 - φ / 2) * x + (φ / 2) * y ≤ (1 - φ / 2) * max x y + (φ / 2) * max x y :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1')
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h0')
        _ = max x y := by ring
  by_cases hvx : 0 ≤ vx
  · rw [nndInterfaceState_of_nonneg β hvx, nndSlopeCorr_def]
    exact hmem uL uR _ (genVanLeerPhi_nonneg _ _ _) ((genVanLeerPhi_le_beta hβ0 _ _).trans hβ2)
  · rw [nndInterfaceState_of_neg β (not_le.mp hvx), nndSlopeCorr_def,
      min_comm uL uR, max_comm uL uR]
    exact hmem uR uL _ (genVanLeerPhi_nonneg _ _ _) ((genVanLeerPhi_le_beta hβ0 _ _).trans hβ2)

/-! ### 5. Linear dispersion/dissipation PDEs, Rankine--Hugoniot, and isentropic vortex -/

/-- Plane shear wave `u_y(x, t) = A exp(-4 π² ν t / Lx²) sin(2 π x / Lx)`
(`_main.tex:1274-1283`). -/
def shearWaveMode (A ν Lx t x : ℝ) : ℝ :=
  A * Real.exp (-(4 * Real.pi ^ 2 * ν / Lx ^ 2) * t) * Real.sin (2 * Real.pi * x / Lx)
theorem shearWaveMode_def (A ν Lx t x : ℝ) : shearWaveMode A ν Lx t x =
    A * Real.exp (-(4 * Real.pi ^ 2 * ν / Lx ^ 2) * t) * Real.sin (2 * Real.pi * x / Lx) :=
  shearWaveMode.eq_1 A ν Lx t x
theorem shearWaveMode_zero_time (A ν Lx x : ℝ) :
    shearWaveMode A ν Lx 0 x = A * Real.sin (2 * Real.pi * x / Lx) := by
  rw [shearWaveMode_def, mul_zero, Real.exp_zero, mul_one]

private lemma dampedSineMode_pde {Lx : ℝ} (hLx : Lx ≠ 0) (A rate t x : ℝ) :
    deriv (fun t' ↦ A * Real.exp (-(4 * Real.pi ^ 2 * rate / Lx ^ 2) * t') *
      Real.sin (2 * Real.pi * x / Lx)) t =
    rate * deriv (fun x' ↦ deriv (fun y ↦ A * Real.exp (-(4 * Real.pi ^ 2 * rate / Lx ^ 2) * t) *
      Real.sin (2 * Real.pi * y / Lx)) x') x := by
  let k : ℝ := 2 * Real.pi / Lx; let c : ℝ := -(4 * Real.pi ^ 2 * rate / Lx ^ 2)
  have hdt := (((hasDerivAt_id t).const_mul c).congr_deriv (by ring : c * 1 = c)).exp.const_mul A
  have hdt' : deriv (fun t' ↦ A * Real.exp (c * t') * Real.sin (2 * Real.pi * x / Lx)) t =
      A * (Real.exp (c * t) * c) * Real.sin (2 * Real.pi * x / Lx) :=
    (hdt.mul_const (Real.sin (2 * Real.pi * x / Lx))).deriv
  have hdx1 : ∀ y : ℝ, deriv (fun z ↦ A * Real.exp (c * t) * Real.sin (2 * Real.pi * z / Lx)) y =
      A * Real.exp (c * t) * k * Real.cos (k * y) := fun y ↦ by
    rw [show (fun z ↦ A * Real.exp (c * t) * Real.sin (2 * Real.pi * z / Lx)) =
        fun z ↦ A * Real.exp (c * t) * Real.sin (k * z) from
      funext fun z ↦ congrArg (fun u ↦ A * Real.exp (c * t) * Real.sin u) (by dsimp [k]; ring)]
    have hz : deriv (fun z ↦ A * Real.exp (c * t) * Real.sin (k * z)) y =
        A * Real.exp (c * t) * (Real.cos (k * y) * k) :=
      ((((hasDerivAt_id y).const_mul k).congr_deriv (by ring : k * 1 = k)).sin.const_mul
        (A * Real.exp (c * t))).deriv
    rw [hz]; ring
  have hfun : (fun x' ↦ deriv (fun z ↦ A * Real.exp (c * t) *
        Real.sin (2 * Real.pi * z / Lx)) x') =
      fun x' ↦ A * Real.exp (c * t) * k * Real.cos (k * x') := funext hdx1
  have hdx2 : deriv (fun x' ↦ A * Real.exp (c * t) * k * Real.cos (k * x')) x =
      A * Real.exp (c * t) * k * (-Real.sin (k * x) * k) :=
    (((((hasDerivAt_id x).const_mul k).congr_deriv (by ring : k * 1 = k)).cos).const_mul
      (A * Real.exp (c * t) * k)).deriv
  rw [hdt', hfun, hdx2, show k * x = 2 * Real.pi * x / Lx by dsimp [k]; ring]
  dsimp [c, k]; field_simp [hLx]; ring

/-- Exact plane shear wave PDE `∂_t u_y = ν ∂_{xx} u_y` (`_main.tex:1274-1283`). -/
theorem shearWaveMode_pde {Lx : ℝ} (hLx : Lx ≠ 0) (A ν t x : ℝ) :
    deriv (fun t' ↦ shearWaveMode A ν Lx t' x) t =
      ν * deriv (fun x' ↦ deriv (fun y ↦ shearWaveMode A ν Lx t y) x') x := by
  simp_rw [shearWaveMode_def]; exact dampedSineMode_pde hLx A ν t x

theorem shearWaveMode_decay_bound (A ν Lx t x : ℝ) :
    |shearWaveMode A ν Lx t x| ≤ |A| * Real.exp (-(4 * Real.pi ^ 2 * ν / Lx ^ 2) * t) := by
  rw [shearWaveMode_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem shearWaveMode_peak (A ν : ℝ) {Lx : ℝ} (hLx : Lx ≠ 0) (t : ℝ) :
    shearWaveMode A ν Lx t (Lx / 4) = A * Real.exp (-(4 * Real.pi ^ 2 * ν / Lx ^ 2) * t) := by
  rw [shearWaveMode_def, show 2 * Real.pi * (Lx / 4) / Lx = Real.pi / 2 by field_simp [hLx]; ring,
    Real.sin_pi_div_two, mul_one]

/-- Thermal entropic mode `T'(x, t) = B exp(-4 π² α t / Lx²) sin(2 π x / Lx)`
(`_main.tex:1312-1318`). -/
def thermalPerturbMode (B α Lx t x : ℝ) : ℝ :=
  B * Real.exp (-(4 * Real.pi ^ 2 * α / Lx ^ 2) * t) * Real.sin (2 * Real.pi * x / Lx)
theorem thermalPerturbMode_def (B α Lx t x : ℝ) : thermalPerturbMode B α Lx t x =
    B * Real.exp (-(4 * Real.pi ^ 2 * α / Lx ^ 2) * t) * Real.sin (2 * Real.pi * x / Lx) :=
  thermalPerturbMode.eq_1 B α Lx t x
theorem thermalPerturbMode_zero_time (B α Lx x : ℝ) :
    thermalPerturbMode B α Lx 0 x = B * Real.sin (2 * Real.pi * x / Lx) := by
  rw [thermalPerturbMode_def, mul_zero, Real.exp_zero, mul_one]

/-- Exact thermal entropic mode PDE `∂_t T' = α ∂_{xx} T'` (`_main.tex:1312-1318`). -/
theorem thermalPerturbMode_pde {Lx : ℝ} (hLx : Lx ≠ 0) (B α t x : ℝ) :
    deriv (fun t' ↦ thermalPerturbMode B α Lx t' x) t =
      α * deriv (fun x' ↦ deriv (fun y ↦ thermalPerturbMode B α Lx t y) x') x := by
  simp_rw [thermalPerturbMode_def]; exact dampedSineMode_pde hLx B α t x

/-- The thermal IC (`_main.tex:1312`) `T = ρ₀ T₀ / ρ` is strictly isobaric and approximates
`-A sin(2 π x / Lx)` to `O(A²)` at `(ρ₀, T₀) = (1, 1)`. -/
theorem thermalIC_isobaric_and_linear_approx (ρ₀ T₀ R A Lx x : ℝ)
    (hρ : ρ₀ + A * Real.sin (2 * Real.pi * x / Lx) ≠ 0) :
    let ρx := ρ₀ + A * Real.sin (2 * Real.pi * x / Lx); let Tx := ρ₀ * T₀ / ρx
    pressure ρx R Tx = pressure ρ₀ R T₀ ∧ (ρ₀ = 1 → T₀ = 1 → |A| < 1 →
      |(Tx - 1) - (-A * Real.sin (2 * Real.pi * x / Lx))| ≤ A ^ 2 / (1 - |A|)) := by
  intro ρx Tx; refine ⟨?_, fun h1 h2 hA ↦ ?_⟩
  · have hρx : ρx ≠ 0 := hρ; simp only [pressure_def, Tx]; field_simp [hρx]
  · subst h1 h2; have hpos : 0 < 1 - |A| := by linarith
    have hsin : |A * Real.sin (2 * Real.pi * x / Lx)| ≤ |A| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_sin_le_one _)
    have hlow : 1 - |A| ≤ |ρx| := by
      have h1 : 1 - |A * Real.sin (2 * Real.pi * x / Lx)| ≤
          |1 + A * Real.sin (2 * Real.pi * x / Lx)| := by
        simpa [sub_eq_add_neg] using
          abs_sub_abs_le_abs_sub (1 : ℝ) (-(A * Real.sin (2 * Real.pi * x / Lx)))
      dsimp [ρx]; linarith
    have hid : Tx - 1 - (-A * Real.sin (2 * Real.pi * x / Lx)) =
        (A * Real.sin (2 * Real.pi * x / Lx)) ^ 2 / ρx := by
      dsimp [Tx, ρx]; field_simp [hρ]; ring
    rw [hid, abs_div, abs_sq]
    have hnum : (A * Real.sin (2 * Real.pi * x / Lx)) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg A) (Real.sin_sq_le_one _)
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (sq_nonneg A) hpos hlow)

/-- `d`-dimensional longitudinal effective viscosity `(2 - 2 / d) * ν + ζ` (`_main.tex:653`). -/
def effViscD (d : ℕ) (ν ζ : ℝ) : ℝ := (2 - 2 / (d : ℝ)) * ν + ζ
theorem effViscD_def (d : ℕ) (ν ζ : ℝ) : effViscD d ν ζ = (2 - 2 / (d : ℝ)) * ν + ζ :=
  effViscD.eq_1 d ν ζ

/-- Chapman--Enskog kinematic bulk viscosity `ζ = (2 / d - R / Cᵥ) * ν` (`_main.tex:680, 694`). -/
def bulkViscCE (d : ℕ) (R Cᵥ ν : ℝ) : ℝ := (2 / (d : ℝ) - R / Cᵥ) * ν
theorem bulkViscCE_def (d : ℕ) (R Cᵥ ν : ℝ) : bulkViscCE d R Cᵥ ν = (2 / (d : ℝ) - R / Cᵥ) * ν :=
  bulkViscCE.eq_1 d R Cᵥ ν

theorem effViscD_bulkViscCE (d : ℕ) (R Cᵥ ν : ℝ) :
    effViscD d ν (bulkViscCE d R Cᵥ ν) = (2 - R / Cᵥ) * ν := by
  rw [effViscD_def, bulkViscCE_def]; ring

/-- Case-1 discrepancy in Sec. 3.4.2 (`_main.tex:1301`): `(4/3) ν + ζ` equals the `d`-dimensional
effective longitudinal viscosity `(2 - 2/d) ν + ζ` iff `d = 3` (for `ν ≠ 0`). -/
theorem effVisc3D_eq_effViscD_iff {d : ℕ} {ν : ℝ} (hν : ν ≠ 0) (ζ : ℝ) :
    (4 / 3 : ℝ) * ν + ζ = effViscD d ν ζ ↔ d = 3 := by
  rw [effViscD_def]; constructor
  · intro h
    have h2 : (4 / 3 : ℝ) = 2 - 2 / (d : ℝ) := mul_right_cancel₀ hν (by linarith)
    by_cases hd0 : d = 0
    · subst hd0; norm_num at h2
    · have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      exact Nat.cast_injective (show (d : ℝ) = ((3 : ℕ) : ℝ) by
        push_cast; field_simp [hdR] at h2; linarith)
  · rintro rfl; norm_num

theorem effVisc3D_ne_effVisc2D {ν : ℝ} (hν : ν ≠ 0) (R Cᵥ : ℝ) :
    (4 / 3 : ℝ) * ν + bulkViscCE 2 R Cᵥ ν ≠ effViscD 2 ν (bulkViscCE 2 R Cᵥ ν) := fun h ↦ by
  have hd : (2 : ℕ) = 3 := (effVisc3D_eq_effViscD_iff hν (bulkViscCE 2 R Cᵥ ν)).mp h; omega

/-- Post-shock density (`_main.tex:1415`). -/
def rhDensity (ρl γ Mas : ℝ) : ℝ := ρl * ((γ + 1) * Mas ^ 2) / ((γ - 1) * Mas ^ 2 + 2)
theorem rhDensity_def (ρl γ Mas : ℝ) :
    rhDensity ρl γ Mas = ρl * ((γ + 1) * Mas ^ 2) / ((γ - 1) * Mas ^ 2 + 2) :=
  rhDensity.eq_1 ρl γ Mas

/-- Post-shock pressure (`_main.tex:1416`). -/
def rhPressure (pl γ Mas : ℝ) : ℝ := pl * (2 * γ * Mas ^ 2 - (γ - 1)) / (γ + 1)
theorem rhPressure_def (pl γ Mas : ℝ) :
    rhPressure pl γ Mas = pl * (2 * γ * Mas ^ 2 - (γ - 1)) / (γ + 1) := rhPressure.eq_1 pl γ Mas

/-- Post-shock velocity (`_main.tex:1417`). -/
def rhVelocity (uxl γ Mas : ℝ) : ℝ := uxl * ((γ - 1) * Mas ^ 2 + 2) / ((γ + 1) * Mas ^ 2)
theorem rhVelocity_def (uxl γ Mas : ℝ) :
    rhVelocity uxl γ Mas = uxl * ((γ - 1) * Mas ^ 2 + 2) / ((γ + 1) * Mas ^ 2) :=
  rhVelocity.eq_1 uxl γ Mas

/-- Stationary Rankine--Hugoniot mass flux conservation `ρ_r u_{x,r} = ρ_l u_{x,l}`. -/
theorem rh_mass_flux_conserved (ρl uxl γ Mas : ℝ) (hγ1 : γ + 1 ≠ 0) (hMa : Mas ≠ 0)
    (hden : (γ - 1) * Mas ^ 2 + 2 ≠ 0) :
    rhDensity ρl γ Mas * rhVelocity uxl γ Mas = ρl * uxl := by
  rw [rhDensity_def, rhVelocity_def]; set A := (γ + 1) * Mas ^ 2; set B := (γ - 1) * Mas ^ 2 + 2
  have hA : A ≠ 0 := mul_ne_zero hγ1 (pow_ne_zero 2 hMa)
  change (ρl * A / B) * (uxl * B / A) = ρl * uxl; field_simp [hA, hden]

/-- Stationary Rankine--Hugoniot momentum flux conservation. -/
theorem rh_momentum_flux_conserved (ρl pl uxl γ Mas : ℝ) (hρ : ρl ≠ 0) (hγ1 : γ + 1 ≠ 0)
    (hMa : Mas ≠ 0) (hden : (γ - 1) * Mas ^ 2 + 2 ≠ 0)
    (hux : uxl ^ 2 = Mas ^ 2 * (γ * pl / ρl)) :
    rhDensity ρl γ Mas * rhVelocity uxl γ Mas ^ 2 + rhPressure pl γ Mas = ρl * uxl ^ 2 + pl := by
  rw [rhDensity_def, rhVelocity_def, rhPressure_def]
  have hρu : ρl * uxl ^ 2 = γ * Mas ^ 2 * pl := by rw [hux]; field_simp [hρ]
  set A := (γ + 1) * Mas ^ 2; set B := (γ - 1) * Mas ^ 2 + 2
  have hA : A ≠ 0 := mul_ne_zero hγ1 (pow_ne_zero 2 hMa)
  have h1 : (ρl * A / B) * (uxl * B / A) ^ 2 = (ρl * uxl ^ 2) * B / A := by field_simp [hA, hden]
  change (ρl * A / B) * (uxl * B / A) ^ 2 + pl * (2 * γ * Mas ^ 2 - (γ - 1)) / (γ + 1) =
    ρl * uxl ^ 2 + pl
  rw [h1, hρu]; dsimp [A, B]; field_simp [hγ1, hMa]; ring

/-- Stationary Rankine--Hugoniot total energy flux conservation. -/
theorem rh_energy_flux_conserved (ρl pl uxl γ Mas : ℝ) (hρ : ρl ≠ 0) (hγsub : γ - 1 ≠ 0)
    (hγ1 : γ + 1 ≠ 0) (hMa : Mas ≠ 0) (hden : (γ - 1) * Mas ^ 2 + 2 ≠ 0)
    (hux : uxl ^ 2 = Mas ^ 2 * (γ * pl / ρl)) :
    (γ / (γ - 1) * rhPressure pl γ Mas +
        (1 / 2 : ℝ) * rhDensity ρl γ Mas * rhVelocity uxl γ Mas ^ 2) *
      rhVelocity uxl γ Mas =
    (γ / (γ - 1) * pl + (1 / 2 : ℝ) * ρl * uxl ^ 2) * uxl := by
  rw [rhDensity_def, rhPressure_def, rhVelocity_def]
  have hρu : ρl * uxl ^ 2 = γ * Mas ^ 2 * pl := by rw [hux]; field_simp [hρ]
  set A := (γ + 1) * Mas ^ 2; set B := (γ - 1) * Mas ^ 2 + 2
  have hA : A ≠ 0 := mul_ne_zero hγ1 (pow_ne_zero 2 hMa)
  have hke : (1 / 2 : ℝ) * (ρl * A / B) * (uxl * B / A) ^ 2 =
      (1 / 2 : ℝ) * (ρl * uxl ^ 2) * B / A := by
    field_simp [hA, hden]
  change (γ / (γ - 1) * (pl * (2 * γ * Mas ^ 2 - (γ - 1)) / (γ + 1)) +
      (1 / 2 : ℝ) * (ρl * A / B) * (uxl * B / A) ^ 2) * (uxl * B / A) =
    (γ / (γ - 1) * pl + (1 / 2 : ℝ) * ρl * uxl ^ 2) * uxl
  rw [hke, mul_assoc (1 / 2 : ℝ) ρl (uxl ^ 2), hρu]; dsimp [A, B]; field_simp [hγsub, hγ1, hMa]
  ring

/-- Bridge from polytropic ideal-gas total energy `p/(γ - 1) + ρ u_x²/2` to `Model.totalEnergy`. -/
theorem rh_polytropic_totalEnergy_eq (ρ R Cᵥ T ux : ℝ) (hCv : Cᵥ ≠ 0) (hR : R ≠ 0) :
    let γ := adiabaticExp R Cᵥ; let p := pressure ρ R T
    let u : EuclideanSpace ℝ (Fin 2) := !₂[ux, 0]
    p / (γ - 1) + (1 / 2 : ℝ) * ρ * ux ^ 2 = totalEnergy ρ Cᵥ T u := by
  intro γ p u
  have hγ : γ - 1 = R / Cᵥ := by dsimp [γ]; rw [adiabaticExp_def]; field_simp [hCv]; ring
  have hu : ‖u‖ ^ 2 = ux ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]
  rw [totalEnergy_def, hu, hγ]; dsimp [p]; rw [pressure_def]; field_simp [hR, hCv]

/-- Connection to `CompressibleEuler.IsRankineHugoniotJump`. -/
theorem rh_isRankineHugoniotJump {ρl pl uxl γ Mas : ℝ} (hρ : 0 < ρl) (hp : 0 < pl)
    (hγ : 1 < γ) (hMa : 1 ≤ Mas) (hux : uxl ^ 2 = Mas ^ 2 * (γ * pl / ρl)) (hux0 : uxl ≠ 0) :
    CompressibleEuler.IsRankineHugoniotJump γ 0 (1 / Mas) ρl
      (rhVelocity uxl γ Mas / uxl - 1)
      (Real.sqrt (γ * rhPressure pl γ Mas / rhDensity ρl γ Mas) / uxl)
      (rhDensity ρl γ Mas) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ + 1 ≠ 0 := by linarith
  have hMa0 : Mas ≠ 0 := by linarith
  have hMa2 : 1 ≤ Mas ^ 2 := by nlinarith
  have hden : 0 < (γ - 1) * Mas ^ 2 + 2 := by nlinarith
  have hp_num : 0 < 2 * γ * Mas ^ 2 - (γ - 1) := by nlinarith
  have hγ1_pos : 0 < γ + 1 := by linarith
  have hpr : 0 < rhPressure pl γ Mas := by rw [rhPressure_def]; positivity
  have hρr : 0 < rhDensity ρl γ Mas := by rw [rhDensity_def]; positivity
  set A := (γ + 1) * Mas ^ 2; set B := (γ - 1) * Mas ^ 2 + 2
  have hA : A ≠ 0 := mul_ne_zero hγ1 (pow_ne_zero 2 hMa0)
  rw [CompressibleEuler.isRankineHugoniotJump_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [rhVelocity_def]; change 1 + (uxl * B / A / uxl - 1) = _
    have h1 : 1 + (uxl * B / A / uxl - 1) = B / A := by field_simp [hA, hux0]; ring
    rw [h1]; dsimp [A, B]; field_simp [hγ1, hMa0]; ring
  · rw [div_pow, Real.sq_sqrt (by positivity), rhPressure_def, rhDensity_def, rhVelocity_def]
    have hux_inv : pl / (ρl * uxl ^ 2) = 1 / (γ * Mas ^ 2) := by
      rw [hux]; field_simp [hρ.ne', hMa0, hγ0]
    change (γ * (pl * (2 * γ * Mas ^ 2 - (γ - 1)) / (γ + 1)) / (ρl * A / B)) / uxl ^ 2 =
      (1 / Mas) ^ 2 + (γ - 1) / 2 * ((1 + 0) ^ 2 - (1 + (uxl * B / A / uxl - 1)) ^ 2)
    have hL : (γ * (pl * (2 * γ * Mas ^ 2 - (γ - 1)) / (γ + 1)) / (ρl * A / B)) / uxl ^ 2 =
        (pl / (ρl * uxl ^ 2)) * (γ * (2 * γ * Mas ^ 2 - (γ - 1)) * B / ((γ + 1) * A)) := by
      field_simp [hγ1, hρ.ne', hux0, hA, hden.ne']
    have hR : 1 + (uxl * B / A / uxl - 1) = B / A := by field_simp [hA, hux0]; ring
    rw [hL, hR, hux_inv]; dsimp [A, B]; field_simp [hγ1, hMa0, hγ0]; ring
  · rw [rhDensity_def, rhVelocity_def]; change (ρl * A / B) * (1 + (uxl * B / A / uxl - 1)) = _
    field_simp [hA, hden.ne', hux0]; ring

/-- Supersonic stationary shocks (`Ma_s > 1`, `γ > 1`, `u_{x,l} > 0`) are Lax 1-shocks. -/
theorem rh_isLaxOneShock {ρl pl uxl γ Mas : ℝ} (hρ : 0 < ρl) (hp : 0 < pl) (hγ : 1 < γ)
    (hMa : 1 < Mas) (hux : uxl ^ 2 = Mas ^ 2 * (γ * pl / ρl)) (hux_pos : 0 < uxl) :
    CompressibleEuler.IsLaxOneShock 0 (1 / Mas) (rhVelocity uxl γ Mas / uxl - 1)
      (Real.sqrt (γ * rhPressure pl γ Mas / rhDensity ρl γ Mas) / uxl) := by
  have hrh := rh_isRankineHugoniotJump hρ hp hγ hMa.le hux hux_pos.ne'
  rw [CompressibleEuler.isRankineHugoniotJump_iff_rhPost] at hrh
  rcases hrh with ⟨hvPlus, hcPlusSq, _⟩
  rw [CompressibleEuler.isLaxOneShock_iff]
  refine ⟨by rw [add_zero, div_lt_one (by linarith)]; exact hMa, ?_⟩
  have hγ1 : γ + 1 ≠ 0 := by linarith
  have hMa2 : 1 < Mas ^ 2 := by nlinarith
  have hgap := CompressibleEuler.rhPostCSq_sub_sq_one_add_rhPostV (vMinus := 0)
    (cMinus := 1 / Mas) hγ1 (by norm_num)
  simp only [add_zero, div_one] at hgap
  have hV_pos : 0 < 1 + CompressibleEuler.rhPostV γ 0 (1 / Mas) :=
    CompressibleEuler.one_add_rhPostV_pos hγ (by norm_num)
  have hc_lt : (1 / Mas) ^ 2 < 1 := by
    have h0 : 1 / Mas < 1 := (div_lt_one (by linarith)).mpr hMa
    nlinarith [show (0 : ℝ) < 1 / Mas by positivity]
  have hdiff_pos : 0 < 1 - (1 / Mas) ^ 2 := by linarith
  have hsq_lt : (1 + (rhVelocity uxl γ Mas / uxl - 1)) ^ 2 <
      (Real.sqrt (γ * rhPressure pl γ Mas / rhDensity ρl γ Mas) / uxl) ^ 2 := by
    rw [hcPlusSq, hvPlus]; linarith [mul_pos hdiff_pos hV_pos]
  have hden : 0 < (γ - 1) * Mas ^ 2 + 2 := by nlinarith
  have hp_num : 0 < 2 * γ * Mas ^ 2 - (γ - 1) := by nlinarith
  have hγ1_pos : 0 < γ + 1 := by linarith
  have hp_pos : 0 < rhPressure pl γ Mas := by rw [rhPressure_def]; positivity
  have hρ_pos : 0 < rhDensity ρl γ Mas := by rw [rhDensity_def]; positivity
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- Reduced squared radius `((x - x_v)² + (y - y_v)²) / r_v²` of the isentropic vortex. -/
def vortexRadiusSq (xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((z 0 - xv) ^ 2 + (z 1 - yv) ^ 2) / rv ^ 2
theorem vortexRadiusSq_def (xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    vortexRadiusSq xv yv rv z = ((z 0 - xv) ^ 2 + (z 1 - yv) ^ 2) / rv ^ 2 :=
  vortexRadiusSq.eq_1 xv yv rv z

/-- Thermodynamic vortex factor `1 - ((γ - 1)/2) Ma_v² exp(1 - r²)` (`_main.tex:1425-1426`). -/
def vortexBase (γ Mav xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ((γ - 1) / 2) * Mav ^ 2 * Real.exp (1 - vortexRadiusSq xv yv rv z)
theorem vortexBase_def (γ Mav xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    vortexBase γ Mav xv yv rv z =
      1 - ((γ - 1) / 2) * Mav ^ 2 * Real.exp (1 - vortexRadiusSq xv yv rv z) :=
  vortexBase.eq_1 γ Mav xv yv rv z

/-- Isentropic vortex velocity field (`_main.tex:1423-1424`). -/
def vortexVelocity (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv rv : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let e := Real.exp ((1 - vortexRadiusSq xv yv rv z) / 2)
  (uInf 0 + csl * Mav * ((z 1 - yv) / rv) * e) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  (uInf 1 - csl * Mav * ((z 0 - xv) / rv) * e) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem vortexVelocity_def (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv rv : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    vortexVelocity uInf csl Mav xv yv rv z =
      (uInf 0 + csl * Mav * ((z 1 - yv) / rv) *
          Real.exp ((1 - vortexRadiusSq xv yv rv z) / 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (uInf 1 - csl * Mav * ((z 0 - xv) / rv) *
          Real.exp ((1 - vortexRadiusSq xv yv rv z) / 2)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
  vortexVelocity.eq_1 uInf csl Mav xv yv rv z

@[simp, grind =]
theorem vortexVelocity_zero (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv rv : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : vortexVelocity uInf csl Mav xv yv rv z 0 =
      uInf 0 + csl * Mav * ((z 1 - yv) / rv) * Real.exp ((1 - vortexRadiusSq xv yv rv z) / 2) := by
  rw [vortexVelocity_def]; simp [PiLp.add_apply, PiLp.smul_apply]
@[simp, grind =]
theorem vortexVelocity_one (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv rv : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : vortexVelocity uInf csl Mav xv yv rv z 1 =
      uInf 1 - csl * Mav * ((z 0 - xv) / rv) * Real.exp ((1 - vortexRadiusSq xv yv rv z) / 2) := by
  rw [vortexVelocity_def]; simp [PiLp.add_apply, PiLp.smul_apply]

/-- Isentropic vortex density field (`_main.tex:1425`). -/
def vortexDensity (ρInf γ Mav xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρInf * (vortexBase γ Mav xv yv rv z) ^ (1 / (γ - 1))
theorem vortexDensity_def (ρInf γ Mav xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    vortexDensity ρInf γ Mav xv yv rv z =
      ρInf * (vortexBase γ Mav xv yv rv z) ^ (1 / (γ - 1)) :=
  vortexDensity.eq_1 ρInf γ Mav xv yv rv z

/-- Isentropic vortex pressure field (`_main.tex:1426`). -/
def vortexPressure (pInf γ Mav xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pInf * (vortexBase γ Mav xv yv rv z) ^ (γ / (γ - 1))
theorem vortexPressure_def (pInf γ Mav xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    vortexPressure pInf γ Mav xv yv rv z =
      pInf * (vortexBase γ Mav xv yv rv z) ^ (γ / (γ - 1)) :=
  vortexPressure.eq_1 pInf γ Mav xv yv rv z

theorem vortexBase_pos {γ Mav : ℝ} (hγ : 1 ≤ γ)
    (hsub : ((γ - 1) / 2) * Mav ^ 2 * Real.exp 1 < 1) (xv yv rv : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : 0 < vortexBase γ Mav xv yv rv z := by
  rw [vortexBase_def]
  have hr2 : 0 ≤ vortexRadiusSq xv yv rv z := by rw [vortexRadiusSq_def]; positivity
  have hexp : Real.exp (1 - vortexRadiusSq xv yv rv z) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by linarith)
  have hcoef : 0 ≤ ((γ - 1) / 2) * Mav ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hγ) (by norm_num)) (sq_nonneg Mav)
  nlinarith

/-- Isentropic vortex relation `p_v / ρ_v^γ = p_∞ / ρ_∞^γ` (`_main.tex:1425-1426`). -/
theorem vortex_isentropic_law {ρInf pInf γ Mav : ℝ} (hρ : 0 < ρInf) (hγ : γ ≠ 1)
    (xv yv rv : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (hbase : 0 < vortexBase γ Mav xv yv rv z) :
    vortexPressure pInf γ Mav xv yv rv z / (vortexDensity ρInf γ Mav xv yv rv z) ^ γ =
      pInf / ρInf ^ γ := by
  rw [vortexPressure_def, vortexDensity_def]; set b := vortexBase γ Mav xv yv rv z
  have hbpow0 : 0 ≤ b ^ (1 / (γ - 1)) := (Real.rpow_pos_of_pos hbase _).le
  have hden : (ρInf * b ^ (1 / (γ - 1))) ^ γ = ρInf ^ γ * b ^ (γ / (γ - 1)) := by
    rw [Real.mul_rpow hρ.le hbpow0, ← Real.rpow_mul hbase.le,
      show (1 / (γ - 1)) * γ = γ / (γ - 1) by field_simp [sub_ne_zero.mpr hγ]]
  have hbpow_pos : 0 < b ^ (γ / (γ - 1)) := Real.rpow_pos_of_pos hbase _
  have hρpow_pos : 0 < ρInf ^ γ := Real.rpow_pos_of_pos hρ _
  rw [hden]; field_simp [hbpow_pos.ne', hρpow_pos.ne']

private def euclidCoord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma euclidCoord_single_eq (i j : Fin 2) :
    euclidCoord i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  change EuclideanSpace.single j (1 : ℝ) i = if i = j then 1 else 0
  rw [PiLp.single_apply 2 ℝ j 1 i]

private lemma vortexVelocity_hasFDerivAt (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv : ℝ)
    {rv : ℝ} (hrv : rv ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    let e := Real.exp ((1 - vortexRadiusSq xv yv rv z) / 2)
    let dx := (z 0 - xv) / rv; let dy := (z 1 - yv) / rv
    let de : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (-(e / rv)) • (dx • euclidCoord 0 + dy • euclidCoord 1)
    let du0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (csl * Mav) • ((e / rv) • euclidCoord 1 + dy • de)
    let du1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (-(csl * Mav)) • ((e / rv) • euclidCoord 0 + dx • de)
    HasFDerivAt (vortexVelocity uInf csl Mav xv yv rv)
      (du0.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
       du1.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) z := by
  intro e dx dy de du0 du1
  have hc0 : HasFDerivAt (fun w ↦ (w 0 - xv) / rv) ((1 / rv) • euclidCoord 0) z :=
    (((euclidCoord 0).hasFDerivAt.sub_const xv).const_mul (1 / rv)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by change _ = (1 / rv) * (w 0 - xv); ring)
  have hc1 : HasFDerivAt (fun w ↦ (w 1 - yv) / rv) ((1 / rv) • euclidCoord 1) z :=
    (((euclidCoord 1).hasFDerivAt.sub_const yv).const_mul (1 / rv)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by change _ = (1 / rv) * (w 1 - yv); ring)
  have hsq0 : HasFDerivAt (fun w ↦ ((w 0 - xv) / rv) ^ 2) ((2 * dx / rv) • euclidCoord 0) z :=
    (hc0.pow 2).congr_fderiv (by ext w; simp [dx]; ring)
  have hsq1 : HasFDerivAt (fun w ↦ ((w 1 - yv) / rv) ^ 2) ((2 * dy / rv) • euclidCoord 1) z :=
    (hc1.pow 2).congr_fderiv (by ext w; simp [dy]; ring)
  have hr2 : HasFDerivAt (fun w ↦ (1 - vortexRadiusSq xv yv rv w) / 2)
      ((-1 / rv) • (dx • euclidCoord 0 + dy • euclidCoord 1)) z := by
    have hcomb := ((hasFDerivAt_const (1 : ℝ) z).sub (hsq0.add hsq1)).const_mul (1 / 2 : ℝ)
    refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · change (1 - vortexRadiusSq xv yv rv w) / 2 =
        (1 / 2) * (1 - (((w 0 - xv) / rv) ^ 2 + ((w 1 - yv) / rv) ^ 2))
      rw [vortexRadiusSq_def]; field_simp [hrv]
    · ext w; simp; ring
  have he : HasFDerivAt (fun w ↦ Real.exp ((1 - vortexRadiusSq xv yv rv w) / 2)) de z :=
    hr2.exp.congr_fderiv (by ext w; simp [de, e]; ring)
  have hu0 : HasFDerivAt
      (fun w ↦ uInf 0 + csl * Mav * ((w 1 - yv) / rv) *
        Real.exp ((1 - vortexRadiusSq xv yv rv w) / 2)) du0 z := by
    refine (((hc1.mul he).const_mul (csl * Mav)).const_add (uInf 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv ?_
    · change _ = uInf 0 + (csl * Mav) * (((w 1 - yv) / rv) * Real.exp _); ring
    · ext w; dsimp [du0, e, dy]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hu1 : HasFDerivAt
      (fun w ↦ uInf 1 - csl * Mav * ((w 0 - xv) / rv) *
        Real.exp ((1 - vortexRadiusSq xv yv rv w) / 2)) du1 z := by
    refine ((hasFDerivAt_const (uInf 1) z).sub
      ((hc0.mul he).const_mul (csl * Mav))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv ?_
    · change _ = uInf 1 - (csl * Mav) * (((w 0 - xv) / rv) * Real.exp _); ring
    · ext w; dsimp [du1, e, dx]
      simp only [sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul]; ring
  exact ((hu0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hu1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by rw [Pi.add_apply, vortexVelocity_def])

theorem vortexVelocity_differentiableAt (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv : ℝ)
    {rv : ℝ} (hrv : rv ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (vortexVelocity uInf csl Mav xv yv rv) z :=
  (vortexVelocity_hasFDerivAt uInf csl Mav xv yv hrv z).differentiableAt

/-- Divergence-free identity `div u = ∂_x u_x + ∂_y u_y = 0` via `fderiv ℝ`
(`_main.tex:1423-1424`). -/
theorem vortexVelocity_div_eq_zero (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv : ℝ)
    {rv : ℝ} (hrv : rv ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (vortexVelocity uInf csl Mav xv yv rv) z
      (EuclideanSpace.single i 1) i = 0 := by
  rw [(vortexVelocity_hasFDerivAt uInf csl Mav xv yv hrv z).fderiv, Fin.sum_univ_two]
  simp [ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply,
    euclidCoord_single_eq]
  ring

/-- Partial-derivative form `∂_x u_x + ∂_y u_y = 0` of the isentropic vortex via `deriv`. -/
theorem vortexVelocity_partial_div_eq_zero (uInf : EuclideanSpace ℝ (Fin 2)) (csl Mav xv yv : ℝ)
    {rv : ℝ} (hrv : rv ≠ 0) (x y : ℝ) :
    deriv (fun x' ↦ vortexVelocity uInf csl Mav xv yv rv !₂[x', y] 0) x +
    deriv (fun y' ↦ vortexVelocity uInf csl Mav xv yv rv !₂[x, y'] 1) y = 0 := by
  have hγx : HasDerivAt (fun x' ↦ (!₂[x', y] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    refine (((hasDerivAt_const x (!₂[0, y] : EuclideanSpace ℝ (Fin 2))).add
      ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr_deriv
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_)
    ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]
  have hγy : HasDerivAt (fun y' ↦ (!₂[x, y'] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y := by
    refine (((hasDerivAt_const y (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))).add
      ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_deriv
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ ?_)
    ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]
  have hfd := vortexVelocity_hasFDerivAt uInf csl Mav xv yv hrv !₂[x, y]
  have hdx : HasDerivAt (fun x' ↦ vortexVelocity uInf csl Mav xv yv rv !₂[x', y] 0)
      (fderiv ℝ (vortexVelocity uInf csl Mav xv yv rv) !₂[x, y]
        (EuclideanSpace.single 0 1) 0) x := by
    rw [hfd.fderiv]
    refine ((euclidCoord 0).hasFDerivAt.comp_hasDerivAt x
      (hfd.comp_hasDerivAt_of_eq x hγx rfl)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ by simp [Function.comp, euclidCoord])
  have hdy : HasDerivAt (fun y' ↦ vortexVelocity uInf csl Mav xv yv rv !₂[x, y'] 1)
      (fderiv ℝ (vortexVelocity uInf csl Mav xv yv rv) !₂[x, y]
        (EuclideanSpace.single 1 1) 1) y := by
    rw [hfd.fderiv]
    refine ((euclidCoord 1).hasFDerivAt.comp_hasDerivAt y
      (hfd.comp_hasDerivAt_of_eq y hγy rfl)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ by simp [Function.comp, euclidCoord])
  rw [hdx.deriv, hdy.deriv]
  simpa [Fin.sum_univ_two] using vortexVelocity_div_eq_zero uInf csl Mav xv yv hrv !₂[x, y]

end Papers.arxiv_2510_04197
