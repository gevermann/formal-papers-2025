module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2512_11210.Operators

/-!
# Nonlocal Hamiltonians, Mild Formulation, and Standing Assumptions

This module formalizes the nonlocal nonseparable Hamiltonians $H_1, H_2$, the terminal
distribution functional $\Omega(v, m)$, the Duhamel fixed-point mapping
$\mathcal{T} = (\mathcal{T}_1, \mathcal{T}_2)$, the mild solution predicate `IsMildSolution`,
Assumption 1 (`HamiltonianAssumptionAt` and `HamiltonianScaleAssumption`), the Hamiltonian
growth bounds, Lemma 1 (`norm_nonlocalHamiltonian1_sub_le`,
`norm_nonlocalHamiltonian2_sub_le`), and Assumption 2 (`PayoffAssumption`) from Sections 1--4 of
`arXiv:2512.11210v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_11210.nonlocalHamiltonian1`,
  `Papers.arxiv_2512_11210.nonlocalHamiltonian2`: nonlocal Hamiltonians
  $H_i(v, m) = g_i(v) \int_{\mathbb{T}^d} f_i(v) m\,dx$.
* `Papers.arxiv_2512_11210.terminalDist`: terminal distribution $\Omega(v, m) \in PM^{\alpha T}$.
* `Papers.arxiv_2512_11210.mfgMap1`, `Papers.arxiv_2512_11210.mfgMap2`,
  `Papers.arxiv_2512_11210.mfgMap`: Duhamel fixed-point operator $\mathcal{T}$.
* `Papers.arxiv_2512_11210.IsMildSolution`: mild solution of the coupled MFG Duhamel system.
* `Papers.arxiv_2512_11210.IsPowerLipschitz`,
  `Papers.arxiv_2512_11210.HamiltonianAssumptionAt`,
  `Papers.arxiv_2512_11210.HamiltonianScaleAssumption`: Assumption 1 on $(f_1, f_2, g_1, g_2)$.
* `Papers.arxiv_2512_11210.norm_nonlocalHamiltonian1_le`,
  `Papers.arxiv_2512_11210.norm_nonlocalHamiltonian2_le`: growth bounds on $H_1$ and $H_2$.
* `Papers.arxiv_2512_11210.norm_nonlocalHamiltonian1_sub_le`,
  `Papers.arxiv_2512_11210.norm_nonlocalHamiltonian2_sub_le`: Lemma 1 local Lipschitz bounds.
* `Papers.arxiv_2512_11210.PayoffAssumption`: Assumption 2 on the smoothing terminal payoff $G$.

## Source correspondence

* Equations `formOfHamiltonians`, `duhamelM`, `omegaDefinition`, `duhamelV`, `H1Bound`, `H2Bound`,
  Assumptions `HamiltonianAssumption` and `payoffAssumption`, Lemma `hamiltonianLipschitz`, and
  Section `existenceSection` fixed-point formulation of `arXiv:2512.11210v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 1. Nonlocal Nonseparable Hamiltonians (`formOfHamiltonians`) -/

/-- Scalar nonlocal Hamiltonian $H_1(v, m) = g_1(v) \int_{\mathbb{T}^d} f_1(v) m\,dx$ in
$\mathcal{B}_{\alpha T}$ (`\eqref{formOfHamiltonians}`, `arXiv:2512.11210v1`). -/
def nonlocalHamiltonian1 {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₁ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    SpaceTimeWiener d T (α * T) :=
  SpaceTimeWiener.timeSMul (spaceTimePairing hT hα (f₁ v) m) (g₁ v)

theorem nonlocalHamiltonian1_def {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₁ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    nonlocalHamiltonian1 hT hα f₁ g₁ v m =
      SpaceTimeWiener.timeSMul (spaceTimePairing hT hα (f₁ v) m) (g₁ v) := by rfl

@[simp]
theorem nonlocalHamiltonian1_apply {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₁ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (p : Torus d × Set.Icc (0 : ℝ) T) :
    nonlocalHamiltonian1 hT hα f₁ g₁ v m p =
      spaceTimePairing hT hα (f₁ v) m p.2 * g₁ v p := by
  simp [nonlocalHamiltonian1]

@[simp]
theorem nonlocalHamiltonian1_zero_right {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₁ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) :
    nonlocalHamiltonian1 hT hα f₁ g₁ v 0 = 0 := by
  simp [nonlocalHamiltonian1]

/-- Vector nonlocal Hamiltonian $H_2(v, m) = g_2(v) \int_{\mathbb{T}^d} f_2(v) m\,dx$ in
$(\mathcal{B}_{\alpha T})^d$ (`\eqref{formOfHamiltonians}`, `arXiv:2512.11210v1`). -/
def nonlocalHamiltonian2 {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    VecSpaceTimeWiener d T (α * T) :=
  VecSpaceTimeWiener.timeSMul (spaceTimePairing hT hα (f₂ v) m) (g₂ v)

theorem nonlocalHamiltonian2_def {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    nonlocalHamiltonian2 hT hα f₂ g₂ v m =
      VecSpaceTimeWiener.timeSMul (spaceTimePairing hT hα (f₂ v) m) (g₂ v) := by rfl

@[simp]
theorem nonlocalHamiltonian2_coord_apply {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (i : Fin d) (p : Torus d × Set.Icc (0 : ℝ) T) :
    nonlocalHamiltonian2 hT hα f₂ g₂ v m i p =
      spaceTimePairing hT hα (f₂ v) m p.2 * g₂ v i p := by
  simp [nonlocalHamiltonian2]

@[simp]
theorem nonlocalHamiltonian2_zero_right {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (v : VecSpaceTimeWiener d T (α * T)) :
    nonlocalHamiltonian2 hT hα f₂ g₂ v 0 = 0 := by
  simp [nonlocalHamiltonian2]

/-- Compatibility of `nonlocalHamiltonian1` with the unweighted inclusion into $\mathcal{B}_0$. -/
theorem castLE_nonlocalHamiltonian1_eq_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (f₁₀ g₁₀ : VecSpaceTimeWiener d T 0 → SpaceTimeWiener d T 0)
    (hf₁ : ∀ v, SpaceTimeWiener.castLE (mul_nonneg hα hT) (f₁ v) =
      f₁₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v))
    (hg₁ : ∀ v, SpaceTimeWiener.castLE (mul_nonneg hα hT) (g₁ v) =
      g₁₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    SpaceTimeWiener.castLE (mul_nonneg hα hT) (nonlocalHamiltonian1 hT hα f₁ g₁ v m) =
      SpaceTimeWiener.timeSMul
        (spaceTimePairingZero hT (f₁₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v))
          (SpaceTimePseudomeasure.castLE hT hα m))
        (g₁₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v)) := by
  rw [nonlocalHamiltonian1, SpaceTimeWiener.castLE_timeSMul,
    spaceTimePairing_eq_zero_castLE hT hα (f₁ v) m, hf₁ v, hg₁ v]

/-- Compatibility of `nonlocalHamiltonian2` with the unweighted inclusion into
$(\mathcal{B}_0)^d$. -/
theorem castLE_nonlocalHamiltonian2_eq_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (f₂₀ : VecSpaceTimeWiener d T 0 → SpaceTimeWiener d T 0)
    (g₂₀ : VecSpaceTimeWiener d T 0 → VecSpaceTimeWiener d T 0)
    (hf₂ : ∀ v, SpaceTimeWiener.castLE (mul_nonneg hα hT) (f₂ v) =
      f₂₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v))
    (hg₂ : ∀ v, VecSpaceTimeWiener.castLE (mul_nonneg hα hT) (g₂ v) =
      g₂₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v))
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    VecSpaceTimeWiener.castLE (mul_nonneg hα hT) (nonlocalHamiltonian2 hT hα f₂ g₂ v m) =
      VecSpaceTimeWiener.timeSMul
        (spaceTimePairingZero hT (f₂₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v))
          (SpaceTimePseudomeasure.castLE hT hα m))
        (g₂₀ (VecSpaceTimeWiener.castLE (mul_nonneg hα hT) v)) := by
  rw [nonlocalHamiltonian2, VecSpaceTimeWiener.castLE_timeSMul,
    spaceTimePairing_eq_zero_castLE hT hα (f₂ v) m, hf₂ v, hg₂ v]

/-! ### 2. Terminal Distribution, Fixed-Point Operator, and Mild Solutions -/

/-- Forward Duhamel map $\mathcal{T}_2(\nu, \mu) = e^{t\Delta} m_0 + I^+(H_2(\nu, \mu), \mu)$ in
$\mathcal{PM}^\alpha$ (`\eqref{duhamelM}`, Section 4 of `arXiv:2512.11210v1`). -/
def mfgMap2 {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    SpaceTimePseudomeasure d T α :=
  forwardHeatPM hT hα0 hα1.le m₀ +
    duhamelPlus hT hα0 hα1 (nonlocalHamiltonian2 hT hα0 f₂ g₂ ν μ) μ

theorem mfgMap2_def {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν μ =
      forwardHeatPM hT hα0 hα1.le m₀ +
        duhamelPlus hT hα0 hα1 (nonlocalHamiltonian2 hT hα0 f₂ g₂ ν μ) μ := by rfl

@[simp]
theorem sliceZero_mfgMap2 {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    (mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν μ).sliceZero hT = m₀ := by
  simp [mfgMap2]

/-- Terminal distribution functional
$\Omega(\nu, \mu) = e^{T\Delta} m_0 + I^+(H_2(\nu, \mu), \mu)(\cdot, T) \in PM^{\alpha T}$
(`\eqref{omegaDefinition}`, `arXiv:2512.11210v1`). -/
def terminalDist {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    PseudomeasureSpace d (α * T) :=
  (mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν μ).sliceTerminal hT

theorem terminalDist_def {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ =
      (forwardHeatPM hT hα0 hα1.le m₀).sliceTerminal hT +
        (duhamelPlus hT hα0 hα1 (nonlocalHamiltonian2 hT hα0 f₂ g₂ ν μ) μ).sliceTerminal hT := by
  rw [terminalDist, mfgMap2, SpaceTimePseudomeasure.sliceTerminal_add]

@[simp]
theorem sliceTerminal_mfgMap2 {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    (mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν μ).sliceTerminal hT =
      terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ := by rfl

/-- Backward Duhamel map
$\mathcal{T}_1(\nu, \mu) = e^{(T-t)\Delta} \nabla G(\Omega(\nu, \mu), \cdot) + I^-(H_1(\nu, \mu))$
in $(\mathcal{B}_{\alpha T})^d$ (`\eqref{duhamelV}`, Section 4 of `arXiv:2512.11210v1`). -/
def mfgMap1 {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    VecSpaceTimeWiener d T (α * T) :=
  backwardHeatGrad hT (mul_nonneg hα0 hT) (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ)) +
    duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν μ)

theorem mfgMap1_def {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (ν : VecSpaceTimeWiener d T (α * T)) (μ : SpaceTimePseudomeasure d T α) :
    mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ ν μ =
      backwardHeatGrad hT (mul_nonneg hα0 hT) (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ)) +
        duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν μ) := by rfl

/-- Coupled Duhamel fixed-point operator
$\mathcal{T}(\nu, \mu) = (\mathcal{T}_1(\nu, \mu), \mathcal{T}_2(\nu, \mu))$ on
$(\mathcal{B}_{\alpha T})^d \times \mathcal{PM}^\alpha$ (Section 4 of `arXiv:2512.11210v1`). -/
def mfgMap {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (p : VecSpaceTimeWiener d T (α * T) × SpaceTimePseudomeasure d T α) :
    VecSpaceTimeWiener d T (α * T) × SpaceTimePseudomeasure d T α :=
  (mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ p.1 p.2, mfgMap2 hT hα0 hα1 f₂ g₂ m₀ p.1 p.2)

@[simp]
theorem mfgMap_fst {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (p : VecSpaceTimeWiener d T (α * T) × SpaceTimePseudomeasure d T α) :
    (mfgMap hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ p).1 =
      mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ p.1 p.2 := by rfl

@[simp]
theorem mfgMap_snd {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (p : VecSpaceTimeWiener d T (α * T) × SpaceTimePseudomeasure d T α) :
    (mfgMap hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ p).2 =
      mfgMap2 hT hα0 hα1 f₂ g₂ m₀ p.1 p.2 := by rfl

/-- Mild solution of the coupled nonlocal mean field games system (`\eqref{duhamelM}`,
`\eqref{duhamelV}`, `arXiv:2512.11210v1`) with initial pseudomeasure $m_0 \in PM^0$ and payoff
$G : PM^{\alpha T} \to B_{1, \alpha T}$. -/
def IsMildSolution {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) : Prop :=
  v = mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ∧ m = mfgMap2 hT hα0 hα1 f₂ g₂ m₀ v m

theorem isMildSolution_def {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ↔
      v = mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ∧ m = mfgMap2 hT hα0 hα1 f₂ g₂ m₀ v m := by
  rfl

/-- Equivalence between `IsMildSolution` and fixed points of $\mathcal{T}$ (`mfgMap`). -/
@[simp]
theorem isMildSolution_iff_isFixedPt {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T))
    (m₀ : PseudomeasureSpace d 0)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ↔
      Function.IsFixedPt (mfgMap hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀) (v, m) := by
  simp [IsMildSolution, Function.IsFixedPt, mfgMap, Prod.ext_iff, eq_comm]

namespace IsMildSolution

/-- A mild solution attains the prescribed initial pseudomeasure $m(\cdot, 0) = m_0$. -/
theorem sliceZero_eq {d : ℕ} {T α : ℝ} {hT : 0 ≤ T} {hα0 : 0 ≤ α} {hα1 : α < 1}
    {f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {m₀ : PseudomeasureSpace d 0}
    {v : VecSpaceTimeWiener d T (α * T)} {m : SpaceTimePseudomeasure d T α}
    (hsol : IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m) :
    m.sliceZero hT = m₀ := by
  have hm := congrArg (SpaceTimePseudomeasure.sliceZero hT) hsol.2
  simpa using hm

/-- For any mild solution, $\Omega(v, m)$ coincides with the terminal slice $m(\cdot, T)$. -/
theorem terminalDist_eq_sliceTerminal {d : ℕ} {T α : ℝ} {hT : 0 ≤ T} {hα0 : 0 ≤ α} {hα1 : α < 1}
    {f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {m₀ : PseudomeasureSpace d 0}
    {v : VecSpaceTimeWiener d T (α * T)} {m : SpaceTimePseudomeasure d T α}
    (hsol : IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m) :
    terminalDist hT hα0 hα1 f₂ g₂ m₀ v m = m.sliceTerminal hT := by
  rw [terminalDist, ← hsol.2]

/-- A mild solution satisfies the terminal condition
$v_i(\cdot, T) = \partial_{x_i} G(m(\cdot, T))$. -/
theorem slice_terminal_eq {d : ℕ} {T α : ℝ} {hT : 0 ≤ T} {hα0 : 0 ≤ α} {hα1 : α < 1}
    {f₁ g₁ f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {m₀ : PseudomeasureSpace d 0}
    {v : VecSpaceTimeWiener d T (α * T)} {m : SpaceTimePseudomeasure d T α}
    (hsol : IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m) (i : Fin d) :
    (v i).slice ⟨T, Set.right_mem_Icc.2 hT⟩ =
      spatialGrad (mul_nonneg hα0 hT) (G (m.sliceTerminal hT)) i := by
  let tT : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.2 hT⟩
  have hv : v i = mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m i := congrArg (fun w ↦ w i) hsol.1
  have hslice_add (u₁ u₂ : SpaceTimeWiener d T (α * T)) :
      (u₁ + u₂).slice tT = u₁.slice tT + u₂.slice tT := by
    ext x; simp
  change (v i).slice tT = _
  rw [hv, mfgMap1]
  change ((backwardHeatGrad hT (mul_nonneg hα0 hT) (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ v m)) i) +
      duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ v m) i).slice tT = _
  rw [hslice_add, backwardHeatGrad_apply, slice_terminal_backwardHeatVecWiener,
    slice_terminal_duhamelMinus, add_zero, hsol.terminalDist_eq_sliceTerminal]

end IsMildSolution

/-! ### 3. Assumption 1, Hamiltonian Growth Bounds, and Lemma 1 (`hamiltonianLipschitz`) -/

/-- Power-type growth and local Lipschitz condition (`\eqref{assumptionOnFunctions}` and the
difference estimate in Assumption 1 of `arXiv:2512.11210v1`) for a mapping $h : E \to F$ between
normed spaces. -/
def IsPowerLipschitz {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (h : E → F) (c p cTilde pTilde : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ cTilde ∧ 0 ≤ pTilde ∧
    (∀ v : E, ‖h v‖ ≤ c * ‖v‖ ^ p) ∧
    (∀ v₁ v₂ : E, ‖h v₁ - h v₂‖ ≤ cTilde * ‖v₁ - v₂‖ * (‖v₁‖ ^ pTilde + ‖v₂‖ ^ pTilde))

theorem isPowerLipschitz_iff {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {h : E → F} {c p cTilde pTilde : ℝ} :
    IsPowerLipschitz h c p cTilde pTilde ↔
      0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ cTilde ∧ 0 ≤ pTilde ∧
        (∀ v : E, ‖h v‖ ≤ c * ‖v‖ ^ p) ∧
        (∀ v₁ v₂ : E, ‖h v₁ - h v₂‖ ≤ cTilde * ‖v₁ - v₂‖ * (‖v₁‖ ^ pTilde + ‖v₂‖ ^ pTilde)) := by
  rfl

/-- **Assumption 1** (`\label{HamiltonianAssumption}`, `arXiv:2512.11210v1`) instantiated at a
fixed weight $\beta = \alpha T$ with explicit growth and local Lipschitz constants and exponents
for $(f_1, f_2, g_1, g_2)$. -/
def HamiltonianAssumptionAt {d : ℕ} {T α : ℝ}
    (f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
    (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
    (cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ) : Prop :=
  IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁' ∧
    IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁' ∧
    IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂' ∧
    IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂'

/-- **Assumption 1** (`\label{HamiltonianAssumption}`, `arXiv:2512.11210v1`) across the scale of
weights $\beta = \alpha T$ for $\alpha \in [0, 1)$, asserting that $(f_1, f_2, g_1, g_2)$ act
consistently across `castLE` inclusions and satisfy `IsPowerLipschitz` for every
$\alpha \in [0, 1)$. -/
def HamiltonianScaleAssumption {d : ℕ} {T : ℝ}
    (f₁ f₂ g₁ : ∀ β : ℝ, VecSpaceTimeWiener d T β → SpaceTimeWiener d T β)
    (g₂ : ∀ β : ℝ, VecSpaceTimeWiener d T β → VecSpaceTimeWiener d T β) : Prop :=
  (∀ {β β' : ℝ} (h : β ≤ β') (v : VecSpaceTimeWiener d T β'),
    SpaceTimeWiener.castLE h (f₁ β' v) = f₁ β (VecSpaceTimeWiener.castLE h v) ∧
      SpaceTimeWiener.castLE h (f₂ β' v) = f₂ β (VecSpaceTimeWiener.castLE h v) ∧
      SpaceTimeWiener.castLE h (g₁ β' v) = g₁ β (VecSpaceTimeWiener.castLE h v) ∧
      VecSpaceTimeWiener.castLE h (g₂ β' v) = g₂ β (VecSpaceTimeWiener.castLE h v)) ∧
    ∀ α ∈ Set.Ico (0 : ℝ) 1,
      (∃ c p c' p', IsPowerLipschitz (f₁ (α * T)) c p c' p') ∧
        (∃ c p c' p', IsPowerLipschitz (g₁ (α * T)) c p c' p') ∧
        (∃ c p c' p', IsPowerLipschitz (f₂ (α * T)) c p c' p') ∧
        (∃ c p c' p', IsPowerLipschitz (g₂ (α * T)) c p c' p')

/-- Growth bound `\eqref{H1Bound}` (`arXiv:2512.11210v1`):
$\|H_1(v, m)\|_{\mathcal{B}_{\alpha T}} \le c_{f_1} c_{g_1} \|v\|^{p_{f_1} + p_{g_1}}
\|m\|_{\mathcal{PM}^\alpha}$. -/
theorem norm_nonlocalHamiltonian1_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    {f₁ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' : ℝ}
    (hf₁ : IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁')
    (hg₁ : IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁')
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    ‖nonlocalHamiltonian1 hT hα f₁ g₁ v m‖ ≤
      cf₁ * cg₁ * ‖v‖ ^ (pf₁ + pg₁) * ‖m‖ := by
  rcases hf₁ with ⟨hcf₁, hpf₁, _, _, hf₁_bound, _⟩
  rcases hg₁ with ⟨hcg₁, hpg₁, _, _, hg₁_bound, _⟩
  calc ‖nonlocalHamiltonian1 hT hα f₁ g₁ v m‖
      ≤ ‖spaceTimePairing hT hα (f₁ v) m‖ * ‖g₁ v‖ :=
        SpaceTimeWiener.norm_timeSMul_le _ _
    _ ≤ (‖f₁ v‖ * ‖m‖) * ‖g₁ v‖ :=
        mul_le_mul_of_nonneg_right (norm_spaceTimePairing_le hT hα (f₁ v) m) (norm_nonneg _)
    _ ≤ ((cf₁ * ‖v‖ ^ pf₁) * ‖m‖) * (cg₁ * ‖v‖ ^ pg₁) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hf₁_bound v) (norm_nonneg m)) (hg₁_bound v)
          (norm_nonneg _) (mul_nonneg (mul_nonneg hcf₁ (Real.rpow_nonneg (norm_nonneg v) _))
            (norm_nonneg m))
    _ = cf₁ * cg₁ * (‖v‖ ^ pf₁ * ‖v‖ ^ pg₁) * ‖m‖ := by ring
    _ = cf₁ * cg₁ * ‖v‖ ^ (pf₁ + pg₁) * ‖m‖ := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg v) hpf₁ hpg₁]

/-- Growth bound `\eqref{H2Bound}` (`arXiv:2512.11210v1`):
$\|H_2(v, m)\|_{(\mathcal{B}_{\alpha T})^d} \le c_{f_2} c_{g_2} \|v\|^{p_{f_2} + p_{g_2}}
\|m\|_{\mathcal{PM}^\alpha}$. -/
theorem norm_nonlocalHamiltonian2_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    {f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂')
    (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α) :
    ‖nonlocalHamiltonian2 hT hα f₂ g₂ v m‖ ≤
      cf₂ * cg₂ * ‖v‖ ^ (pf₂ + pg₂) * ‖m‖ := by
  rcases hf₂ with ⟨hcf₂, hpf₂, _, _, hf₂_bound, _⟩
  rcases hg₂ with ⟨hcg₂, hpg₂, _, _, hg₂_bound, _⟩
  calc ‖nonlocalHamiltonian2 hT hα f₂ g₂ v m‖
      ≤ ‖spaceTimePairing hT hα (f₂ v) m‖ * ‖g₂ v‖ :=
        VecSpaceTimeWiener.norm_timeSMul_le _ _
    _ ≤ (‖f₂ v‖ * ‖m‖) * ‖g₂ v‖ :=
        mul_le_mul_of_nonneg_right (norm_spaceTimePairing_le hT hα (f₂ v) m) (norm_nonneg _)
    _ ≤ ((cf₂ * ‖v‖ ^ pf₂) * ‖m‖) * (cg₂ * ‖v‖ ^ pg₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hf₂_bound v) (norm_nonneg m)) (hg₂_bound v)
          (norm_nonneg _) (mul_nonneg (mul_nonneg hcf₂ (Real.rpow_nonneg (norm_nonneg v) _))
            (norm_nonneg m))
    _ = cf₂ * cg₂ * (‖v‖ ^ pf₂ * ‖v‖ ^ pg₂) * ‖m‖ := by ring
    _ = cf₂ * cg₂ * ‖v‖ ^ (pf₂ + pg₂) * ‖m‖ := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg v) hpf₂ hpg₂]

private lemma norm_timeSMul_pairing_sub_le {d : ℕ} {T α : ℝ} {E : Type*}
    [NormedAddCommGroup E] (hT : 0 ≤ T) (hα : 0 ≤ α)
    (tsmul : C(Set.Icc (0 : ℝ) T, ℝ) → E → E)
    (htsmul_sub_left : ∀ a₁ a₂ e, tsmul (a₁ - a₂) e = tsmul a₁ e - tsmul a₂ e)
    (htsmul_sub_right : ∀ a e₁ e₂, tsmul a (e₁ - e₂) = tsmul a e₁ - tsmul a e₂)
    (htsmul_norm : ∀ a e, ‖tsmul a e‖ ≤ ‖a‖ * ‖e‖)
    {f : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g : VecSpaceTimeWiener d T (α * T) → E}
    {cf pf cf' pf' cg pg cg' pg' ρ₁ ρ₂ : ℝ}
    (hf : IsPowerLipschitz f cf pf cf' pf') (hg : IsPowerLipschitz g cg pg cg' pg')
    {ν₁ ν₂ : VecSpaceTimeWiener d T (α * T)} {μ₁ μ₂ : SpaceTimePseudomeasure d T α}
    (hν₁ : ‖ν₁‖ ≤ ρ₁) (hν₂ : ‖ν₂‖ ≤ ρ₁) (hμ₁ : ‖μ₁‖ ≤ ρ₂) :
    ‖tsmul (spaceTimePairing hT hα (f ν₁) μ₁) (g ν₁) -
        tsmul (spaceTimePairing hT hα (f ν₂) μ₂) (g ν₂)‖ ≤
      (2 * cf * cg' * ρ₁ ^ (pf + pg') * ρ₂ + 2 * cg * cf' * ρ₁ ^ (pg + pf') * ρ₂ +
          cf * cg * ρ₁ ^ (pf + pg)) * (‖ν₁ - ν₂‖ + ‖μ₁ - μ₂‖) := by
  have hρ₁ : 0 ≤ ρ₁ := (norm_nonneg ν₁).trans hν₁
  have hρ₂ : 0 ≤ ρ₂ := (norm_nonneg μ₁).trans hμ₁
  rcases hf with ⟨hcf, hpf, hcf', hpf', hf_b, hf_lip⟩
  rcases hg with ⟨hcg, hpg, hcg', hpg', hg_b, hg_lip⟩
  let A := spaceTimePairing (d := d) hT hα
  have hdecomp : tsmul (A (f ν₁) μ₁) (g ν₁) - tsmul (A (f ν₂) μ₂) (g ν₂) =
      tsmul (A (f ν₁) μ₁) (g ν₁ - g ν₂) +
        (tsmul (A (f ν₁ - f ν₂) μ₁) (g ν₂) + tsmul (A (f ν₂) (μ₁ - μ₂)) (g ν₂)) := by
    have hA1 : A (f ν₁ - f ν₂) μ₁ = A (f ν₁) μ₁ - A (f ν₂) μ₁ := A.map_sub₂ (f ν₁) (f ν₂) μ₁
    have hA2 : A (f ν₂) (μ₁ - μ₂) = A (f ν₂) μ₁ - A (f ν₂) μ₂ := (A (f ν₂)).map_sub μ₁ μ₂
    rw [htsmul_sub_right, hA1, htsmul_sub_left, hA2, htsmul_sub_left]
    abel
  have hI : ‖tsmul (A (f ν₁) μ₁) (g ν₁ - g ν₂)‖ ≤
      2 * cf * cg' * ρ₁ ^ (pf + pg') * ρ₂ * ‖ν₁ - ν₂‖ := by
    have hA : ‖A (f ν₁) μ₁‖ ≤ cf * ρ₁ ^ pf * ρ₂ :=
      (norm_spaceTimePairing_le hT hα (f ν₁) μ₁).trans <| mul_le_mul
        ((hf_b ν₁).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hν₁ hpf) hcf))
        hμ₁ (norm_nonneg _) (mul_nonneg hcf (Real.rpow_nonneg hρ₁ _))
    have hgl : ‖g ν₁ - g ν₂‖ ≤ cg' * ‖ν₁ - ν₂‖ * (2 * ρ₁ ^ pg') :=
      (hg_lip ν₁ ν₂).trans <| mul_le_mul_of_nonneg_left
        ((add_le_add (Real.rpow_le_rpow (norm_nonneg _) hν₁ hpg')
          (Real.rpow_le_rpow (norm_nonneg _) hν₂ hpg')).trans_eq (two_mul _).symm)
        (mul_nonneg hcg' (norm_nonneg _))
    calc ‖tsmul (A (f ν₁) μ₁) (g ν₁ - g ν₂)‖
        ≤ ‖A (f ν₁) μ₁‖ * ‖g ν₁ - g ν₂‖ := htsmul_norm _ _
      _ ≤ (cf * ρ₁ ^ pf * ρ₂) * (cg' * ‖ν₁ - ν₂‖ * (2 * ρ₁ ^ pg')) :=
          mul_le_mul hA hgl (norm_nonneg _)
            (mul_nonneg (mul_nonneg hcf (Real.rpow_nonneg hρ₁ _)) hρ₂)
      _ = 2 * cf * cg' * (ρ₁ ^ pf * ρ₁ ^ pg') * ρ₂ * ‖ν₁ - ν₂‖ := by ring
      _ = 2 * cf * cg' * ρ₁ ^ (pf + pg') * ρ₂ * ‖ν₁ - ν₂‖ := by
          rw [← Real.rpow_add_of_nonneg hρ₁ hpf hpg']
  have hII : ‖tsmul (A (f ν₁ - f ν₂) μ₁) (g ν₂)‖ ≤
      2 * cg * cf' * ρ₁ ^ (pg + pf') * ρ₂ * ‖ν₁ - ν₂‖ := by
    have hfl : ‖f ν₁ - f ν₂‖ ≤ cf' * ‖ν₁ - ν₂‖ * (2 * ρ₁ ^ pf') :=
      (hf_lip ν₁ ν₂).trans <| mul_le_mul_of_nonneg_left
        ((add_le_add (Real.rpow_le_rpow (norm_nonneg _) hν₁ hpf')
          (Real.rpow_le_rpow (norm_nonneg _) hν₂ hpf')).trans_eq (two_mul _).symm)
        (mul_nonneg hcf' (norm_nonneg _))
    have hA : ‖A (f ν₁ - f ν₂) μ₁‖ ≤ cf' * ‖ν₁ - ν₂‖ * (2 * ρ₁ ^ pf') * ρ₂ :=
      (norm_spaceTimePairing_le hT hα _ μ₁).trans <| mul_le_mul hfl hμ₁ (norm_nonneg _)
        (mul_nonneg (mul_nonneg hcf' (norm_nonneg _)) (by positivity))
    have hgb : ‖g ν₂‖ ≤ cg * ρ₁ ^ pg :=
      (hg_b ν₂).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hν₂ hpg) hcg)
    calc ‖tsmul (A (f ν₁ - f ν₂) μ₁) (g ν₂)‖
        ≤ ‖A (f ν₁ - f ν₂) μ₁‖ * ‖g ν₂‖ := htsmul_norm _ _
      _ ≤ (cf' * ‖ν₁ - ν₂‖ * (2 * ρ₁ ^ pf') * ρ₂) * (cg * ρ₁ ^ pg) :=
          mul_le_mul hA hgb (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hcf' (norm_nonneg _)) (by positivity)) hρ₂)
      _ = 2 * cg * cf' * (ρ₁ ^ pg * ρ₁ ^ pf') * ρ₂ * ‖ν₁ - ν₂‖ := by ring
      _ = 2 * cg * cf' * ρ₁ ^ (pg + pf') * ρ₂ * ‖ν₁ - ν₂‖ := by
          rw [← Real.rpow_add_of_nonneg hρ₁ hpg hpf']
  have hIII : ‖tsmul (A (f ν₂) (μ₁ - μ₂)) (g ν₂)‖ ≤
      cf * cg * ρ₁ ^ (pf + pg) * ‖μ₁ - μ₂‖ := by
    have hfb : ‖f ν₂‖ ≤ cf * ρ₁ ^ pf :=
      (hf_b ν₂).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hν₂ hpf) hcf)
    have hgb : ‖g ν₂‖ ≤ cg * ρ₁ ^ pg :=
      (hg_b ν₂).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hν₂ hpg) hcg)
    have hA : ‖A (f ν₂) (μ₁ - μ₂)‖ ≤ cf * ρ₁ ^ pf * ‖μ₁ - μ₂‖ :=
      (norm_spaceTimePairing_le hT hα (f ν₂) (μ₁ - μ₂)).trans
        (mul_le_mul_of_nonneg_right hfb (norm_nonneg _))
    calc ‖tsmul (A (f ν₂) (μ₁ - μ₂)) (g ν₂)‖
        ≤ ‖A (f ν₂) (μ₁ - μ₂)‖ * ‖g ν₂‖ := htsmul_norm _ _
      _ ≤ (cf * ρ₁ ^ pf * ‖μ₁ - μ₂‖) * (cg * ρ₁ ^ pg) :=
          mul_le_mul hA hgb (norm_nonneg _)
            (mul_nonneg (mul_nonneg hcf (Real.rpow_nonneg hρ₁ _)) (norm_nonneg _))
      _ = cf * cg * (ρ₁ ^ pf * ρ₁ ^ pg) * ‖μ₁ - μ₂‖ := by ring
      _ = cf * cg * ρ₁ ^ (pf + pg) * ‖μ₁ - μ₂‖ := by
          rw [← Real.rpow_add_of_nonneg hρ₁ hpf hpg]
  have hc1 : 0 ≤ 2 * cf * cg' * ρ₁ ^ (pf + pg') * ρ₂ := by positivity
  have hc2 : 0 ≤ 2 * cg * cf' * ρ₁ ^ (pg + pf') * ρ₂ := by positivity
  have hc3 : 0 ≤ cf * cg * ρ₁ ^ (pf + pg) := by positivity
  rw [hdecomp]
  calc ‖tsmul (A (f ν₁) μ₁) (g ν₁ - g ν₂) +
          (tsmul (A (f ν₁ - f ν₂) μ₁) (g ν₂) + tsmul (A (f ν₂) (μ₁ - μ₂)) (g ν₂))‖
      ≤ ‖tsmul (A (f ν₁) μ₁) (g ν₁ - g ν₂)‖ +
          (‖tsmul (A (f ν₁ - f ν₂) μ₁) (g ν₂)‖ + ‖tsmul (A (f ν₂) (μ₁ - μ₂)) (g ν₂)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 2 * cf * cg' * ρ₁ ^ (pf + pg') * ρ₂ * ‖ν₁ - ν₂‖ +
          (2 * cg * cf' * ρ₁ ^ (pg + pf') * ρ₂ * ‖ν₁ - ν₂‖ +
            cf * cg * ρ₁ ^ (pf + pg) * ‖μ₁ - μ₂‖) :=
        add_le_add hI (add_le_add hII hIII)
    _ ≤ (2 * cf * cg' * ρ₁ ^ (pf + pg') * ρ₂ + 2 * cg * cf' * ρ₁ ^ (pg + pf') * ρ₂ +
            cf * cg * ρ₁ ^ (pf + pg)) * (‖ν₁ - ν₂‖ + ‖μ₁ - μ₂‖) := by
        nlinarith [norm_nonneg (ν₁ - ν₂), norm_nonneg (μ₁ - μ₂)]

/-- **Lemma 1**, first estimate (`\label{hamiltonianLipschitz}`, `arXiv:2512.11210v1`): local
Lipschitz bound for $H_1$ on norm balls $\|\nu_i\|_{(\mathcal{B}_{\alpha T})^d} \le \rho_1$ and
$\|\mu_i\|_{\mathcal{PM}^\alpha} \le \rho_2$. -/
theorem norm_nonlocalHamiltonian1_sub_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    {f₁ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' ρ₁ ρ₂ : ℝ}
    (hf₁ : IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁')
    (hg₁ : IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁')
    {ν₁ ν₂ : VecSpaceTimeWiener d T (α * T)} {μ₁ μ₂ : SpaceTimePseudomeasure d T α}
    (hν₁ : ‖ν₁‖ ≤ ρ₁) (hν₂ : ‖ν₂‖ ≤ ρ₁) (hμ₁ : ‖μ₁‖ ≤ ρ₂) (hμ₂ : ‖μ₂‖ ≤ ρ₂) :
    ‖nonlocalHamiltonian1 hT hα f₁ g₁ ν₁ μ₁ - nonlocalHamiltonian1 hT hα f₁ g₁ ν₂ μ₂‖ ≤
      (2 * cf₁ * cg₁' * ρ₁ ^ (pf₁ + pg₁') * ρ₂ + 2 * cg₁ * cf₁' * ρ₁ ^ (pg₁ + pf₁') * ρ₂ +
          cf₁ * cg₁ * ρ₁ ^ (pf₁ + pg₁)) * (‖ν₁ - ν₂‖ + ‖μ₁ - μ₂‖) := by
  have hfwd := norm_timeSMul_pairing_sub_le hT hα SpaceTimeWiener.timeSMul
    SpaceTimeWiener.timeSMul_sub_left SpaceTimeWiener.timeSMul_sub_right
    SpaceTimeWiener.norm_timeSMul_le hf₁ hg₁ hν₁ hν₂ hμ₁ (μ₂ := μ₂)
  have hbwd := norm_timeSMul_pairing_sub_le hT hα SpaceTimeWiener.timeSMul
    SpaceTimeWiener.timeSMul_sub_left SpaceTimeWiener.timeSMul_sub_right
    SpaceTimeWiener.norm_timeSMul_le hf₁ hg₁ hν₂ hν₁ hμ₂ (μ₂ := μ₁)
  rw [← nonlocalHamiltonian1_def, ← nonlocalHamiltonian1_def] at hfwd hbwd
  rw [norm_sub_rev (nonlocalHamiltonian1 hT hα f₁ g₁ ν₂ μ₂), norm_sub_rev ν₂, norm_sub_rev μ₂]
    at hbwd
  linarith

/-- **Lemma 1**, second estimate (`\label{hamiltonianLipschitz}`, `arXiv:2512.11210v1`): local
Lipschitz bound for $H_2$ on norm balls $\|\nu_i\|_{(\mathcal{B}_{\alpha T})^d} \le \rho_1$ and
$\|\mu_i\|_{\mathcal{PM}^\alpha} \le \rho_2$. -/
theorem norm_nonlocalHamiltonian2_sub_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    {f₂ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' ρ₁ ρ₂ : ℝ}
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂')
    (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    {ν₁ ν₂ : VecSpaceTimeWiener d T (α * T)} {μ₁ μ₂ : SpaceTimePseudomeasure d T α}
    (hν₁ : ‖ν₁‖ ≤ ρ₁) (hν₂ : ‖ν₂‖ ≤ ρ₁) (hμ₁ : ‖μ₁‖ ≤ ρ₂) (hμ₂ : ‖μ₂‖ ≤ ρ₂) :
    ‖nonlocalHamiltonian2 hT hα f₂ g₂ ν₁ μ₁ - nonlocalHamiltonian2 hT hα f₂ g₂ ν₂ μ₂‖ ≤
      (2 * cf₂ * cg₂' * ρ₁ ^ (pf₂ + pg₂') * ρ₂ + 2 * cg₂ * cf₂' * ρ₁ ^ (pg₂ + pf₂') * ρ₂ +
          cf₂ * cg₂ * ρ₁ ^ (pf₂ + pg₂)) * (‖ν₁ - ν₂‖ + ‖μ₁ - μ₂‖) := by
  have hfwd := norm_timeSMul_pairing_sub_le hT hα VecSpaceTimeWiener.timeSMul
    VecSpaceTimeWiener.timeSMul_sub_left VecSpaceTimeWiener.timeSMul_sub_right
    VecSpaceTimeWiener.norm_timeSMul_le hf₂ hg₂ hν₁ hν₂ hμ₁ (μ₂ := μ₂)
  have hbwd := norm_timeSMul_pairing_sub_le hT hα VecSpaceTimeWiener.timeSMul
    VecSpaceTimeWiener.timeSMul_sub_left VecSpaceTimeWiener.timeSMul_sub_right
    VecSpaceTimeWiener.norm_timeSMul_le hf₂ hg₂ hν₂ hν₁ hμ₂ (μ₂ := μ₁)
  rw [← nonlocalHamiltonian2_def, ← nonlocalHamiltonian2_def] at hfwd hbwd
  rw [norm_sub_rev (nonlocalHamiltonian2 hT hα f₂ g₂ ν₂ μ₂), norm_sub_rev ν₂, norm_sub_rev μ₂]
    at hbwd
  linarith

/-! ### 4. Assumption 2 on the Smoothing Terminal Payoff (`payoffAssumption`) -/

/-- Predicate expressing that $\Psi : \mathbb{R} \to \mathbb{R}$ restricts to a continuous,
non-decreasing, non-negative function on $\mathbb{R}_+ = [0, \infty)$. -/
def IsPayoffModulus (Ψ : ℝ → ℝ) : Prop :=
  ContinuousOn Ψ (Set.Ici 0) ∧ MonotoneOn Ψ (Set.Ici 0) ∧ ∀ r : ℝ, 0 ≤ r → 0 ≤ Ψ r

/-- **Assumption 2** (`\label{payoffAssumption}`, `arXiv:2512.11210v1`): smoothing growth and
local Lipschitz bounds for $G : PM^{\alpha T}(\mathbb{T}^d) \to B_{1, \alpha T}(\mathbb{T}^d)$. -/
def PayoffAssumption {d : ℕ} {β : ℝ}
    (G : PseudomeasureSpace d β → WienerC1Space d β)
    (Ψ₁ Ψ₂ : ℝ → ℝ) (cG cTildeG : ℝ) : Prop :=
  IsPayoffModulus Ψ₁ ∧ IsPayoffModulus Ψ₂ ∧ 0 ≤ cG ∧ 0 ≤ cTildeG ∧
    (∀ m : PseudomeasureSpace d β, ‖G m‖ ≤ cG * ‖m‖ * Ψ₁ ‖m‖) ∧
    (∀ m₁ m₂ : PseudomeasureSpace d β,
      ‖G m₁ - G m₂‖ ≤ cTildeG * ‖m₁ - m₂‖ * Ψ₂ (‖m₁‖ + ‖m₂‖))

theorem payoffAssumption_iff {d : ℕ} {β : ℝ}
    {G : PseudomeasureSpace d β → WienerC1Space d β}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} :
    PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG ↔
      IsPayoffModulus Ψ₁ ∧ IsPayoffModulus Ψ₂ ∧ 0 ≤ cG ∧ 0 ≤ cTildeG ∧
        (∀ m : PseudomeasureSpace d β, ‖G m‖ ≤ cG * ‖m‖ * Ψ₁ ‖m‖) ∧
        (∀ m₁ m₂ : PseudomeasureSpace d β,
          ‖G m₁ - G m₂‖ ≤ cTildeG * ‖m₁ - m₂‖ * Ψ₂ (‖m₁‖ + ‖m₂‖)) := by
  rfl

end Papers.arxiv_2512_11210
