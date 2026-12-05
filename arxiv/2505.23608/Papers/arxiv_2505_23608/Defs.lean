module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Peichl, Matěj Kuře, Wim Michiels,
   Tomáš Vyhlídal, "Integrated design of system structure and delayed resonator towards
   efficient non-collocated vibration absorption", arXiv:2505.23608 (v1),
   https://arxiv.org/abs/2505.23608v1, DOI: https://doi.org/10.1016/j.jsv.2025.119101. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for Non-Collocated Vibration Absorption via Delayed Resonator

Core mathematical objects and frequency-domain / time-domain quantities for a linear chain of `d`
flexibly linked masses equipped with a non-collocated delayed resonator, formalized under standard
Lean axioms from `arXiv:2505.23608v1` (`main_revised.tex`).

## Indexing convention

The `d` primary masses `m₁, ..., m_d` are indexed 0-based by `Fin d`, and the `d + 1` elastic
viscous links `(k₁, c₁), ..., (k_{d+1}, c_{d+1})` (connecting the left base to `m₁`, adjacent
masses `m_i` to `m_{i+1}`, and `m_d` to the right base) are indexed 0-based by `Fin (d + 1)`. For
absorber location `p : Fin d` and target mass `s : Fin d` with `p < s`:
- the resonating subsystem consists of the `s.val` masses `0, ..., s.val - 1` (`Fin s.val`);
- the target mass is `s : Fin d`;
- the vibrating subsystem consists of the `d - 1 - s.val` masses `s.val + 1, ..., d - 1`
  (`Fin (d - 1 - s.val)`).

## Main declarations

- `Papers.arxiv_2505_23608.MassSpringChain`: primary `d`-DOF spring-mass-damper chain.
- `Papers.arxiv_2505_23608.DelayedResonator`: active vibration absorber `(m_a, c_a, k_a)`.
- `Papers.arxiv_2505_23608.chainTridiagonal`, `massMatrix`, `dampingMatrix`, `stiffnessMatrix`,
  `dynamicStiffness`: chain structural and dynamic stiffness matrices.
- `Papers.arxiv_2505_23608.resonatingDSM`, `vibratingDSM`, `resonatingCoupling`,
  `vibratingCoupling`, `targetDiagEntry`: 3-block dynamic stiffness partition at target `s`.
- `Papers.arxiv_2505_23608.stoppedAbsorberForceNormal`, `stoppedAbsorberForceMarginal`,
  `stoppedAbsorberForce`: target-stage total absorber link force phasors.
- `Papers.arxiv_2505_23608.linkElasticEnergy`, `linkEnergyMean`, `linkEnergyPhasor`,
  `linkEnergyMax`: instantaneous, mean, double-frequency phasor, and maximal link elastic energies.
- `Papers.arxiv_2505_23608.drTransferQ`, `drGainPlus`, `drDelayPlus`, `drGainMinus`,
  `drDelayMinus`, `drMinDelayPair`: delayed resonator gain-delay synthesis quantities.
- `Papers.arxiv_2505_23608.actuationPower`, `actuationPowerMean`, `actuationPowerPhasor`,
  `actuationPowerAmp`, `actuationPowerMax`: steady-state resonator actuation power quantities.

## Source correspondence

- `main_revised.tex` lines 237–360 (`eq:disturbance-cosine-form`–`eq:sys-resonating-vector-form`).
- `main_revised.tex` lines 361–374 (`proposition:total-absorber-force`).
- `main_revised.tex` lines 402–451 (`eq:elastic-energies-general-timedomain`–
  `proposition:potential-elastic-energies-links`).
- `main_revised.tex` lines 487–608 (`eq:resonator-dynamics-newton-prelim`–
  `eq:resonator-actuation-power-PMAX`).

## Formalization Notes

In `proposition:potential-elastic-energies-links` (`main_revised.tex` line 450), the vibrating
subsystem unit vector has leading zero count written `s - j - 1` instead of `j - s - 1` (and zero
boundary vector length `d - s - 1` instead of `d - s`); `vibratingExtendedBasis` below places the
unit entry at `j - (s + 1)` inside `Fin (d - 1 - s.val) → R`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_23608

open scoped Matrix ComplexConjugate

/-! ### Primary Chain and Delayed Resonator Carriers -/

/-- A linear chain of `d` primary masses connected by `d + 1` parallel spring-damper links
anchored to rigid bases at both ends. -/
@[ext]
structure MassSpringChain (d : ℕ) where
  /-- Masses `m₁, ..., m_d` of the primary chain. -/
  mass : Fin d → ℝ
  /-- Viscous damping coefficients `c₁, ..., c_{d+1}` of the `d + 1` links. -/
  damping : Fin (d + 1) → ℝ
  /-- Elastic spring stiffnesses `k₁, ..., k_{d+1}` of the `d + 1` links. -/
  stiffness : Fin (d + 1) → ℝ

/-- Strict physical positivity of all masses, dampings, and spring stiffnesses of a chain. -/
def MassSpringChain.IsPhysicallyPositive {d : ℕ} (P : MassSpringChain d) : Prop :=
  (∀ i : Fin d, 0 < P.mass i) ∧
    (∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) ∧
    (∀ ℓ : Fin (d + 1), 0 < P.stiffness ℓ)

@[simp]
theorem MassSpringChain.isPhysicallyPositive_iff {d : ℕ} (P : MassSpringChain d) :
    P.IsPhysicallyPositive ↔
      (∀ i : Fin d, 0 < P.mass i) ∧
        (∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) ∧
        (∀ ℓ : Fin (d + 1), 0 < P.stiffness ℓ) :=
  Iff.rfl

/-- An active vibration absorber with mass `m_a`, viscous damping `c_a`, and stiffness `k_a`. -/
@[ext]
structure DelayedResonator where
  /-- Absorber mass `m_a`. -/
  mass : ℝ
  /-- Absorber link damping coefficient `c_a`. -/
  damping : ℝ
  /-- Absorber link spring stiffness `k_a`. -/
  stiffness : ℝ

/-- Strict physical positivity of absorber mass, damping, and stiffness. -/
def DelayedResonator.IsPhysicallyPositive (R : DelayedResonator) : Prop :=
  0 < R.mass ∧ 0 < R.damping ∧ 0 < R.stiffness

@[simp]
theorem DelayedResonator.isPhysicallyPositive_iff (R : DelayedResonator) :
    R.IsPhysicallyPositive ↔ 0 < R.mass ∧ 0 < R.damping ∧ 0 < R.stiffness :=
  Iff.rfl

/-! ### Chain Matrices and Input Vectors -/

/-- Symmetric tridiagonal matrix of a `d`-mass fixed-fixed chain with link weights
`w₀, ..., w_d`, having diagonal entries `w_i + w_{i+1}` and off-diagonal entries `-w_{max i j}`
on adjacent indices. -/
def chainTridiagonal {R : Type*} [AddGroup R] {d : ℕ}
    (w : Fin (d + 1) → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦
    if i = j then w i.castSucc + w i.succ
    else if j.val + 1 = i.val then -w i.castSucc
    else if i.val + 1 = j.val then -w j.castSucc
    else 0

theorem chainTridiagonal_def {R : Type*} [AddGroup R] {d : ℕ} (w : Fin (d + 1) → R) :
    chainTridiagonal w = Matrix.of fun i j ↦
      if i = j then w i.castSucc + w i.succ
      else if j.val + 1 = i.val then -w i.castSucc
      else if i.val + 1 = j.val then -w j.castSucc
      else 0 := by
  rfl

@[simp]
theorem chainTridiagonal_apply {R : Type*} [AddGroup R] {d : ℕ}
    (w : Fin (d + 1) → R) (i j : Fin d) :
    chainTridiagonal w i j =
      if i = j then w i.castSucc + w i.succ
      else if j.val + 1 = i.val then -w i.castSucc
      else if i.val + 1 = j.val then -w j.castSucc
      else 0 := by
  rfl

theorem chainTridiagonal_diag {R : Type*} [AddGroup R] {d : ℕ}
    (w : Fin (d + 1) → R) (i : Fin d) :
    chainTridiagonal w i i = w i.castSucc + w i.succ := by
  simp [chainTridiagonal]

/-- Diagonal mass matrix `M = diag(m₁, ..., m_d)`. -/
def MassSpringChain.massMatrix {d : ℕ} (P : MassSpringChain d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal P.mass

theorem MassSpringChain.massMatrix_def {d : ℕ} (P : MassSpringChain d) :
    P.massMatrix = Matrix.diagonal P.mass := by
  rfl

@[simp]
theorem MassSpringChain.massMatrix_apply {d : ℕ} [DecidableEq (Fin d)]
    (P : MassSpringChain d) (i j : Fin d) :
    P.massMatrix i j = if i = j then P.mass i else 0 := by
  simp [MassSpringChain.massMatrix, Matrix.diagonal]

/-- Tridiagonal viscous damping matrix `C` of the chain. -/
def MassSpringChain.dampingMatrix {d : ℕ} (P : MassSpringChain d) : Matrix (Fin d) (Fin d) ℝ :=
  chainTridiagonal P.damping

theorem MassSpringChain.dampingMatrix_def {d : ℕ} (P : MassSpringChain d) :
    P.dampingMatrix = chainTridiagonal P.damping := by
  rfl

@[simp]
theorem MassSpringChain.dampingMatrix_apply {d : ℕ} (P : MassSpringChain d) (i j : Fin d) :
    P.dampingMatrix i j = chainTridiagonal P.damping i j := by
  rfl

/-- Tridiagonal elastic stiffness matrix `K` of the chain. -/
def MassSpringChain.stiffnessMatrix {d : ℕ} (P : MassSpringChain d) : Matrix (Fin d) (Fin d) ℝ :=
  chainTridiagonal P.stiffness

theorem MassSpringChain.stiffnessMatrix_def {d : ℕ} (P : MassSpringChain d) :
    P.stiffnessMatrix = chainTridiagonal P.stiffness := by
  rfl

@[simp]
theorem MassSpringChain.stiffnessMatrix_apply {d : ℕ} (P : MassSpringChain d) (i j : Fin d) :
    P.stiffnessMatrix i j = chainTridiagonal P.stiffness i j := by
  rfl

/-- Disturbance input vector `B_d = [0, ..., 0, 1]ᵀ` acting on the last mass `m_d`. -/
def disturbanceInput (R : Type*) [Zero R] [One R] (d : ℕ) : Fin d → R :=
  fun i ↦ if i.val + 1 = d then 1 else 0

theorem disturbanceInput_def (R : Type*) [Zero R] [One R] (d : ℕ) :
    disturbanceInput R d = fun i ↦ if i.val + 1 = d then 1 else 0 := by
  rfl

@[simp]
theorem disturbanceInput_apply (R : Type*) [Zero R] [One R] {d : ℕ} (i : Fin d) :
    disturbanceInput R d i = if i.val + 1 = d then 1 else 0 := by
  rfl

/-- Absorber input vector `B_a = e_p` acting on mass `m_p`. -/
def absorberInput (R : Type*) [Zero R] [One R] {d : ℕ} (p : Fin d) : Fin d → R :=
  fun i ↦ if i = p then 1 else 0

theorem absorberInput_def (R : Type*) [Zero R] [One R] {d : ℕ} (p : Fin d) :
    absorberInput R p = fun i ↦ if i = p then 1 else 0 := by
  rfl

@[simp]
theorem absorberInput_apply (R : Type*) [Zero R] [One R] {d : ℕ} (p i : Fin d) :
    absorberInput R p i = if i = p then 1 else 0 := by
  rfl

/-! ### Harmonic Signals, Chain ODE, and Dynamic Stiffness Phasor Form -/

/-- Cosine disturbance force `f_d(t) = f̄_d cos(ω t)`. -/
noncomputable def harmonicCosine (fBar ω t : ℝ) : ℝ :=
  fBar * Real.cos (ω * t)

theorem harmonicCosine_def (fBar ω t : ℝ) :
    harmonicCosine fBar ω t = fBar * Real.cos (ω * t) := by
  rfl

@[simp]
theorem harmonicCosine_apply (fBar ω t : ℝ) :
    harmonicCosine fBar ω t = fBar * Real.cos (ω * t) := by
  rfl

/-- Real-part harmonic signal `t ↦ Re(F e^{i ω t})` associated with complex phasor `F` at angular
frequency `ω`. -/
noncomputable def harmonicSignal (F : ℂ) (ω t : ℝ) : ℝ :=
  (F * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re

theorem harmonicSignal_def (F : ℂ) (ω t : ℝ) :
    harmonicSignal F ω t = (F * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re := by
  rfl

@[simp]
theorem harmonicSignal_apply (F : ℂ) (ω t : ℝ) :
    harmonicSignal F ω t = (F * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re := by
  rfl

/-- Total force in the absorber's link `f_a(t) = u(t) + k_a(x_p(t) - x_a(t)) +
c_a(x'_p(t) - x'_a(t))`. -/
noncomputable def absorberLinkForce (R : DelayedResonator) (u xp xa : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t + R.stiffness * (xp t - xa t) + R.damping * (deriv xp t - deriv xa t)

theorem absorberLinkForce_def (R : DelayedResonator) (u xp xa : ℝ → ℝ) :
    absorberLinkForce R u xp xa = fun t ↦
      u t + R.stiffness * (xp t - xa t) + R.damping * (deriv xp t - deriv xa t) := by
  rfl

@[simp]
theorem absorberLinkForce_apply (R : DelayedResonator) (u xp xa : ℝ → ℝ) (t : ℝ) :
    absorberLinkForce R u xp xa t =
      u t + R.stiffness * (xp t - xa t) + R.damping * (deriv xp t - deriv xa t) := by
  rfl

/-- Twice-differentiable trajectory `x : ℝ → Fin d → ℝ` solving the second-order linear chain
equations `M x''(t) + C x'(t) + K x(t) = B_d f_d(t) + B_a f_a(t)`. -/
def IsChainTrajectory {d : ℕ} (P : MassSpringChain d) (p : Fin d)
    (fd fa : ℝ → ℝ) (x : ℝ → Fin d → ℝ) : Prop :=
  (∀ i : Fin d, Differentiable ℝ (fun t ↦ x t i)) ∧
    (∀ i : Fin d, Differentiable ℝ (deriv (fun t ↦ x t i))) ∧
    ∀ t : ℝ,
      P.massMatrix *ᵥ (fun i ↦ deriv (deriv (fun τ ↦ x τ i)) t) +
          P.dampingMatrix *ᵥ (fun i ↦ deriv (fun τ ↦ x τ i) t) +
          P.stiffnessMatrix *ᵥ (x t) =
        fd t • disturbanceInput ℝ d + fa t • absorberInput ℝ p

theorem isChainTrajectory_def {d : ℕ} (P : MassSpringChain d) (p : Fin d)
    (fd fa : ℝ → ℝ) (x : ℝ → Fin d → ℝ) :
    IsChainTrajectory P p fd fa x ↔
      (∀ i : Fin d, Differentiable ℝ (fun t ↦ x t i)) ∧
        (∀ i : Fin d, Differentiable ℝ (deriv (fun t ↦ x t i))) ∧
        ∀ t : ℝ,
          P.massMatrix *ᵥ (fun i ↦ deriv (deriv (fun τ ↦ x τ i)) t) +
              P.dampingMatrix *ᵥ (fun i ↦ deriv (fun τ ↦ x τ i) t) +
              P.stiffnessMatrix *ᵥ (x t) =
            fd t • disturbanceInput ℝ d + fa t • absorberInput ℝ p :=
  Iff.rfl

/-- Complex dynamic stiffness matrix `A(ω) = -ω² M + i ω C + K` of the primary chain. -/
noncomputable def MassSpringChain.dynamicStiffness {d : ℕ}
    (P : MassSpringChain d) (ω : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  -((ω : ℂ) ^ 2) • P.massMatrix.map Complex.ofReal +
    (Complex.I * (ω : ℂ)) • P.dampingMatrix.map Complex.ofReal +
    P.stiffnessMatrix.map Complex.ofReal

theorem MassSpringChain.dynamicStiffness_def {d : ℕ} (P : MassSpringChain d) (ω : ℝ) :
    P.dynamicStiffness ω =
      -((ω : ℂ) ^ 2) • P.massMatrix.map Complex.ofReal +
        (Complex.I * (ω : ℂ)) • P.dampingMatrix.map Complex.ofReal +
        P.stiffnessMatrix.map Complex.ofReal := by
  rfl

@[simp]
theorem MassSpringChain.dynamicStiffness_apply {d : ℕ} [DecidableEq (Fin d)]
    (P : MassSpringChain d) (ω : ℝ) (i j : Fin d) :
    P.dynamicStiffness ω i j =
      -((ω : ℂ) ^ 2) * ((if i = j then P.mass i else 0 : ℝ) : ℂ) +
        Complex.I * (ω : ℂ) * (P.dampingMatrix i j : ℂ) +
        (P.stiffnessMatrix i j : ℂ) := by
  simp [MassSpringChain.dynamicStiffness, MassSpringChain.massMatrix, Matrix.diagonal]

/-- Steady-state phasor balance `A(ω) x⃗ = B_d f⃗_d + B_a f⃗_a`. -/
def IsPhasorBalance {d : ℕ} (P : MassSpringChain d) (p : Fin d) (ω : ℝ)
    (fdVec faVec : ℂ) (xVec : Fin d → ℂ) : Prop :=
  P.dynamicStiffness ω *ᵥ xVec =
    fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p

@[simp]
theorem isPhasorBalance_iff {d : ℕ} (P : MassSpringChain d) (p : Fin d) (ω : ℝ)
    (fdVec faVec : ℂ) (xVec : Fin d → ℂ) :
    IsPhasorBalance P p ω fdVec faVec xVec ↔
      P.dynamicStiffness ω *ᵥ xVec =
        fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p :=
  Iff.rfl

/-! ### Three-Subsystem Block Decomposition (`Resonating`, `Target`, `Vibrating`) -/

/-- Displacement subvector `x⃗_R` of the resonating subsystem (`0, ..., s - 1`). -/
def resonatingSubvec {α : Type*} {d : ℕ} (s : Fin d) (xVec : Fin d → α) : Fin s.val → α :=
  fun i ↦ xVec ⟨i.val, lt_trans i.isLt s.isLt⟩

@[simp]
theorem resonatingSubvec_apply {α : Type*} {d : ℕ} (s : Fin d) (xVec : Fin d → α) (i : Fin s.val) :
    resonatingSubvec s xVec i = xVec ⟨i.val, lt_trans i.isLt s.isLt⟩ := by
  rfl

/-- Displacement subvector `x⃗_V` of the vibrating subsystem (`s + 1, ..., d - 1`). -/
def vibratingSubvec {α : Type*} {d : ℕ} (s : Fin d) (xVec : Fin d → α) :
    Fin (d - 1 - s.val) → α :=
  fun j ↦ xVec ⟨s.val + 1 + j.val, by omega⟩

@[simp]
theorem vibratingSubvec_apply {α : Type*} {d : ℕ} (s : Fin d) (xVec : Fin d → α)
    (j : Fin (d - 1 - s.val)) :
    vibratingSubvec s xVec j = xVec ⟨s.val + 1 + j.val, by omega⟩ := by
  rfl

/-- Reassembly of `[x⃗_Rᵀ, x⃗_s, x⃗_Vᵀ]ᵀ` into a full `Fin d → α` vector. -/
def assembleSubvecs {α : Type*} {d : ℕ} (s : Fin d)
    (xR : Fin s.val → α) (xs : α) (xV : Fin (d - 1 - s.val) → α) : Fin d → α :=
  fun k ↦
    if hlt : k.val < s.val then xR ⟨k.val, hlt⟩
    else if heq : k.val = s.val then xs
    else xV ⟨k.val - s.val - 1, by omega⟩

theorem assembleSubvecs_def {α : Type*} {d : ℕ} (s : Fin d)
    (xR : Fin s.val → α) (xs : α) (xV : Fin (d - 1 - s.val) → α) :
    assembleSubvecs s xR xs xV = fun k ↦
      if hlt : k.val < s.val then xR ⟨k.val, hlt⟩
      else if heq : k.val = s.val then xs
      else xV ⟨k.val - s.val - 1, by omega⟩ := by
  rfl

/-- Dynamic stiffness submatrix `A_R(ω)` of the resonating subsystem (`0, ..., s - 1`). -/
noncomputable def MassSpringChain.resonatingDSM {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) : Matrix (Fin s.val) (Fin s.val) ℂ :=
  Matrix.of fun i j ↦
    P.dynamicStiffness ω ⟨i.val, lt_trans i.isLt s.isLt⟩ ⟨j.val, lt_trans j.isLt s.isLt⟩

@[simp]
theorem MassSpringChain.resonatingDSM_apply {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (i j : Fin s.val) :
    P.resonatingDSM s ω i j =
      P.dynamicStiffness ω ⟨i.val, lt_trans i.isLt s.isLt⟩ ⟨j.val, lt_trans j.isLt s.isLt⟩ := by
  rfl

/-- Dynamic stiffness submatrix `A_V(ω)` of the vibrating subsystem (`s + 1, ..., d - 1`). -/
noncomputable def MassSpringChain.vibratingDSM {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) :
    Matrix (Fin (d - 1 - s.val)) (Fin (d - 1 - s.val)) ℂ :=
  Matrix.of fun i j ↦
    P.dynamicStiffness ω ⟨s.val + 1 + i.val, by omega⟩ ⟨s.val + 1 + j.val, by omega⟩

@[simp]
theorem MassSpringChain.vibratingDSM_apply {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (i j : Fin (d - 1 - s.val)) :
    P.vibratingDSM s ω i j =
      P.dynamicStiffness ω ⟨s.val + 1 + i.val, by omega⟩ ⟨s.val + 1 + j.val, by omega⟩ := by
  rfl

/-- Coupling vector `a_R(ω)` linking the resonating subsystem to the target mass `m_s`. -/
noncomputable def MassSpringChain.resonatingCoupling {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) : Fin s.val → ℂ :=
  fun i ↦ P.dynamicStiffness ω ⟨i.val, lt_trans i.isLt s.isLt⟩ s

@[simp]
theorem MassSpringChain.resonatingCoupling_apply {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (i : Fin s.val) :
    P.resonatingCoupling s ω i = P.dynamicStiffness ω ⟨i.val, lt_trans i.isLt s.isLt⟩ s := by
  rfl

/-- Coupling vector `a_V(ω)` linking the vibrating subsystem to the target mass `m_s`. -/
noncomputable def MassSpringChain.vibratingCoupling {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) : Fin (d - 1 - s.val) → ℂ :=
  fun j ↦ P.dynamicStiffness ω ⟨s.val + 1 + j.val, by omega⟩ s

@[simp]
theorem MassSpringChain.vibratingCoupling_apply {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (j : Fin (d - 1 - s.val)) :
    P.vibratingCoupling s ω j = P.dynamicStiffness ω ⟨s.val + 1 + j.val, by omega⟩ s := by
  rfl

/-- Diagonal dynamic stiffness entry `a_{s,s}(ω)` of the target mass `m_s`. -/
noncomputable def MassSpringChain.targetDiagEntry {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) : ℂ :=
  P.dynamicStiffness ω s s

@[simp]
theorem MassSpringChain.targetDiagEntry_apply {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) :
    P.targetDiagEntry s ω = P.dynamicStiffness ω s s := by
  rfl

/-- Resonating-subsystem absorber input vector `D_a`. -/
def resonatingInput (R : Type*) [Zero R] [One R] {d : ℕ} (p s : Fin d) : Fin s.val → R :=
  fun i ↦ if i.val = p.val then 1 else 0

@[simp]
theorem resonatingInput_apply (R : Type*) [Zero R] [One R] {d : ℕ} (p s : Fin d) (i : Fin s.val) :
    resonatingInput R p s i = if i.val = p.val then 1 else 0 := by
  rfl

/-- Vibrating-subsystem disturbance input vector `D_d`. -/
def vibratingInput (R : Type*) [Zero R] [One R] (d : ℕ) (s : Fin d) :
    Fin (d - 1 - s.val) → R :=
  fun j ↦ if j.val + 1 = d - 1 - s.val then 1 else 0

@[simp]
theorem vibratingInput_apply (R : Type*) [Zero R] [One R] {d : ℕ} (s : Fin d)
    (j : Fin (d - 1 - s.val)) :
    vibratingInput R d s j = if j.val + 1 = d - 1 - s.val then 1 else 0 := by
  rfl

/-- Scalar transfer coupling `a_R(ω)ᵀ A_R(ω)⁻¹ D_a` from absorber force `f⃗_a` to target mass
force balance. -/
noncomputable def MassSpringChain.resonatingTransfer {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) : ℂ :=
  dotProduct (P.resonatingCoupling s ω) ((P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s)

theorem MassSpringChain.resonatingTransfer_def {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) :
    P.resonatingTransfer p s ω =
      dotProduct (P.resonatingCoupling s ω) ((P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s) := by
  rfl

/-- Scalar transfer coupling `a_V(ω)ᵀ A_V(ω)⁻¹ D_d` from disturbance force `f⃗_d` to target mass
force balance when `s < d - 1`. -/
noncomputable def MassSpringChain.vibratingTransfer {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) : ℂ :=
  dotProduct (P.vibratingCoupling s ω) ((P.vibratingDSM s ω)⁻¹ *ᵥ vibratingInput ℂ d s)

theorem MassSpringChain.vibratingTransfer_def {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) :
    P.vibratingTransfer s ω =
      dotProduct (P.vibratingCoupling s ω) ((P.vibratingDSM s ω)⁻¹ *ᵥ vibratingInput ℂ d s) := by
  rfl

/-- Required total absorber link force phasor `f⃗_a = -(a_Vᵀ A_V⁻¹ D_d)(a_Rᵀ A_R⁻¹ D_a)⁻¹ f⃗_d`
in the interior non-collocated case `p < s < d - 1` (`1 ≤ p < s < d` in 1-based indexing). -/
noncomputable def stoppedAbsorberForceNormal {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℂ :=
  -(P.vibratingTransfer s ω) * (P.resonatingTransfer p s ω)⁻¹ * fdVec

theorem stoppedAbsorberForceNormal_def {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    stoppedAbsorberForceNormal P p s ω fdVec =
      -(P.vibratingTransfer s ω) * (P.resonatingTransfer p s ω)⁻¹ * fdVec := by
  rfl

/-- Required total absorber link force phasor `f⃗_a = (a_Rᵀ A_R⁻¹ D_a)⁻¹ f⃗_d` in the marginal
case `p < s = d - 1` (`1 ≤ p < s = d` in 1-based indexing). -/
noncomputable def stoppedAbsorberForceMarginal {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℂ :=
  (P.resonatingTransfer p s ω)⁻¹ * fdVec

theorem stoppedAbsorberForceMarginal_def {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    stoppedAbsorberForceMarginal P p s ω fdVec =
      (P.resonatingTransfer p s ω)⁻¹ * fdVec := by
  rfl

/-- Unified target-stage absorber link force phasor combining the normal (`s.val + 1 < d`) and
marginal (`s.val + 1 = d`) regimes. -/
noncomputable def stoppedAbsorberForce {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℂ :=
  if s.val + 1 < d then stoppedAbsorberForceNormal P p s ω fdVec
  else stoppedAbsorberForceMarginal P p s ω fdVec

theorem stoppedAbsorberForce_def {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    stoppedAbsorberForce P p s ω fdVec =
      if s.val + 1 < d then stoppedAbsorberForceNormal P p s ω fdVec
      else stoppedAbsorberForceMarginal P p s ω fdVec := by
  rfl

/-! ### Link Elastic Potential Energies and Extended Basis Vectors -/

/-- Extended standard basis vector `e_m ∈ R^d` for `0 ≤ m ≤ d + 1`, equal to `0` at the left base
`m = 0` and right base `m = d + 1`, and to the `(m - 1)`-th coordinate vector for `1 ≤ m ≤ d`. -/
def extendedBasis (R : Type*) [Zero R] [One R] (d m : ℕ) : Fin d → R :=
  fun i ↦ if i.val + 1 = m then 1 else 0

@[simp]
theorem extendedBasis_apply (R : Type*) [Zero R] [One R] {d : ℕ} (m : ℕ) (i : Fin d) :
    extendedBasis R d m i = if i.val + 1 = m then 1 else 0 := by
  rfl

/-- Extended resonating-subsystem basis vector `e_{r,m} ∈ R^{s.val}`, equal to `0` at `m = 0` and
`m = s.val + 1`, and to the `(m - 1)`-th coordinate vector for `1 ≤ m ≤ s.val`. -/
def resonatingExtendedBasis (R : Type*) [Zero R] [One R] {d : ℕ} (s : Fin d) (m : ℕ) :
    Fin s.val → R :=
  fun i ↦ if i.val + 1 = m then 1 else 0

@[simp]
theorem resonatingExtendedBasis_apply (R : Type*) [Zero R] [One R] {d : ℕ}
    (s : Fin d) (m : ℕ) (i : Fin s.val) :
    resonatingExtendedBasis R s m i = if i.val + 1 = m then 1 else 0 := by
  rfl

/-- Extended vibrating-subsystem basis vector `e_{v,m} ∈ R^{d - 1 - s.val}`, equal to `0` at the
target boundary `m = s.val + 1` and right base `m = d + 1`, and to the `(m - s.val - 2)`-th
coordinate vector for `s.val + 2 ≤ m ≤ d`. -/
def vibratingExtendedBasis (R : Type*) [Zero R] [One R] {d : ℕ} (s : Fin d) (m : ℕ) :
    Fin (d - 1 - s.val) → R :=
  fun j ↦ if s.val + 2 + j.val = m then 1 else 0

@[simp]
theorem vibratingExtendedBasis_apply (R : Type*) [Zero R] [One R] {d : ℕ}
    (s : Fin d) (m : ℕ) (j : Fin (d - 1 - s.val)) :
    vibratingExtendedBasis R s m j = if s.val + 2 + j.val = m then 1 else 0 := by
  rfl

/-- Relative displacement `Δx_ℓ = x_ℓ - x_{ℓ-1}` across link `ℓ : Fin (d + 1)`, with rigid-base
boundary displacements `x_{-1} = 0` and `x_d = 0`. -/
def linkExtension {R : Type*} [AddGroup R] {d : ℕ} (x : Fin d → R) (ℓ : Fin (d + 1)) : R :=
  (if h : ℓ.val < d then x ⟨ℓ.val, h⟩ else 0) -
    (if h : 0 < ℓ.val then x ⟨ℓ.val - 1, by omega⟩ else 0)

theorem linkExtension_def {R : Type*} [AddGroup R] {d : ℕ} (x : Fin d → R) (ℓ : Fin (d + 1)) :
    linkExtension x ℓ =
      (if h : ℓ.val < d then x ⟨ℓ.val, h⟩ else 0) -
        (if h : 0 < ℓ.val then x ⟨ℓ.val - 1, by omega⟩ else 0) := by
  rfl

/-- Instantaneous elastic potential energy `W_ℓ(t) = (1/2) k_ℓ (Δx_ℓ(t))²` in link `ℓ`. -/
noncomputable def linkElasticEnergy {d : ℕ}
    (P : MassSpringChain d) (x : ℝ → Fin d → ℝ) (ℓ : Fin (d + 1)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * P.stiffness ℓ * (linkExtension (x t) ℓ) ^ 2

theorem linkElasticEnergy_def {d : ℕ}
    (P : MassSpringChain d) (x : ℝ → Fin d → ℝ) (ℓ : Fin (d + 1)) (t : ℝ) :
    linkElasticEnergy P x ℓ t = (1 / 2 : ℝ) * P.stiffness ℓ * (linkExtension (x t) ℓ) ^ 2 := by
  rfl

/-- Time-average elastic potential energy `W̄_{ℓ,mean} = (1/4) k_ℓ ‖Δx⃗_ℓ‖²` in link `ℓ`. -/
noncomputable def linkEnergyMean {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) : ℝ :=
  (1 / 4 : ℝ) * P.stiffness ℓ * ‖linkExtension xVec ℓ‖ ^ 2

theorem linkEnergyMean_def {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) :
    linkEnergyMean P xVec ℓ = (1 / 4 : ℝ) * P.stiffness ℓ * ‖linkExtension xVec ℓ‖ ^ 2 := by
  rfl

/-- Double-frequency complex phasor `W⃗_ℓ = (1/4) k_ℓ (Δx⃗_ℓ)²` of elastic energy in link `ℓ`. -/
noncomputable def linkEnergyPhasor {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) : ℂ :=
  ((1 / 4 : ℝ) * P.stiffness ℓ : ℂ) * (linkExtension xVec ℓ) ^ 2

theorem linkEnergyPhasor_def {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) :
    linkEnergyPhasor P xVec ℓ = ((1 / 4 : ℝ) * P.stiffness ℓ : ℂ) * (linkExtension xVec ℓ) ^ 2 := by
  rfl

/-- Maximal elastic potential energy `W_{ℓ,max} = (1/2) k_ℓ ‖Δx⃗_ℓ‖²` in link `ℓ`. -/
noncomputable def linkEnergyMax {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) : ℝ :=
  (1 / 2 : ℝ) * P.stiffness ℓ * ‖linkExtension xVec ℓ‖ ^ 2

theorem linkEnergyMax_def {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) :
    linkEnergyMax P xVec ℓ = (1 / 2 : ℝ) * P.stiffness ℓ * ‖linkExtension xVec ℓ‖ ^ 2 := by
  rfl

/-! ### Delayed Resonator Synthesis, Absorber Link Energy, and Actuation Power -/

/-- Scalar receptance entry `e_{r,p}ᵀ A_R(ω)⁻¹ D_a` of the resonating subsystem at the absorber
attachment mass `m_p`. -/
noncomputable def MassSpringChain.absorberAttachmentReceptance {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) : ℂ :=
  dotProduct (resonatingExtendedBasis ℂ s (p.val + 1))
    ((P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s)

theorem MassSpringChain.absorberAttachmentReceptance_def {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) :
    P.absorberAttachmentReceptance p s ω =
      dotProduct (resonatingExtendedBasis ℂ s (p.val + 1))
        ((P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s) := by
  rfl

/-- Complex delayed-resonator synthesis quantity
`Q(ω) = -m_a ω² [1 - (i ω c_a + k_a)(e_{r,p}ᵀ A_R(ω)⁻¹ D_a + 1/(m_a ω²))]`. -/
noncomputable def drTransferQ {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) : ℂ :=
  -((R.mass : ℂ) * (ω : ℂ) ^ 2) *
    (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
      (P.absorberAttachmentReceptance p s ω + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)))

theorem drTransferQ_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) :
    drTransferQ P R p s ω =
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) *
        (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
          (P.absorberAttachmentReceptance p s ω + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2))) := by
  rfl

/-- Newtonian action-reaction counterpart of `Q(ω)` when the absorber link reaction acts with
sign `-B_a` on `m_p` and `+1` on `m_a`:
`Q_phys(ω) = -m_a ω² [1 - (i ω c_a + k_a)(-e_{r,p}ᵀ A_R(ω)⁻¹ D_a + 1/(m_a ω²))]`. -/
noncomputable def drTransferQActionReaction {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) : ℂ :=
  -((R.mass : ℂ) * (ω : ℂ) ^ 2) *
    (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
      (-P.absorberAttachmentReceptance p s ω + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)))

theorem drTransferQActionReaction_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) :
    drTransferQActionReaction P R p s ω =
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) *
        (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
          (-P.absorberAttachmentReceptance p s ω + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2))) := by
  rfl

/-- Positive feedback gain branch `g⁺ = ‖Q‖`. -/
noncomputable def drGainPlus (Q : ℂ) : ℝ :=
  ‖Q‖

@[simp]
theorem drGainPlus_apply (Q : ℂ) : drGainPlus Q = ‖Q‖ := by
  rfl

/-- Delay branch `τ⁺_k = (-arg Q + 2 k π) / ω` associated with `g⁺`. -/
noncomputable def drDelayPlus (Q : ℂ) (ω : ℝ) (k : ℤ) : ℝ :=
  (-Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω

theorem drDelayPlus_def (Q : ℂ) (ω : ℝ) (k : ℤ) :
    drDelayPlus Q ω k = (-Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω := by
  rfl

/-- Negative feedback gain branch `g⁻ = -‖Q‖`. -/
noncomputable def drGainMinus (Q : ℂ) : ℝ :=
  -‖Q‖

@[simp]
theorem drGainMinus_apply (Q : ℂ) : drGainMinus Q = -‖Q‖ := by
  rfl

/-- Delay branch `τ⁻_k = (π - arg Q + 2 k π) / ω` associated with `g⁻`. -/
noncomputable def drDelayMinus (Q : ℂ) (ω : ℝ) (k : ℤ) : ℝ :=
  (Real.pi - Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω

theorem drDelayMinus_def (Q : ℂ) (ω : ℝ) (k : ℤ) :
    drDelayMinus Q ω k = (Real.pi - Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω := by
  rfl

/-- Membership of `(g, τ)` in the union of the positive-gain and negative-gain delayed resonator
branch families for complex target `Q` at frequency `ω`. -/
def IsInDrBranchSet (Q : ℂ) (ω g τ : ℝ) : Prop :=
  (∃ k : ℤ, g = drGainPlus Q ∧ τ = drDelayPlus Q ω k) ∨
    (∃ k : ℤ, g = drGainMinus Q ∧ τ = drDelayMinus Q ω k)

@[simp]
theorem isInDrBranchSet_iff (Q : ℂ) (ω g τ : ℝ) :
    IsInDrBranchSet Q ω g τ ↔
      (∃ k : ℤ, g = drGainPlus Q ∧ τ = drDelayPlus Q ω k) ∨
        (∃ k : ℤ, g = drGainMinus Q ∧ τ = drDelayMinus Q ω k) :=
  Iff.rfl

/-- Canonical gain-delay pair `(g, τ)` achieving the smallest nonnegative delay `τ ≥ 0` among all
branches: `(g⁻, τ⁻_0)` when `0 < arg Q`, and `(g⁺, τ⁺_0)` when `arg Q ≤ 0`. -/
noncomputable def drMinDelayPair (Q : ℂ) (ω : ℝ) : ℝ × ℝ :=
  if 0 < Complex.arg Q then (drGainMinus Q, drDelayMinus Q ω 0)
  else (drGainPlus Q, drDelayPlus Q ω 0)

theorem drMinDelayPair_def (Q : ℂ) (ω : ℝ) :
    drMinDelayPair Q ω =
      if 0 < Complex.arg Q then (drGainMinus Q, drDelayMinus Q ω 0)
      else (drGainPlus Q, drDelayPlus Q ω 0) := by
  rfl

/-- Instantaneous elastic potential energy `W_a(t) = (1/2) k_a (x_a(t) - x_p(t))²` in the
absorber's link. -/
noncomputable def absorberLinkEnergy (R : DelayedResonator) (xa xp : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R.stiffness * (xa t - xp t) ^ 2

theorem absorberLinkEnergy_def (R : DelayedResonator) (xa xp : ℝ → ℝ) (t : ℝ) :
    absorberLinkEnergy R xa xp t = (1 / 2 : ℝ) * R.stiffness * (xa t - xp t) ^ 2 := by
  rfl

/-- Mean elastic potential energy `W̄_{a,mean} = (1/4) k_a ‖x⃗_a - x⃗_p‖²` in the absorber link. -/
noncomputable def absorberLinkEnergyMean (R : DelayedResonator) (xaVec xpVec : ℂ) : ℝ :=
  (1 / 4 : ℝ) * R.stiffness * ‖xaVec - xpVec‖ ^ 2

theorem absorberLinkEnergyMean_def (R : DelayedResonator) (xaVec xpVec : ℂ) :
    absorberLinkEnergyMean R xaVec xpVec = (1 / 4 : ℝ) * R.stiffness * ‖xaVec - xpVec‖ ^ 2 := by
  rfl

/-- Double-frequency complex phasor `W⃗_a = (1/4) k_a (x⃗_a - x⃗_p)²` of absorber link energy. -/
noncomputable def absorberLinkEnergyPhasor (R : DelayedResonator) (xaVec xpVec : ℂ) : ℂ :=
  ((1 / 4 : ℝ) * R.stiffness : ℂ) * (xaVec - xpVec) ^ 2

theorem absorberLinkEnergyPhasor_def (R : DelayedResonator) (xaVec xpVec : ℂ) :
    absorberLinkEnergyPhasor R xaVec xpVec =
      ((1 / 4 : ℝ) * R.stiffness : ℂ) * (xaVec - xpVec) ^ 2 := by
  rfl

/-- Maximal elastic potential energy `W_{a,max} = (1/2) k_a ‖x⃗_a - x⃗_p‖²` in the absorber link. -/
noncomputable def absorberLinkEnergyMax (R : DelayedResonator) (xaVec xpVec : ℂ) : ℝ :=
  (1 / 2 : ℝ) * R.stiffness * ‖xaVec - xpVec‖ ^ 2

theorem absorberLinkEnergyMax_def (R : DelayedResonator) (xaVec xpVec : ℂ) :
    absorberLinkEnergyMax R xaVec xpVec = (1 / 2 : ℝ) * R.stiffness * ‖xaVec - xpVec‖ ^ 2 := by
  rfl

/-- Instantaneous resonator actuation power `p(t) = u(t)(x'_p(t) - x'_a(t))`. -/
noncomputable def actuationPower (u xp xa : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * (deriv xp t - deriv xa t)

theorem actuationPower_def (u xp xa : ℝ → ℝ) (t : ℝ) :
    actuationPower u xp xa t = u t * (deriv xp t - deriv xa t) := by
  rfl

/-- Time-average actuation power `p̄_{mean} = (1/2) Re(i ω conj(u⃗)(x⃗_p - x⃗_a))`. -/
noncomputable def actuationPowerMean (ω : ℝ) (uVec xpVec xaVec : ℂ) : ℝ :=
  (1 / 2 : ℝ) * (Complex.I * (ω : ℂ) * conj uVec * (xpVec - xaVec)).re

theorem actuationPowerMean_def (ω : ℝ) (uVec xpVec xaVec : ℂ) :
    actuationPowerMean ω uVec xpVec xaVec =
      (1 / 2 : ℝ) * (Complex.I * (ω : ℂ) * conj uVec * (xpVec - xaVec)).re := by
  rfl

/-- Double-frequency complex power phasor `p⃗ = (1/2) i ω u⃗ (x⃗_p - x⃗_a)`. -/
noncomputable def actuationPowerPhasor (ω : ℝ) (uVec xpVec xaVec : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * Complex.I * (ω : ℂ) * uVec * (xpVec - xaVec)

theorem actuationPowerPhasor_def (ω : ℝ) (uVec xpVec xaVec : ℂ) :
    actuationPowerPhasor ω uVec xpVec xaVec =
      ((1 / 2 : ℝ) : ℂ) * Complex.I * (ω : ℂ) * uVec * (xpVec - xaVec) := by
  rfl

/-- Oscillating actuation power amplitude `p̄ = (1/2) ω ‖u⃗ (x⃗_p - x⃗_a)‖`. -/
noncomputable def actuationPowerAmp (ω : ℝ) (uVec xpVec xaVec : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ω * ‖uVec * (xpVec - xaVec)‖

theorem actuationPowerAmp_def (ω : ℝ) (uVec xpVec xaVec : ℂ) :
    actuationPowerAmp ω uVec xpVec xaVec = (1 / 2 : ℝ) * ω * ‖uVec * (xpVec - xaVec)‖ := by
  rfl

/-- Peak steady-state actuation power `P_{max} = max(|p̄ + p̄_{mean}|, |p̄ - p̄_{mean}|)`. -/
noncomputable def actuationPowerMax (ω : ℝ) (uVec xpVec xaVec : ℂ) : ℝ :=
  max |actuationPowerAmp ω uVec xpVec xaVec + actuationPowerMean ω uVec xpVec xaVec|
    |actuationPowerAmp ω uVec xpVec xaVec - actuationPowerMean ω uVec xpVec xaVec|

theorem actuationPowerMax_def (ω : ℝ) (uVec xpVec xaVec : ℂ) :
    actuationPowerMax ω uVec xpVec xaVec =
      max |actuationPowerAmp ω uVec xpVec xaVec + actuationPowerMean ω uVec xpVec xaVec|
        |actuationPowerAmp ω uVec xpVec xaVec - actuationPowerMean ω uVec xpVec xaVec| := by
  rfl

end Papers.arxiv_2505_23608
