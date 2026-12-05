module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parham Oveissi, Ankit Goel, "Model-free
   Dynamic Mode Adaptive Control using Matrix RLS", arXiv:2505.11844 (v1),
   https://arxiv.org/abs/2505.11844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic

/-!
# Benchmark Dynamical Systems for Dynamic Mode Adaptive Control

This module formalizes the four continuous-time and spatially discretized benchmark dynamical
systems studied in the numerical examples of Parham Oveissi and Ankit Goel, *Model-free Dynamic
Mode Adaptive Control using Matrix RLS* (`arXiv:2505.11844v1`), together with their state-space
representations, energy and Lyapunov stability properties, discrete-time sampled measurement and
output maps, and nominal Dynamic Mode Adaptive Control (DMAC) hyperparameter configurations.

## Main declarations

* **Mass-Damper-Spring (MCK) system**:
  * `IsMCKSolution`: continuous-time trajectory predicate for $m \ddot{q} + c \dot{q} + k q = u$.
  * `mckVectorField`: first-order state-space vector field on $\mathbb{R}^2$.
  * `mckMeasuredState`, `mckOutput`: sampled DMAC state and output signals at period
    $T_{\mathrm{s}}$.
  * `mckEnergy`, `hasDerivAt_mckEnergy`, `antitone_mckEnergy_unforced`: mechanical energy and
    power dissipation along trajectories.
  * `mckNominalM`, `mckNominalC`, `mckNominalK`, `mckNominalTs`, `mckNominalLambda`,
    `mckNominalRTheta`, `mckNominalR1`, `mckNominalR2`: nominal physical and DMAC parameters.
* **Connected 3-mass spring system**:
  * `threeMassForce1`, `threeMassForce2`, `threeMassForce3`, `threeMassStiffnessMatrix`: restoring
    forces and symmetric tridiagonal stiffness matrix $K \in \mathbb{R}^{3 \times 3}$.
  * `threeMassForces_eq_mulVec`: vector equation of motion $K q + [u, 0, 0]^{\mathrm{T}}$.
  * `IsThreeMassSolution`: continuous-time trajectory predicate for the three-mass system.
  * `threeMassPotentialEnergy`, `threeMassTotalEnergy`, `threeMassPotentialEnergy_eq_quadratic`:
    spring potential energy, total mechanical energy, and quadratic-form identity
    $U(q) = -\frac{1}{2} q^{\mathrm{T}} K q$.
  * `neg_threeMassStiffnessMatrix_posDef`, `threeMassTotalEnergy_eq_zero_iff`: positive
    definiteness of $-K$ and strict positive definiteness of the total energy Lyapunov function.
  * `hasDerivAt_threeMassTotalEnergy`, `threeMassTotalEnergy_conserved_unforced`,
    `threeMass_position_sq_le_of_unforced`, `threeMass_velocity_sq_le_of_unforced`: exact energy
    conservation and uniform componentwise Lyapunov stability bounds in the unforced undamped
    system.
  * `threeMassMeasuredState`, `threeMassOutput`: partial-state DMAC measurement vector
    $\xi_k = [q_1(k T_{\mathrm{s}}), q_3(k T_{\mathrm{s}}), \dot{q}_1(k T_{\mathrm{s}})]^\mathrm{T}$
    and output $y_k = q_3(k T_{\mathrm{s}})$.
* **Van der Pol oscillator**:
  * `IsVDPSolution`, `vdpVectorField`: second-order differential equation
    $\ddot{q} - \mu (1 - q^2) \dot{q} + q = u$ and first-order vector field.
  * `vdpEnergy`, `hasDerivAt_vdpEnergy`, `vdp_power_pos_of_abs_lt_one`,
    `vdp_power_neg_of_one_lt_abs`: harmonic energy rate showing energy injection for $|q| < 1$
    and dissipation for $|q| > 1$.
  * `vdpMeasuredState`, `vdpOutput` and nominal DMAC parameters.
* **One-dimensional Burgers' equation and periodic central-difference semi-discretization**:
  * `burgersDeltaX`, `burgersNode`: uniform spatial grid step $\Delta x = 2\pi / (N - 1)$ and
    nodes $x_i = (i - 1)\Delta x$ on $[0, 2\pi]$.
  * `periodicNext`, `periodicPrev`, `periodicNextEquiv`: periodic boundary index wrap-around on
    `Fin N`.
  * `burgersCentralDiff1`, `burgersCentralDiff2`, `burgersSemiDiscreteRHS`: central-difference
    first and second spatial derivative operators and semi-discrete Burgers' vector field.
  * `sum_burgersCentralDiff1_eq_zero`, `sum_burgersCentralDiff2_eq_zero`,
    `sum_mul_burgersCentralDiff2_eq`, `sum_mul_burgersCentralDiff2_nonpos`: discrete conservation
    and Dirichlet energy dissipation identities under periodic boundary conditions.
  * `burgersSensorIndices`, `burgersMeasuredState`, `burgersOutput`, `burgersControlInput`:
    sparse 7-sensor DMAC measurement configuration, 61st-node output, and 55th-node actuator on
    the 100-node grid.

## Source correspondence

* Section III-A, equation `\eqref{eq:MCK}` and lines 533–637: `IsMCKSolution`, `mckVectorField`,
  `mckMeasuredState`, `mckOutput`, `mckEnergy`, `hasDerivAt_mckEnergy`, and `mckNominal*`.
* Section III-B, equations `\eqref{eq:3Meq1}`–`\eqref{eq:3Meq3}`, Figure `\ref{fig:MassSpring}`,
  and lines 681–866: `threeMassForce1`, `threeMassForce2`, `threeMassForce3`,
  `threeMassStiffnessMatrix`, `IsThreeMassSolution`, `threeMassPotentialEnergy`,
  `threeMassTotalEnergy`, `neg_threeMassStiffnessMatrix_posDef`,
  `hasDerivAt_threeMassTotalEnergy`, `threeMassTotalEnergy_conserved_unforced`,
  `threeMassMeasuredState`, `threeMassOutput`, and `threeMassNominal*`.
* Section III-C, equation `\eqref{eq:VDP_ODE}` and lines 1009–1064: `IsVDPSolution`,
  `vdpVectorField`, `vdpEnergy`, `hasDerivAt_vdpEnergy`, `vdpMeasuredState`, `vdpOutput`, and
  `vdpNominal*`.
* Section III-D, equations `\eqref{eq:Burgers_PDE}`, `\eqref{eq:discretizedODE}`, and
  lines 1068–1189: `burgersDeltaX`, `burgersNode`, `periodicNextEquiv`, `burgersCentralDiff1`,
  `burgersCentralDiff2`, `burgersSemiDiscreteRHS`, `sum_burgersCentralDiff1_eq_zero`,
  `sum_burgersCentralDiff2_eq_zero`, `sum_mul_burgersCentralDiff2_eq`, `burgersSensorIndices`,
  `burgersMeasuredState`, `burgersOutput`, `burgersControlInput`, and `burgersNominal*`.
-/

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace Papers.arxiv_2505_11844

private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * f') t := by
  have h : HasDerivAt (fun s ↦ f s * f s) (f' * f t + f t * f') t := hf.mul hf
  convert h using 1
  · ext s
    ring
  · ring

private theorem posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_one.smul c
  · change 0 < x ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x)
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hne : x ⬝ᵥ x ≠ 0 := dotProduct_self_eq_zero.not.mpr hx
    exact mul_pos hc (lt_of_le_of_ne' hnonneg hne)

private theorem posDef_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  simpa using posDef_smul_one (n := n) one_pos

/-! ### Mass-Damper-Spring (MCK) System -/

/-- A pair of trajectories `(q, dq)` with control input `u` satisfies the mass-damper-spring
differential equation $m \ddot{q}(t) + c \dot{q}(t) + k q(t) = u(t)$ for all $t \in \mathbb{R}$. -/
def IsMCKSolution (m c k : ℝ) (q dq u : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt q (dq t) t) ∧
    ∀ t, ∃ ddq, HasDerivAt dq ddq t ∧ m * ddq + c * dq t + k * q t = u t

theorem isMCKSolution_def (m c k : ℝ) (q dq u : ℝ → ℝ) :
    IsMCKSolution m c k q dq u =
      ((∀ t, HasDerivAt q (dq t) t) ∧
        ∀ t, ∃ ddq, HasDerivAt dq ddq t ∧ m * ddq + c * dq t + k * q t = u t) :=
  rfl

@[simp, grind =]
theorem isMCKSolution_iff (m c k : ℝ) (q dq u : ℝ → ℝ) :
    IsMCKSolution m c k q dq u ↔
      (∀ t, HasDerivAt q (dq t) t) ∧
        ∀ t, ∃ ddq, HasDerivAt dq ddq t ∧ m * ddq + c * dq t + k * q t = u t :=
  Iff.rfl

/-- First-order state-space vector field for the mass-damper-spring system with state
$x = [q, \dot{q}]^{\mathrm{T}} \in \mathbb{R}^2$ and control input $u \in \mathbb{R}$. -/
noncomputable def mckVectorField (m c k : ℝ) (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![x 1, -(k / m) * x 0 - (c / m) * x 1 + (1 / m) * u]

theorem mckVectorField_def (m c k : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    mckVectorField m c k x u = ![x 1, -(k / m) * x 0 - (c / m) * x 1 + (1 / m) * u] :=
  rfl

@[simp, grind =]
theorem mckVectorField_apply_zero (m c k : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    mckVectorField m c k x u 0 = x 1 :=
  rfl

@[simp, grind =]
theorem mckVectorField_apply_one (m c k : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    mckVectorField m c k x u 1 = -(k / m) * x 0 - (c / m) * x 1 + (1 / m) * u :=
  rfl

/-- For nonzero mass $m \neq 0$, the first-order state-space equation
$\dot{x} = f_{\mathrm{MCK}}(x, u)$ at $x = [q, \dot{q}]^{\mathrm{T}}$ is equivalent to the
kinematic relation $\dot{x}_0 = \dot{q}$ and the second-order balance
$m \dot{x}_1 + c \dot{q} + k q = u$. -/
theorem mckVectorField_eq_iff {m c k q dq u : ℝ} (hm : m ≠ 0) (dx : Fin 2 → ℝ) :
    dx = mckVectorField m c k ![q, dq] u ↔
      dx 0 = dq ∧ m * dx 1 + c * dq + k * q = u := by
  constructor
  · intro h
    have h0 : dx 0 = dq := by
      simpa [mckVectorField] using congrFun h 0
    have h1 : dx 1 = -(k / m) * q - (c / m) * dq + (1 / m) * u := by
      simpa [mckVectorField] using congrFun h 1
    refine ⟨h0, ?_⟩
    rw [h1]
    field_simp [hm]
    ring
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa [mckVectorField] using h0
    · simp only [Fin.mk_one, mckVectorField_apply_one, cons_val_zero, cons_val_one,
        cons_val_fin_one]
      have hu : u = m * dx 1 + c * dq + k * q := h1.symm
      rw [hu]
      field_simp [hm]
      ring

/-- Sampled state vector $\xi_k = [q(k T_{\mathrm{s}}), \dot{q}(k T_{\mathrm{s}})]^{\mathrm{T}}$
used by DMAC for the mass-damper-spring system at sampling step $k \in \mathbb{N}$. -/
def mckMeasuredState (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![q (k * T_s), dq (k * T_s)]

theorem mckMeasuredState_def (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) :
    mckMeasuredState T_s q dq k = ![q (k * T_s), dq (k * T_s)] :=
  rfl

@[simp, grind =]
theorem mckMeasuredState_apply_zero (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) :
    mckMeasuredState T_s q dq k 0 = q (k * T_s) :=
  rfl

@[simp, grind =]
theorem mckMeasuredState_apply_one (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) :
    mckMeasuredState T_s q dq k 1 = dq (k * T_s) :=
  rfl

/-- Sampled position output $y_k = q(k T_{\mathrm{s}})$ of the mass-damper-spring system. -/
def mckOutput (T_s : ℝ) (q : ℝ → ℝ) (k : ℕ) : ℝ :=
  q (k * T_s)

theorem mckOutput_def (T_s : ℝ) (q : ℝ → ℝ) (k : ℕ) :
    mckOutput T_s q k = q (k * T_s) :=
  rfl

/-- The sampled position output $y_k$ of the mass-damper-spring system coincides with the first
component of the DMAC measured state vector $\xi_k$. -/
theorem mckOutput_eq_measuredState_zero (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) :
    mckOutput T_s q k = mckMeasuredState T_s q dq k 0 :=
  rfl

/-- Mechanical energy $E(q, \dot{q}) = \frac{1}{2} m \dot{q}^2 + \frac{1}{2} k q^2$ of the
mass-damper-spring system. -/
noncomputable def mckEnergy (m k : ℝ) (q dq : ℝ) : ℝ :=
  (1 / 2) * m * dq ^ 2 + (1 / 2) * k * q ^ 2

theorem mckEnergy_def (m k : ℝ) (q dq : ℝ) :
    mckEnergy m k q dq = (1 / 2) * m * dq ^ 2 + (1 / 2) * k * q ^ 2 :=
  rfl

/-- For nonnegative mass and stiffness, the mechanical energy of the mass-damper-spring system is
nonnegative. -/
theorem mckEnergy_nonneg {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (q dq : ℝ) :
    0 ≤ mckEnergy m k q dq := by
  unfold mckEnergy
  positivity

/-- For positive mass and stiffness, the mechanical energy of the mass-damper-spring system
vanishes if and only if both position and velocity vanish. -/
theorem mckEnergy_eq_zero_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (q dq : ℝ) :
    mckEnergy m k q dq = 0 ↔ q = 0 ∧ dq = 0 := by
  unfold mckEnergy
  constructor
  · intro h
    have hq : q ^ 2 = 0 := by
      nlinarith [sq_nonneg q, sq_nonneg dq]
    have hdq : dq ^ 2 = 0 := by
      nlinarith [sq_nonneg q, sq_nonneg dq]
    exact ⟨sq_eq_zero_iff.mp hq, sq_eq_zero_iff.mp hdq⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Power balance along any trajectory of the mass-damper-spring system:
$\frac{\mathrm{d}}{\mathrm{d}t} E(q(t), \dot{q}(t)) = -c \dot{q}(t)^2 + \dot{q}(t) u(t)$. -/
theorem hasDerivAt_mckEnergy {m c k : ℝ} {q dq u : ℝ → ℝ}
    (hsol : IsMCKSolution m c k q dq u) (t : ℝ) :
    HasDerivAt (fun s ↦ mckEnergy m k (q s) (dq s))
      (-c * (dq t) ^ 2 + dq t * u t) t := by
  rcases hsol with ⟨hq, hdq⟩
  rcases hdq t with ⟨ddq, hddq, heq⟩
  have h1 : HasDerivAt (fun s ↦ (1 / 2) * m * (dq s) ^ 2)
      ((1 / 2) * m * (2 * dq t * ddq)) t :=
    (hasDerivAt_sq hddq).const_mul ((1 / 2) * m)
  have h2 : HasDerivAt (fun s ↦ (1 / 2) * k * (q s) ^ 2)
      ((1 / 2) * k * (2 * q t * dq t)) t :=
    (hasDerivAt_sq (hq t)).const_mul ((1 / 2) * k)
  refine (h1.add h2).congr_deriv ?_
  have hu : u t = m * ddq + c * dq t + k * q t := heq.symm
  rw [hu]
  ring

/-- Along an unforced trajectory ($u = 0$) of the mass-damper-spring system with nonnegative
damping $c \ge 0$, the mechanical energy is nonincreasing in time. -/
theorem antitone_mckEnergy_unforced {m c k : ℝ} (hc : 0 ≤ c) {q dq : ℝ → ℝ}
    (hsol : IsMCKSolution m c k q dq (fun _ ↦ 0)) :
    Antitone (fun t ↦ mckEnergy m k (q t) (dq t)) := by
  refine antitone_of_hasDerivAt_nonpos
    (f' := fun t ↦ -c * (dq t) ^ 2 + dq t * 0) (fun t ↦ hasDerivAt_mckEnergy hsol t) ?_
  intro t
  simp only [Pi.zero_apply, mul_zero, add_zero]
  nlinarith [sq_nonneg (dq t)]

/-- Nominal mass $m = 1$ for the mass-damper-spring benchmark example. -/
def mckNominalM : ℝ := 1

/-- Nominal damping coefficient $c = 0.5$ for the mass-damper-spring benchmark example. -/
noncomputable def mckNominalC : ℝ := 1 / 2

/-- Nominal spring stiffness $k = 2$ for the mass-damper-spring benchmark example. -/
def mckNominalK : ℝ := 2

/-- Nominal sampling period $T_{\mathrm{s}} = 0.1$ seconds for the mass-damper-spring example. -/
noncomputable def mckNominalTs : ℝ := 1 / 10

/-- Nominal MRLS forgetting factor $\lambda = 0.995$ for the mass-damper-spring example. -/
noncomputable def mckNominalLambda : ℝ := 995 / 1000

/-- Nominal MRLS initial covariance matrix $R_\Theta = 10^2 I_3$ for the mass-damper-spring
example. -/
noncomputable def mckNominalRTheta : Matrix (Fin 3) (Fin 3) ℝ := (100 : ℝ) • 1

/-- Nominal FSFI state-weight matrix $R_1 = I_3$ for the mass-damper-spring example. -/
def mckNominalR1 : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Nominal FSFI control-weight scalar $R_2 = 1$ for the mass-damper-spring example. -/
def mckNominalR2 : ℝ := 1

/-- The nominal forgetting factor $\lambda = 0.995$ for the mass-damper-spring benchmark lies in
$(0, 1]$. -/
theorem mckNominalLambda_bounds : 0 < mckNominalLambda ∧ mckNominalLambda ≤ 1 := by
  unfold mckNominalLambda
  constructor <;> norm_num

/-- The nominal MRLS covariance matrix $R_\Theta = 100 I_3$ is symmetric positive definite. -/
theorem mckNominalRTheta_posDef : mckNominalRTheta.PosDef := by
  unfold mckNominalRTheta
  exact posDef_smul_one (by norm_num : (0 : ℝ) < 100)

/-- The nominal FSFI state-weight matrix $R_1 = I_3$ is symmetric positive definite. -/
theorem mckNominalR1_posDef : mckNominalR1.PosDef := by
  unfold mckNominalR1
  exact posDef_one

/-- The nominal FSFI control weight $R_2 = 1$ is strictly positive. -/
theorem mckNominalR2_pos : 0 < mckNominalR2 := by
  unfold mckNominalR2
  norm_num

/-! ### Connected 3-Mass Spring System -/

/-- Total horizontal force $-k q_1 + k (q_2 - q_1) + u$ acting on the first mass in the
series-connected three-mass spring system. -/
def threeMassForce1 (k q1 q2 u : ℝ) : ℝ :=
  -k * q1 + k * (q2 - q1) + u

theorem threeMassForce1_def (k q1 q2 u : ℝ) :
    threeMassForce1 k q1 q2 u = -k * q1 + k * (q2 - q1) + u :=
  rfl

/-- Total horizontal force $-k (q_2 - q_1) + k (q_3 - q_2)$ acting on the second mass in the
series-connected three-mass spring system. -/
def threeMassForce2 (k q1 q2 q3 : ℝ) : ℝ :=
  -k * (q2 - q1) + k * (q3 - q2)

theorem threeMassForce2_def (k q1 q2 q3 : ℝ) :
    threeMassForce2 k q1 q2 q3 = -k * (q2 - q1) + k * (q3 - q2) :=
  rfl

/-- Total horizontal force $-k (q_3 - q_2) + k (-q_3)$ acting on the third mass in the
series-connected three-mass spring system. -/
def threeMassForce3 (k q2 q3 : ℝ) : ℝ :=
  -k * (q3 - q2) + k * (-q3)

theorem threeMassForce3_def (k q2 q3 : ℝ) :
    threeMassForce3 k q2 q3 = -k * (q3 - q2) + k * (-q3) :=
  rfl

/-- Stiffness matrix
$$K = \begin{bmatrix} -2k & k & 0 \\ k & -2k & k \\ 0 & k & -2k \end{bmatrix}$$
of the series-connected three-mass spring system. -/
def threeMassStiffnessMatrix (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2 * k, k, 0], ![k, -2 * k, k], ![0, k, -2 * k]]

theorem threeMassStiffnessMatrix_def (k : ℝ) :
    threeMassStiffnessMatrix k =
      Matrix.of ![![-2 * k, k, 0], ![k, -2 * k, k], ![0, k, -2 * k]] :=
  rfl

/-- The stiffness matrix $K$ of the three-mass spring system is symmetric. -/
theorem threeMassStiffnessMatrix_isSymm (k : ℝ) :
    (threeMassStiffnessMatrix k).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The vector of forces acting on the three masses equals $K q + [u, 0, 0]^{\mathrm{T}}$. -/
theorem threeMassForces_eq_mulVec (k : ℝ) (q : Fin 3 → ℝ) (u : ℝ) :
    ![threeMassForce1 k (q 0) (q 1) u,
      threeMassForce2 k (q 0) (q 1) (q 2),
      threeMassForce3 k (q 1) (q 2)] =
      threeMassStiffnessMatrix k *ᵥ q + ![u, 0, 0] := by
  ext i
  fin_cases i <;>
    · simp [threeMassForce1, threeMassForce2, threeMassForce3, threeMassStiffnessMatrix,
        dotProduct, Fin.sum_univ_three]
      ring

/-- A pair of position and velocity trajectories `(q, dq)` in $\mathbb{R}^3$ with scalar control
input `u` satisfies the equations of motion of the connected three-mass system. -/
def IsThreeMassSolution (m k : ℝ) (q dq : ℝ → Fin 3 → ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ t i, HasDerivAt (fun s ↦ q s i) (dq t i) t) ∧
    ∀ t,
      (∃ ddq1, HasDerivAt (fun s ↦ dq s 0) ddq1 t ∧
        m * ddq1 = threeMassForce1 k (q t 0) (q t 1) (u t)) ∧
      (∃ ddq2, HasDerivAt (fun s ↦ dq s 1) ddq2 t ∧
        m * ddq2 = threeMassForce2 k (q t 0) (q t 1) (q t 2)) ∧
      (∃ ddq3, HasDerivAt (fun s ↦ dq s 2) ddq3 t ∧
        m * ddq3 = threeMassForce3 k (q t 1) (q t 2))

theorem isThreeMassSolution_def (m k : ℝ) (q dq : ℝ → Fin 3 → ℝ) (u : ℝ → ℝ) :
    IsThreeMassSolution m k q dq u =
      ((∀ t i, HasDerivAt (fun s ↦ q s i) (dq t i) t) ∧
        ∀ t,
          (∃ ddq1, HasDerivAt (fun s ↦ dq s 0) ddq1 t ∧
            m * ddq1 = threeMassForce1 k (q t 0) (q t 1) (u t)) ∧
          (∃ ddq2, HasDerivAt (fun s ↦ dq s 1) ddq2 t ∧
            m * ddq2 = threeMassForce2 k (q t 0) (q t 1) (q t 2)) ∧
          (∃ ddq3, HasDerivAt (fun s ↦ dq s 2) ddq3 t ∧
            m * ddq3 = threeMassForce3 k (q t 1) (q t 2))) :=
  rfl

@[simp, grind =]
theorem isThreeMassSolution_iff (m k : ℝ) (q dq : ℝ → Fin 3 → ℝ) (u : ℝ → ℝ) :
    IsThreeMassSolution m k q dq u ↔
      (∀ t i, HasDerivAt (fun s ↦ q s i) (dq t i) t) ∧
        ∀ t,
          (∃ ddq1, HasDerivAt (fun s ↦ dq s 0) ddq1 t ∧
            m * ddq1 = threeMassForce1 k (q t 0) (q t 1) (u t)) ∧
          (∃ ddq2, HasDerivAt (fun s ↦ dq s 1) ddq2 t ∧
            m * ddq2 = threeMassForce2 k (q t 0) (q t 1) (q t 2)) ∧
          (∃ ddq3, HasDerivAt (fun s ↦ dq s 2) ddq3 t ∧
            m * ddq3 = threeMassForce3 k (q t 1) (q t 2)) :=
  Iff.rfl

/-- Elastic potential energy
$U(q) = \frac{1}{2} k (q_1^2 + (q_2 - q_1)^2 + (q_3 - q_2)^2 + q_3^2)$ stored in the four springs
of the connected three-mass system. -/
noncomputable def threeMassPotentialEnergy (k : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * k * ((q 0) ^ 2 + (q 1 - q 0) ^ 2 + (q 2 - q 1) ^ 2 + (q 2) ^ 2)

theorem threeMassPotentialEnergy_def (k : ℝ) (q : Fin 3 → ℝ) :
    threeMassPotentialEnergy k q =
      (1 / 2) * k * ((q 0) ^ 2 + (q 1 - q 0) ^ 2 + (q 2 - q 1) ^ 2 + (q 2) ^ 2) :=
  rfl

/-- Total mechanical energy (Lyapunov function)
$V(q, \dot{q}) = \frac{1}{2} m (\dot{q}_1^2 + \dot{q}_2^2 + \dot{q}_3^2) + U(q)$ of the connected
three-mass system. -/
noncomputable def threeMassTotalEnergy (m k : ℝ) (q dq : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * m * ((dq 0) ^ 2 + (dq 1) ^ 2 + (dq 2) ^ 2) + threeMassPotentialEnergy k q

theorem threeMassTotalEnergy_def (m k : ℝ) (q dq : Fin 3 → ℝ) :
    threeMassTotalEnergy m k q dq =
      (1 / 2) * m * ((dq 0) ^ 2 + (dq 1) ^ 2 + (dq 2) ^ 2) + threeMassPotentialEnergy k q :=
  rfl

/-- The quadratic form $q^{\mathrm{T}} (-K) q$ of the negative stiffness matrix equals
$k (q_1^2 + (q_2 - q_1)^2 + (q_3 - q_2)^2 + q_3^2)$. -/
theorem dotProduct_neg_threeMassStiffnessMatrix_mulVec (k : ℝ) (q : Fin 3 → ℝ) :
    q ⬝ᵥ ((-threeMassStiffnessMatrix k) *ᵥ q) =
      k * ((q 0) ^ 2 + (q 1 - q 0) ^ 2 + (q 2 - q 1) ^ 2 + (q 2) ^ 2) := by
  simp [threeMassStiffnessMatrix, dotProduct, Fin.sum_univ_three]
  ring

/-- The spring potential energy of the three-mass system equals the quadratic form
$-\frac{1}{2} q^{\mathrm{T}} K q$. -/
theorem threeMassPotentialEnergy_eq_quadratic (k : ℝ) (q : Fin 3 → ℝ) :
    threeMassPotentialEnergy k q = -(1 / 2) * (q ⬝ᵥ (threeMassStiffnessMatrix k *ᵥ q)) := by
  simp [threeMassPotentialEnergy, threeMassStiffnessMatrix, dotProduct, Fin.sum_univ_three]
  ring

/-- For positive spring stiffness $k > 0$, the negative stiffness matrix $-K$ of the three-mass
system is symmetric positive definite. -/
theorem neg_threeMassStiffnessMatrix_posDef {k : ℝ} (hk : 0 < k) :
    (-threeMassStiffnessMatrix k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (threeMassStiffnessMatrix_isSymm k).neg
  · intro x hx
    change 0 < x ⬝ᵥ ((-threeMassStiffnessMatrix k) *ᵥ x)
    rw [dotProduct_neg_threeMassStiffnessMatrix_mulVec]
    have hsum_nonneg :
        0 ≤ (x 0) ^ 2 + (x 1 - x 0) ^ 2 + (x 2 - x 1) ^ 2 + (x 2) ^ 2 := by
      positivity
    have hsum_ne :
        (x 0) ^ 2 + (x 1 - x 0) ^ 2 + (x 2 - x 1) ^ 2 + (x 2) ^ 2 ≠ 0 := by
      intro hzero
      apply hx
      have hx0_sq : (x 0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0), sq_nonneg (x 2 - x 1), sq_nonneg (x 2)]
      have hx10_sq : (x 1 - x 0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0), sq_nonneg (x 2 - x 1), sq_nonneg (x 2)]
      have hx2_sq : (x 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0), sq_nonneg (x 2 - x 1), sq_nonneg (x 2)]
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp hx0_sq
      have hx10 : x 1 - x 0 = 0 := sq_eq_zero_iff.mp hx10_sq
      have hx2 : x 2 = 0 := sq_eq_zero_iff.mp hx2_sq
      ext i
      fin_cases i
      · exact hx0
      · change x 1 = 0
        linarith
      · exact hx2
    exact mul_pos hk (lt_of_le_of_ne' hsum_nonneg hsum_ne)

/-- The spring potential energy of the three-mass system is nonnegative for $k \ge 0$. -/
theorem threeMassPotentialEnergy_nonneg {k : ℝ} (hk : 0 ≤ k) (q : Fin 3 → ℝ) :
    0 ≤ threeMassPotentialEnergy k q := by
  unfold threeMassPotentialEnergy
  positivity

/-- The total mechanical energy of the three-mass system is nonnegative for $m \ge 0$ and
$k \ge 0$. -/
theorem threeMassTotalEnergy_nonneg {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (q dq : Fin 3 → ℝ) :
    0 ≤ threeMassTotalEnergy m k q dq := by
  unfold threeMassTotalEnergy
  have hU := threeMassPotentialEnergy_nonneg hk q
  positivity

/-- For $m > 0$ and $k > 0$, the total mechanical energy of the three-mass system is strictly
positive definite: it vanishes if and only if $q = 0$ and $\dot{q} = 0$. -/
theorem threeMassTotalEnergy_eq_zero_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (q dq : Fin 3 → ℝ) :
    threeMassTotalEnergy m k q dq = 0 ↔ q = 0 ∧ dq = 0 := by
  unfold threeMassTotalEnergy threeMassPotentialEnergy
  constructor
  · intro h
    have hK_nonneg : 0 ≤ (1 / 2) * m * ((dq 0) ^ 2 + (dq 1) ^ 2 + (dq 2) ^ 2) := by positivity
    have hU_nonneg :
        0 ≤ (1 / 2) * k * ((q 0) ^ 2 + (q 1 - q 0) ^ 2 + (q 2 - q 1) ^ 2 + (q 2) ^ 2) := by
      positivity
    have hK_zero : (dq 0) ^ 2 + (dq 1) ^ 2 + (dq 2) ^ 2 = 0 := by
      nlinarith
    have hU_zero : (q 0) ^ 2 + (q 1 - q 0) ^ 2 + (q 2 - q 1) ^ 2 + (q 2) ^ 2 = 0 := by
      nlinarith
    have hq0_sq : (q 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1 - q 0), sq_nonneg (q 2 - q 1), sq_nonneg (q 2)]
    have hq10_sq : (q 1 - q 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1 - q 0), sq_nonneg (q 2 - q 1), sq_nonneg (q 2)]
    have hq2_sq : (q 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1 - q 0), sq_nonneg (q 2 - q 1), sq_nonneg (q 2)]
    have hdq0_sq : (dq 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dq 0), sq_nonneg (dq 1), sq_nonneg (dq 2)]
    have hdq1_sq : (dq 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dq 0), sq_nonneg (dq 1), sq_nonneg (dq 2)]
    have hdq2_sq : (dq 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dq 0), sq_nonneg (dq 1), sq_nonneg (dq 2)]
    have hq0 : q 0 = 0 := sq_eq_zero_iff.mp hq0_sq
    have hq10 : q 1 - q 0 = 0 := sq_eq_zero_iff.mp hq10_sq
    have hq2 : q 2 = 0 := sq_eq_zero_iff.mp hq2_sq
    have hdq0 : dq 0 = 0 := sq_eq_zero_iff.mp hdq0_sq
    have hdq1 : dq 1 = 0 := sq_eq_zero_iff.mp hdq1_sq
    have hdq2 : dq 2 = 0 := sq_eq_zero_iff.mp hdq2_sq
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i
      · exact hq0
      · change q 1 = 0
        linarith
      · exact hq2
    · ext i
      fin_cases i
      · exact hdq0
      · exact hdq1
      · exact hdq2
  · rintro ⟨rfl, rfl⟩
    simp

/-- Time derivative of the total mechanical energy along any solution of the three-mass system:
$\frac{\mathrm{d}}{\mathrm{d}t} V(q(t), \dot{q}(t)) = \dot{q}_1(t) u(t)$. -/
theorem hasDerivAt_threeMassTotalEnergy {m k : ℝ} {q dq : ℝ → Fin 3 → ℝ} {u : ℝ → ℝ}
    (hsol : IsThreeMassSolution m k q dq u) (t : ℝ) :
    HasDerivAt (fun s ↦ threeMassTotalEnergy m k (q s) (dq s))
      (dq t 0 * u t) t := by
  rcases hsol with ⟨hq, hdq⟩
  rcases hdq t with ⟨⟨ddq1, hddq1, heq1⟩, ⟨ddq2, hddq2, heq2⟩, ⟨ddq3, hddq3, heq3⟩⟩
  have hq0 := hq t 0
  have hq1 := hq t 1
  have hq2 := hq t 2
  have hK1 : HasDerivAt (fun s ↦ (dq s 0) ^ 2) (2 * dq t 0 * ddq1) t := hasDerivAt_sq hddq1
  have hK2 : HasDerivAt (fun s ↦ (dq s 1) ^ 2) (2 * dq t 1 * ddq2) t := hasDerivAt_sq hddq2
  have hK3 : HasDerivAt (fun s ↦ (dq s 2) ^ 2) (2 * dq t 2 * ddq3) t := hasDerivAt_sq hddq3
  have hK : HasDerivAt (fun s ↦ (1 / 2) * m * ((dq s 0) ^ 2 + (dq s 1) ^ 2 + (dq s 2) ^ 2))
      ((1 / 2) * m * (2 * dq t 0 * ddq1 + 2 * dq t 1 * ddq2 + 2 * dq t 2 * ddq3)) t :=
    ((hK1.add hK2).add hK3).const_mul ((1 / 2) * m)
  have hU1 : HasDerivAt (fun s ↦ (q s 0) ^ 2) (2 * q t 0 * dq t 0) t := hasDerivAt_sq hq0
  have hU2 : HasDerivAt (fun s ↦ (q s 1 - q s 0) ^ 2)
      (2 * (q t 1 - q t 0) * (dq t 1 - dq t 0)) t :=
    hasDerivAt_sq (hq1.sub hq0)
  have hU3 : HasDerivAt (fun s ↦ (q s 2 - q s 1) ^ 2)
      (2 * (q t 2 - q t 1) * (dq t 2 - dq t 1)) t :=
    hasDerivAt_sq (hq2.sub hq1)
  have hU4 : HasDerivAt (fun s ↦ (q s 2) ^ 2) (2 * q t 2 * dq t 2) t := hasDerivAt_sq hq2
  have hU : HasDerivAt (fun s ↦ threeMassPotentialEnergy k (q s))
      ((1 / 2) * k * (2 * q t 0 * dq t 0 + 2 * (q t 1 - q t 0) * (dq t 1 - dq t 0) +
        2 * (q t 2 - q t 1) * (dq t 2 - dq t 1) + 2 * q t 2 * dq t 2)) t :=
    (((hU1.add hU2).add hU3).add hU4).const_mul ((1 / 2) * k)
  refine (hK.add hU).congr_deriv ?_
  calc
    (1 / 2) * m * (2 * dq t 0 * ddq1 + 2 * dq t 1 * ddq2 + 2 * dq t 2 * ddq3) +
        (1 / 2) * k * (2 * q t 0 * dq t 0 + 2 * (q t 1 - q t 0) * (dq t 1 - dq t 0) +
          2 * (q t 2 - q t 1) * (dq t 2 - dq t 1) + 2 * q t 2 * dq t 2)
      = dq t 0 * (m * ddq1) + dq t 1 * (m * ddq2) + dq t 2 * (m * ddq3) +
        (1 / 2) * k * (2 * q t 0 * dq t 0 + 2 * (q t 1 - q t 0) * (dq t 1 - dq t 0) +
          2 * (q t 2 - q t 1) * (dq t 2 - dq t 1) + 2 * q t 2 * dq t 2) := by ring
    _ = dq t 0 * u t := by
      rw [heq1, heq2, heq3, threeMassForce1, threeMassForce2, threeMassForce3]
      ring

/-- In the unforced three-mass system ($u = 0$), the time derivative of the total mechanical
energy vanishes identically because there is no damping in the system. -/
theorem hasDerivAt_threeMassTotalEnergy_unforced {m k : ℝ} {q dq : ℝ → Fin 3 → ℝ}
    (hsol : IsThreeMassSolution m k q dq (fun _ ↦ 0)) (t : ℝ) :
    HasDerivAt (fun s ↦ threeMassTotalEnergy m k (q s) (dq s)) 0 t := by
  simpa using hasDerivAt_threeMassTotalEnergy hsol t

/-- Exact conservation of mechanical energy along any unforced trajectory of the undamped
three-mass system: $V(q(t), \dot{q}(t)) = V(q(0), \dot{q}(0))$ for all $t \in \mathbb{R}$. -/
theorem threeMassTotalEnergy_conserved_unforced {m k : ℝ} {q dq : ℝ → Fin 3 → ℝ}
    (hsol : IsThreeMassSolution m k q dq (fun _ ↦ 0)) (t : ℝ) :
    threeMassTotalEnergy m k (q t) (dq t) = threeMassTotalEnergy m k (q 0) (dq 0) := by
  have hmono : Monotone (fun s ↦ threeMassTotalEnergy m k (q s) (dq s)) :=
    monotone_of_hasDerivAt_nonneg (fun s ↦ hasDerivAt_threeMassTotalEnergy_unforced hsol s)
      (fun _ ↦ le_rfl)
  have hanti : Antitone (fun s ↦ threeMassTotalEnergy m k (q s) (dq s)) :=
    antitone_of_hasDerivAt_nonpos (fun s ↦ hasDerivAt_threeMassTotalEnergy_unforced hsol s)
      (fun _ ↦ le_rfl)
  rcases le_total 0 t with ht | ht
  · exact le_antisymm (hanti ht) (hmono ht)
  · exact le_antisymm (hmono ht) (hanti ht)

/-- Componentwise position bound establishing Lyapunov stability of the unforced three-mass system:
for every mass index $i \in \{0, 1, 2\}$ and time $t \in \mathbb{R}$,
$(q_i(t))^2 \le \frac{2}{k} V(q(0), \dot{q}(0))$. -/
theorem threeMass_position_sq_le_of_unforced {m k : ℝ} (hm : 0 ≤ m) (hk : 0 < k)
    {q dq : ℝ → Fin 3 → ℝ} (hsol : IsThreeMassSolution m k q dq (fun _ ↦ 0))
    (t : ℝ) (i : Fin 3) :
    (q t i) ^ 2 ≤ (2 / k) * threeMassTotalEnergy m k (q 0) (dq 0) := by
  rw [← threeMassTotalEnergy_conserved_unforced hsol t]
  have hK_nonneg : 0 ≤ (1 / 2) * m * ((dq t 0) ^ 2 + (dq t 1) ^ 2 + (dq t 2) ^ 2) := by
    positivity
  have hU_le :
      threeMassPotentialEnergy k (q t) ≤ threeMassTotalEnergy m k (q t) (dq t) := by
    unfold threeMassTotalEnergy
    linarith
  have hqi_le_sum :
      (q t i) ^ 2 ≤
        (q t 0) ^ 2 + (q t 1 - q t 0) ^ 2 + (q t 2 - q t 1) ^ 2 + (q t 2) ^ 2 := by
    fin_cases i
    · change (q t 0) ^ 2 ≤ _
      nlinarith [sq_nonneg (q t 1 - q t 0), sq_nonneg (q t 2 - q t 1), sq_nonneg (q t 2)]
    · change (q t 1) ^ 2 ≤ _
      nlinarith [sq_nonneg (q t 0 - q t 1 / 2), sq_nonneg (q t 2 - q t 1 / 2)]
    · change (q t 2) ^ 2 ≤ _
      nlinarith [sq_nonneg (q t 0), sq_nonneg (q t 1 - q t 0), sq_nonneg (q t 2 - q t 1)]
  have hsum_eq :
      (q t 0) ^ 2 + (q t 1 - q t 0) ^ 2 + (q t 2 - q t 1) ^ 2 + (q t 2) ^ 2 =
        (2 / k) * threeMassPotentialEnergy k (q t) := by
    unfold threeMassPotentialEnergy
    field_simp [hk.ne']
  have h2k_pos : 0 ≤ 2 / k := by positivity
  calc
    (q t i) ^ 2 ≤ (q t 0) ^ 2 + (q t 1 - q t 0) ^ 2 + (q t 2 - q t 1) ^ 2 + (q t 2) ^ 2 :=
      hqi_le_sum
    _ = (2 / k) * threeMassPotentialEnergy k (q t) := hsum_eq
    _ ≤ (2 / k) * threeMassTotalEnergy m k (q t) (dq t) :=
      mul_le_mul_of_nonneg_left hU_le h2k_pos

/-- Componentwise velocity bound establishing Lyapunov stability of the unforced three-mass system:
for every mass index $i \in \{0, 1, 2\}$ and time $t \in \mathbb{R}$,
$(\dot{q}_i(t))^2 \le \frac{2}{m} V(q(0), \dot{q}(0))$. -/
theorem threeMass_velocity_sq_le_of_unforced {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    {q dq : ℝ → Fin 3 → ℝ} (hsol : IsThreeMassSolution m k q dq (fun _ ↦ 0))
    (t : ℝ) (i : Fin 3) :
    (dq t i) ^ 2 ≤ (2 / m) * threeMassTotalEnergy m k (q 0) (dq 0) := by
  rw [← threeMassTotalEnergy_conserved_unforced hsol t]
  have hU_nonneg : 0 ≤ threeMassPotentialEnergy k (q t) :=
    threeMassPotentialEnergy_nonneg hk (q t)
  have hK_le :
      (1 / 2) * m * ((dq t 0) ^ 2 + (dq t 1) ^ 2 + (dq t 2) ^ 2) ≤
        threeMassTotalEnergy m k (q t) (dq t) := by
    unfold threeMassTotalEnergy
    linarith
  have hdqi_le_sum :
      (dq t i) ^ 2 ≤ (dq t 0) ^ 2 + (dq t 1) ^ 2 + (dq t 2) ^ 2 := by
    fin_cases i
    · change (dq t 0) ^ 2 ≤ _
      nlinarith [sq_nonneg (dq t 1), sq_nonneg (dq t 2)]
    · change (dq t 1) ^ 2 ≤ _
      nlinarith [sq_nonneg (dq t 0), sq_nonneg (dq t 2)]
    · change (dq t 2) ^ 2 ≤ _
      nlinarith [sq_nonneg (dq t 0), sq_nonneg (dq t 1)]
  have hsum_eq :
      (dq t 0) ^ 2 + (dq t 1) ^ 2 + (dq t 2) ^ 2 =
        (2 / m) * ((1 / 2) * m * ((dq t 0) ^ 2 + (dq t 1) ^ 2 + (dq t 2) ^ 2)) := by
    field_simp [hm.ne']
  have h2m_pos : 0 ≤ 2 / m := by positivity
  calc
    (dq t i) ^ 2 ≤ (dq t 0) ^ 2 + (dq t 1) ^ 2 + (dq t 2) ^ 2 := hdqi_le_sum
    _ = (2 / m) * ((1 / 2) * m * ((dq t 0) ^ 2 + (dq t 1) ^ 2 + (dq t 2) ^ 2)) := hsum_eq
    _ ≤ (2 / m) * threeMassTotalEnergy m k (q t) (dq t) :=
      mul_le_mul_of_nonneg_left hK_le h2m_pos

/-- Partial-state DMAC measurement vector
$\xi_k = [q_1(k T_{\mathrm{s}}), q_3(k T_{\mathrm{s}}), \dot{q}_1(k T_{\mathrm{s}})]^{\mathrm{T}}$
in $\mathbb{R}^3$ for the three-mass system at sampling step $k \in \mathbb{N}$. -/
def threeMassMeasuredState (T_s : ℝ) (q dq : ℝ → Fin 3 → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ![q (k * T_s) 0, q (k * T_s) 2, dq (k * T_s) 0]

theorem threeMassMeasuredState_def (T_s : ℝ) (q dq : ℝ → Fin 3 → ℝ) (k : ℕ) :
    threeMassMeasuredState T_s q dq k = ![q (k * T_s) 0, q (k * T_s) 2, dq (k * T_s) 0] :=
  rfl

@[simp, grind =]
theorem threeMassMeasuredState_apply_zero (T_s : ℝ) (q dq : ℝ → Fin 3 → ℝ) (k : ℕ) :
    threeMassMeasuredState T_s q dq k 0 = q (k * T_s) 0 :=
  rfl

@[simp, grind =]
theorem threeMassMeasuredState_apply_one (T_s : ℝ) (q dq : ℝ → Fin 3 → ℝ) (k : ℕ) :
    threeMassMeasuredState T_s q dq k 1 = q (k * T_s) 2 :=
  rfl

@[simp, grind =]
theorem threeMassMeasuredState_apply_two (T_s : ℝ) (q dq : ℝ → Fin 3 → ℝ) (k : ℕ) :
    threeMassMeasuredState T_s q dq k 2 = dq (k * T_s) 0 :=
  rfl

/-- Sampled position output $y_k = q_3(k T_{\mathrm{s}})$ of the third mass in the three-mass
system. -/
def threeMassOutput (T_s : ℝ) (q : ℝ → Fin 3 → ℝ) (k : ℕ) : ℝ :=
  q (k * T_s) 2

theorem threeMassOutput_def (T_s : ℝ) (q : ℝ → Fin 3 → ℝ) (k : ℕ) :
    threeMassOutput T_s q k = q (k * T_s) 2 :=
  rfl

/-- The sampled third-mass position output $y_k$ coincides with the second component (index `1`)
of the partial-state DMAC measurement vector $\xi_k$. -/
theorem threeMassOutput_eq_measuredState_one (T_s : ℝ) (q dq : ℝ → Fin 3 → ℝ) (k : ℕ) :
    threeMassOutput T_s q k = threeMassMeasuredState T_s q dq k 1 :=
  rfl

/-- Nominal mass $m = 1$ for the connected three-mass benchmark example. -/
def threeMassNominalM : ℝ := 1

/-- Nominal spring stiffness $k = 2$ for the connected three-mass benchmark example. -/
def threeMassNominalK : ℝ := 2

/-- Nominal sampling period $T_{\mathrm{s}} = 0.1$ seconds for the connected three-mass example. -/
noncomputable def threeMassNominalTs : ℝ := 1 / 10

/-- Nominal MRLS forgetting factor $\lambda = 0.999$ for the connected three-mass example. -/
noncomputable def threeMassNominalLambda : ℝ := 999 / 1000

/-- Nominal MRLS initial covariance matrix $R_\Theta = 10^2 I_4$ for the connected three-mass
example. -/
noncomputable def threeMassNominalRTheta : Matrix (Fin 4) (Fin 4) ℝ := (100 : ℝ) • 1

/-- Nominal FSFI state-weight matrix $R_1 = I_4$ for the connected three-mass example. -/
def threeMassNominalR1 : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Nominal FSFI control-weight scalar $R_2 = 1$ for the connected three-mass example. -/
def threeMassNominalR2 : ℝ := 1

/-- The nominal forgetting factor $\lambda = 0.999$ for the three-mass benchmark lies in
$(0, 1]$. -/
theorem threeMassNominalLambda_bounds :
    0 < threeMassNominalLambda ∧ threeMassNominalLambda ≤ 1 := by
  unfold threeMassNominalLambda
  constructor <;> norm_num

/-- The nominal MRLS covariance matrix $R_\Theta = 100 I_4$ for the three-mass benchmark is
symmetric positive definite. -/
theorem threeMassNominalRTheta_posDef : threeMassNominalRTheta.PosDef := by
  unfold threeMassNominalRTheta
  exact posDef_smul_one (by norm_num : (0 : ℝ) < 100)

/-- The nominal FSFI state-weight matrix $R_1 = I_4$ for the three-mass benchmark is symmetric
positive definite. -/
theorem threeMassNominalR1_posDef : threeMassNominalR1.PosDef := by
  unfold threeMassNominalR1
  exact posDef_one

/-! ### Van der Pol Oscillator -/

/-- A pair of trajectories `(q, dq)` with control input `u` satisfies the forced Van der Pol
oscillator equation $\ddot{q}(t) - \mu (1 - q(t)^2) \dot{q}(t) + q(t) = u(t)$ for all
$t \in \mathbb{R}$. -/
def IsVDPSolution (mu : ℝ) (q dq u : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt q (dq t) t) ∧
    ∀ t, ∃ ddq, HasDerivAt dq ddq t ∧ ddq - mu * (1 - (q t) ^ 2) * dq t + q t = u t

theorem isVDPSolution_def (mu : ℝ) (q dq u : ℝ → ℝ) :
    IsVDPSolution mu q dq u =
      ((∀ t, HasDerivAt q (dq t) t) ∧
        ∀ t, ∃ ddq, HasDerivAt dq ddq t ∧ ddq - mu * (1 - (q t) ^ 2) * dq t + q t = u t) :=
  rfl

@[simp, grind =]
theorem isVDPSolution_iff (mu : ℝ) (q dq u : ℝ → ℝ) :
    IsVDPSolution mu q dq u ↔
      (∀ t, HasDerivAt q (dq t) t) ∧
        ∀ t, ∃ ddq, HasDerivAt dq ddq t ∧ ddq - mu * (1 - (q t) ^ 2) * dq t + q t = u t :=
  Iff.rfl

/-- First-order state-space vector field for the forced Van der Pol oscillator with state
$x = [q, \dot{q}]^{\mathrm{T}} \in \mathbb{R}^2$ and control input $u \in \mathbb{R}$. -/
def vdpVectorField (mu : ℝ) (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![x 1, mu * (1 - (x 0) ^ 2) * x 1 - x 0 + u]

theorem vdpVectorField_def (mu : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    vdpVectorField mu x u = ![x 1, mu * (1 - (x 0) ^ 2) * x 1 - x 0 + u] :=
  rfl

@[simp, grind =]
theorem vdpVectorField_apply_zero (mu : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    vdpVectorField mu x u 0 = x 1 :=
  rfl

@[simp, grind =]
theorem vdpVectorField_apply_one (mu : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    vdpVectorField mu x u 1 = mu * (1 - (x 0) ^ 2) * x 1 - x 0 + u :=
  rfl

/-- The first-order state-space equation $\dot{x} = f_{\mathrm{VDP}}(x, u)$ at
$x = [q, \dot{q}]^{\mathrm{T}}$ is equivalent to $\dot{x}_0 = \dot{q}$ and the Van der Pol
balance $\dot{x}_1 - \mu (1 - q^2) \dot{q} + q = u$. -/
theorem vdpVectorField_eq_iff (mu q dq u : ℝ) (dx : Fin 2 → ℝ) :
    dx = vdpVectorField mu ![q, dq] u ↔
      dx 0 = dq ∧ dx 1 - mu * (1 - q ^ 2) * dq + q = u := by
  constructor
  · intro h
    have h0 : dx 0 = dq := by
      simpa [vdpVectorField] using congrFun h 0
    have h1 : dx 1 = mu * (1 - q ^ 2) * dq - q + u := by
      simpa [vdpVectorField] using congrFun h 1
    refine ⟨h0, ?_⟩
    linarith
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa [vdpVectorField] using h0
    · simp only [Fin.mk_one, vdpVectorField_apply_one, cons_val_zero, cons_val_one,
        cons_val_fin_one]
      linarith

/-- Harmonic oscillator energy $E(q, \dot{q}) = \frac{1}{2} (\dot{q}^2 + q^2)$ for the Van der Pol
oscillator. -/
noncomputable def vdpEnergy (q dq : ℝ) : ℝ :=
  (1 / 2) * (dq ^ 2 + q ^ 2)

theorem vdpEnergy_def (q dq : ℝ) :
    vdpEnergy q dq = (1 / 2) * (dq ^ 2 + q ^ 2) :=
  rfl

/-- Energy balance along any trajectory of the forced Van der Pol oscillator:
$\frac{\mathrm{d}}{\mathrm{d}t} \frac{1}{2}(\dot{q}(t)^2 + q(t)^2) =
\mu (1 - q(t)^2) \dot{q}(t)^2 + \dot{q}(t) u(t)$. -/
theorem hasDerivAt_vdpEnergy {mu : ℝ} {q dq u : ℝ → ℝ}
    (hsol : IsVDPSolution mu q dq u) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2) * ((dq s) ^ 2 + (q s) ^ 2))
      (mu * (1 - (q t) ^ 2) * (dq t) ^ 2 + dq t * u t) t := by
  rcases hsol with ⟨hq, hdq⟩
  rcases hdq t with ⟨ddq, hddq, heq⟩
  have h1 : HasDerivAt (fun s ↦ (dq s) ^ 2) (2 * dq t * ddq) t := hasDerivAt_sq hddq
  have h2 : HasDerivAt (fun s ↦ (q s) ^ 2) (2 * q t * dq t) t := hasDerivAt_sq (hq t)
  refine ((h1.add h2).const_mul (1 / 2)).congr_deriv ?_
  have hddq_eq : ddq = mu * (1 - (q t) ^ 2) * dq t - q t + u t := by linarith
  rw [hddq_eq]
  ring

/-- In the unforced Van der Pol oscillator with $\mu > 0$, energy is strictly injected into the
oscillator whenever $|q| < 1$ and $\dot{q} \neq 0$. -/
theorem vdp_power_pos_of_abs_lt_one {mu q dq : ℝ} (hmu : 0 < mu) (hq : |q| < 1)
    (hdq : dq ≠ 0) :
    0 < mu * (1 - q ^ 2) * dq ^ 2 := by
  rcases abs_lt.mp hq with ⟨hq_gt, hq_lt⟩
  have h1q : 0 < 1 - q ^ 2 := by nlinarith
  have hdq2 : 0 < dq ^ 2 := sq_pos_of_ne_zero hdq
  positivity

/-- In the unforced Van der Pol oscillator with $\mu > 0$, energy is strictly dissipated whenever
$|q| > 1$ and $\dot{q} \neq 0$. -/
theorem vdp_power_neg_of_one_lt_abs {mu q dq : ℝ} (hmu : 0 < mu) (hq : 1 < |q|)
    (hdq : dq ≠ 0) :
    mu * (1 - q ^ 2) * dq ^ 2 < 0 := by
  have h1q : 1 - q ^ 2 < 0 := by
    rcases lt_abs.mp hq with h | h <;> nlinarith
  have hdq2 : 0 < dq ^ 2 := sq_pos_of_ne_zero hdq
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hmu h1q) hdq2

/-- Sampled state vector $\xi_k = [q(k T_{\mathrm{s}}), \dot{q}(k T_{\mathrm{s}})]^{\mathrm{T}}$
used by DMAC for the Van der Pol oscillator at sampling step $k \in \mathbb{N}$. -/
def vdpMeasuredState (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![q (k * T_s), dq (k * T_s)]

theorem vdpMeasuredState_def (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) :
    vdpMeasuredState T_s q dq k = ![q (k * T_s), dq (k * T_s)] :=
  rfl

/-- Sampled position output $y_k = q(k T_{\mathrm{s}})$ of the Van der Pol oscillator. -/
def vdpOutput (T_s : ℝ) (q : ℝ → ℝ) (k : ℕ) : ℝ :=
  q (k * T_s)

theorem vdpOutput_def (T_s : ℝ) (q : ℝ → ℝ) (k : ℕ) :
    vdpOutput T_s q k = q (k * T_s) :=
  rfl

/-- The sampled position output $y_k$ of the Van der Pol oscillator coincides with the first
component of the DMAC measured state vector $\xi_k$. -/
theorem vdpOutput_eq_measuredState_zero (T_s : ℝ) (q dq : ℝ → ℝ) (k : ℕ) :
    vdpOutput T_s q k = vdpMeasuredState T_s q dq k 0 :=
  rfl

/-- Nominal nonlinear damping coefficient $\mu = 1$ for the Van der Pol benchmark example. -/
def vdpNominalMu : ℝ := 1

/-- Nominal sampling period $T_{\mathrm{s}} = 0.1$ seconds for the Van der Pol example. -/
noncomputable def vdpNominalTs : ℝ := 1 / 10

/-- Nominal MRLS forgetting factor $\lambda = 0.995$ for the Van der Pol example. -/
noncomputable def vdpNominalLambda : ℝ := 995 / 1000

/-- Nominal MRLS initial covariance matrix $R_\Theta = 10^2 I_3$ for the Van der Pol example. -/
noncomputable def vdpNominalRTheta : Matrix (Fin 3) (Fin 3) ℝ := (100 : ℝ) • 1

/-- Nominal FSFI state-weight matrix $R_1 = I_3$ for the Van der Pol example. -/
def vdpNominalR1 : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Nominal FSFI control-weight scalar $R_2 = 1$ for the Van der Pol example. -/
def vdpNominalR2 : ℝ := 1

/-- The nominal forgetting factor $\lambda = 0.995$ for the Van der Pol benchmark lies in
$(0, 1]$. -/
theorem vdpNominalLambda_bounds : 0 < vdpNominalLambda ∧ vdpNominalLambda ≤ 1 := by
  unfold vdpNominalLambda
  constructor <;> norm_num

/-- The nominal MRLS covariance matrix $R_\Theta = 100 I_3$ for the Van der Pol benchmark is
symmetric positive definite. -/
theorem vdpNominalRTheta_posDef : vdpNominalRTheta.PosDef := by
  unfold vdpNominalRTheta
  exact posDef_smul_one (by norm_num : (0 : ℝ) < 100)

/-! ### One-Dimensional Burgers' Equation and Spatial Semi-Discretization -/

/-- Spatial grid step size $\Delta x = 2\pi / (N - 1)$ for a uniform grid of $N$ nodes over
$[0, 2\pi]$. -/
noncomputable def burgersDeltaX (N : ℕ) : ℝ :=
  (2 * Real.pi) / ((N : ℝ) - 1)

theorem burgersDeltaX_def (N : ℕ) :
    burgersDeltaX N = (2 * Real.pi) / ((N : ℝ) - 1) :=
  rfl

/-- For $N \ge 2$ spatial nodes, the Burgers' grid spacing $\Delta x = 2\pi / (N - 1)$ is strictly
positive. -/
theorem burgersDeltaX_pos {N : ℕ} (hN : 2 ≤ N) : 0 < burgersDeltaX N := by
  unfold burgersDeltaX
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdenom : 0 < (N : ℝ) - 1 := by linarith
  exact div_pos (mul_pos zero_lt_two Real.pi_pos) hdenom

/-- For $N \ge 2$ spatial nodes, the Burgers' grid spacing $\Delta x$ is nonzero. -/
theorem burgersDeltaX_ne_zero {N : ℕ} (hN : 2 ≤ N) : burgersDeltaX N ≠ 0 :=
  (burgersDeltaX_pos hN).ne'

/-- Coordinate $x_i = (i - 1) \Delta x$ of the $i$th spatial node (1-indexed) on $[0, 2\pi]$. -/
noncomputable def burgersNode (N : ℕ) (i : ℕ) : ℝ :=
  ((i : ℝ) - 1) * burgersDeltaX N

theorem burgersNode_def (N : ℕ) (i : ℕ) :
    burgersNode N i = ((i : ℝ) - 1) * burgersDeltaX N :=
  rfl

/-- The first spatial node $x_1$ is located at the left boundary $0$. -/
@[simp, grind =]
theorem burgersNode_one (N : ℕ) : burgersNode N 1 = 0 := by
  simp [burgersNode]

/-- For $N \ge 2$, the $N$th spatial node $x_N$ is located at the right boundary $2\pi$. -/
theorem burgersNode_last {N : ℕ} (hN : 2 ≤ N) : burgersNode N N = 2 * Real.pi := by
  unfold burgersNode burgersDeltaX
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdenom : (N : ℝ) - 1 ≠ 0 := by linarith
  exact mul_div_cancel₀ (2 * Real.pi) hdenom

/-- Periodic forward shift $i \mapsto (i + 1) \bmod N$ on `Fin N`, implementing the periodic
boundary condition $w_{N+1} = w_1$. -/
def periodicNext {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem periodicNext_def {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNext i = ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
  rfl

/-- Periodic backward shift $i \mapsto (i + N - 1) \bmod N$ on `Fin N`, implementing the periodic
boundary condition $w_0 = w_N$. -/
def periodicPrev {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem periodicPrev_def {N : ℕ} [NeZero N] (i : Fin N) :
    periodicPrev i = ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
  rfl

@[simp, grind =]
theorem periodicPrev_periodicNext {N : ℕ} [NeZero N] (i : Fin N) :
    periodicPrev (periodicNext i) = i := by
  ext
  simp only [periodicPrev, periodicNext]
  have hi : i.val < N := i.isLt
  by_cases h : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + N - 1 = i.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h1 : i.val + 1 = N := by omega
    rw [h1, Nat.mod_self, Nat.zero_add]
    have h2 : N - 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

@[simp, grind =]
theorem periodicNext_periodicPrev {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNext (periodicPrev i) = i := by
  ext
  simp only [periodicNext, periodicPrev]
  have hi : i.val < N := i.isLt
  by_cases h : i.val = 0
  · rw [h, Nat.zero_add]
    have hN : N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt hN]
    have h1 : N - 1 + 1 = N := by omega
    rw [h1, Nat.mod_self]
  · have h1 : i.val + N - 1 = i.val - 1 + N := by omega
    have h2 : i.val - 1 < N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have h3 : i.val - 1 + 1 = i.val := by omega
    rw [h3, Nat.mod_eq_of_lt hi]

/-- Equivalence `Fin N ≃ Fin N` given by the periodic forward shift $i \mapsto (i + 1) \bmod N$,
whose inverse is the periodic backward shift $i \mapsto (i + N - 1) \bmod N$. -/
def periodicNextEquiv {N : ℕ} [NeZero N] : Fin N ≃ Fin N where
  toFun := periodicNext
  invFun := periodicPrev
  left_inv := periodicPrev_periodicNext
  right_inv := periodicNext_periodicPrev

@[simp, grind =]
theorem periodicNextEquiv_apply {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNextEquiv i = periodicNext i :=
  rfl

@[simp, grind =]
theorem periodicNextEquiv_symm_apply {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNextEquiv.symm i = periodicPrev i :=
  rfl

/-- Periodic central-difference approximation $(w_{i+1} - w_{i-1}) / (2 \Delta x)$ of the first
spatial derivative $\partial w / \partial x$ at node $i$. -/
noncomputable def burgersCentralDiff1 {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (w (periodicNextEquiv i) - w (periodicNextEquiv.symm i)) / (2 * dx)

theorem burgersCentralDiff1_def {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    burgersCentralDiff1 dx w i =
      (w (periodicNextEquiv i) - w (periodicNextEquiv.symm i)) / (2 * dx) :=
  rfl

/-- Periodic central-difference approximation $(w_{i+1} - 2 w_i + w_{i-1}) / \Delta x^2$ of the
second spatial derivative $\partial^2 w / \partial x^2$ at node $i$. -/
noncomputable def burgersCentralDiff2 {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (w (periodicNextEquiv i) - 2 * w i + w (periodicNextEquiv.symm i)) / (dx ^ 2)

theorem burgersCentralDiff2_def {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    burgersCentralDiff2 dx w i =
      (w (periodicNextEquiv i) - 2 * w i + w (periodicNextEquiv.symm i)) / (dx ^ 2) :=
  rfl

/-- Right-hand side of the spatially semi-discretized Burgers' ordinary differential equation
$\dot{w}_i = -w_i \frac{w_{i+1} - w_{i-1}}{2 \Delta x} +
\nu \frac{w_{i+1} - 2 w_i + w_{i-1}}{\Delta x^2} + u_{\mathrm{c}, i}$ under periodic boundary
conditions. -/
noncomputable def burgersSemiDiscreteRHS {N : ℕ} [NeZero N] (nu dx : ℝ) (w uc : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  -w i * burgersCentralDiff1 dx w i + nu * burgersCentralDiff2 dx w i + uc i

theorem burgersSemiDiscreteRHS_def {N : ℕ} [NeZero N] (nu dx : ℝ) (w uc : Fin N → ℝ)
    (i : Fin N) :
    burgersSemiDiscreteRHS nu dx w uc i =
      -w i * burgersCentralDiff1 dx w i + nu * burgersCentralDiff2 dx w i + uc i :=
  rfl

/-- Under periodic boundary conditions, the sum of the first central differences over all grid
nodes vanishes identically: $\sum_{i=1}^N \frac{w_{i+1} - w_{i-1}}{2 \Delta x} = 0$. -/
theorem sum_burgersCentralDiff1_eq_zero {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ) :
    ∑ i : Fin N, burgersCentralDiff1 dx w i = 0 := by
  unfold burgersCentralDiff1
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  have hnext : (∑ i : Fin N, w (periodicNextEquiv i)) = ∑ i : Fin N, w i :=
    Equiv.sum_comp periodicNextEquiv w
  have hprev : (∑ i : Fin N, w (periodicNextEquiv.symm i)) = ∑ i : Fin N, w i :=
    Equiv.sum_comp periodicNextEquiv.symm w
  rw [hnext, hprev, sub_self, zero_mul]

/-- Under periodic boundary conditions, the sum of the second central differences over all grid
nodes vanishes identically: $\sum_{i=1}^N \frac{w_{i+1} - 2 w_i + w_{i-1}}{\Delta x^2} = 0$. -/
theorem sum_burgersCentralDiff2_eq_zero {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ) :
    ∑ i : Fin N, burgersCentralDiff2 dx w i = 0 := by
  unfold burgersCentralDiff2
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnext : (∑ i : Fin N, w (periodicNextEquiv i)) = ∑ i : Fin N, w i :=
    Equiv.sum_comp periodicNextEquiv w
  have hprev : (∑ i : Fin N, w (periodicNextEquiv.symm i)) = ∑ i : Fin N, w i :=
    Equiv.sum_comp periodicNextEquiv.symm w
  rw [hnext, hprev]
  ring

/-- Discrete summation-by-parts (Dirichlet energy dissipation) identity for the periodic second
central-difference operator:
$\sum_{i=1}^N w_i \frac{w_{i+1} - 2 w_i + w_{i-1}}{\Delta x^2} =
-\frac{1}{\Delta x^2} \sum_{i=1}^N (w_{i+1} - w_i)^2$. -/
theorem sum_mul_burgersCentralDiff2_eq {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ) :
    ∑ i : Fin N, w i * burgersCentralDiff2 dx w i =
      -(1 / dx ^ 2) * ∑ i : Fin N, (w (periodicNextEquiv i) - w i) ^ 2 := by
  unfold burgersCentralDiff2
  have hterm : ∀ i : Fin N,
      w i * ((w (periodicNextEquiv i) - 2 * w i + w (periodicNextEquiv.symm i)) / dx ^ 2) =
        (1 / dx ^ 2) *
          (w i * w (periodicNextEquiv i) - 2 * (w i) ^ 2 + w i * w (periodicNextEquiv.symm i)) := by
    intro i
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hprev_prod :
      (∑ i : Fin N, w i * w (periodicNextEquiv.symm i)) =
        ∑ i : Fin N, w i * w (periodicNextEquiv i) := by
    have hcomp :=
      Equiv.sum_comp periodicNextEquiv (fun j : Fin N ↦ w j * w (periodicNextEquiv.symm j))
    have hcongr :
        (∑ i : Fin N, w (periodicNextEquiv i) * w (periodicNextEquiv.symm (periodicNextEquiv i))) =
          ∑ i : Fin N, w i * w (periodicNextEquiv i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [periodicNextEquiv.symm_apply_apply, mul_comm]
    exact hcomp.symm.trans hcongr
  have hsq_expand : ∀ i : Fin N,
      (w (periodicNextEquiv i) - w i) ^ 2 =
        (w (periodicNextEquiv i)) ^ 2 - 2 * (w i * w (periodicNextEquiv i)) + (w i) ^ 2 := by
    intro i
    ring
  simp_rw [hsq_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnext_sq :
      (∑ i : Fin N, (w (periodicNextEquiv i)) ^ 2) = ∑ i : Fin N, (w i) ^ 2 :=
    Equiv.sum_comp periodicNextEquiv (fun j : Fin N ↦ (w j) ^ 2)
  rw [hprev_prod, hnext_sq]
  ring

/-- The periodic discrete Laplacian is dissipative in the $L^2$ inner product:
$\sum_{i=1}^N w_i \frac{w_{i+1} - 2 w_i + w_{i-1}}{\Delta x^2} \le 0$. -/
theorem sum_mul_burgersCentralDiff2_nonpos {N : ℕ} [NeZero N] (dx : ℝ) (w : Fin N → ℝ) :
    ∑ i : Fin N, w i * burgersCentralDiff2 dx w i ≤ 0 := by
  rw [sum_mul_burgersCentralDiff2_eq]
  have hsum : 0 ≤ ∑ i : Fin N, (w (periodicNextEquiv i) - w i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hdx : 0 ≤ 1 / dx ^ 2 := one_div_nonneg.mpr (sq_nonneg dx)
  nlinarith

/-- Seven sparse sensor node indices `0, 15, 30, 45, 60, 75, 90` in `Fin 100` (corresponding to the
1-indexed spatial nodes $\{1, 16, 31, 46, 61, 76, 91\}$ on the 100-node Burgers' grid). -/
def burgersSensorIndices (j : Fin 7) : Fin 100 :=
  ⟨15 * j.val, by omega⟩

theorem burgersSensorIndices_def (j : Fin 7) :
    burgersSensorIndices j = ⟨15 * j.val, by omega⟩ :=
  rfl

/-- The 7-sensor index map on the 100-node Burgers' grid is strictly increasing. -/
theorem strictMono_burgersSensorIndices : StrictMono burgersSensorIndices := by
  intro j1 j2 hlt
  change 15 * j1.val < 15 * j2.val
  exact Nat.mul_lt_mul_of_pos_left hlt (by decide)

/-- Sparse 7-dimensional DMAC measured state vector
$x_k = [w_1, w_{16}, w_{31}, w_{46}, w_{61}, w_{76}, w_{91}]^{\mathrm{T}} \in \mathbb{R}^7$
extracted from the 100-node Burgers' state vector $w$. -/
def burgersMeasuredState (w : Fin 100 → ℝ) : Fin 7 → ℝ :=
  fun j ↦ w (burgersSensorIndices j)

theorem burgersMeasuredState_def (w : Fin 100 → ℝ) :
    burgersMeasuredState w = fun j ↦ w (burgersSensorIndices j) :=
  rfl

@[simp, grind =]
theorem burgersMeasuredState_apply (w : Fin 100 → ℝ) (j : Fin 7) :
    burgersMeasuredState w j = w (burgersSensorIndices j) :=
  rfl

/-- Output $y = w_{61}$ of the discretized Burgers' equation at the 61st spatial node (0-indexed
node `60 : Fin 100`). -/
def burgersOutput (w : Fin 100 → ℝ) : ℝ :=
  w ⟨60, by decide⟩

theorem burgersOutput_def (w : Fin 100 → ℝ) :
    burgersOutput w = w ⟨60, by decide⟩ :=
  rfl

/-- The Burgers' output $y = w_{61}$ coincides with the 5th component (0-indexed component `4`) of
the 7-sensor DMAC measurement vector. -/
theorem burgersOutput_eq_measuredState_four (w : Fin 100 → ℝ) :
    burgersOutput w = burgersMeasuredState w 4 :=
  rfl

/-- Spatial control distribution $u_{\mathrm{c}} \in \mathbb{R}^{100}$ applying the scalar control
signal $u$ solely at the 55th spatial node (0-indexed node `54 : Fin 100`). -/
def burgersControlInput (u : ℝ) : Fin 100 → ℝ :=
  fun i ↦ if i = ⟨54, by decide⟩ then u else 0

theorem burgersControlInput_def (u : ℝ) :
    burgersControlInput u = fun i ↦ if i = ⟨54, by decide⟩ then u else 0 :=
  rfl

@[simp, grind =]
theorem burgersControlInput_at_actuator (u : ℝ) :
    burgersControlInput u ⟨54, by decide⟩ = u := by
  simp [burgersControlInput]

/-- The total spatial sum of the single-actuator Burgers' control distribution equals the scalar
control input $u$. -/
@[simp, grind =]
theorem sum_burgersControlInput (u : ℝ) :
    ∑ i : Fin 100, burgersControlInput u i = u := by
  simp [burgersControlInput]

/-- Nominal grid size $N = 100$ for the discretized Burgers' benchmark example. -/
def burgersNominalN : ℕ := 100

/-- Nominal viscosity $\nu = 0.1$ for the discretized Burgers' benchmark example. -/
noncomputable def burgersNominalNu : ℝ := 1 / 10

/-- Nominal sampling period $T_{\mathrm{s}} = 0.01$ seconds for the discretized Burgers'
example. -/
noncomputable def burgersNominalTs : ℝ := 1 / 100

/-- Nominal MRLS forgetting factor $\lambda = 0.9995$ for the discretized Burgers' example. -/
noncomputable def burgersNominalLambda : ℝ := 9995 / 10000

/-- Nominal MRLS initial covariance matrix $R_\Theta = 10^2 I_8$ for the discretized Burgers'
example. -/
noncomputable def burgersNominalRTheta : Matrix (Fin 8) (Fin 8) ℝ := (100 : ℝ) • 1

/-- Nominal FSFI state-weight matrix $R_1 = 10 I_8$ for the discretized Burgers' example. -/
noncomputable def burgersNominalR1 : Matrix (Fin 8) (Fin 8) ℝ := (10 : ℝ) • 1

/-- Nominal FSFI control-weight scalar $R_2 = 0.1$ for the discretized Burgers' example. -/
noncomputable def burgersNominalR2 : ℝ := 1 / 10

/-- The nominal forgetting factor $\lambda = 0.9995$ for the Burgers' benchmark lies in
$(0, 1]$. -/
theorem burgersNominalLambda_bounds :
    0 < burgersNominalLambda ∧ burgersNominalLambda ≤ 1 := by
  unfold burgersNominalLambda
  constructor <;> norm_num

/-- The nominal MRLS covariance matrix $R_\Theta = 100 I_8$ for the Burgers' benchmark is
symmetric positive definite. -/
theorem burgersNominalRTheta_posDef : burgersNominalRTheta.PosDef := by
  unfold burgersNominalRTheta
  exact posDef_smul_one (by norm_num : (0 : ℝ) < 100)

/-- The nominal FSFI state-weight matrix $R_1 = 10 I_8$ for the Burgers' benchmark is symmetric
positive definite. -/
theorem burgersNominalR1_posDef : burgersNominalR1.PosDef := by
  unfold burgersNominalR1
  exact posDef_smul_one (by norm_num : (0 : ℝ) < 10)

/-- The nominal FSFI control weight $R_2 = 0.1$ for the Burgers' benchmark is strictly positive. -/
theorem burgersNominalR2_pos : 0 < burgersNominalR2 := by
  unfold burgersNominalR2
  norm_num

end Papers.arxiv_2505_11844
