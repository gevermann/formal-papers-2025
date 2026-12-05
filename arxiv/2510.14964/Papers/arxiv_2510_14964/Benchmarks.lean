module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Reynolds, Sylvia Amihere, Dashon
   Mitchell, Vu Thai Luan, "Efficient and Flexible Multirate Temporal Adaptivity",
   arXiv:2510.14964v2, https://arxiv.org/abs/2510.14964v2. Original paper copyright (c) 2025-2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Benchmarks: 2-Scale KPR, Stiff Brusselator, Accuracy Metric, and 3-Scale KPR

Formalization under standard Lean axioms of the benchmark test problems, additive splittings,
local accuracy metric, and 3-scale coupling matrix spectral analysis from Section 5 of Reynolds,
Amihere, Mitchell, and Luan, *Efficient and Flexible Multirate Temporal Adaptivity*
(`arXiv:2510.14964v2`).

## Main declarations

- **2-scale nonlinear KPR benchmark**: `kpr2P`, `kpr2PDeriv`, `kpr2Q`, `kpr2QDeriv`,
  `hasDerivAt_kpr2P`, `hasDerivAt_kpr2Q`, `kpr2SolU`, `kpr2SolV`, `kpr2Sol`, `kpr2Sol_zero`,
  `kpr2Matrix`, `kpr2RHS`, `kpr2Impl`, `kpr2Expl`, `kpr2Slow`, `kpr2Fast`,
  `kpr2Impl_add_kpr2Expl_add_kpr2Fast`, `hasDerivAt_kpr2Sol`.
- **Stiff Brusselator benchmark**: `brussRHS`, `brussImpl`, `brussExpl`, `brussSlow`, `brussFast`,
  `brussY0`, `brussImpl_add_brussExpl_add_brussFast`, `brussRHS_eq_zero_iff`,
  `brussRHS_default_eq_zero_iff`.
- **Accuracy metric**: `accuracyMetric`, `accuracyMetric_nonneg`, `accuracyMetric_eq_zero_iff`,
  `accuracyMetric_le_iff`, `accuracyMetric_le_mul_iff`, `accuracyMetric_scale_error`,
  `accuracyMetric_scale_tol`, `accuracyMetric_scale_all`, `accuracyMetric_witness_two_by_two`.
- **3-scale nested KPR benchmark & spectral analysis**: `kpr3P`, `kpr3Q`, `kpr3R`, `kpr3Sol`,
  `kpr3Matrix`, `kpr3RHS`, `kpr3Slow`, `kpr3Med`, `kpr3Fast`,
  `kpr3Slow_add_kpr3Med_add_kpr3Fast`, `hasDerivAt_kpr3Sol`, `det_kpr3Matrix`,
  `charpoly_kpr3Matrix`, `det_kpr3Matrix_test`, `charpoly_kpr3Matrix_test`,
  `kpr3Matrix_test_three_real_eigenvalues`, `kpr3Matrix_test_spectrum_complex_im_eq_zero`,
  `kpr3Matrix_test_not_hurwitz_and_not_oscillatory`, `kpr3Matrix_decoupled_hurwitz_and_oscillatory`,
  `sq_lt_of_hurwitz_kpr3Matrix`, `kpr3Matrix_coupled_hurwitz_and_oscillatory`.

## Source correspondence

- Section 5 (2-scale KPR ODE and splitting): `kpr2RHS`, `kpr2Sol`, `kpr2Impl`, `kpr2Expl`,
  `kpr2Fast`, `kpr2Impl_add_kpr2Expl_add_kpr2Fast`, `hasDerivAt_kpr2Sol`.
- Section 5 (stiff Brusselator ODE and splitting): `brussRHS`, `brussImpl`, `brussExpl`,
  `brussFast`, `brussY0`, `brussImpl_add_brussExpl_add_brussFast`, `brussRHS_eq_zero_iff`.
- Section 5.2 (accuracy metric): `accuracyMetric`, `accuracyMetric_nonneg`,
  `accuracyMetric_eq_zero_iff`, `accuracyMetric_le_iff`.
- Section 5.3 (3-scale nested KPR ODE and coupling matrix): `kpr3RHS`, `kpr3Sol`, `kpr3Slow`,
  `kpr3Med`, `kpr3Fast`, `hasDerivAt_kpr3Sol`, `kpr3Matrix`, `charpoly_kpr3Matrix`.
-/

@[expose] public section

namespace Papers.arxiv_2510_14964

section KPR2Scale

/-- Slow forcing function `p(t) = cos t` for the 2-scale KPR benchmark. -/
noncomputable def kpr2P (t : ℝ) : ℝ := Real.cos t

/-- Explicit derivative `p'(t) = -sin t` of `kpr2P`. -/
noncomputable def kpr2PDeriv (t : ℝ) : ℝ := -Real.sin t

/-- Fast time-varying forcing function `q(t) = cos (ω * t * (1 + exp (-(t - 2)^2)))`
for the 2-scale KPR benchmark. -/
noncomputable def kpr2Q (ω t : ℝ) : ℝ :=
  Real.cos (ω * t * (1 + Real.exp (-(t - 2) ^ 2)))

/-- Explicit derivative `q'(t)` of `kpr2Q`. -/
noncomputable def kpr2QDeriv (ω t : ℝ) : ℝ :=
  -Real.sin (ω * t * (1 + Real.exp (-(t - 2) ^ 2))) *
    (ω * (1 + (1 - 2 * t * (t - 2)) * Real.exp (-(t - 2) ^ 2)))

/-- Derivative of `kpr2P`. -/
theorem hasDerivAt_kpr2P (t : ℝ) : HasDerivAt kpr2P (kpr2PDeriv t) t :=
  Real.hasDerivAt_cos t

/-- Derivative of `kpr2Q ω`. -/
theorem hasDerivAt_kpr2Q (ω t : ℝ) : HasDerivAt (kpr2Q ω) (kpr2QDeriv ω t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(s - 2) ^ 2) (-2 * (t - 2)) t := by
    have hs : HasDerivAt (fun s : ℝ => s - 2) 1 t := (hasDerivAt_id t).sub_const 2
    have hsq : HasDerivAt (fun s : ℝ => (s - 2) ^ 2) (2 * (t - 2) ^ 1 * 1) t := hs.pow 2
    convert hsq.neg using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ => 1 + Real.exp (-(s - 2) ^ 2))
      (Real.exp (-(t - 2) ^ 2) * (-2 * (t - 2))) t :=
    (h1.exp).const_add 1
  have h3 : HasDerivAt (fun s : ℝ => ω * s * (1 + Real.exp (-(s - 2) ^ 2)))
      (ω * (1 + (1 - 2 * t * (t - 2)) * Real.exp (-(t - 2) ^ 2))) t := by
    have ht : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    convert ht.mul h2 using 1
    ring
  change HasDerivAt (fun s : ℝ => Real.cos (ω * s * (1 + Real.exp (-(s - 2) ^ 2))))
    (kpr2QDeriv ω t) t
  exact h3.cos

/-- Lower bound `1 ≤ 2 + kpr2P t`. -/
theorem one_le_two_add_kpr2P (t : ℝ) : 1 ≤ 2 + kpr2P t := by
  have h : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  dsimp [kpr2P]
  linarith

/-- Lower bound `1 ≤ 2 + kpr2Q ω t`. -/
theorem one_le_two_add_kpr2Q (ω t : ℝ) : 1 ≤ 2 + kpr2Q ω t := by
  have h : -1 ≤ Real.cos (ω * t * (1 + Real.exp (-(t - 2) ^ 2))) := Real.neg_one_le_cos _
  dsimp [kpr2Q]
  linarith

/-- Analytical slow component `u(t) = √(2 + p(t))` for the 2-scale KPR benchmark. -/
noncomputable def kpr2SolU (t : ℝ) : ℝ := Real.sqrt (2 + kpr2P t)

/-- Analytical fast component `v(t) = √(2 + q(t))` for the 2-scale KPR benchmark. -/
noncomputable def kpr2SolV (ω t : ℝ) : ℝ := Real.sqrt (2 + kpr2Q ω t)

/-- Analytical vector solution `(u(t), v(t))` for the 2-scale KPR benchmark. -/
noncomputable def kpr2Sol (ω t : ℝ) : Fin 2 → ℝ := ![kpr2SolU t, kpr2SolV ω t]

/-- Lower bound `1 ≤ kpr2SolU t`. -/
theorem one_le_kpr2SolU (t : ℝ) : 1 ≤ kpr2SolU t := by
  dsimp [kpr2SolU]
  exact Real.one_le_sqrt.mpr (one_le_two_add_kpr2P t)

/-- Lower bound `1 ≤ kpr2SolV ω t`. -/
theorem one_le_kpr2SolV (ω t : ℝ) : 1 ≤ kpr2SolV ω t := by
  dsimp [kpr2SolV]
  exact Real.one_le_sqrt.mpr (one_le_two_add_kpr2Q ω t)

/-- Positivity of `kpr2SolU t`. -/
theorem kpr2SolU_pos (t : ℝ) : 0 < kpr2SolU t :=
  lt_of_lt_of_le zero_lt_one (one_le_kpr2SolU t)

/-- Positivity of `kpr2SolV ω t`. -/
theorem kpr2SolV_pos (ω t : ℝ) : 0 < kpr2SolV ω t :=
  lt_of_lt_of_le zero_lt_one (one_le_kpr2SolV ω t)

/-- Squared identity `kpr2SolU t ^ 2 = 2 + kpr2P t`. -/
@[simp]
theorem kpr2SolU_sq (t : ℝ) : kpr2SolU t ^ 2 = 2 + kpr2P t :=
  Real.sq_sqrt (by linarith [one_le_two_add_kpr2P t])

/-- Squared identity `kpr2SolV ω t ^ 2 = 2 + kpr2Q ω t`. -/
@[simp]
theorem kpr2SolV_sq (ω t : ℝ) : kpr2SolV ω t ^ 2 = 2 + kpr2Q ω t :=
  Real.sq_sqrt (by linarith [one_le_two_add_kpr2Q ω t])

/-- Initial value of `kpr2Sol` at `t = 0`. -/
theorem kpr2Sol_zero (ω : ℝ) : kpr2Sol ω 0 = ![Real.sqrt 3, Real.sqrt 3] := by
  ext i
  fin_cases i <;> simp [kpr2Sol, kpr2SolU, kpr2SolV, kpr2P, kpr2Q] <;> norm_num

/-- Coupling matrix for the 2-scale KPR system. -/
def kpr2Matrix (G e_s e_f : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![G, e_s], ![e_f, -1]]

/-- Full right-hand side of the 2-scale nonlinear KPR ODE system. -/
noncomputable def kpr2RHS (G e_s e_f ω t : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![G * ((y 0 ^ 2 - kpr2P t - 2) / (2 * y 0)) +
      e_s * ((y 1 ^ 2 - kpr2Q ω t - 2) / (2 * y 1)) + kpr2PDeriv t / (2 * y 0),
    e_f * ((y 0 ^ 2 - kpr2P t - 2) / (2 * y 0)) -
      (y 1 ^ 2 - kpr2Q ω t - 2) / (2 * y 1) + kpr2QDeriv ω t / (2 * y 1)]

/-- Matrix-vector form of the 2-scale KPR right-hand side. -/
theorem kpr2RHS_eq_mulVec (G e_s e_f ω t : ℝ) (y : Fin 2 → ℝ) :
    kpr2RHS G e_s e_f ω t y =
      (kpr2Matrix G e_s e_f).mulVec
        ![(y 0 ^ 2 - kpr2P t - 2) / (2 * y 0),
          (y 1 ^ 2 - kpr2Q ω t - 2) / (2 * y 1)] +
        ![kpr2PDeriv t / (2 * y 0), kpr2QDeriv ω t / (2 * y 1)] := by
  ext i
  fin_cases i <;>
    simp [kpr2RHS, kpr2Matrix] <;>
    ring

/-- Slow-implicit operator `f^i` in the 3-way splitting of the 2-scale KPR problem. -/
noncomputable def kpr2Impl (G e_s ω t : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![G * ((y 0 ^ 2 - kpr2P t - 2) / (2 * y 0)) +
      e_s * ((y 1 ^ 2 - kpr2Q ω t - 2) / (2 * y 1)), 0]

/-- Slow-explicit operator `f^e` in the 3-way splitting of the 2-scale KPR problem. -/
noncomputable def kpr2Expl (t : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![kpr2PDeriv t / (2 * y 0), 0]

/-- Combined slow operator `f^s = f^i + f^e` for the 2-scale KPR problem. -/
noncomputable def kpr2Slow (G e_s ω t : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  kpr2Impl G e_s ω t y + kpr2Expl t y

/-- Fast operator `f^f` in the splitting of the 2-scale KPR problem. -/
noncomputable def kpr2Fast (e_f ω t : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, e_f * ((y 0 ^ 2 - kpr2P t - 2) / (2 * y 0)) -
    (y 1 ^ 2 - kpr2Q ω t - 2 - kpr2QDeriv ω t) / (2 * y 1)]

/-- Exactness of the 3-way ImEx-MRI additive splitting for the 2-scale KPR problem. -/
theorem kpr2Impl_add_kpr2Expl_add_kpr2Fast (G e_s e_f ω t : ℝ) (y : Fin 2 → ℝ) :
    kpr2Impl G e_s ω t y + kpr2Expl t y + kpr2Fast e_f ω t y = kpr2RHS G e_s e_f ω t y := by
  ext i
  fin_cases i <;>
    simp [kpr2Impl, kpr2Expl, kpr2Fast, kpr2RHS]; ring

/-- Exactness of the combined slow/fast splitting for the 2-scale KPR problem. -/
theorem kpr2Slow_add_kpr2Fast (G e_s e_f ω t : ℝ) (y : Fin 2 → ℝ) :
    kpr2Slow G e_s ω t y + kpr2Fast e_f ω t y = kpr2RHS G e_s e_f ω t y := by
  dsimp [kpr2Slow]
  exact kpr2Impl_add_kpr2Expl_add_kpr2Fast G e_s e_f ω t y

/-- Derivative of the slow analytical component `kpr2SolU`. -/
theorem hasDerivAt_kpr2SolU (t : ℝ) :
    HasDerivAt kpr2SolU (kpr2PDeriv t / (2 * kpr2SolU t)) t := by
  have hp : HasDerivAt (fun s : ℝ => 2 + kpr2P s) (kpr2PDeriv t) t :=
    (hasDerivAt_kpr2P t).const_add 2
  exact hp.sqrt (by linarith [one_le_two_add_kpr2P t])

/-- Derivative of the fast analytical component `kpr2SolV ω`. -/
theorem hasDerivAt_kpr2SolV (ω t : ℝ) :
    HasDerivAt (kpr2SolV ω) (kpr2QDeriv ω t / (2 * kpr2SolV ω t)) t := by
  have hq : HasDerivAt (fun s : ℝ => 2 + kpr2Q ω s) (kpr2QDeriv ω t) t :=
    (hasDerivAt_kpr2Q ω t).const_add 2
  exact hq.sqrt (by linarith [one_le_two_add_kpr2Q ω t])

/-- Value of the 2-scale KPR right-hand side along the analytical solution. -/
theorem kpr2RHS_kpr2Sol (G e_s e_f ω t : ℝ) :
    kpr2RHS G e_s e_f ω t (kpr2Sol ω t) =
      ![kpr2PDeriv t / (2 * kpr2SolU t), kpr2QDeriv ω t / (2 * kpr2SolV ω t)] := by
  ext i
  fin_cases i <;>
    simp [kpr2RHS, kpr2Sol, kpr2SolU_sq, kpr2SolV_sq]

/-- Exact analytical solution verification for the 2-scale KPR ODE system for all parameters. -/
theorem hasDerivAt_kpr2Sol (G e_s e_f ω t : ℝ) :
    HasDerivAt (kpr2Sol ω) (kpr2RHS G e_s e_f ω t (kpr2Sol ω t)) t := by
  rw [kpr2RHS_kpr2Sol, hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [kpr2Sol] using hasDerivAt_kpr2SolU t
  · simpa [kpr2Sol] using hasDerivAt_kpr2SolV ω t

end KPR2Scale

section Brusselator

/-- Right-hand side of the stiff Brusselator ODE system. -/
noncomputable def brussRHS (a b eps : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a + y 1 * y 0 ^ 2 - (y 2 + 1) * y 0,
    y 2 * y 0 - y 1 * y 0 ^ 2,
    (b - y 2) / eps - y 2 * y 0]

/-- Slow-implicit operator `f^i` for the stiff Brusselator splitting. -/
def brussImpl (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(y 2 + 1) * y 0, y 2 * y 0, -y 2 * y 0]

/-- Slow-explicit operator `f^e` for the stiff Brusselator splitting. -/
def brussExpl (a : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a + y 1 * y 0 ^ 2, -y 1 * y 0 ^ 2, 0]

/-- Combined slow operator `f^s = f^i + f^e` for the stiff Brusselator splitting. -/
def brussSlow (a : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  brussImpl y + brussExpl a y

/-- Fast stiff operator `f^f` for the stiff Brusselator splitting. -/
noncomputable def brussFast (b eps : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, (b - y 2) / eps]

/-- Default initial condition `(1.2, 3.1, 3)` for the stiff Brusselator benchmark. -/
noncomputable def brussY0 : Fin 3 → ℝ := ![6 / 5, 31 / 10, 3]

/-- Exactness of the 3-way splitting for the stiff Brusselator right-hand side. -/
theorem brussImpl_add_brussExpl_add_brussFast (a b eps : ℝ) (y : Fin 3 → ℝ) :
    brussImpl y + brussExpl a y + brussFast b eps y = brussRHS a b eps y := by
  ext i
  fin_cases i <;>
    simp [brussImpl, brussExpl, brussFast, brussRHS] <;>
    ring

/-- Exactness of the combined slow/fast splitting for the stiff Brusselator right-hand side. -/
theorem brussSlow_add_brussFast (a b eps : ℝ) (y : Fin 3 → ℝ) :
    brussSlow a y + brussFast b eps y = brussRHS a b eps y :=
  brussImpl_add_brussExpl_add_brussFast a b eps y

/-- Unique equilibrium characterization for the stiff Brusselator system when `a ≠ 0`, `eps ≠ 0`,
and `1 + eps * a ≠ 0`. -/
theorem brussRHS_eq_zero_iff {a b eps : ℝ} (ha : a ≠ 0) (heps : eps ≠ 0)
    (hden : 1 + eps * a ≠ 0) (y : Fin 3 → ℝ) :
    brussRHS a b eps y = 0 ↔
      y = ![a, b / (a * (1 + eps * a)), b / (1 + eps * a)] := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    dsimp [brussRHS] at h0 h1 h2
    have hu : y 0 = a := by linarith
    have hw : y 2 = b / (1 + eps * a) := by
      rw [hu] at h2
      field_simp at h2 ⊢
      linarith
    have hv : y 1 = b / (a * (1 + eps * a)) := by
      rw [hu, hw] at h1
      field_simp at h1 ⊢
      have hmul : a * (b - a * (1 + eps * a) * y 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with rfl | hzero
      · exact absurd rfl ha
      · linear_combination -hzero
    ext i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · rintro rfl
    ext i
    fin_cases i <;> dsimp [brussRHS] <;> field_simp <;> ring

/-- Unique equilibrium specialization at default benchmark parameters
`(a, b, eps) = (1, 3.5, 5e-6)`. -/
theorem brussRHS_default_eq_zero_iff (y : Fin 3 → ℝ) :
    brussRHS 1 (7 / 2) (5 / 10 ^ 6) y = 0 ↔
      y = ![1, 700000 / 200001, 700000 / 200001] := by
  have h := brussRHS_eq_zero_iff (a := (1 : ℝ)) (b := (7 / 2 : ℝ)) (eps := (5 / 10 ^ 6 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) y
  convert h using 2
  norm_num

/-- The default initial condition `brussY0` is not an equilibrium of the default Brusselator. -/
theorem brussRHS_brussY0_default_ne_zero :
    brussRHS 1 (7 / 2) (5 / 10 ^ 6) brussY0 ≠ 0 := by
  intro h
  rw [brussRHS_default_eq_zero_iff] at h
  have h0 := congr_fun h 0
  dsimp [brussY0] at h0
  norm_num at h0

end Brusselator

section AccuracyMetric

/-- Maximum scaled local accuracy metric across `T` time steps and `N` solution components,
returning `0` when either `T = 0` or `N = 0`. -/
noncomputable def accuracyMetric {N T : ℕ} (abstol reltol : ℝ)
    (y yRef : Fin T → Fin N → ℝ) : ℝ :=
  if h : 0 < T ∧ 0 < N then
    Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩ fun p : Fin T × Fin N =>
      |(y p.1 p.2 - yRef p.1 p.2) / (abstol + reltol * |yRef p.1 p.2|)|
  else 0

/-- Expansion of `accuracyMetric` as a `Finset.sup'` when `0 < T` and `0 < N`. -/
theorem accuracyMetric_eq_sup' {N T : ℕ} (hT : 0 < T) (hN : 0 < N)
    (abstol reltol : ℝ) (y yRef : Fin T → Fin N → ℝ) :
    accuracyMetric abstol reltol y yRef =
      Finset.univ.sup' ⟨(⟨0, hT⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p : Fin T × Fin N =>
        |(y p.1 p.2 - yRef p.1 p.2) / (abstol + reltol * |yRef p.1 p.2|)| := by
  dsimp [accuracyMetric]
  split_ifs with h
  · rfl
  · exact absurd ⟨hT, hN⟩ h

/-- Degenerate dimensions yield `accuracyMetric = 0`. -/
theorem accuracyMetric_eq_zero_of_not_pos {N T : ℕ} (h : ¬(0 < T ∧ 0 < N))
    (abstol reltol : ℝ) (y yRef : Fin T → Fin N → ℝ) :
    accuracyMetric abstol reltol y yRef = 0 := by
  dsimp [accuracyMetric]
  split_ifs
  rfl

/-- Nonnegativity of `accuracyMetric`. -/
theorem accuracyMetric_nonneg {N T : ℕ} (abstol reltol : ℝ)
    (y yRef : Fin T → Fin N → ℝ) :
    0 ≤ accuracyMetric abstol reltol y yRef := by
  by_cases h : 0 < T ∧ 0 < N
  · rw [accuracyMetric_eq_sup' h.1 h.2]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, h.1⟩, ⟨0, h.2⟩)) (abs_nonneg _)
  · rw [accuracyMetric_eq_zero_of_not_pos h]

/-- Zero accuracy error when `y = yRef`. -/
@[simp]
theorem accuracyMetric_self {N T : ℕ} (abstol reltol : ℝ)
    (y : Fin T → Fin N → ℝ) :
    accuracyMetric abstol reltol y y = 0 := by
  by_cases h : 0 < T ∧ 0 < N
  · rw [accuracyMetric_eq_sup' h.1 h.2]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun p _ => by simp
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, h.1⟩, ⟨0, h.2⟩)) (by simp)
  · exact accuracyMetric_eq_zero_of_not_pos h abstol reltol y y

/-- Componentwise upper-bound equivalence for `accuracyMetric` when `0 < T` and `0 < N`. -/
theorem accuracyMetric_le_iff {N T : ℕ} (hT : 0 < T) (hN : 0 < N)
    (abstol reltol : ℝ) (y yRef : Fin T → Fin N → ℝ) (c : ℝ) :
    accuracyMetric abstol reltol y yRef ≤ c ↔
      ∀ (n : Fin T) (l : Fin N),
        |(y n l - yRef n l) / (abstol + reltol * |yRef n l|)| ≤ c := by
  rw [accuracyMetric_eq_sup' hT hN]
  constructor
  · intro h n l
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (n, l)) le_rfl |>.trans h
  · intro h
    exact Finset.sup'_le _ _ fun p _ => h p.1 p.2

/-- Denominator-cleared upper-bound equivalence for `accuracyMetric` under `0 < abstol` and
`0 ≤ reltol`. -/
theorem accuracyMetric_le_mul_iff {N T : ℕ} (hT : 0 < T) (hN : 0 < N)
    {abstol reltol : ℝ} (hab : 0 < abstol) (hrel : 0 ≤ reltol)
    (y yRef : Fin T → Fin N → ℝ) (c : ℝ) :
    accuracyMetric abstol reltol y yRef ≤ c ↔
      ∀ (n : Fin T) (l : Fin N),
        |y n l - yRef n l| ≤ c * (abstol + reltol * |yRef n l|) := by
  rw [accuracyMetric_le_iff hT hN]
  refine forall₂_congr fun n l => ?_
  have hpos : 0 < abstol + reltol * |yRef n l| := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]

/-- Characterization of `accuracyMetric = 0` when `0 < T`, `0 < N`, `0 < abstol`, and
`0 ≤ reltol`. -/
theorem accuracyMetric_eq_zero_iff {N T : ℕ} (hT : 0 < T) (hN : 0 < N)
    {abstol reltol : ℝ} (hab : 0 < abstol) (hrel : 0 ≤ reltol)
    (y yRef : Fin T → Fin N → ℝ) :
    accuracyMetric abstol reltol y yRef = 0 ↔ y = yRef := by
  constructor
  · intro h
    have hle := (accuracyMetric_le_mul_iff hT hN hab hrel y yRef 0).mp h.le
    ext n l
    have hnl := hle n l
    rw [zero_mul] at hnl
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hnl)
  · rintro rfl
    exact accuracyMetric_self abstol reltol y

/-- Scaling the error residual `y - yRef` by `c` scales `accuracyMetric` by `|c|`. -/
theorem accuracyMetric_scale_error {N T : ℕ} (abstol reltol c : ℝ)
    (y yRef : Fin T → Fin N → ℝ) :
    accuracyMetric abstol reltol (fun n l => yRef n l + c * (y n l - yRef n l)) yRef =
      |c| * accuracyMetric abstol reltol y yRef := by
  by_cases h : 0 < T ∧ 0 < N
  · refine le_antisymm ?_ ?_
    · rw [accuracyMetric_le_iff h.1 h.2]
      intro n l
      have hterm : |(yRef n l + c * (y n l - yRef n l) - yRef n l) /
          (abstol + reltol * |yRef n l|)| =
          |c| * |(y n l - yRef n l) / (abstol + reltol * |yRef n l|)| := by
        rw [add_sub_cancel_left, mul_div_assoc, abs_mul]
      rw [hterm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      exact (accuracyMetric_le_iff h.1 h.2 abstol reltol y yRef _).mp le_rfl n l
    · by_cases hc : c = 0
      · simp [hc]
      · have hcpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hcpos, accuracyMetric_le_iff h.1 h.2]
        intro n l
        rw [le_div_iff₀' hcpos]
        have hterm : |c| * |(y n l - yRef n l) / (abstol + reltol * |yRef n l|)| =
            |(yRef n l + c * (y n l - yRef n l) - yRef n l) /
              (abstol + reltol * |yRef n l|)| := by
          rw [add_sub_cancel_left, mul_div_assoc, abs_mul]
        rw [hterm]
        exact (accuracyMetric_le_iff h.1 h.2 abstol reltol
          (fun n l => yRef n l + c * (y n l - yRef n l)) yRef _).mp le_rfl n l
  · simp [accuracyMetric_eq_zero_of_not_pos h]

/-- Positively scaling both tolerances `(abstol, reltol)` by `c > 0` divides `accuracyMetric`
by `c`. -/
theorem accuracyMetric_scale_tol {N T : ℕ} {abstol reltol c : ℝ} (hc : 0 < c)
    (y yRef : Fin T → Fin N → ℝ) :
    accuracyMetric (c * abstol) (c * reltol) y yRef =
      accuracyMetric abstol reltol y yRef / c := by
  by_cases h : 0 < T ∧ 0 < N
  · have hterm : ∀ n l, |(y n l - yRef n l) / (c * abstol + c * reltol * |yRef n l|)| =
        |(y n l - yRef n l) / (abstol + reltol * |yRef n l|)| / c := by
      intro n l
      rw [show c * abstol + c * reltol * |yRef n l| = (abstol + reltol * |yRef n l|) * c by ring,
        ← div_div, abs_div, abs_of_pos hc]
    refine le_antisymm ?_ ?_
    · rw [accuracyMetric_le_iff h.1 h.2]
      intro n l
      rw [hterm n l]
      refine div_le_div_of_nonneg_right ?_ hc.le
      exact (accuracyMetric_le_iff h.1 h.2 abstol reltol y yRef _).mp le_rfl n l
    · rw [div_le_iff₀ hc, accuracyMetric_le_iff h.1 h.2]
      intro n l
      rw [← div_le_iff₀ hc, ← hterm n l]
      exact (accuracyMetric_le_iff h.1 h.2 (c * abstol) (c * reltol) y yRef _).mp le_rfl n l
  · simp [accuracyMetric_eq_zero_of_not_pos h]

/-- Scaling the solution vectors by `c ≠ 0` and `abstol` by `|c|` preserves `accuracyMetric`. -/
theorem accuracyMetric_scale_all {N T : ℕ} {abstol reltol c : ℝ} (hc : c ≠ 0)
    (y yRef : Fin T → Fin N → ℝ) :
    accuracyMetric (|c| * abstol) reltol (fun n l => c * y n l) (fun n l => c * yRef n l) =
      accuracyMetric abstol reltol y yRef := by
  by_cases h : 0 < T ∧ 0 < N
  · rw [accuracyMetric_eq_sup' h.1 h.2, accuracyMetric_eq_sup' h.1 h.2]
    congr 1
    ext p
    have hterm : |(c * y p.1 p.2 - c * yRef p.1 p.2) /
        (|c| * abstol + reltol * |c * yRef p.1 p.2|)| =
        |(y p.1 p.2 - yRef p.1 p.2) / (abstol + reltol * |yRef p.1 p.2|)| := by
      rw [← mul_sub, abs_mul, abs_div, abs_mul,
        show |c| * abstol + reltol * (|c| * |yRef p.1 p.2|) =
          |c| * (abstol + reltol * |yRef p.1 p.2|) by ring,
        abs_mul, abs_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← abs_div]
    exact hterm
  · simp [accuracyMetric_eq_zero_of_not_pos h]

/-- Concrete benchmark computation of `accuracyMetric` on `T = 2, N = 2`. -/
theorem accuracyMetric_witness_two_by_two :
    accuracyMetric (N := 2) (T := 2) 1 (1 / 2)
      ![![1 / 2, 3], ![1, 3 / 2]] ![![0, 2], ![4, 0]] = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [accuracyMetric_le_iff (by norm_num) (by norm_num)]
    intro n l
    fin_cases n <;> fin_cases l <;> norm_num
  · have h := (accuracyMetric_le_iff (by norm_num) (by norm_num) 1 (1 / 2)
      ![![1 / 2, 3], ![1, 3 / 2]] ![![0, 2], ![4, 0]] _).mp le_rfl ⟨1, by norm_num⟩
      ⟨1, by norm_num⟩
    norm_num at h
    exact h

end AccuracyMetric

section KPR3Scale

/-- Slow forcing function `p(t) = (1 / 2) * cos t` for the 3-scale nested KPR benchmark. -/
noncomputable def kpr3P (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.cos t

/-- Explicit derivative `p'(t) = -(1 / 2) * sin t` of `kpr3P`. -/
noncomputable def kpr3PDeriv (t : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.sin t

/-- Intermediate forcing function `q(t)` for the 3-scale nested KPR benchmark. -/
noncomputable def kpr3Q (ω t : ℝ) : ℝ :=
  Real.cos (ω * t * (1 + Real.exp (-(t - 2) ^ 2)))

/-- Explicit derivative `q'(t)` of `kpr3Q`. -/
noncomputable def kpr3QDeriv (ω t : ℝ) : ℝ :=
  -Real.sin (ω * t * (1 + Real.exp (-(t - 2) ^ 2))) *
    (ω * (1 + (1 - 2 * t * (t - 2)) * Real.exp (-(t - 2) ^ 2)))

/-- Fast forcing function `r(t) = cos (ω^2 * t * (1 + exp (-(t - 3)^2)))` for the 3-scale
nested KPR benchmark. -/
noncomputable def kpr3R (ω t : ℝ) : ℝ :=
  Real.cos (ω ^ 2 * t * (1 + Real.exp (-(t - 3) ^ 2)))

/-- Explicit derivative `r'(t)` of `kpr3R`. -/
noncomputable def kpr3RDeriv (ω t : ℝ) : ℝ :=
  -Real.sin (ω ^ 2 * t * (1 + Real.exp (-(t - 3) ^ 2))) *
    (ω ^ 2 * (1 + (1 - 2 * t * (t - 3)) * Real.exp (-(t - 3) ^ 2)))

/-- Derivative of `kpr3P`. -/
theorem hasDerivAt_kpr3P (t : ℝ) : HasDerivAt kpr3P (kpr3PDeriv t) t := by
  change HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.cos s) (kpr3PDeriv t) t
  convert (Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ) using 1
  dsimp [kpr3PDeriv]
  ring

/-- Derivative of `kpr3Q ω`. -/
theorem hasDerivAt_kpr3Q (ω t : ℝ) : HasDerivAt (kpr3Q ω) (kpr3QDeriv ω t) t :=
  hasDerivAt_kpr2Q ω t

/-- Derivative of `kpr3R ω`. -/
theorem hasDerivAt_kpr3R (ω t : ℝ) : HasDerivAt (kpr3R ω) (kpr3RDeriv ω t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(s - 3) ^ 2) (-2 * (t - 3)) t := by
    have hs : HasDerivAt (fun s : ℝ => s - 3) 1 t := (hasDerivAt_id t).sub_const 3
    have hsq : HasDerivAt (fun s : ℝ => (s - 3) ^ 2) (2 * (t - 3) ^ 1 * 1) t := hs.pow 2
    convert hsq.neg using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ => 1 + Real.exp (-(s - 3) ^ 2))
      (Real.exp (-(t - 3) ^ 2) * (-2 * (t - 3))) t :=
    (h1.exp).const_add 1
  have h3 : HasDerivAt (fun s : ℝ => ω ^ 2 * s * (1 + Real.exp (-(s - 3) ^ 2)))
      (ω ^ 2 * (1 + (1 - 2 * t * (t - 3)) * Real.exp (-(t - 3) ^ 2))) t := by
    have ht : HasDerivAt (fun s : ℝ => ω ^ 2 * s) (ω ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (ω ^ 2)
    convert ht.mul h2 using 1
    ring
  change HasDerivAt (fun s : ℝ => Real.cos (ω ^ 2 * s * (1 + Real.exp (-(s - 3) ^ 2))))
    (kpr3RDeriv ω t) t
  exact h3.cos

/-- Lower bound `3 / 2 ≤ 2 + kpr3P t`. -/
theorem three_halves_le_two_add_kpr3P (t : ℝ) : (3 / 2 : ℝ) ≤ 2 + kpr3P t := by
  have h : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  dsimp [kpr3P]
  linarith

/-- Lower bound `1 ≤ 2 + kpr3Q ω t`. -/
theorem one_le_two_add_kpr3Q (ω t : ℝ) : 1 ≤ 2 + kpr3Q ω t :=
  one_le_two_add_kpr2Q ω t

/-- Lower bound `1 ≤ 2 + kpr3R ω t`. -/
theorem one_le_two_add_kpr3R (ω t : ℝ) : 1 ≤ 2 + kpr3R ω t := by
  have h : -1 ≤ Real.cos (ω ^ 2 * t * (1 + Real.exp (-(t - 3) ^ 2))) := Real.neg_one_le_cos _
  dsimp [kpr3R]
  linarith

/-- Analytical slow component `u(t) = √(2 + p(t))` for the 3-scale nested KPR benchmark. -/
noncomputable def kpr3SolU (t : ℝ) : ℝ := Real.sqrt (2 + kpr3P t)

/-- Analytical intermediate component `v(t) = √(2 + q(t))` for the 3-scale nested KPR
benchmark. -/
noncomputable def kpr3SolV (ω t : ℝ) : ℝ := Real.sqrt (2 + kpr3Q ω t)

/-- Analytical fast component `w(t) = √(2 + r(t))` for the 3-scale nested KPR benchmark. -/
noncomputable def kpr3SolW (ω t : ℝ) : ℝ := Real.sqrt (2 + kpr3R ω t)

/-- Analytical vector solution `(u(t), v(t), w(t))` for the 3-scale nested KPR benchmark. -/
noncomputable def kpr3Sol (ω t : ℝ) : Fin 3 → ℝ := ![kpr3SolU t, kpr3SolV ω t, kpr3SolW ω t]

/-- Strict lower bound `1 < kpr3SolU t`. -/
theorem one_lt_kpr3SolU (t : ℝ) : 1 < kpr3SolU t := by
  dsimp [kpr3SolU]
  exact Real.lt_sqrt_of_sq_lt (by linarith [three_halves_le_two_add_kpr3P t])

/-- Lower bound `1 ≤ kpr3SolV ω t`. -/
theorem one_le_kpr3SolV (ω t : ℝ) : 1 ≤ kpr3SolV ω t :=
  one_le_kpr2SolV ω t

/-- Lower bound `1 ≤ kpr3SolW ω t`. -/
theorem one_le_kpr3SolW (ω t : ℝ) : 1 ≤ kpr3SolW ω t := by
  dsimp [kpr3SolW]
  exact Real.one_le_sqrt.mpr (one_le_two_add_kpr3R ω t)

/-- Squared identity `kpr3SolU t ^ 2 = 2 + kpr3P t`. -/
@[simp]
theorem kpr3SolU_sq (t : ℝ) : kpr3SolU t ^ 2 = 2 + kpr3P t :=
  Real.sq_sqrt (by linarith [three_halves_le_two_add_kpr3P t])

/-- Squared identity `kpr3SolV ω t ^ 2 = 2 + kpr3Q ω t`. -/
@[simp]
theorem kpr3SolV_sq (ω t : ℝ) : kpr3SolV ω t ^ 2 = 2 + kpr3Q ω t :=
  kpr2SolV_sq ω t

/-- Squared identity `kpr3SolW ω t ^ 2 = 2 + kpr3R ω t`. -/
@[simp]
theorem kpr3SolW_sq (ω t : ℝ) : kpr3SolW ω t ^ 2 = 2 + kpr3R ω t :=
  Real.sq_sqrt (by linarith [one_le_two_add_kpr3R ω t])

/-- Initial value of `kpr3Sol` at `t = 0`. -/
theorem kpr3Sol_zero (ω : ℝ) :
    kpr3Sol ω 0 = ![Real.sqrt (5 / 2), Real.sqrt 3, Real.sqrt 3] := by
  ext i
  fin_cases i <;> simp [kpr3Sol, kpr3SolU, kpr3SolV, kpr3SolW, kpr3P, kpr3Q, kpr3R] <;> norm_num

/-- Coupling matrix for the 3-scale nested KPR ODE system. -/
def kpr3Matrix (G e α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![G, e, e], ![e, α, β], ![e, -β, α]]

/-- Full right-hand side of the 3-scale nested KPR ODE system. -/
noncomputable def kpr3RHS (G e α β ω t : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![G * ((y 0 ^ 2 - kpr3P t - 2) / (2 * y 0)) +
      e * ((y 1 ^ 2 - kpr3Q ω t - 2) / (2 * y 1)) +
      e * ((y 2 ^ 2 - kpr3R ω t - 2) / (2 * y 2)) + kpr3PDeriv t / (2 * y 0),
    e * ((y 0 ^ 2 - kpr3P t - 2) / (2 * y 0)) +
      α * ((y 1 ^ 2 - kpr3Q ω t - 2) / (2 * y 1)) +
      β * ((y 2 ^ 2 - kpr3R ω t - 2) / (2 * y 2)) + kpr3QDeriv ω t / (2 * y 1),
    e * ((y 0 ^ 2 - kpr3P t - 2) / (2 * y 0)) -
      β * ((y 1 ^ 2 - kpr3Q ω t - 2) / (2 * y 1)) +
      α * ((y 2 ^ 2 - kpr3R ω t - 2) / (2 * y 2)) + kpr3RDeriv ω t / (2 * y 2)]

/-- Matrix-vector form of the 3-scale nested KPR right-hand side. -/
theorem kpr3RHS_eq_mulVec (G e α β ω t : ℝ) (y : Fin 3 → ℝ) :
    kpr3RHS G e α β ω t y =
      (kpr3Matrix G e α β).mulVec
        ![(y 0 ^ 2 - kpr3P t - 2) / (2 * y 0),
          (y 1 ^ 2 - kpr3Q ω t - 2) / (2 * y 1),
          (y 2 ^ 2 - kpr3R ω t - 2) / (2 * y 2)] +
        ![kpr3PDeriv t / (2 * y 0), kpr3QDeriv ω t / (2 * y 1), kpr3RDeriv ω t / (2 * y 2)] := by
  ext i
  fin_cases i <;>
    simp [kpr3RHS, kpr3Matrix] <;>
    ring

/-- Slow operator `f^s` in the 3-way splitting of the 3-scale nested KPR problem. -/
noncomputable def kpr3Slow (G e α β ω t : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![kpr3RHS G e α β ω t y 0, 0, 0]

/-- Medium-scale operator `f^m` in the 3-way splitting of the 3-scale nested KPR problem. -/
noncomputable def kpr3Med (G e α β ω t : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, kpr3RHS G e α β ω t y 1, 0]

/-- Fast operator `f^f` in the 3-way splitting of the 3-scale nested KPR problem. -/
noncomputable def kpr3Fast (G e α β ω t : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, kpr3RHS G e α β ω t y 2]

/-- Exactness of the 3-way splitting for the 3-scale nested KPR problem. -/
theorem kpr3Slow_add_kpr3Med_add_kpr3Fast (G e α β ω t : ℝ) (y : Fin 3 → ℝ) :
    kpr3Slow G e α β ω t y + kpr3Med G e α β ω t y + kpr3Fast G e α β ω t y =
      kpr3RHS G e α β ω t y := by
  ext i
  fin_cases i <;> simp [kpr3Slow, kpr3Med, kpr3Fast]

/-- Derivative of the slow analytical component `kpr3SolU`. -/
theorem hasDerivAt_kpr3SolU (t : ℝ) :
    HasDerivAt kpr3SolU (kpr3PDeriv t / (2 * kpr3SolU t)) t := by
  have hp : HasDerivAt (fun s : ℝ => 2 + kpr3P s) (kpr3PDeriv t) t :=
    (hasDerivAt_kpr3P t).const_add 2
  exact hp.sqrt (by linarith [three_halves_le_two_add_kpr3P t])

/-- Derivative of the intermediate analytical component `kpr3SolV ω`. -/
theorem hasDerivAt_kpr3SolV (ω t : ℝ) :
    HasDerivAt (kpr3SolV ω) (kpr3QDeriv ω t / (2 * kpr3SolV ω t)) t :=
  hasDerivAt_kpr2SolV ω t

/-- Derivative of the fast analytical component `kpr3SolW ω`. -/
theorem hasDerivAt_kpr3SolW (ω t : ℝ) :
    HasDerivAt (kpr3SolW ω) (kpr3RDeriv ω t / (2 * kpr3SolW ω t)) t := by
  have hr : HasDerivAt (fun s : ℝ => 2 + kpr3R ω s) (kpr3RDeriv ω t) t :=
    (hasDerivAt_kpr3R ω t).const_add 2
  exact hr.sqrt (by linarith [one_le_two_add_kpr3R ω t])

/-- Value of the 3-scale KPR right-hand side along the analytical solution. -/
theorem kpr3RHS_kpr3Sol (G e α β ω t : ℝ) :
    kpr3RHS G e α β ω t (kpr3Sol ω t) =
      ![kpr3PDeriv t / (2 * kpr3SolU t), kpr3QDeriv ω t / (2 * kpr3SolV ω t),
        kpr3RDeriv ω t / (2 * kpr3SolW ω t)] := by
  ext i
  fin_cases i <;>
    simp [kpr3RHS, kpr3Sol, kpr3SolU_sq, kpr3SolV_sq, kpr3SolW_sq]

/-- Exact analytical solution verification for the 3-scale nested KPR ODE system for all
parameters. -/
theorem hasDerivAt_kpr3Sol (G e α β ω t : ℝ) :
    HasDerivAt (kpr3Sol ω) (kpr3RHS G e α β ω t (kpr3Sol ω t)) t := by
  rw [kpr3RHS_kpr3Sol, hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [kpr3Sol] using hasDerivAt_kpr3SolU t
  · simpa [kpr3Sol] using hasDerivAt_kpr3SolV ω t
  · simpa [kpr3Sol] using hasDerivAt_kpr3SolW ω t

/-- Exact determinant formula for the 3-scale KPR coupling matrix. -/
theorem det_kpr3Matrix (G e α β : ℝ) :
    (kpr3Matrix G e α β).det = G * (α ^ 2 + β ^ 2) - 2 * e ^ 2 * α := by
  rw [Matrix.det_fin_three]
  simp [kpr3Matrix]
  ring

/-- Exact characteristic polynomial of the 3-scale KPR coupling matrix. -/
theorem charpoly_kpr3Matrix (G e α β : ℝ) :
    (kpr3Matrix G e α β).charpoly =
      (Polynomial.X - Polynomial.C G) *
          ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) -
        Polynomial.C (2 * e ^ 2) * (Polynomial.X - Polynomial.C α) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, kpr3Matrix]
  simp only [map_ofNat]
  ring

/-- Determinant of the 3-scale KPR coupling matrix at the test parameters
`(G, e, α, β) = (-10, 5, -1, 1)`. -/
theorem det_kpr3Matrix_test :
    (kpr3Matrix (-10) 5 (-1) 1).det = 30 := by
  rw [det_kpr3Matrix]
  norm_num

/-- Characteristic polynomial of the 3-scale KPR coupling matrix at the test parameters
`(G, e, α, β) = (-10, 5, -1, 1)`. -/
theorem charpoly_kpr3Matrix_test :
    (kpr3Matrix (-10) 5 (-1) 1).charpoly =
      Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 - 28 * Polynomial.X - 30 := by
  rw [charpoly_kpr3Matrix]
  norm_num
  simp only [map_ofNat]
  ring

private lemma kpr3TestPoly_eval (x : ℝ) :
    ((Polynomial.X : Polynomial ℝ) ^ 3 + 12 * Polynomial.X ^ 2 - 28 * Polynomial.X - 30).eval x =
      x ^ 3 + 12 * x ^ 2 - 28 * x - 30 := by
  simp

private lemma exists_root_Ioo_of_neg_pos {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : P.eval a < 0) (hb : 0 < P.eval b) :
    ∃ r ∈ Set.Ioo a b, P.IsRoot r := by
  have hmem : (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval b) := ⟨ha.le, hb.le⟩
  obtain ⟨r, hrIcc, hr⟩ := intermediate_value_Icc hab.le P.continuous.continuousOn hmem
  refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩, hr⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

private lemma exists_root_Ioo_of_pos_neg {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : 0 < P.eval a) (hb : P.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, P.IsRoot r := by
  have hmem : (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) := ⟨hb.le, ha.le⟩
  obtain ⟨r, hrIcc, hr⟩ := intermediate_value_Icc' hab.le P.continuous.continuousOn hmem
  refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩, hr⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

/-- At `(G, e, α, β) = (-10, 5, -1, 1)`, the 3-scale KPR coupling matrix has three distinct real
eigenvalues in `(-14, -13)`, `(-1, 0)`, and `(2, 3)`. -/
theorem kpr3Matrix_test_three_real_eigenvalues :
    ∃ r₁ ∈ Set.Ioo (-14 : ℝ) (-13), ∃ r₂ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3,
      Module.End.HasEigenvalue (Matrix.toLin' (kpr3Matrix (-10) 5 (-1) 1)) r₁ ∧
      Module.End.HasEigenvalue (Matrix.toLin' (kpr3Matrix (-10) 5 (-1) 1)) r₂ ∧
      Module.End.HasEigenvalue (Matrix.toLin' (kpr3Matrix (-10) 5 (-1) 1)) r₃ ∧
      r₁ ∈ spectrum ℝ (kpr3Matrix (-10) 5 (-1) 1) ∧
      r₂ ∈ spectrum ℝ (kpr3Matrix (-10) 5 (-1) 1) ∧
      r₃ ∈ spectrum ℝ (kpr3Matrix (-10) 5 (-1) 1) := by
  let P := (kpr3Matrix (-10) 5 (-1) 1).charpoly
  have hP : P = Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 - 28 * Polynomial.X - 30 :=
    charpoly_kpr3Matrix_test
  have h1 : ∃ r₁ ∈ Set.Ioo (-14 : ℝ) (-13), P.IsRoot r₁ := by
    refine exists_root_Ioo_of_neg_pos (by norm_num) ?_ ?_
    · rw [hP, kpr3TestPoly_eval]; norm_num
    · rw [hP, kpr3TestPoly_eval]; norm_num
  have h2 : ∃ r₂ ∈ Set.Ioo (-1 : ℝ) 0, P.IsRoot r₂ := by
    refine exists_root_Ioo_of_pos_neg (by norm_num) ?_ ?_
    · rw [hP, kpr3TestPoly_eval]; norm_num
    · rw [hP, kpr3TestPoly_eval]; norm_num
  have h3 : ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3, P.IsRoot r₃ := by
    refine exists_root_Ioo_of_neg_pos (by norm_num) ?_ ?_
    · rw [hP, kpr3TestPoly_eval]; norm_num
    · rw [hP, kpr3TestPoly_eval]; norm_num
  rcases h1 with ⟨r₁, hr₁, hroot₁⟩
  rcases h2 with ⟨r₂, hr₂, hroot₂⟩
  rcases h3 with ⟨r₃, hr₃, hroot₃⟩
  have hspec₁ : r₁ ∈ spectrum ℝ (kpr3Matrix (-10) 5 (-1) 1) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot₁
  have hspec₂ : r₂ ∈ spectrum ℝ (kpr3Matrix (-10) 5 (-1) 1) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot₂
  have hspec₃ : r₃ ∈ spectrum ℝ (kpr3Matrix (-10) 5 (-1) 1) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot₃
  refine ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, ?_, ?_, ?_, hspec₁, hspec₂, hspec₃⟩
  · rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
  · rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
  · rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']

/-- Explicit monic cubic factorization of `charpoly (kpr3Matrix (-10) 5 (-1) 1)` across any three
distinct real roots `r₁ < r₂ < r₃`. -/
theorem charpoly_kpr3Matrix_test_eq_prod {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : (kpr3Matrix (-10) 5 (-1) 1).charpoly.IsRoot r₁)
    (hr₂ : (kpr3Matrix (-10) 5 (-1) 1).charpoly.IsRoot r₂)
    (hr₃ : (kpr3Matrix (-10) 5 (-1) 1).charpoly.IsRoot r₃) :
    (kpr3Matrix (-10) 5 (-1) 1).charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
  classical
  let P := (kpr3Matrix (-10) 5 (-1) 1).charpoly
  have hmon : P.Monic := Matrix.charpoly_monic _
  have hne0 : P ≠ 0 := hmon.ne_zero
  have hdeg : P.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim]
    norm_num
  let m : Multiset ℝ := r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0
  have hnodup : m.Nodup := by
    simp [m, h12.ne, h23.ne, (h12.trans h23).ne]
  have hm_le : m ≤ P.roots := by
    rw [Multiset.le_iff_subset hnodup]
    intro r hr
    simp only [m, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hr
    rw [Polynomial.mem_roots hne0]
    rcases hr with rfl | rfl | rfl <;> assumption
  have hcard_le : P.roots.card ≤ 3 := hdeg ▸ Polynomial.card_roots' P
  have hm_card : m.card = 3 := by simp [m]
  have hroots_eq : P.roots = m :=
    (Multiset.eq_of_le_of_card_le hm_le (hm_card ▸ hcard_le)).symm
  have hcard_eq : P.roots.card = P.natDegree := by
    rw [hroots_eq, hm_card, hdeg]
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard_eq
  rw [hroots_eq] at hprod
  simpa [m, mul_assoc] using hprod.symm

/-- At `(G, e, α, β) = (-10, 5, -1, 1)`, every complex eigenvalue of the 3-scale KPR coupling
matrix is real (`z.im = 0`). -/
theorem kpr3Matrix_test_spectrum_complex_im_eq_zero :
    ∀ z ∈ spectrum ℂ ((kpr3Matrix (-10) 5 (-1) 1).map Complex.ofReal), z.im = 0 := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, -, -, -, hs₁, hs₂, hs₃⟩ :=
    kpr3Matrix_test_three_real_eigenvalues
  have hroot₁ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hs₁
  have hroot₂ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hs₂
  have hroot₃ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hs₃
  have h12 : r₁ < r₂ := lt_trans hr₁.2 (by linarith [hr₂.1])
  have h23 : r₂ < r₃ := lt_trans hr₂.2 (by linarith [hr₃.1])
  have hfac := charpoly_kpr3Matrix_test_eq_prod h12 h23 hroot₁ hroot₂ hroot₃
  intro z hz
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    show (kpr3Matrix (-10) 5 (-1) 1).map Complex.ofReal =
      (kpr3Matrix (-10) 5 (-1) 1).map Complex.ofRealHom by rfl,
    Matrix.charpoly_map, hfac] at hz
  simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_C, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with ((rfl | rfl) | rfl) <;> simp

/-- Direct refutation of both Hurwitz stability and complex oscillatory eigenvalues at the
paper test parameters `(G, e, α, β) = (-10, 5, -1, 1)`. -/
theorem kpr3Matrix_test_not_hurwitz_and_not_oscillatory :
    (¬ ∀ z ∈ spectrum ℂ ((kpr3Matrix (-10) 5 (-1) 1).map Complex.ofReal), z.re < 0) ∧
    (¬ ∃ z ∈ spectrum ℂ ((kpr3Matrix (-10) 5 (-1) 1).map Complex.ofReal), z.im ≠ 0) := by
  constructor
  · intro hH
    obtain ⟨-, -, -, -, r₃, hr₃, -, -, -, -, -, hs₃⟩ := kpr3Matrix_test_three_real_eigenvalues
    have hroot₃ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hs₃
    have hz : (r₃ : ℂ) ∈ spectrum ℂ ((kpr3Matrix (-10) 5 (-1) 1).map Complex.ofReal) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
        show (kpr3Matrix (-10) 5 (-1) 1).map Complex.ofReal =
          (kpr3Matrix (-10) 5 (-1) 1).map Complex.ofRealHom by rfl,
        Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map]
      change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom r₃) _ = 0
      have hev := (Polynomial.hom_eval₂ (kpr3Matrix (-10) 5 (-1) 1).charpoly
        (RingHom.id ℝ) Complex.ofRealHom r₃).symm
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at hev
      rw [hev, Polynomial.IsRoot.eq_zero hroot₃, map_zero]
    have hre := hH (r₃ : ℂ) hz
    simp only [Complex.ofReal_re] at hre
    linarith [hr₃.1]
  · rintro ⟨z, hz, him⟩
    exact him (kpr3Matrix_test_spectrum_complex_im_eq_zero z hz)

/-- Characteristic polynomial of the decoupled (`e = 0`) 3-scale KPR matrix over `ℂ`. -/
theorem charpoly_kpr3Matrix_decoupled (G α β : ℝ) :
    ((kpr3Matrix G 0 α β).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (G : ℂ)) *
        ((Polynomial.X - Polynomial.C ((α : ℂ) + (β : ℂ) * Complex.I)) *
          (Polynomial.X - Polynomial.C ((α : ℂ) - (β : ℂ) * Complex.I))) := by
  rw [show (kpr3Matrix G 0 α β).map Complex.ofReal =
    (kpr3Matrix G 0 α β).map Complex.ofRealHom by rfl,
    Matrix.charpoly_map, charpoly_kpr3Matrix]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Polynomial.C_0, zero_mul, sub_zero, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow, map_pow]
  change (Polynomial.X - Polynomial.C (G : ℂ)) *
      ((Polynomial.X - Polynomial.C (α : ℂ)) ^ 2 + Polynomial.C (β : ℂ) ^ 2) =
    (Polynomial.X - Polynomial.C (G : ℂ)) *
      ((Polynomial.X - Polynomial.C ((α : ℂ) + (β : ℂ) * Complex.I)) *
        (Polynomial.X - Polynomial.C ((α : ℂ) - (β : ℂ) * Complex.I)))
  congr 1
  simp only [map_add, map_sub, map_mul]
  calc (Polynomial.X - Polynomial.C (α : ℂ)) ^ 2 + Polynomial.C (β : ℂ) ^ 2
      = (Polynomial.X - Polynomial.C (α : ℂ)) ^ 2 -
          (Polynomial.C (β : ℂ) * Polynomial.C Complex.I) ^ 2 := by
          have hI : Polynomial.C Complex.I ^ 2 = (-1 : Polynomial ℂ) := by
            rw [← map_pow, Complex.I_sq, map_neg, map_one]
          rw [mul_pow, hI]; ring
    _ = _ := by ring

/-- Exact complex spectrum of the decoupled (`e = 0`) 3-scale KPR matrix. -/
theorem mem_spectrum_kpr3Matrix_decoupled_iff (G α β : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((kpr3Matrix G 0 α β).map Complex.ofReal) ↔
      z = (G : ℂ) ∨ z = (α : ℂ) + (β : ℂ) * Complex.I ∨ z = (α : ℂ) - (β : ℂ) * Complex.I := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_kpr3Matrix_decoupled]
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]

/-- Explicit eigenvalues of the decoupled (`e = 0`) 3-scale KPR matrix as a linear operator. -/
theorem kpr3Matrix_decoupled_hasEigenvalues (G α β : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((kpr3Matrix G 0 α β).map Complex.ofReal)) (G : ℂ) ∧
    Module.End.HasEigenvalue (Matrix.toLin' ((kpr3Matrix G 0 α β).map Complex.ofReal))
      ((α : ℂ) + (β : ℂ) * Complex.I) ∧
    Module.End.HasEigenvalue (Matrix.toLin' ((kpr3Matrix G 0 α β).map Complex.ofReal))
      ((α : ℂ) - (β : ℂ) * Complex.I) := by
  simp [Module.End.hasEigenvalue_iff_mem_spectrum, mem_spectrum_kpr3Matrix_decoupled_iff]

/-- In the decoupled regime `e = 0`, `G < 0`, `α < 0`, `β ≠ 0`, the 3-scale KPR matrix is both
Hurwitz-stable and oscillatory. -/
theorem kpr3Matrix_decoupled_hurwitz_and_oscillatory {G α β : ℝ}
    (hG : G < 0) (hα : α < 0) (hβ : β ≠ 0) :
    (∀ z ∈ spectrum ℂ ((kpr3Matrix G 0 α β).map Complex.ofReal), z.re < 0) ∧
    ∃ z ∈ spectrum ℂ ((kpr3Matrix G 0 α β).map Complex.ofReal), z.im ≠ 0 := by
  constructor
  · intro z hz
    rw [mem_spectrum_kpr3Matrix_decoupled_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp [hG, hα]
  · refine ⟨(α : ℂ) + (β : ℂ) * Complex.I, ?_, ?_⟩
    · rw [mem_spectrum_kpr3Matrix_decoupled_iff]
      exact Or.inr (Or.inl rfl)
    · simpa using hβ

/-- Determinant of the negated 3-scale KPR coupling matrix. -/
theorem det_neg_kpr3Matrix (G e α β : ℝ) :
    (-kpr3Matrix G e α β).det = 2 * e ^ 2 * α - G * (α ^ 2 + β ^ 2) := by
  rw [Matrix.det_neg, Fintype.card_fin, det_kpr3Matrix]
  norm_num

/-- Any Hurwitz-stable 3-scale KPR coupling matrix satisfies `0 < (-kpr3Matrix G e α β).det`. -/
theorem det_neg_kpr3Matrix_pos_of_hurwitz {G e α β : ℝ}
    (hH : ∀ z ∈ spectrum ℂ ((kpr3Matrix G e α β).map Complex.ofReal), z.re < 0) :
    0 < (-kpr3Matrix G e α β).det := by
  have hroots : ∀ r : ℝ, (kpr3Matrix G e α β).charpoly.IsRoot r → r < 0 := by
    intro r hr
    have hz : (r : ℂ) ∈ spectrum ℂ ((kpr3Matrix G e α β).map Complex.ofReal) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
        show (kpr3Matrix G e α β).map Complex.ofReal =
          (kpr3Matrix G e α β).map Complex.ofRealHom by rfl,
        Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map]
      change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom r) _ = 0
      have hev := (Polynomial.hom_eval₂ (kpr3Matrix G e α β).charpoly
        (RingHom.id ℝ) Complex.ofRealHom r).symm
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at hev
      rw [hev, Polynomial.IsRoot.eq_zero hr, map_zero]
    have hre := hH (r : ℂ) hz
    simpa using hre
  have hlc : (0 : ℝ) ≤ (kpr3Matrix G e α β).charpoly.leadingCoeff := by
    rw [(Matrix.charpoly_monic _).leadingCoeff]
    exact zero_le_one
  have heval := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroots hlc
  rw [Matrix.eval_charpoly] at heval
  simpa using heval

/-- Necessary coupling stability bound for Hurwitz stability of `kpr3Matrix G e α β` when
`α < 0`: `e ^ 2 < G * (α ^ 2 + β ^ 2) / (2 * α)`. -/
theorem sq_lt_of_hurwitz_kpr3Matrix {G e α β : ℝ} (hα : α < 0)
    (hH : ∀ z ∈ spectrum ℂ ((kpr3Matrix G e α β).map Complex.ofReal), z.re < 0) :
    e ^ 2 < G * (α ^ 2 + β ^ 2) / (2 * α) := by
  have hdet := det_neg_kpr3Matrix_pos_of_hurwitz hH
  rw [det_neg_kpr3Matrix] at hdet
  have h2α : 2 * α < 0 := by linarith
  rw [lt_div_iff_of_neg h2α]
  linarith

/-- Specialization of the necessary coupling bound at `(G, α, β) = (-10, -1, 1)`: Hurwitz
stability requires `e ^ 2 < 10`, which fails at `e = 5` and holds at `e = 1`. -/
theorem kpr3Matrix_coupling_bound_test_params {e : ℝ}
    (hH : ∀ z ∈ spectrum ℂ ((kpr3Matrix (-10) e (-1) 1).map Complex.ofReal), z.re < 0) :
    e ^ 2 < 10 := by
  have h := sq_lt_of_hurwitz_kpr3Matrix (G := (-10 : ℝ)) (e := e) (α := (-1 : ℝ)) (β := (1 : ℝ))
    (by norm_num) hH
  norm_num at h
  exact h

/-- Determinant of the 3-scale KPR matrix at the coupled stable parameters
`(G, e, α, β) = (-10, 1, -1, 1)`. -/
theorem det_kpr3Matrix_coupled_stable_params :
    (kpr3Matrix (-10) 1 (-1) 1).det = -18 := by
  rw [det_kpr3Matrix]
  norm_num

/-- Characteristic polynomial of the 3-scale KPR matrix at `(G, e, α, β) = (-10, 1, -1, 1)`. -/
theorem charpoly_kpr3Matrix_coupled_stable_params :
    (kpr3Matrix (-10) 1 (-1) 1).charpoly =
      Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 + 20 * Polynomial.X + 18 := by
  rw [charpoly_kpr3Matrix]
  norm_num
  simp only [map_ofNat]
  ring

/-- At `(G, e, α, β) = (-10, 1, -1, 1)` (satisfying `e ^ 2 < 10`), the coupled 3-scale KPR
matrix is genuinely Hurwitz-stable and oscillatory. -/
theorem kpr3Matrix_coupled_hurwitz_and_oscillatory :
    (∀ z ∈ spectrum ℂ ((kpr3Matrix (-10) 1 (-1) 1).map Complex.ofReal), z.re < 0) ∧
    ∃ z ∈ spectrum ℂ ((kpr3Matrix (-10) 1 (-1) 1).map Complex.ofReal), z.im ≠ 0 := by
  let P := (kpr3Matrix (-10) 1 (-1) 1).charpoly
  have hP : P = Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 + 20 * Polynomial.X + 18 :=
    charpoly_kpr3Matrix_coupled_stable_params
  have heval : ∀ x : ℝ, P.eval x = x ^ 3 + 12 * x ^ 2 + 20 * x + 18 := by
    intro x; rw [hP]; simp
  obtain ⟨r₀, hr₀, hroot₀⟩ : ∃ r₀ ∈ Set.Ioo (-11 : ℝ) (-51 / 5), P.IsRoot r₀ := by
    refine exists_root_Ioo_of_neg_pos (by norm_num) ?_ ?_
    · rw [heval]; norm_num
    · rw [heval]; norm_num
  have hroot_eq : r₀ ^ 3 + 12 * r₀ ^ 2 + 20 * r₀ = -18 := by
    have h0 := Polynomial.IsRoot.eq_zero hroot₀
    rw [heval] at h0
    linarith
  let b : ℝ := 12 + r₀
  let c : ℝ := 20 + 12 * r₀ + r₀ ^ 2
  have hb_pos : 0 < b := by dsimp [b]; linarith [hr₀.1]
  let d : ℝ := (4 * c - b ^ 2) / 4
  have hd_pos : 0 < d := by
    dsimp [d, b, c]
    have hsq : (31 / 5 : ℝ) ^ 2 < (-(r₀ + 4)) ^ 2 := by
      have hlt : (31 / 5 : ℝ) < -(r₀ + 4) := by linarith [hr₀.2]
      nlinarith
    nlinarith
  have hfac : P = (Polynomial.X - Polynomial.C r₀) *
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
    rw [hP]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat]
    dsimp [b, c]
    linear_combination hroot_eq
  have hfacC : ((kpr3Matrix (-10) 1 (-1) 1).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (r₀ : ℂ)) *
        (Polynomial.X ^ 2 + Polynomial.C (b : ℂ) * Polynomial.X + Polynomial.C (c : ℂ)) := by
    rw [show (kpr3Matrix (-10) 1 (-1) 1).map Complex.ofReal =
      (kpr3Matrix (-10) 1 (-1) 1).map Complex.ofRealHom by rfl,
      Matrix.charpoly_map, show (kpr3Matrix (-10) 1 (-1) 1).charpoly = P from rfl, hfac]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rfl
  have hquad_iff : ∀ z : ℂ,
      z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ↔
        z = -((b / 2 : ℝ) : ℂ) + ((Real.sqrt d : ℝ) : ℂ) * Complex.I ∨
        z = -((b / 2 : ℝ) : ℂ) - ((Real.sqrt d : ℝ) : ℂ) * Complex.I := by
    intro z
    have hsqd : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
      exact_mod_cast Real.sq_sqrt hd_pos.le
    have hsplit : z ^ 2 + (b : ℂ) * z + (c : ℂ) =
        (z - (-((b / 2 : ℝ) : ℂ) + ((Real.sqrt d : ℝ) : ℂ) * Complex.I)) *
          (z - (-((b / 2 : ℝ) : ℂ) - ((Real.sqrt d : ℝ) : ℂ) * Complex.I)) := by
      have hdc : (d : ℂ) = (c : ℂ) - (b : ℂ) ^ 2 / 4 := by
        dsimp [d]
        push_cast
        ring
      calc
        z ^ 2 + (b : ℂ) * z + (c : ℂ)
            = (z + (b : ℂ) / 2) ^ 2 + (d : ℂ) := by rw [hdc]; ring
        _ = (z + (b : ℂ) / 2) ^ 2 - (((Real.sqrt d : ℝ) : ℂ) * Complex.I) ^ 2 := by
            rw [mul_pow, Complex.I_sq, hsqd]; ring
        _ = _ := by push_cast; ring
    rw [hsplit, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hfacC] at hz
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | hq
    · simp only [Complex.ofReal_re]
      linarith [hr₀.2]
    · rw [hquad_iff] at hq
      rcases hq with rfl | rfl <;> simp <;> linarith
  · refine ⟨-((b / 2 : ℝ) : ℂ) + ((Real.sqrt d : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hfacC]
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
      right
      exact (hquad_iff _).mpr (Or.inl rfl)
    · simp [ne_of_gt (Real.sqrt_pos.mpr hd_pos)]

end KPR3Scale

end Papers.arxiv_2510_14964
