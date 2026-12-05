module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Nagahara, Takuya Ikeda, and Ritsuki
   Hoshimoto, "Switched Systems Control via Discreteness-Promoting Regularization",
   arXiv:2505.01803 (v1), https://arxiv.org/abs/2505.01803. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Switched Systems Control and Discreteness-Promoting Regularization: Problem Formulation

Mathematical formulation of finite-horizon optimal control for continuous-time linear switched
systems, their exact one-hot control-affine reformulation, and continuous simplex relaxations with
discreteness-promoting integral regularization under standard Lean axioms.

## Main declarations

* Vector and signal quantities: `lpVecNorm`, `lpVecNorm_nonneg`, `lpVecNorm_zero`,
  `lpVecNorm_one`, `lpVecNorm_two_sq`, `lpVecNorm_rpow`, `hadamardProd`, `hadamardProd_eq_mul`,
  `hadamardProd_comm`, `hadamardProd_assoc`, `lpSignalNorm`, `lpSignalNorm_one`,
  `lpSignalNorm_two_sq`.
* Switched and control-affine plant models: `plantPhi`, `plantPhi_mulVec`,
  `plantPhi_mulVec_eq_sum_smul`, `plantPhi_mulVec_single`, `oneHotOfSignal`,
  `IsSwitchingSignal`, `IsOneHotVec`, `isOneHotVec_iff_exists_single`, `relaxedControlSet`,
  `relaxedControlSet_eq_stdSimplex`, `convex_relaxedControlSet`, `isCompact_relaxedControlSet`,
  `isClosed_relaxedControlSet`, `nonempty_relaxedControlSet`,
  `convexHull_oneHotVec_eq_relaxedControlSet`.
* Carathéodory state trajectories and origin non-reachability: `IsSwitchedTrajectory`,
  `IsControlTrajectory`, `isSwitchedTrajectory_iff_ac_ae_hasDerivAt`,
  `isControlTrajectory_iff_ac_ae_hasDerivAt`, `controlTrajectory`, `switchedTrajectory`,
  `isControlTrajectory_controlTrajectory`, `eqOn_controlTrajectory_of_isControlTrajectory`,
  `controlTrajectory_eqOn_of_ae_eq`, `isSwitchedTrajectory_switchedTrajectory`,
  `eqOn_switchedTrajectory_of_isSwitchedTrajectory`, `controlTrajectory_end_ne_zero_of_ne_zero`,
  `switchedTrajectory_end_ne_zero_of_ne_zero`.
* Optimal control problems and equivalence: `terminalCost`, `terminalCost_nonneg_of_posSemidef`,
  `terminalCost_pos_of_posDef`, `switchedCost`, `IsOptimalSwitchingSignal`, `IsOneHotControl`,
  `controlTerminalCost`, `IsOptimalOneHotControl`, `signalOfOneHotControl`,
  `isOptimalSwitchingSignal_iff_isOptimalOneHotControl_oneHotOfSignal`,
  `isOptimalSwitchingSignal_signalOfOneHotControl`, `regularizationTerm`, `relaxedCost`,
  `IsRelaxedAdmissible`, `IsOptimalRelaxedControl`.
* Regularization functionals and discreteness-promoting structure: `soavPsi`,
  `soavPsi_eq_card_of_mem_relaxedControlSet`, `regularizationTerm_soavPsi_eq`, `l1MinusL2Psi`,
  `l1MinusL2Psi_eq_on_relaxedControlSet`, `regularizationTerm_l1MinusL2Psi_eq_lpSignalNorm_sub`,
  `convexOn_univ_sum_coord`, `convexOn_univ_sum_sq`, `l1MinusL2Psi_dc_on_relaxedControlSet`,
  `IsDiscretenessPromotingWith`, `IsDiscretenessPromoting`, `quadDiscretenessComp`,
  `quadDiscretenessPsi`, `isDiscretenessPromoting_quadDiscretenessPsi`,
  `isDiscretenessPromoting_l1MinusL2Psi`, `not_isDiscretenessPromoting_soavPsi`,
  `shiftedSoavPsi`, `not_isDiscretenessPromoting_shiftedSoavPsi`.

## Source correspondence

* `main.tex`, Section I Notation (Eqs. (1)–(3)):
  `lpVecNorm`, `hadamardProd`, `lpSignalNorm`.
* `main.tex`, Section II: `IsSwitchedTrajectory`,
  `switchedTrajectory`, `switchedTrajectory_end_ne_zero_of_ne_zero`, `terminalCost`,
  `switchedCost`, `IsOptimalSwitchingSignal`.
* `main.tex`, Section III.A: `plantPhi`, `oneHotOfSignal`, `IsOneHotVec`, `IsOneHotControl`,
  `IsOptimalOneHotControl`, `signalOfOneHotControl`,
  `isOptimalSwitchingSignal_iff_isOptimalOneHotControl_oneHotOfSignal`,
  `isOptimalSwitchingSignal_signalOfOneHotControl`, `relaxedControlSet`, `regularizationTerm`,
  `relaxedCost`, `IsRelaxedAdmissible`, `IsOptimalRelaxedControl`.
* `main.tex`, Section III.B:
  `soavPsi`, `regularizationTerm_soavPsi_eq`, `l1MinusL2Psi`,
  `regularizationTerm_l1MinusL2Psi_eq_lpSignalNorm_sub`,
  `convexHull_oneHotVec_eq_relaxedControlSet`, `l1MinusL2Psi_dc_on_relaxedControlSet`,
  `IsDiscretenessPromotingWith`, `IsDiscretenessPromoting`, `quadDiscretenessPsi`,
  `isDiscretenessPromoting_quadDiscretenessPsi`, `isDiscretenessPromoting_l1MinusL2Psi`,
  `not_isDiscretenessPromoting_soavPsi`, `shiftedSoavPsi`,
  `not_isDiscretenessPromoting_shiftedSoavPsi`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_01803

/-! ### Vector and Signal Norm Notation -/

/-- Vector `ℓ^p` quantity `(∑ i, |x i| ^ p) ^ (1 / p)` on `Fin N → ℝ`. -/
@[expose] noncomputable def lpVecNorm {N : ℕ} (p : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, |x i| ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpVecNorm`. -/
theorem lpVecNorm_def {N : ℕ} (p : ℝ) (x : Fin N → ℝ) :
    lpVecNorm p x = (∑ i : Fin N, |x i| ^ p) ^ (1 / p) := rfl

/-- Nonnegativity of `lpVecNorm p x`. -/
theorem lpVecNorm_nonneg {N : ℕ} (p : ℝ) (x : Fin N → ℝ) :
    0 ≤ lpVecNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p) _

/-- `lpVecNorm p 0 = 0` for `0 < p`. -/
@[simp, grind =]
theorem lpVecNorm_zero {N : ℕ} {p : ℝ} (hp : 0 < p) :
    lpVecNorm p (0 : Fin N → ℝ) = 0 := by
  rw [lpVecNorm_def]
  have hsum : (∑ i : Fin N, |(0 : Fin N → ℝ) i| ^ p) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [Real.zero_rpow hp.ne']
  rw [hsum, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- At `p = 1`, `lpVecNorm 1 x` equals the sum of coordinate absolute values. -/
@[simp, grind =]
theorem lpVecNorm_one {N : ℕ} (x : Fin N → ℝ) :
    lpVecNorm 1 x = ∑ i : Fin N, |x i| := by
  simp [lpVecNorm]

/-- Raising `lpVecNorm p x` to the power `p > 0` recovers `∑ i, |x i| ^ p`. -/
theorem lpVecNorm_rpow {N : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin N → ℝ) :
    lpVecNorm p x ^ p = ∑ i : Fin N, |x i| ^ p := by
  rw [lpVecNorm_def, ← Real.rpow_mul
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Squared Euclidean expression `lpVecNorm 2 x ^ 2 = ∑ i, x i ^ 2`. -/
@[simp, grind =]
theorem lpVecNorm_two_sq {N : ℕ} (x : Fin N → ℝ) :
    lpVecNorm 2 x ^ 2 = ∑ i : Fin N, x i ^ 2 := by
  have h2 : lpVecNorm 2 x ^ (2 : ℕ) = lpVecNorm 2 x ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
  rw [h2, lpVecNorm_rpow two_pos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- Hadamard (entrywise) product `x ⊙ y` on `Fin N → ℝ`. -/
@[expose] def hadamardProd {N : ℕ} (x y : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ x i * y i

/-- Definitional unfolding of `hadamardProd`. -/
theorem hadamardProd_def {N : ℕ} (x y : Fin N → ℝ) :
    hadamardProd x y = fun i ↦ x i * y i := rfl

@[simp, grind =]
theorem hadamardProd_apply {N : ℕ} (x y : Fin N → ℝ) (i : Fin N) :
    hadamardProd x y i = x i * y i := rfl

/-- `hadamardProd` coincides with pointwise multiplication on `Fin N → ℝ`. -/
theorem hadamardProd_eq_mul {N : ℕ} (x y : Fin N → ℝ) :
    hadamardProd x y = x * y := rfl

/-- Commutativity of `hadamardProd`. -/
theorem hadamardProd_comm {N : ℕ} (x y : Fin N → ℝ) :
    hadamardProd x y = hadamardProd y x := by
  ext i; exact mul_comm (x i) (y i)

/-- Associativity of `hadamardProd`. -/
theorem hadamardProd_assoc {N : ℕ} (x y z : Fin N → ℝ) :
    hadamardProd (hadamardProd x y) z = hadamardProd x (hadamardProd y z) := by
  ext i; exact mul_assoc (x i) (y i) (z i)

/-- Signal `L^p` quantity `(∫ t in 0..T, lpVecNorm p (u t) ^ p) ^ (1 / p)` over `[0, T]`. -/
@[expose] noncomputable def lpSignalNorm {N : ℕ} (p T : ℝ) (u : ℝ → Fin N → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, lpVecNorm p (u t) ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpSignalNorm`. -/
theorem lpSignalNorm_def {N : ℕ} (p T : ℝ) (u : ℝ → Fin N → ℝ) :
    lpSignalNorm p T u = (∫ t in (0 : ℝ)..T, lpVecNorm p (u t) ^ p) ^ (1 / p) := rfl

/-- At `p = 1`, `lpSignalNorm 1 T u = ∫ t in 0..T, ∑ i, |u t i|`. -/
@[simp, grind =]
theorem lpSignalNorm_one {N : ℕ} (T : ℝ) (u : ℝ → Fin N → ℝ) :
    lpSignalNorm 1 T u = ∫ t in (0 : ℝ)..T, ∑ i : Fin N, |u t i| := by
  simp [lpSignalNorm]

/-- Squared `L^2` signal norm when the energy integral is nonnegative. -/
theorem lpSignalNorm_two_sq_of_integral_nonneg {N : ℕ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (h_int : 0 ≤ ∫ t in (0 : ℝ)..T, lpVecNorm 2 (u t) ^ 2) :
    lpSignalNorm 2 T u ^ 2 = ∫ t in (0 : ℝ)..T, ∑ i : Fin N, u t i ^ 2 := by
  have hpow : ∀ t : ℝ, lpVecNorm 2 (u t) ^ (2 : ℝ) = lpVecNorm 2 (u t) ^ 2 :=
    fun t ↦ Real.rpow_natCast _ 2
  have h_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, lpVecNorm 2 (u t) ^ (2 : ℝ) := by
    simpa only [hpow] using h_int
  have hsq : lpSignalNorm 2 T u ^ 2 = ∫ t in (0 : ℝ)..T, lpVecNorm 2 (u t) ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, lpSignalNorm_def, ← Real.rpow_mul h_nonneg]
    norm_num
  rw [hsq]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [hpow t, lpVecNorm_two_sq]

/-- Squared `L^2` signal norm `lpSignalNorm 2 T u ^ 2 = ∫ t in 0..T, ∑ i, u t i ^ 2` for `0 ≤ T`. -/
theorem lpSignalNorm_two_sq {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : ℝ → Fin N → ℝ) :
    lpSignalNorm 2 T u ^ 2 = ∫ t in (0 : ℝ)..T, ∑ i : Fin N, u t i ^ 2 :=
  lpSignalNorm_two_sq_of_integral_nonneg
    (intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (lpVecNorm 2 (u t)))

/-! ### Control-Affine Plant Matrix, One-Hot Vectors, and Simplex Relaxation Set -/

/-- Control-affine plant matrix `Φ(x) = [A₁ x, …, A_N x] ∈ ℝ^{n × N}`. -/
@[expose] def plantPhi {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun j i ↦ (A i *ᵥ x) j

/-- Definitional unfolding of `plantPhi`. -/
theorem plantPhi_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    plantPhi A x = Matrix.of fun j i ↦ (A i *ᵥ x) j := rfl

@[simp, grind =]
theorem plantPhi_apply {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j : Fin n) (i : Fin N) :
    plantPhi A x j i = (A i *ᵥ x) j := rfl

/-- Action of `plantPhi A x` on a control vector `u : Fin N → ℝ`. -/
@[simp, grind =]
theorem plantPhi_mulVec {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (u : Fin N → ℝ) :
    plantPhi A x *ᵥ u = ∑ i : Fin N, u i • (A i *ᵥ x) := by
  ext j
  simp only [mulVec, dotProduct, plantPhi_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- Rewriting `plantPhi A x *ᵥ u` via the linear combination of mode matrices `∑ i, u_i A_i`. -/
theorem plantPhi_mulVec_eq_sum_smul {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (u : Fin N → ℝ) :
    plantPhi A x *ᵥ u = (∑ i : Fin N, u i • A i) *ᵥ x := by
  rw [plantPhi_mulVec, sum_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_mulVec (u i) (A i) x).symm

/-- Column `i` of `plantPhi A x` is the `i`-th subsystem vector field `A_i x`. -/
@[simp, grind =]
theorem plantPhi_col {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin N) :
    (plantPhi A x).col i = A i *ᵥ x := by
  ext j; rfl

/-- Evaluating `plantPhi A x *ᵥ e_i` selects the `i`-th subsystem vector field `A_i x`. -/
@[grind =]
theorem plantPhi_mulVec_single {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin N) :
    plantPhi A x *ᵥ Pi.single i 1 = A i *ᵥ x := by
  ext j; simp

/-- One-hot control signal `t ↦ e_{σ(t)}` induced by a switching signal `σ : ℝ → Fin N`. -/
@[expose] def oneHotOfSignal {N : ℕ} (σ : ℝ → Fin N) (t : ℝ) : Fin N → ℝ :=
  Pi.single (σ t) 1

/-- Definitional unfolding of `oneHotOfSignal`. -/
theorem oneHotOfSignal_def {N : ℕ} (σ : ℝ → Fin N) :
    oneHotOfSignal σ = fun t ↦ Pi.single (σ t) 1 := rfl

@[simp, grind =]
theorem oneHotOfSignal_apply {N : ℕ} (σ : ℝ → Fin N) (t : ℝ) :
    oneHotOfSignal σ t = Pi.single (σ t) 1 := rfl

/-- Admissible switching signal on `[0, T]`: Lebesgue a.e.-measurable mode map `σ : ℝ → Fin N`. -/
@[expose] def IsSwitchingSignal {N : ℕ} (T : ℝ) (σ : ℝ → Fin N) : Prop :=
  AEMeasurable σ (volume.restrict (Icc 0 T))

/-- Definitional unfolding of `IsSwitchingSignal`. -/
theorem isSwitchingSignal_def {N : ℕ} (T : ℝ) (σ : ℝ → Fin N) :
    IsSwitchingSignal T σ = AEMeasurable σ (volume.restrict (Icc 0 T)) := rfl

@[simp, grind =]
theorem isSwitchingSignal_iff {N : ℕ} (T : ℝ) (σ : ℝ → Fin N) :
    IsSwitchingSignal T σ ↔ AEMeasurable σ (volume.restrict (Icc 0 T)) := Iff.rfl

/-- Every admissible switching signal induces an a.e. strongly measurable one-hot control. -/
theorem IsSwitchingSignal.aestronglyMeasurable_oneHotOfSignal {N : ℕ} {T : ℝ} {σ : ℝ → Fin N}
    (hσ : IsSwitchingSignal T σ) :
    AEStronglyMeasurable (oneHotOfSignal σ) (volume.restrict (Icc 0 T)) :=
  (continuous_of_discreteTopology (f := fun i : Fin N ↦ (Pi.single i 1 : Fin N → ℝ))).measurable
    |>.comp_aemeasurable hσ |>.aestronglyMeasurable

/-- Binary unit-sum constraint characterizing one-hot vectors in `Fin N → ℝ`. -/
@[expose] def IsOneHotVec {N : ℕ} (u : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, u i = 0 ∨ u i = 1) ∧ ∑ i : Fin N, u i = 1

/-- Definitional unfolding of `IsOneHotVec`. -/
theorem isOneHotVec_def {N : ℕ} (u : Fin N → ℝ) :
    IsOneHotVec u = ((∀ i : Fin N, u i = 0 ∨ u i = 1) ∧ ∑ i : Fin N, u i = 1) := rfl

@[simp, grind =]
theorem isOneHotVec_iff {N : ℕ} (u : Fin N → ℝ) :
    IsOneHotVec u ↔ (∀ i : Fin N, u i = 0 ∨ u i = 1) ∧ ∑ i : Fin N, u i = 1 := Iff.rfl

/-- Every standard basis vector `Pi.single i 1` is one-hot. -/
theorem isOneHotVec_single {N : ℕ} (i : Fin N) : IsOneHotVec (Pi.single i 1) := by
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hji : j = i
  · subst hji; exact Or.inr (Pi.single_eq_same j 1)
  · exact Or.inl (Pi.single_eq_of_ne hji 1)

/-- `IsOneHotVec u` holds if and only if `u` is a canonical basis vector `Pi.single i 1`. -/
theorem isOneHotVec_iff_exists_single {N : ℕ} {u : Fin N → ℝ} :
    IsOneHotVec u ↔ ∃ i : Fin N, u = Pi.single i 1 := by
  refine ⟨fun ⟨hbin, hsum⟩ ↦ ?_, fun ⟨i, hu⟩ ↦ hu ▸ isOneHotVec_single i⟩
  have hnn : ∀ j : Fin N, 0 ≤ u j := fun j ↦ by rcases hbin j with hj | hj <;> simp [hj]
  have hex : ∃ i : Fin N, u i ≠ 0 := by
    by_contra hzero; push Not at hzero
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hzero i]
  obtain ⟨i, hi_ne⟩ := hex
  have hi_one : u i = 1 := (hbin i).resolve_left hi_ne
  refine ⟨i, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hi_one]
  · rw [Pi.single_eq_of_ne hji]
    have hpair : u i + u j ≤ ∑ k : Fin N, u k :=
      Finset.add_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
    linarith [hnn j]

/-- `oneHotOfSignal σ t` is pointwise a one-hot vector. -/
theorem isOneHotVec_oneHotOfSignal {N : ℕ} (σ : ℝ → Fin N) (t : ℝ) :
    IsOneHotVec (oneHotOfSignal σ t) :=
  isOneHotVec_single (σ t)

/-- Relaxed control set `𝒰 = {u ∈ ℝ^N | (∀ i, u_i ∈ [0, 1]) ∧ ∑ i, u_i = 1}`. -/
@[expose] def relaxedControlSet (N : ℕ) : Set (Fin N → ℝ) :=
  {u | (∀ i : Fin N, u i ∈ Icc (0 : ℝ) 1) ∧ ∑ i : Fin N, u i = 1}

/-- Definitional unfolding of `relaxedControlSet`. -/
theorem relaxedControlSet_def (N : ℕ) :
    relaxedControlSet N = {u | (∀ i : Fin N, u i ∈ Icc (0 : ℝ) 1) ∧ ∑ i : Fin N, u i = 1} := rfl

@[simp, grind =]
theorem mem_relaxedControlSet_iff {N : ℕ} {u : Fin N → ℝ} :
    u ∈ relaxedControlSet N ↔ (∀ i : Fin N, u i ∈ Icc (0 : ℝ) 1) ∧ ∑ i : Fin N, u i = 1 :=
  Iff.rfl

/-- Identification of `relaxedControlSet N` with the weight embedding of `Convexity.StdSimplex`. -/
theorem relaxedControlSet_eq_stdSimplex {N : ℕ} :
    relaxedControlSet N =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ (t.weights : Fin N → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext u
  simp only [mem_relaxedControlSet_iff, mem_inter_iff, mem_iInter, mem_Icc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hIcc, hsum⟩ ↦ ⟨fun i ↦ (hIcc i).1, hsum⟩,
    fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ ⟨hnn i, ?_⟩, hsum⟩⟩
  exact hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)

/-- Every canonical basis vector `Pi.single i 1` belongs to `relaxedControlSet N`. -/
theorem single_mem_relaxedControlSet {N : ℕ} (i : Fin N) :
    Pi.single i 1 ∈ relaxedControlSet N := by
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

/-- Every one-hot vector belongs to `relaxedControlSet N`. -/
theorem IsOneHotVec.mem_relaxedControlSet {N : ℕ} {u : Fin N → ℝ} (hu : IsOneHotVec u) :
    u ∈ relaxedControlSet N := by
  obtain ⟨i, rfl⟩ := isOneHotVec_iff_exists_single.mp hu
  exact single_mem_relaxedControlSet i

/-- Nonemptiness of `relaxedControlSet N` when `N ≠ 0`. -/
theorem nonempty_relaxedControlSet {N : ℕ} [NeZero N] : (relaxedControlSet N).Nonempty :=
  ⟨Pi.single 0 1, single_mem_relaxedControlSet 0⟩

/-- Sup-norm bound `‖u‖ ≤ 1` for vectors in `relaxedControlSet N`. -/
theorem norm_le_one_of_mem_relaxedControlSet {N : ℕ} {u : Fin N → ℝ}
    (hu : u ∈ relaxedControlSet N) : ‖u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hu.1 i).1]
  exact (hu.1 i).2

/-- Convexity of `relaxedControlSet N`. -/
theorem convex_relaxedControlSet {N : ℕ} : Convex ℝ (relaxedControlSet N) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hu.1 i).1) (mul_nonneg hb (hv.1 i).1), ?_⟩, ?_⟩
  · calc a * u i + b * v i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hv.1 i).2 hb)
      _ = 1 := by linarith
  · simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu.2, hv.2, mul_one, hab]

/-- Closedness of `relaxedControlSet N`. -/
theorem isClosed_relaxedControlSet {N : ℕ} : IsClosed (relaxedControlSet N) := by
  have heq : relaxedControlSet N =
      (⋂ i : Fin N, {u : Fin N → ℝ | 0 ≤ u i ∧ u i ≤ 1}) ∩
        {u : Fin N → ℝ | ∑ i : Fin N, u i = 1} := by
    ext u; simp [mem_relaxedControlSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) ?_
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · exact isClosed_eq (by fun_prop) continuous_const

/-- Compactness of `relaxedControlSet N`. -/
theorem isCompact_relaxedControlSet {N : ℕ} : IsCompact (relaxedControlSet N) :=
  IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := 1))
    isClosed_relaxedControlSet fun _ hu ↦ ⟨fun i ↦ (hu.1 i).1, fun i ↦ (hu.1 i).2⟩

/-- The relaxed control set `relaxedControlSet N` is the convex hull of the one-hot vectors. -/
theorem convexHull_oneHotVec_eq_relaxedControlSet {N : ℕ} :
    convexHull ℝ {u : Fin N → ℝ | IsOneHotVec u} = relaxedControlSet N := by
  refine Subset.antisymm (convexHull_min (fun _ hu ↦ hu.mem_relaxedControlSet)
    convex_relaxedControlSet) fun u hu ↦ ?_
  have hrepr : Finset.univ.centerMass u (fun i : Fin N ↦ (Pi.single i 1 : Fin N → ℝ)) = u := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hu.2]
    ext j; simp [Pi.single_apply]
  rw [← hrepr]
  exact Finset.univ.centerMass_mem_convexHull (fun i _ ↦ (hu.1 i).1)
    (hu.2.symm ▸ zero_lt_one) (fun i _ ↦ isOneHotVec_single i)

/-! ### Carathéodory State Trajectories and Origin Non-Reachability -/

private noncomputable def plantCLM {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin N → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ∑ i : Fin N, v i • (Matrix.mulVecLin (A i)).toContinuousLinearMap

private lemma plantCLM_apply {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin N → ℝ) (x : Fin n → ℝ) : plantCLM A v x = plantPhi A x *ᵥ v := by simp [plantCLM]

private lemma aestronglyMeasurable_plantCLM {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} {u : ℝ → Fin N → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (fun t ↦ plantCLM A (u t)) (volume.restrict (Icc 0 T)) :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    ((continuous_apply i).comp_aestronglyMeasurable hu).smul_const _

private lemma norm_plantCLM_le {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (v : Fin N → ℝ) :
    ‖plantCLM A v‖ ≤ (∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖) * ‖v‖ := by
  calc ‖plantCLM A v‖
    _ ≤ ∑ i : Fin N, ‖v i • (Matrix.mulVecLin (A i)).toContinuousLinearMap‖ := norm_sum_le _ _
    _ = ∑ i : Fin N, ‖v i‖ * ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ :=
        Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
    _ ≤ ∑ i : Fin N, ‖v‖ * ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)
    _ = (∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖) * ‖v‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma integrableOn_norm_plantCLM {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} {u : ℝ → Fin N → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    IntegrableOn (fun t ↦ ‖plantCLM A (u t)‖) (Icc 0 T) := by
  refine (hu_int.const_mul
    (∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖)).mono'
    (aestronglyMeasurable_plantCLM A hu_meas).norm ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_plantCLM_le A (u t)

private lemma isCaratheodoryLipschitzOn_plantPhi {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) {T : ℝ} {u : ℝ → Fin N → ℝ} (hT : 0 ≤ T)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ plantPhi A x *ᵥ u t) 0 T
      (fun t ↦ ‖plantCLM A (u t)‖) := by
  simpa only [Pi.zero_apply, add_zero, plantCLM_apply] using
    ODE.isCaratheodoryLipschitzOn_linear (A := fun t ↦ plantCLM A (u t)) (g := 0) hT
      (aestronglyMeasurable_plantCLM A hu_meas) (integrableOn_norm_plantCLM A hu_meas hu_int)
      integrableOn_zero

/-- Any a.e. strongly measurable control valued a.e. in `relaxedControlSet N` is norm-integrable
on `[0, T]`. -/
theorem integrableOn_norm_of_ae_mem_relaxedControlSet {N : ℕ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) :
    IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hu_meas.norm ?_
  filter_upwards [hu_mem] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_le_one_of_mem_relaxedControlSet ht

/-- Carathéodory trajectory predicate on `[0, T]` for the switched linear system
`ẋ(t) = A_{σ(t)} x(t)` with initial state `x(0) = ξ`. -/
@[expose] def IsSwitchedTrajectory {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧ ∀ t ∈ Icc 0 T, x t = ξ + ∫ s in (0 : ℝ)..t, A (σ s) *ᵥ x s

/-- Definitional unfolding of `IsSwitchedTrajectory`. -/
theorem isSwitchedTrajectory_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) (x : ℝ → Fin n → ℝ) :
    IsSwitchedTrajectory A ξ T σ x = (ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧
      ∀ t ∈ Icc 0 T, x t = ξ + ∫ s in (0 : ℝ)..t, A (σ s) *ᵥ x s) := rfl

@[simp, grind =]
theorem isSwitchedTrajectory_iff {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) (x : ℝ → Fin n → ℝ) :
    IsSwitchedTrajectory A ξ T σ x ↔ ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧
      ∀ t ∈ Icc 0 T, x t = ξ + ∫ s in (0 : ℝ)..t, A (σ s) *ᵥ x s := Iff.rfl

/-- Carathéodory trajectory predicate on `[0, T]` for the control-affine system
`ẋ(t) = Φ(x(t)) u(t)` with initial state `x(0) = ξ`. -/
@[expose] def IsControlTrajectory {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧
    ∀ t ∈ Icc 0 T, x t = ξ + ∫ s in (0 : ℝ)..t, plantPhi A (x s) *ᵥ u s

/-- Definitional unfolding of `IsControlTrajectory`. -/
theorem isControlTrajectory_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) (x : ℝ → Fin n → ℝ) :
    IsControlTrajectory A ξ T u x = (ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧
      ∀ t ∈ Icc 0 T, x t = ξ + ∫ s in (0 : ℝ)..t, plantPhi A (x s) *ᵥ u s) := rfl

@[simp, grind =]
theorem isControlTrajectory_iff {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) (x : ℝ → Fin n → ℝ) :
    IsControlTrajectory A ξ T u x ↔ ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧
      ∀ t ∈ Icc 0 T, x t = ξ + ∫ s in (0 : ℝ)..t, plantPhi A (x s) *ᵥ u s := Iff.rfl

/-- Under `oneHotOfSignal σ`, `IsControlTrajectory` and `IsSwitchedTrajectory` are identical. -/
theorem isControlTrajectory_oneHotOfSignal_iff {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) (x : ℝ → Fin n → ℝ) :
    IsControlTrajectory A ξ T (oneHotOfSignal σ) x ↔ IsSwitchedTrajectory A ξ T σ x := by
  simp only [isControlTrajectory_iff, isSwitchedTrajectory_iff, oneHotOfSignal_apply,
    plantPhi_mulVec_single]

/-- Absolute-continuity and a.e.-derivative characterization of `IsControlTrajectory`. -/
theorem isControlTrajectory_iff_ac_ae_hasDerivAt {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ}
    {u : ℝ → Fin N → ℝ} {x : ℝ → Fin n → ℝ} (hT : 0 ≤ T)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    IsControlTrajectory A ξ T u x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧ x 0 = ξ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (plantPhi A (x t) *ᵥ u t) t := by
  have hf := isCaratheodoryLipschitzOn_plantPhi A hT hu_meas hu_int
  refine ⟨fun ⟨hx_cont, hx0, hsol⟩ ↦ ?_, fun ⟨hx_ac, hx0, hderiv⟩ ↦ ?_⟩
  · have h_iff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x) hT (hf.integrableOn_comp hx_cont)).mpr fun t ht ↦ by rw [hx0]; exact hsol t ht
    exact ⟨h_iff.1, hx0, h_iff.2⟩
  · have hx_cont : ContinuousOn x (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hx_ac.continuousOn
    have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x) hT (hf.integrableOn_comp hx_cont)).mp ⟨hx_ac, hderiv⟩
    exact ⟨hx_cont, hx0, fun t ht ↦ by rw [← hx0]; exact hsol t ht⟩

/-- Absolute-continuity and a.e.-derivative characterization of `IsSwitchedTrajectory`. -/
theorem isSwitchedTrajectory_iff_ac_ae_hasDerivAt {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ}
    {σ : ℝ → Fin N} {x : ℝ → Fin n → ℝ} (hT : 0 ≤ T) (hσ : IsSwitchingSignal T σ) :
    IsSwitchedTrajectory A ξ T σ x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧ x 0 = ξ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (A (σ t) *ᵥ x t) t := by
  have hu_meas := hσ.aestronglyMeasurable_oneHotOfSignal
  have hu_int := integrableOn_norm_of_ae_mem_relaxedControlSet hu_meas
    (Eventually.of_forall fun t ↦ (isOneHotVec_oneHotOfSignal σ t).mem_relaxedControlSet)
  rw [← isControlTrajectory_oneHotOfSignal_iff,
    isControlTrajectory_iff_ac_ae_hasDerivAt hT hu_meas hu_int]
  simp only [oneHotOfSignal_apply, plantPhi_mulVec_single]

/-- Canonical state trajectory `x(u; ·)` of `ẋ(t) = Φ(x(t)) u(t)`, `x(0) = ξ` on `[0, T]`. -/
noncomputable def controlTrajectory {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) : ℝ → Fin n → ℝ :=
  @dite _ (ODE.IsCaratheodoryLipschitzOn (fun t x ↦ plantPhi A x *ᵥ u t) 0 T
      (fun t ↦ ‖plantCLM A (u t)‖))
    (Classical.propDecidable _) (fun hf ↦ hf.forwardSol ξ) (fun _ ↦ fun _ ↦ ξ)

/-- Canonical state trajectory of `ẋ(t) = A_{σ(t)} x(t)`, `x(0) = ξ` on `[0, T]`. -/
@[expose] noncomputable def switchedTrajectory {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) : ℝ → Fin n → ℝ :=
  controlTrajectory A ξ T (oneHotOfSignal σ)

/-- Definitional unfolding of `switchedTrajectory`. -/
theorem switchedTrajectory_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) :
    switchedTrajectory A ξ T σ = controlTrajectory A ξ T (oneHotOfSignal σ) := rfl

/-- `controlTrajectory` under `oneHotOfSignal σ` coincides with `switchedTrajectory`. -/
theorem controlTrajectory_oneHotOfSignal_eq {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) :
    controlTrajectory A ξ T (oneHotOfSignal σ) = switchedTrajectory A ξ T σ := rfl

/-- Initial condition `controlTrajectory A ξ T u 0 = ξ`. -/
@[simp, grind =]
theorem controlTrajectory_zero {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) : controlTrajectory A ξ T u 0 = ξ := by
  classical
  dsimp only [controlTrajectory]; split_ifs with hf
  · exact hf.forwardSol_initial ξ
  · rfl

/-- Initial condition `switchedTrajectory A ξ T σ 0 = ξ`. -/
@[simp, grind =]
theorem switchedTrajectory_zero {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) : switchedTrajectory A ξ T σ 0 = ξ :=
  controlTrajectory_zero A ξ T (oneHotOfSignal σ)

/-- Continuity of `controlTrajectory A ξ T u` on `[0, T]`. -/
theorem continuousOn_controlTrajectory {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) :
    ContinuousOn (controlTrajectory A ξ T u) (Icc 0 T) := by
  classical
  dsimp only [controlTrajectory]; split_ifs with hf
  · exact hf.continuousOn_forwardSol ξ
  · exact continuousOn_const

/-- Continuity of `switchedTrajectory A ξ T σ` on `[0, T]`. -/
theorem continuousOn_switchedTrajectory {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) :
    ContinuousOn (switchedTrajectory A ξ T σ) (Icc 0 T) :=
  continuousOn_controlTrajectory A ξ T (oneHotOfSignal σ)

private lemma controlTrajectory_eq_forwardSol {n N : ℕ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ plantPhi A x *ᵥ u t) 0 T
      (fun t ↦ ‖plantCLM A (u t)‖)) :
    controlTrajectory A ξ T u = hf.forwardSol ξ :=
  dite_eq_left hf

/-- Integral equation satisfied by `controlTrajectory A ξ T u` on `[0, T]`. -/
theorem controlTrajectory_eq_add_intervalIntegral {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hT : 0 ≤ T) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, controlTrajectory A ξ T u t =
      ξ + ∫ s in (0 : ℝ)..t, plantPhi A (controlTrajectory A ξ T u s) *ᵥ u s := by
  have hf := isCaratheodoryLipschitzOn_plantPhi A hT hu_meas hu_int
  rw [controlTrajectory_eq_forwardSol hf]; exact hf.forwardSol_eq_add_intervalIntegral ξ

/-- `controlTrajectory A ξ T u` is a Carathéodory solution of `ẋ = Φ(x) u` on `[0, T]`. -/
theorem isControlTrajectory_controlTrajectory {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hT : 0 ≤ T) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    IsControlTrajectory A ξ T u (controlTrajectory A ξ T u) :=
  ⟨continuousOn_controlTrajectory A ξ T u, controlTrajectory_zero A ξ T u,
    controlTrajectory_eq_add_intervalIntegral hT hu_meas hu_int⟩

/-- `controlTrajectory A ξ T u` solves `ẋ = Φ(x) u` for any measurable simplex-valued control. -/
theorem isControlTrajectory_controlTrajectory_of_ae_mem_relaxedControlSet {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hT : 0 ≤ T) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) :
    IsControlTrajectory A ξ T u (controlTrajectory A ξ T u) :=
  isControlTrajectory_controlTrajectory hT hu_meas
    (integrableOn_norm_of_ae_mem_relaxedControlSet hu_meas hu_mem)

/-- Absolute continuity of `controlTrajectory A ξ T u` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_controlTrajectory {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hT : 0 ≤ T) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (controlTrajectory A ξ T u) 0 T :=
  ((isControlTrajectory_iff_ac_ae_hasDerivAt hT hu_meas hu_int).mp
    (isControlTrajectory_controlTrajectory hT hu_meas hu_int)).1

/-- Almost-everywhere ODE satisfied by `controlTrajectory A ξ T u` on `[0, T]`. -/
theorem ae_hasDerivAt_controlTrajectory {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hT : 0 ≤ T) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (controlTrajectory A ξ T u)
        (plantPhi A (controlTrajectory A ξ T u t) *ᵥ u t) t :=
  ((isControlTrajectory_iff_ac_ae_hasDerivAt hT hu_meas hu_int).mp
    (isControlTrajectory_controlTrajectory hT hu_meas hu_int)).2.2

/-- Uniqueness of Carathéodory state trajectories for `ẋ = Φ(x) u` on `[0, T]`. -/
theorem eqOn_controlTrajectory_of_isControlTrajectory {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ}
    {u : ℝ → Fin N → ℝ} {x : ℝ → Fin n → ℝ} (hT : 0 ≤ T)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) (hx : IsControlTrajectory A ξ T u x) :
    EqOn x (controlTrajectory A ξ T u) (Icc 0 T) := by
  have hf := isCaratheodoryLipschitzOn_plantPhi A hT hu_meas hu_int
  rw [controlTrajectory_eq_forwardSol hf]
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx.1 hx.2.2

/-- Controls agreeing almost everywhere on `[0, T]` generate identical trajectories on `[0, T]`. -/
theorem controlTrajectory_eqOn_of_ae_eq {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ}
    {u₁ u₂ : ℝ → Fin N → ℝ} (hT : 0 ≤ T)
    (hu₁_meas : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 T)))
    (hu₁_int : IntegrableOn (fun t ↦ ‖u₁ t‖) (Icc 0 T))
    (hae : u₁ =ᵐ[volume.restrict (Icc 0 T)] u₂) :
    EqOn (controlTrajectory A ξ T u₁) (controlTrajectory A ξ T u₂) (Icc 0 T) := by
  have hx₂ := isControlTrajectory_controlTrajectory (A := A) (ξ := ξ) hT (hu₁_meas.congr hae)
    (Integrable.congr hu₁_int (hae.fun_comp norm))
  refine (eqOn_controlTrajectory_of_isControlTrajectory hT hu₁_meas hu₁_int
    ⟨hx₂.1, hx₂.2.1, fun t ht ↦ ?_⟩).symm
  rw [hx₂.2.2 t ht]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae.symm] with s hs hst
  rw [uIoc_of_le ht.1] at hst; rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]

/-- `switchedTrajectory A ξ T σ` is a Carathéodory solution of `ẋ = A_{σ(t)} x` on `[0, T]`. -/
theorem isSwitchedTrajectory_switchedTrajectory {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {σ : ℝ → Fin N}
    (hT : 0 ≤ T) (hσ : IsSwitchingSignal T σ) :
    IsSwitchedTrajectory A ξ T σ (switchedTrajectory A ξ T σ) := by
  rw [← isControlTrajectory_oneHotOfSignal_iff]
  exact isControlTrajectory_controlTrajectory_of_ae_mem_relaxedControlSet hT
    hσ.aestronglyMeasurable_oneHotOfSignal
    (Eventually.of_forall fun t ↦ (isOneHotVec_oneHotOfSignal σ t).mem_relaxedControlSet)

/-- Integral equation satisfied by `switchedTrajectory A ξ T σ` on `[0, T]`. -/
theorem switchedTrajectory_eq_add_intervalIntegral {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {σ : ℝ → Fin N}
    (hT : 0 ≤ T) (hσ : IsSwitchingSignal T σ) :
    ∀ t ∈ Icc 0 T, switchedTrajectory A ξ T σ t =
      ξ + ∫ s in (0 : ℝ)..t, A (σ s) *ᵥ switchedTrajectory A ξ T σ s :=
  (isSwitchedTrajectory_switchedTrajectory hT hσ).2.2

/-- Uniqueness of Carathéodory trajectories for `ẋ = A_{σ(t)} x` on `[0, T]`. -/
theorem eqOn_switchedTrajectory_of_isSwitchedTrajectory {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ}
    {σ : ℝ → Fin N} {x : ℝ → Fin n → ℝ} (hT : 0 ≤ T) (hσ : IsSwitchingSignal T σ)
    (hx : IsSwitchedTrajectory A ξ T σ x) :
    EqOn x (switchedTrajectory A ξ T σ) (Icc 0 T) := by
  have hu_meas := hσ.aestronglyMeasurable_oneHotOfSignal
  have hu_int := integrableOn_norm_of_ae_mem_relaxedControlSet hu_meas
    (Eventually.of_forall fun t ↦ (isOneHotVec_oneHotOfSignal σ t).mem_relaxedControlSet)
  exact eqOn_controlTrajectory_of_isControlTrajectory hT hu_meas hu_int
    ((isControlTrajectory_oneHotOfSignal_iff A ξ T σ x).mpr hx)

/-- Origin non-reachability in finite horizon: for `0 ≤ T` and nonzero initial state `ξ ≠ 0`, no
norm-integrable control drives the linear driftless system `ẋ = Φ(x) u` to `x(T) = 0`. -/
theorem controlTrajectory_end_ne_zero_of_ne_zero {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {u : ℝ → Fin N → ℝ}
    (hT : 0 ≤ T) (hξ : ξ ≠ 0)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) :
    controlTrajectory A ξ T u T ≠ 0 := by
  intro hxT
  let x := controlTrajectory A ξ T u
  have hf := isCaratheodoryLipschitzOn_plantPhi A hT hu_meas hu_int
  have hx : IsControlTrajectory A ξ T u x :=
    isControlTrajectory_controlTrajectory (A := A) (ξ := ξ) hT hu_meas hu_int
  have hg := hf.integrableOn_comp hx.1
  have h_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := x) hT hg).mpr fun t ht ↦ by rw [hx.2.1]; exact hx.2.2 t ht
  have h_bwd :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := x) hT hg).mp h_ac
  have hx_eq : EqOn x (hf.backwardSol 0) (Icc 0 T) :=
    hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hx.1 fun t ht ↦ by
      rw [← hxT]; exact h_bwd t ht
  have hz_eq : EqOn (fun _ : ℝ ↦ (0 : Fin n → ℝ)) (hf.backwardSol 0) (Icc 0 T) :=
    hf.eqOn_backwardSol_of_eq_sub_intervalIntegral continuousOn_const fun t _ ↦ by
      have hp0 : plantPhi A (0 : Fin n → ℝ) = 0 := by ext j i; simp
      simp [hp0]
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  exact hξ (hx.2.1.symm.trans ((hx_eq h0_mem).trans (hz_eq h0_mem).symm))

/-- Origin non-reachability for switched trajectories: for `0 ≤ T` and `ξ ≠ 0`, no admissible
switching signal achieves `x(T) = 0`. -/
theorem switchedTrajectory_end_ne_zero_of_ne_zero {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {σ : ℝ → Fin N}
    (hT : 0 ≤ T) (hξ : ξ ≠ 0) (hσ : IsSwitchingSignal T σ) :
    switchedTrajectory A ξ T σ T ≠ 0 := by
  have hu_meas := hσ.aestronglyMeasurable_oneHotOfSignal
  have hu_int := integrableOn_norm_of_ae_mem_relaxedControlSet hu_meas
    (Eventually.of_forall fun t ↦ (isOneHotVec_oneHotOfSignal σ t).mem_relaxedControlSet)
  exact controlTrajectory_end_ne_zero_of_ne_zero hT hξ hu_meas hu_int

/-! ### Optimal Control Problems, Equivalence, and Regularization Functionals -/

/-- Quadratic terminal state cost `xᵀ Q x`. -/
@[expose] def terminalCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ Q *ᵥ x

/-- Definitional unfolding of `terminalCost`. -/
theorem terminalCost_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    terminalCost Q x = x ⬝ᵥ Q *ᵥ x := rfl

@[simp, grind =]
theorem terminalCost_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    terminalCost Q x = x ⬝ᵥ Q *ᵥ x := rfl

/-- Nonnegativity of `terminalCost Q x` when `Q` is positive semidefinite. -/
theorem terminalCost_nonneg_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : Fin n → ℝ) : 0 ≤ terminalCost Q x := by
  simpa only [terminalCost_apply, star_trivial] using hQ.dotProduct_mulVec_nonneg x

/-- Strict positivity of `terminalCost Q x` for `x ≠ 0` when `Q` is positive definite. -/
theorem terminalCost_pos_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < terminalCost Q x := by
  simpa only [terminalCost_apply, star_trivial] using hQ.dotProduct_mulVec_pos hx

/-- Terminal cost `J(σ) = x(T)ᵀ Q x(T)` of a switching signal `σ`. -/
@[expose] noncomputable def switchedCost {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) : ℝ :=
  terminalCost Q (switchedTrajectory A ξ T σ T)

/-- Definitional unfolding of `switchedCost`. -/
theorem switchedCost_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) :
    switchedCost A Q ξ T σ = terminalCost Q (switchedTrajectory A ξ T σ T) := rfl

/-- Strict positivity of `switchedCost` for `Q.PosDef`, `0 ≤ T`, and `ξ ≠ 0`. -/
theorem switchedCost_pos_of_posDef {n N : ℕ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T : ℝ} {σ : ℝ → Fin N}
    (hT : 0 ≤ T) (hQ : Q.PosDef) (hξ : ξ ≠ 0) (hσ : IsSwitchingSignal T σ) :
    0 < switchedCost A Q ξ T σ :=
  terminalCost_pos_of_posDef hQ (switchedTrajectory_end_ne_zero_of_ne_zero hT hξ hσ)

/-- Optimality predicate for the switched-mode optimal control problem on `[0, T]`. -/
@[expose] def IsOptimalSwitchingSignal {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (σStar : ℝ → Fin N) : Prop :=
  IsSwitchingSignal T σStar ∧
    ∀ σ : ℝ → Fin N, IsSwitchingSignal T σ → switchedCost A Q ξ T σStar ≤ switchedCost A Q ξ T σ

/-- Definitional unfolding of `IsOptimalSwitchingSignal`. -/
theorem isOptimalSwitchingSignal_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (σStar : ℝ → Fin N) :
    IsOptimalSwitchingSignal A Q ξ T σStar =
      (IsSwitchingSignal T σStar ∧ ∀ σ : ℝ → Fin N, IsSwitchingSignal T σ →
        switchedCost A Q ξ T σStar ≤ switchedCost A Q ξ T σ) := rfl

@[simp, grind =]
theorem isOptimalSwitchingSignal_iff {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (σStar : ℝ → Fin N) :
    IsOptimalSwitchingSignal A Q ξ T σStar ↔
      IsSwitchingSignal T σStar ∧ ∀ σ : ℝ → Fin N, IsSwitchingSignal T σ →
        switchedCost A Q ξ T σStar ≤ switchedCost A Q ξ T σ := Iff.rfl

/-- Admissible one-hot control on `[0, T]`: a.e. strongly measurable and a.e. one-hot valued. -/
@[expose] def IsOneHotControl {N : ℕ} (T : ℝ) (u : ℝ → Fin N → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), IsOneHotVec (u t)

/-- Definitional unfolding of `IsOneHotControl`. -/
theorem isOneHotControl_def {N : ℕ} (T : ℝ) (u : ℝ → Fin N → ℝ) :
    IsOneHotControl T u = (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), IsOneHotVec (u t)) := rfl

@[simp, grind =]
theorem isOneHotControl_iff {N : ℕ} (T : ℝ) (u : ℝ → Fin N → ℝ) :
    IsOneHotControl T u ↔ AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), IsOneHotVec (u t) := Iff.rfl

/-- Any admissible switching signal `σ` yields an admissible one-hot control `oneHotOfSignal σ`. -/
theorem IsSwitchingSignal.isOneHotControl_oneHotOfSignal {N : ℕ} {T : ℝ} {σ : ℝ → Fin N}
    (hσ : IsSwitchingSignal T σ) : IsOneHotControl T (oneHotOfSignal σ) :=
  ⟨hσ.aestronglyMeasurable_oneHotOfSignal,
    Eventually.of_forall fun t ↦ isOneHotVec_oneHotOfSignal σ t⟩

/-- Terminal state cost `J(u) = x(u; T)ᵀ Q x(u; T)` of a control `u`. -/
@[expose] noncomputable def controlTerminalCost {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) : ℝ :=
  terminalCost Q (controlTrajectory A ξ T u T)

/-- Definitional unfolding of `controlTerminalCost`. -/
theorem controlTerminalCost_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) :
    controlTerminalCost A Q ξ T u = terminalCost Q (controlTrajectory A ξ T u T) := rfl

/-- `controlTerminalCost` of `oneHotOfSignal σ` coincides with `switchedCost`. -/
@[simp, grind =]
theorem controlTerminalCost_oneHotOfSignal {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (σ : ℝ → Fin N) :
    controlTerminalCost A Q ξ T (oneHotOfSignal σ) = switchedCost A Q ξ T σ := rfl

/-- Almost-everywhere equal controls on `[0, T]` have identical terminal state cost. -/
theorem controlTerminalCost_congr_ae {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) {T : ℝ} {u₁ u₂ : ℝ → Fin N → ℝ}
    (hu₁_meas : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 T)))
    (hu₁_int : IntegrableOn (fun t ↦ ‖u₁ t‖) (Icc 0 T))
    (hae : u₁ =ᵐ[volume.restrict (Icc 0 T)] u₂) :
    controlTerminalCost A Q ξ T u₁ = controlTerminalCost A Q ξ T u₂ := by
  by_cases hT : 0 ≤ T
  · rw [controlTerminalCost_def, controlTerminalCost_def,
      controlTrajectory_eqOn_of_ae_eq hT hu₁_meas hu₁_int hae (right_mem_Icc.mpr hT)]
  · have hn₁ : ¬ ODE.IsCaratheodoryLipschitzOn (fun t x ↦ plantPhi A x *ᵥ u₁ t) 0 T
        (fun t ↦ ‖plantCLM A (u₁ t)‖) := fun hf ↦ hT hf.le
    have hn₂ : ¬ ODE.IsCaratheodoryLipschitzOn (fun t x ↦ plantPhi A x *ᵥ u₂ t) 0 T
        (fun t ↦ ‖plantCLM A (u₂ t)‖) := fun hf ↦ hT hf.le
    simp only [controlTerminalCost_def, controlTrajectory, dite_eq_right hn₁, dite_eq_right hn₂]

/-- Optimality predicate for the one-hot reformulated optimal control problem on `[0, T]`. -/
@[expose] def IsOptimalOneHotControl {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (uStar : ℝ → Fin N → ℝ) : Prop :=
  IsOneHotControl T uStar ∧ ∀ u : ℝ → Fin N → ℝ, IsOneHotControl T u →
    controlTerminalCost A Q ξ T uStar ≤ controlTerminalCost A Q ξ T u

/-- Definitional unfolding of `IsOptimalOneHotControl`. -/
theorem isOptimalOneHotControl_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (uStar : ℝ → Fin N → ℝ) :
    IsOptimalOneHotControl A Q ξ T uStar =
      (IsOneHotControl T uStar ∧ ∀ u : ℝ → Fin N → ℝ, IsOneHotControl T u →
        controlTerminalCost A Q ξ T uStar ≤ controlTerminalCost A Q ξ T u) := rfl

@[simp, grind =]
theorem isOptimalOneHotControl_iff {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) (uStar : ℝ → Fin N → ℝ) :
    IsOptimalOneHotControl A Q ξ T uStar ↔
      IsOneHotControl T uStar ∧ ∀ u : ℝ → Fin N → ℝ, IsOneHotControl T u →
        controlTerminalCost A Q ξ T uStar ≤ controlTerminalCost A Q ξ T u := Iff.rfl

/-- Switching signal decoded from a control `u : ℝ → Fin N → ℝ` by selecting the first active
mode `i` with `u t i = 1` (or `0` off the one-hot locus). -/
@[expose] noncomputable def signalOfOneHotControl {N : ℕ} [NeZero N]
    (u : ℝ → Fin N → ℝ) (t : ℝ) : Fin N :=
  @dite _ (∃ i : Fin N, u t i = 1) (Classical.propDecidable _)
    (fun h ↦ @Fin.find N (fun i : Fin N ↦ u t i = 1) (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional characterization of `signalOfOneHotControl` via `Fin.find` on `{i | u t i = 1}`. -/
theorem signalOfOneHotControl_def {N : ℕ} [NeZero N] (u : ℝ → Fin N → ℝ) (t : ℝ) :
    signalOfOneHotControl u t =
      @dite _ (∃ i : Fin N, u t i = 1) (Classical.propDecidable _)
        (fun h ↦ @Fin.find N (fun i : Fin N ↦ u t i = 1) (Classical.decPred _) h)
        (fun _ ↦ 0) := rfl

private lemma signalOfOneHotControl_const_single {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ) :
    signalOfOneHotControl (fun _ ↦ (Pi.single i 1 : Fin N → ℝ)) t = i := by
  classical
  let v : Fin N → ℝ := Pi.single i 1
  have hv_i : v i = 1 := Pi.single_eq_same i 1
  have hex : ∃ k : Fin N, v k = 1 := ⟨i, hv_i⟩
  change signalOfOneHotControl (fun _ ↦ v) t = i
  rw [signalOfOneHotControl_def, dite_eq_left hex, Fin.find_eq_iff]
  refine ⟨hv_i, fun j hji hj1 ↦ ?_⟩
  have hv_j : v j = 0 := Pi.single_eq_of_ne hji.ne 1
  linarith

/-- Decoding `oneHotOfSignal σ` at time `t` recovers `σ t`. -/
@[simp, grind =]
theorem signalOfOneHotControl_oneHotOfSignal_apply {N : ℕ} [NeZero N] (σ : ℝ → Fin N) (t : ℝ) :
    signalOfOneHotControl (oneHotOfSignal σ) t = σ t :=
  signalOfOneHotControl_const_single (σ t) t

/-- Decoding `oneHotOfSignal σ` recovers `σ` identically. -/
@[simp, grind =]
theorem signalOfOneHotControl_oneHotOfSignal {N : ℕ} [NeZero N] (σ : ℝ → Fin N) :
    signalOfOneHotControl (oneHotOfSignal σ) = σ :=
  funext (signalOfOneHotControl_oneHotOfSignal_apply σ)

private lemma measurable_decodeOneHot {N : ℕ} [NeZero N] :
    Measurable (fun v : Fin N → ℝ ↦ signalOfOneHotControl (fun _ ↦ v) 0) := by
  classical
  let dec : (Fin N → ℝ) → Fin N := fun v ↦ signalOfOneHotControl (fun _ ↦ v) 0
  intro s _
  have h_union : dec ⁻¹' s = ⋃ i ∈ s, dec ⁻¹' {i} := by ext v; simp
  rw [h_union]
  refine Set.Finite.measurableSet_biUnion s.toFinite fun i _ ↦ ?_
  have h1 (k : Fin N) : MeasurableSet {v : Fin N → ℝ | v k = 1} :=
    (isClosed_eq (continuous_apply k) continuous_const).measurableSet
  by_cases hi0 : i = 0
  · subst hi0
    have hpre0 : dec ⁻¹' {(0 : Fin N)} =
        {v : Fin N → ℝ | v 0 = 1} ∪ ⋂ k : Fin N, {v : Fin N → ℝ | v k = 1}ᶜ := by
      ext v
      simp only [dec, signalOfOneHotControl_def, mem_preimage, mem_singleton_iff, mem_union,
        Set.mem_ofPred_eq, mem_iInter, mem_compl_iff]
      split_ifs with hex
      · rw [Fin.find_eq_iff]
        refine ⟨fun ⟨hv0, _⟩ ↦ Or.inl hv0, fun hor ↦ ?_⟩
        rcases hor with hv0 | hall
        · exact ⟨hv0, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
        · obtain ⟨k, hk⟩ := hex; exact absurd hk (hall k)
      · push Not at hex; exact ⟨fun _ ↦ Or.inr hex, fun _ ↦ rfl⟩
    rw [hpre0]
    exact (h1 0).union (MeasurableSet.iInter fun k ↦ (h1 k).compl)
  · have hpre : dec ⁻¹' {i} = {v : Fin N → ℝ | v i = 1} ∩
        ⋂ k : {k : Fin N // k < i}, {v : Fin N → ℝ | v k.1 = 1}ᶜ := by
      ext v
      simp only [dec, signalOfOneHotControl_def, mem_preimage, mem_singleton_iff, mem_inter_iff,
        Set.mem_ofPred_eq, mem_iInter, mem_compl_iff, Subtype.forall]
      split_ifs with hex
      · rw [Fin.find_eq_iff]
      · exact ⟨fun h0i ↦ absurd h0i.symm hi0, fun ⟨hvi, _⟩ ↦ absurd ⟨i, hvi⟩ hex⟩
    rw [hpre]
    exact (h1 i).inter (MeasurableSet.iInter fun k ↦ (h1 k.1).compl)

/-- Decoding an admissible one-hot control produces an admissible switching signal on `[0, T]`. -/
theorem IsOneHotControl.isSwitchingSignal_signalOfOneHotControl {N : ℕ} [NeZero N] {T : ℝ}
    {u : ℝ → Fin N → ℝ} (hu : IsOneHotControl T u) :
    IsSwitchingSignal T (signalOfOneHotControl u) :=
  measurable_decodeOneHot.comp_aemeasurable hu.1.aemeasurable

/-- Re-encoding `signalOfOneHotControl u` agrees with `u` almost everywhere on `[0, T]`. -/
theorem IsOneHotControl.ae_oneHotOfSignal_signalOfOneHotControl {N : ℕ} [NeZero N] {T : ℝ}
    {u : ℝ → Fin N → ℝ} (hu : IsOneHotControl T u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), oneHotOfSignal (signalOfOneHotControl u) t = u t := by
  filter_upwards [hu.2] with t ht
  obtain ⟨i, hi⟩ := isOneHotVec_iff_exists_single.mp ht
  have hdec : signalOfOneHotControl u t = i := by
    change signalOfOneHotControl (fun _ ↦ u t) t = i
    rw [hi]; exact signalOfOneHotControl_const_single i t
  rw [oneHotOfSignal_apply, hdec, hi]

/-- `switchedCost` of `signalOfOneHotControl u` equals `controlTerminalCost` of `u` for any
one-hot control `u`. -/
theorem IsOneHotControl.switchedCost_signalOfOneHotControl {n N : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    {T : ℝ} {u : ℝ → Fin N → ℝ} (hu : IsOneHotControl T u) :
    switchedCost A Q ξ T (signalOfOneHotControl u) = controlTerminalCost A Q ξ T u := by
  have hu_meas := hu.isSwitchingSignal_signalOfOneHotControl.aestronglyMeasurable_oneHotOfSignal
  have hu_int := integrableOn_norm_of_ae_mem_relaxedControlSet hu_meas (Eventually.of_forall
    fun t ↦ (isOneHotVec_oneHotOfSignal (signalOfOneHotControl u) t).mem_relaxedControlSet)
  rw [← controlTerminalCost_oneHotOfSignal]
  exact controlTerminalCost_congr_ae A Q ξ hu_meas hu_int hu.ae_oneHotOfSignal_signalOfOneHotControl

/-- Equivalence between optimal switching signals and optimal one-hot controls via
`oneHotOfSignal`. -/
theorem isOptimalSwitchingSignal_iff_isOptimalOneHotControl_oneHotOfSignal {n N : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) (σStar : ℝ → Fin N) :
    IsOptimalSwitchingSignal A Q ξ T σStar ↔
      IsOptimalOneHotControl A Q ξ T (oneHotOfSignal σStar) := by
  refine ⟨fun ⟨hσStar, hopt⟩ ↦ ⟨hσStar.isOneHotControl_oneHotOfSignal, fun u hu ↦ ?_⟩,
    fun ⟨huStar, hopt⟩ ↦ ?_⟩
  · rw [controlTerminalCost_oneHotOfSignal, ← hu.switchedCost_signalOfOneHotControl A Q ξ]
    exact hopt _ hu.isSwitchingSignal_signalOfOneHotControl
  · have hσStar : IsSwitchingSignal T σStar := by
      simpa only [signalOfOneHotControl_oneHotOfSignal] using
        huStar.isSwitchingSignal_signalOfOneHotControl
    refine ⟨hσStar, fun σ hσ ↦ ?_⟩
    simpa only [controlTerminalCost_oneHotOfSignal] using
      hopt (oneHotOfSignal σ) hσ.isOneHotControl_oneHotOfSignal

/-- Any optimal one-hot control decodes via `signalOfOneHotControl` to an optimal switching
signal. -/
theorem isOptimalSwitchingSignal_signalOfOneHotControl {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T : ℝ} {uStar : ℝ → Fin N → ℝ}
    (hu : IsOptimalOneHotControl A Q ξ T uStar) :
    IsOptimalSwitchingSignal A Q ξ T (signalOfOneHotControl uStar) := by
  refine ⟨hu.1.isSwitchingSignal_signalOfOneHotControl, fun σ hσ ↦ ?_⟩
  rw [hu.1.switchedCost_signalOfOneHotControl A Q ξ, ← controlTerminalCost_oneHotOfSignal]
  exact hu.2 (oneHotOfSignal σ) hσ.isOneHotControl_oneHotOfSignal

/-- Integral regularization functional `Ω(u) = ∫ t in 0..T, ψ(u(t))`. -/
@[expose] noncomputable def regularizationTerm {N : ℕ} (T : ℝ) (ψ : (Fin N → ℝ) → ℝ)
    (u : ℝ → Fin N → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ψ (u t)

/-- Definitional unfolding of `regularizationTerm`. -/
theorem regularizationTerm_def {N : ℕ} (T : ℝ) (ψ : (Fin N → ℝ) → ℝ) (u : ℝ → Fin N → ℝ) :
    regularizationTerm T ψ u = ∫ t in (0 : ℝ)..T, ψ (u t) := rfl

/-- Regularized objective `J_λ(u) = x(u; T)ᵀ Q x(u; T) + λ Ω(u)`. -/
@[expose] noncomputable def relaxedCost {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (u : ℝ → Fin N → ℝ) : ℝ :=
  controlTerminalCost A Q ξ T u + lam * regularizationTerm T ψ u

/-- Definitional unfolding of `relaxedCost`. -/
theorem relaxedCost_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (u : ℝ → Fin N → ℝ) :
    relaxedCost A Q ξ T lam ψ u =
      controlTerminalCost A Q ξ T u + lam * regularizationTerm T ψ u := rfl

/-- Admissibility for the relaxed control problem on `[0, T]`: a.e. strongly measurable control
valued a.e. in `relaxedControlSet N` with integrable regularization integrand `t ↦ ψ(u(t))`. -/
@[expose] def IsRelaxedAdmissible {N : ℕ} (T : ℝ) (ψ : (Fin N → ℝ) → ℝ)
    (u : ℝ → Fin N → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) ∧
    IntegrableOn (fun t ↦ ψ (u t)) (Icc 0 T)

/-- Definitional unfolding of `IsRelaxedAdmissible`. -/
theorem isRelaxedAdmissible_def {N : ℕ} (T : ℝ) (ψ : (Fin N → ℝ) → ℝ) (u : ℝ → Fin N → ℝ) :
    IsRelaxedAdmissible T ψ u = (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) ∧
      IntegrableOn (fun t ↦ ψ (u t)) (Icc 0 T)) := rfl

@[simp, grind =]
theorem isRelaxedAdmissible_iff {N : ℕ} (T : ℝ) (ψ : (Fin N → ℝ) → ℝ) (u : ℝ → Fin N → ℝ) :
    IsRelaxedAdmissible T ψ u ↔ AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) ∧
      IntegrableOn (fun t ↦ ψ (u t)) (Icc 0 T) := Iff.rfl

/-- Every relaxed-admissible control is norm-integrable on `[0, T]`. -/
theorem IsRelaxedAdmissible.integrableOn_norm_control {N : ℕ} {T : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {u : ℝ → Fin N → ℝ} (hu : IsRelaxedAdmissible T ψ u) :
    IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T) :=
  integrableOn_norm_of_ae_mem_relaxedControlSet hu.1 hu.2.1

/-- When `ψ` is continuous on the compact simplex `relaxedControlSet N`, every a.e. strongly
measurable control with `u t ∈ relaxedControlSet N` a.e. is `IsRelaxedAdmissible`. -/
theorem isRelaxedAdmissible_of_continuousOn {N : ℕ} {T : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    {u : ℝ → Fin N → ℝ} (hψ : ContinuousOn ψ (relaxedControlSet N))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) :
    IsRelaxedAdmissible T ψ u := by
  refine ⟨hu_meas, hu_mem, ?_⟩
  by_cases hN : N = 0
  · subst hN
    have hempty : relaxedControlSet 0 = ∅ := by ext v; simp [mem_relaxedControlSet_iff]
    rw [hempty] at hu_mem
    have hμ0 : volume.restrict (Icc 0 T) = 0 :=
      Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hu_mem)
    simp [IntegrableOn, hμ0]
  · have : NeZero N := ⟨hN⟩
    obtain ⟨g, hg_sm, hg_mem, h_ae⟩ := hu_meas.exists_stronglyMeasurable_range_subset
      isClosed_relaxedControlSet.measurableSet nonempty_relaxedControlSet hu_mem
    have hg_sub : Measurable (fun t : ℝ ↦ (⟨g t, hg_mem t⟩ : relaxedControlSet N)) :=
      hg_sm.measurable.subtype_mk
    have hu_psi : AEStronglyMeasurable (fun t ↦ ψ (u t)) (volume.restrict (Icc 0 T)) :=
      (((continuousOn_iff_continuous_domRestrict.mp hψ).measurable.comp
        hg_sub).aestronglyMeasurable).congr (h_ae.fun_comp ψ).symm
    obtain ⟨M, hM⟩ := isCompact_relaxedControlSet.exists_bound_of_continuousOn hψ
    refine (integrableOn_const (C := max M 0) (hs := measure_Icc_lt_top.ne)).mono' hu_psi ?_
    filter_upwards [hu_mem] with t ht using (hM (u t) ht).trans (le_max_left M 0)

/-- Any one-hot control is relaxed-admissible whenever `ψ` vanishes on all basis vectors. -/
theorem IsOneHotControl.isRelaxedAdmissible {N : ℕ} {T : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    {u : ℝ → Fin N → ℝ} (hu : IsOneHotControl T u) (hψ : ∀ i : Fin N, ψ (Pi.single i 1) = 0) :
    IsRelaxedAdmissible T ψ u := by
  refine ⟨hu.1, ?_, Integrable.congr integrableOn_zero ?_⟩
  · filter_upwards [hu.2] with t ht using ht.mem_relaxedControlSet
  · filter_upwards [hu.2] with t ht
    obtain ⟨i, hi⟩ := isOneHotVec_iff_exists_single.mp ht; simp [hi, hψ i]

/-- For any one-hot control `u` on `[0, T]` with `0 ≤ T`, `regularizationTerm T ψ u = 0` whenever
`ψ` vanishes on all basis vectors. -/
theorem IsOneHotControl.regularizationTerm_eq_zero {N : ℕ} {T : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    {u : ℝ → Fin N → ℝ} (hT : 0 ≤ T) (hu : IsOneHotControl T u)
    (hψ : ∀ i : Fin N, ψ (Pi.single i 1) = 0) : regularizationTerm T ψ u = 0 := by
  have hcongr : ∀ᵐ t : ℝ, t ∈ uIoc 0 T → ψ (u t) = (0 : ℝ) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with t ht ht_mem
    rw [uIoc_of_le hT] at ht_mem
    obtain ⟨i, hi⟩ := isOneHotVec_iff_exists_single.mp (ht ⟨ht_mem.1.le, ht_mem.2⟩)
    simp [hi, hψ i]
  rw [regularizationTerm_def, intervalIntegral.integral_congr_ae hcongr,
    intervalIntegral.integral_zero]

/-- Optimality predicate for the relaxed continuous optimal control problem on `[0, T]`. -/
@[expose] def IsOptimalRelaxedControl {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uStar : ℝ → Fin N → ℝ) : Prop :=
  IsRelaxedAdmissible T ψ uStar ∧ ∀ u : ℝ → Fin N → ℝ, IsRelaxedAdmissible T ψ u →
    relaxedCost A Q ξ T lam ψ uStar ≤ relaxedCost A Q ξ T lam ψ u

/-- Definitional unfolding of `IsOptimalRelaxedControl`. -/
theorem isOptimalRelaxedControl_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uStar : ℝ → Fin N → ℝ) :
    IsOptimalRelaxedControl A Q ξ T lam ψ uStar =
      (IsRelaxedAdmissible T ψ uStar ∧ ∀ u : ℝ → Fin N → ℝ, IsRelaxedAdmissible T ψ u →
        relaxedCost A Q ξ T lam ψ uStar ≤ relaxedCost A Q ξ T lam ψ u) := rfl

@[simp, grind =]
theorem isOptimalRelaxedControl_iff {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uStar : ℝ → Fin N → ℝ) :
    IsOptimalRelaxedControl A Q ξ T lam ψ uStar ↔
      IsRelaxedAdmissible T ψ uStar ∧ ∀ u : ℝ → Fin N → ℝ, IsRelaxedAdmissible T ψ u →
        relaxedCost A Q ξ T lam ψ uStar ≤ relaxedCost A Q ξ T lam ψ u := Iff.rfl

/-! ### Sum-of-Absolute-Values Constancy and $L^1 - L^2$ Difference-of-Convex Regularization -/

/-- Sum-of-absolute-values integrand `ψ_SOAV(u) = ‖u‖₁ + ‖1 - u‖₁`. -/
@[expose] noncomputable def soavPsi {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  lpVecNorm 1 u + lpVecNorm 1 (1 - u)

/-- Definitional unfolding of `soavPsi`. -/
theorem soavPsi_def {N : ℕ} (u : Fin N → ℝ) :
    soavPsi u = lpVecNorm 1 u + lpVecNorm 1 (1 - u) := rfl

/-- Coordinatewise sum expansion `soavPsi u = ∑ i, (|u i| + |1 - u i|)`. -/
theorem soavPsi_eq_sum {N : ℕ} (u : Fin N → ℝ) :
    soavPsi u = ∑ i : Fin N, (|u i| + |1 - u i|) := by
  simp [soavPsi, Finset.sum_add_distrib]

/-- On `relaxedControlSet N`, `soavPsi u` is identically equal to the mode count `(N : ℝ)`. -/
theorem soavPsi_eq_card_of_mem_relaxedControlSet {N : ℕ} {u : Fin N → ℝ}
    (hu : u ∈ relaxedControlSet N) : soavPsi u = (N : ℝ) := by
  rw [soavPsi_eq_sum]
  have hterm : ∀ i : Fin N, |u i| + |1 - u i| = 1 := fun i ↦ by
    rw [abs_of_nonneg (hu.1 i).1, abs_of_nonneg (sub_nonneg.mpr (hu.1 i).2)]; ring
  simp [hterm]

/-- The SOAV regularization integral is constant `(N : ℝ) * T` across all controls valued a.e. in
`relaxedControlSet N`. -/
theorem regularizationTerm_soavPsi_eq {N : ℕ} {T : ℝ} {u : ℝ → Fin N → ℝ} (hT : 0 ≤ T)
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) :
    regularizationTerm T soavPsi u = (N : ℝ) * T := by
  rw [regularizationTerm_def]
  have hcongr : ∀ᵐ t : ℝ, t ∈ uIoc 0 T → soavPsi (u t) = (N : ℝ) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu] with t ht ht_mem
    rw [uIoc_of_le hT] at ht_mem
    exact soavPsi_eq_card_of_mem_relaxedControlSet (ht ⟨ht_mem.1.le, ht_mem.2⟩)
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm]

/-- Non-convex discreteness-promoting integrand `ψ(u) = ‖u ⊙ (1 - u)‖₁`. -/
@[expose] noncomputable def l1MinusL2Psi {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  lpVecNorm 1 (hadamardProd u (1 - u))

/-- Definitional unfolding of `l1MinusL2Psi`. -/
theorem l1MinusL2Psi_def {N : ℕ} (u : Fin N → ℝ) :
    l1MinusL2Psi u = lpVecNorm 1 (hadamardProd u (1 - u)) := rfl

/-- Coordinatewise expansion `l1MinusL2Psi u = ∑ i, |u i * (1 - u i)|`. -/
theorem l1MinusL2Psi_eq_sum_abs {N : ℕ} (u : Fin N → ℝ) :
    l1MinusL2Psi u = ∑ i : Fin N, |u i * (1 - u i)| := by simp [l1MinusL2Psi]

/-- Continuity of `l1MinusL2Psi` on `Fin N → ℝ`. -/
theorem continuous_l1MinusL2Psi {N : ℕ} : Continuous (l1MinusL2Psi (N := N)) := by
  rw [funext l1MinusL2Psi_eq_sum_abs]; fun_prop

/-- On `relaxedControlSet N`, `l1MinusL2Psi u = (∑ i, u i) - ∑ i, u i ^ 2`. -/
theorem l1MinusL2Psi_eq_on_relaxedControlSet {N : ℕ} {u : Fin N → ℝ}
    (hu : u ∈ relaxedControlSet N) :
    l1MinusL2Psi u = (∑ i : Fin N, u i) - ∑ i : Fin N, u i ^ 2 := by
  rw [l1MinusL2Psi_eq_sum_abs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (hu.1 i).1 (sub_nonneg.mpr (hu.1 i).2))]; ring

/-- Representation of the `l1MinusL2Psi` regularization integral as `‖u‖_{L^1} - ‖u‖_{L^2}^2` for
measurable controls valued a.e. in `relaxedControlSet N`. -/
theorem regularizationTerm_l1MinusL2Psi_eq_lpSignalNorm_sub {N : ℕ} {T : ℝ}
    {u : ℝ → Fin N → ℝ} (hT : 0 ≤ T)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ relaxedControlSet N) :
    regularizationTerm T l1MinusL2Psi u = lpSignalNorm 1 T u - lpSignalNorm 2 T u ^ 2 := by
  have h1_int : IntegrableOn (fun t ↦ ∑ i : Fin N, |u t i|) (Icc 0 T) := by
    refine (integrableOn_const (C := (N : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (continuous_abs.comp (continuous_apply i)).comp_aestronglyMeasurable hu_meas) ?_
    filter_upwards [hu_mem] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
    have hle : (∑ i : Fin N, |u t i|) ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_of_nonneg (ht.1 i).1]; exact (ht.1 i).2
    simpa using hle
  have h2_int : IntegrableOn (fun t ↦ ∑ i : Fin N, u t i ^ 2) (Icc 0 T) := by
    refine (integrableOn_const (C := (N : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        ((continuous_apply i).pow 2).comp_aestronglyMeasurable hu_meas) ?_
    filter_upwards [hu_mem] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    have hle : (∑ i : Fin N, u t i ^ 2) ≤ ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [(ht.1 i).1, (ht.1 i).2]
    simpa using hle
  have hcongr : ∀ᵐ t : ℝ, t ∈ uIoc 0 T →
      l1MinusL2Psi (u t) = (∑ i : Fin N, |u t i|) - ∑ i : Fin N, u t i ^ 2 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_mem] with t ht ht_mem
    rw [uIoc_of_le hT] at ht_mem
    have htu := ht ⟨ht_mem.1.le, ht_mem.2⟩
    rw [l1MinusL2Psi_eq_on_relaxedControlSet htu]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (htu.1 i).1).symm
  rw [regularizationTerm_def, intervalIntegral.integral_congr_ae hcongr,
    intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr h1_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr h2_int),
    lpSignalNorm_one, lpSignalNorm_two_sq hT]

/-- Global convexity of the linear coordinate sum `u ↦ ∑ i, u i`. -/
theorem convexOn_univ_sum_coord (N : ℕ) :
    ConvexOn ℝ univ (fun u : Fin N → ℝ ↦ ∑ i : Fin N, u i) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_rfl

/-- Global convexity of the quadratic sum `u ↦ ∑ i, u i ^ 2`. -/
theorem convexOn_univ_sum_sq (N : ℕ) :
    ConvexOn ℝ univ (fun u : Fin N → ℝ ↦ ∑ i : Fin N, u i ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  change (∑ i : Fin N, (a * u i + b * v i) ^ 2) ≤ a * (∑ i : Fin N, u i ^ 2) +
    b * (∑ i : Fin N, v i ^ 2)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : 0 ≤ a * b * (u i - v i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * u i ^ 2 + b * v i ^ 2 - (a * u i + b * v i) ^ 2 = a * b * (u i - v i) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  linarith

/-- Difference-of-convex (DC) decomposition of `l1MinusL2Psi` on `relaxedControlSet N`. -/
theorem l1MinusL2Psi_dc_on_relaxedControlSet (N : ℕ) :
    ConvexOn ℝ univ (fun u : Fin N → ℝ ↦ ∑ i : Fin N, u i) ∧
      ConvexOn ℝ univ (fun u : Fin N → ℝ ↦ ∑ i : Fin N, u i ^ 2) ∧
      ∀ u ∈ relaxedControlSet N, l1MinusL2Psi u = (∑ i : Fin N, u i) - ∑ i : Fin N, u i ^ 2 :=
  ⟨convexOn_univ_sum_coord N, convexOn_univ_sum_sq N,
    fun _ hu ↦ l1MinusL2Psi_eq_on_relaxedControlSet hu⟩

/-! ### Discreteness-Promoting Regularizers and Explicit Benchmarks -/

/-- Explicit separable witness that `ψ : (Fin N → ℝ) → ℝ` is discreteness-promoting with
coordinate functions `ψComp : Fin N → ℝ → ℝ`. -/
@[expose] def IsDiscretenessPromotingWith {N : ℕ} (ψ : (Fin N → ℝ) → ℝ)
    (ψComp : Fin N → ℝ → ℝ) : Prop :=
  (∀ i : Fin N, Measurable (ψComp i)) ∧ (∀ u : Fin N → ℝ, ψ u = ∑ i : Fin N, ψComp i (u i)) ∧
    (∀ i : Fin N, ψComp i 0 = 0 ∧ ψComp i 1 = 0) ∧
    (∀ i : Fin N, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < ψComp i s)

/-- Definitional unfolding of `IsDiscretenessPromotingWith`. -/
theorem isDiscretenessPromotingWith_def {N : ℕ} (ψ : (Fin N → ℝ) → ℝ) (ψComp : Fin N → ℝ → ℝ) :
    IsDiscretenessPromotingWith ψ ψComp =
      ((∀ i : Fin N, Measurable (ψComp i)) ∧ (∀ u : Fin N → ℝ, ψ u = ∑ i : Fin N, ψComp i (u i)) ∧
        (∀ i : Fin N, ψComp i 0 = 0 ∧ ψComp i 1 = 0) ∧
        (∀ i : Fin N, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < ψComp i s)) := rfl

@[simp, grind =]
theorem isDiscretenessPromotingWith_iff {N : ℕ} (ψ : (Fin N → ℝ) → ℝ) (ψComp : Fin N → ℝ → ℝ) :
    IsDiscretenessPromotingWith ψ ψComp ↔
      (∀ i : Fin N, Measurable (ψComp i)) ∧ (∀ u : Fin N → ℝ, ψ u = ∑ i : Fin N, ψComp i (u i)) ∧
        (∀ i : Fin N, ψComp i 0 = 0 ∧ ψComp i 1 = 0) ∧
        (∀ i : Fin N, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < ψComp i s) := Iff.rfl

/-- Existential discreteness-promoting condition on `ψ : (Fin N → ℝ) → ℝ`. -/
@[expose] def IsDiscretenessPromoting {N : ℕ} (ψ : (Fin N → ℝ) → ℝ) : Prop :=
  ∃ ψComp : Fin N → ℝ → ℝ, IsDiscretenessPromotingWith ψ ψComp

/-- Definitional unfolding of `IsDiscretenessPromoting`. -/
theorem isDiscretenessPromoting_def {N : ℕ} (ψ : (Fin N → ℝ) → ℝ) :
    IsDiscretenessPromoting ψ = ∃ ψComp : Fin N → ℝ → ℝ, IsDiscretenessPromotingWith ψ ψComp := rfl

@[simp, grind =]
theorem isDiscretenessPromoting_iff {N : ℕ} (ψ : (Fin N → ℝ) → ℝ) :
    IsDiscretenessPromoting ψ ↔ ∃ ψComp : Fin N → ℝ → ℝ, IsDiscretenessPromotingWith ψ ψComp :=
  Iff.rfl

/-- Nonnegativity `0 ≤ ψComp i s` for all `s ∈ [0, 1]`. -/
theorem IsDiscretenessPromotingWith.nonneg_of_mem_Icc {N : ℕ} {ψ : (Fin N → ℝ) → ℝ}
    {ψComp : Fin N → ℝ → ℝ} (hψ : IsDiscretenessPromotingWith ψ ψComp)
    (i : Fin N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ ψComp i s := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [(hψ.2.2.1 i).1]
  · rcases hs.2.eq_or_lt with rfl | hs1
    · simp [(hψ.2.2.1 i).2]
    · exact (hψ.2.2.2 i s ⟨hs0, hs1⟩).le

/-- On `[0, 1]`, `ψComp i s = 0` holds if and only if `s = 0` or `s = 1`. -/
theorem IsDiscretenessPromotingWith.eq_zero_iff_of_mem_Icc {N : ℕ} {ψ : (Fin N → ℝ) → ℝ}
    {ψComp : Fin N → ℝ → ℝ} (hψ : IsDiscretenessPromotingWith ψ ψComp)
    (i : Fin N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ψComp i s = 0 ↔ s = 0 ∨ s = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ (hψ.2.2.1 i).1) (fun h1 ↦ h1 ▸ (hψ.2.2.1 i).2)⟩
  by_contra hne; push Not at hne
  linarith [hψ.2.2.2 i s ⟨hs.1.lt_of_ne' hne.1, hs.2.lt_of_ne hne.2⟩]

/-- Every discreteness-promoting function vanishes on one-hot vectors. -/
theorem IsDiscretenessPromotingWith.apply_eq_zero_of_isOneHotVec {N : ℕ} {ψ : (Fin N → ℝ) → ℝ}
    {ψComp : Fin N → ℝ → ℝ} (hψ : IsDiscretenessPromotingWith ψ ψComp)
    {u : Fin N → ℝ} (hu : IsOneHotVec u) : ψ u = 0 := by
  rw [hψ.2.1 u]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rcases hu.1 i with hi | hi <;> simp [hi, (hψ.2.2.1 i).1, (hψ.2.2.1 i).2]

/-- Nonnegativity of `ψ u` on `relaxedControlSet N` under `IsDiscretenessPromotingWith`. -/
theorem IsDiscretenessPromotingWith.nonneg_of_mem_relaxedControlSet {N : ℕ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) {u : Fin N → ℝ} (hu : u ∈ relaxedControlSet N) :
    0 ≤ ψ u := by
  rw [hψ.2.1 u]; exact Finset.sum_nonneg fun i _ ↦ hψ.nonneg_of_mem_Icc i (hu.1 i)

/-- On `relaxedControlSet N`, `ψ u = 0` holds if and only if `u` is one-hot. -/
theorem IsDiscretenessPromotingWith.eq_zero_iff_isOneHotVec_of_mem_relaxedControlSet {N : ℕ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) {u : Fin N → ℝ} (hu : u ∈ relaxedControlSet N) :
    ψ u = 0 ↔ IsOneHotVec u := by
  refine ⟨fun h0 ↦ ⟨fun i ↦ ?_, hu.2⟩, hψ.apply_eq_zero_of_isOneHotVec⟩
  rw [hψ.2.1 u, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hψ.nonneg_of_mem_Icc j (hu.1 j))] at h0
  exact (hψ.eq_zero_iff_of_mem_Icc i (hu.1 i)).mp (h0 i (Finset.mem_univ i))

/-- Every discreteness-promoting function vanishes on one-hot vectors. -/
theorem IsDiscretenessPromoting.apply_eq_zero_of_isOneHotVec {N : ℕ} {ψ : (Fin N → ℝ) → ℝ}
    (hψ : IsDiscretenessPromoting ψ) {u : Fin N → ℝ} (hu : IsOneHotVec u) : ψ u = 0 :=
  let ⟨_, hw⟩ := hψ; hw.apply_eq_zero_of_isOneHotVec hu

/-- Every discreteness-promoting function vanishes on all canonical basis vectors. -/
theorem IsDiscretenessPromoting.apply_single_eq_zero {N : ℕ} {ψ : (Fin N → ℝ) → ℝ}
    (hψ : IsDiscretenessPromoting ψ) (i : Fin N) : ψ (Pi.single i 1) = 0 :=
  hψ.apply_eq_zero_of_isOneHotVec (isOneHotVec_single i)

/-- Every discreteness-promoting function is nonnegative on `relaxedControlSet N`. -/
theorem IsDiscretenessPromoting.nonneg_of_mem_relaxedControlSet {N : ℕ} {ψ : (Fin N → ℝ) → ℝ}
    (hψ : IsDiscretenessPromoting ψ) {u : Fin N → ℝ} (hu : u ∈ relaxedControlSet N) : 0 ≤ ψ u :=
  let ⟨_, hw⟩ := hψ; hw.nonneg_of_mem_relaxedControlSet hu

/-- On `relaxedControlSet N`, any discreteness-promoting `ψ` vanishes iff `u` is one-hot. -/
theorem IsDiscretenessPromoting.eq_zero_iff_isOneHotVec_of_mem_relaxedControlSet {N : ℕ}
    {ψ : (Fin N → ℝ) → ℝ} (hψ : IsDiscretenessPromoting ψ)
    {u : Fin N → ℝ} (hu : u ∈ relaxedControlSet N) : ψ u = 0 ↔ IsOneHotVec u :=
  let ⟨_, hw⟩ := hψ; hw.eq_zero_iff_isOneHotVec_of_mem_relaxedControlSet hu

/-- Measurability of any discreteness-promoting function `ψ : (Fin N → ℝ) → ℝ`. -/
theorem IsDiscretenessPromoting.measurable {N : ℕ} {ψ : (Fin N → ℝ) → ℝ}
    (hψ : IsDiscretenessPromoting ψ) : Measurable ψ := by
  obtain ⟨ψComp, hw⟩ := hψ; rw [funext hw.2.1]
  exact Finset.measurable_sum _ fun i _ ↦ (hw.1 i).comp (measurable_pi_apply i)

/-- Scalar quadratic discreteness-promoting component `s ↦ s * (1 - s)`. -/
@[expose] def quadDiscretenessComp (s : ℝ) : ℝ := s * (1 - s)

/-- Definitional unfolding of `quadDiscretenessComp`. -/
theorem quadDiscretenessComp_def (s : ℝ) : quadDiscretenessComp s = s * (1 - s) := rfl

@[simp, grind =]
theorem quadDiscretenessComp_apply (s : ℝ) : quadDiscretenessComp s = s * (1 - s) := rfl

/-- Separable quadratic discreteness-promoting regularizer `u ↦ ∑ i, u_i (1 - u_i)`. -/
@[expose] def quadDiscretenessPsi {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, quadDiscretenessComp (u i)

/-- Definitional unfolding of `quadDiscretenessPsi`. -/
theorem quadDiscretenessPsi_def {N : ℕ} (u : Fin N → ℝ) :
    quadDiscretenessPsi u = ∑ i : Fin N, quadDiscretenessComp (u i) := rfl

@[simp, grind =]
theorem quadDiscretenessPsi_apply {N : ℕ} (u : Fin N → ℝ) :
    quadDiscretenessPsi u = ∑ i : Fin N, quadDiscretenessComp (u i) := rfl

/-- `quadDiscretenessPsi` is discreteness-promoting with component `quadDiscretenessComp`. -/
theorem isDiscretenessPromotingWith_quadDiscretenessPsi {N : ℕ} :
    IsDiscretenessPromotingWith (quadDiscretenessPsi (N := N)) (fun _ ↦ quadDiscretenessComp) :=
  ⟨fun _ ↦ (continuous_id.mul (continuous_const.sub continuous_id)).measurable,
    fun _ ↦ rfl, fun _ ↦ ⟨by simp, by simp⟩, fun _ _ hs ↦ mul_pos hs.1 (sub_pos.mpr hs.2)⟩

/-- `quadDiscretenessPsi` satisfies `IsDiscretenessPromoting`. -/
theorem isDiscretenessPromoting_quadDiscretenessPsi {N : ℕ} :
    IsDiscretenessPromoting (quadDiscretenessPsi (N := N)) :=
  ⟨_, isDiscretenessPromotingWith_quadDiscretenessPsi⟩

/-- On `relaxedControlSet N`, `l1MinusL2Psi` coincides with `quadDiscretenessPsi`. -/
theorem l1MinusL2Psi_eq_quadDiscretenessPsi_of_mem_relaxedControlSet {N : ℕ}
    {u : Fin N → ℝ} (hu : u ∈ relaxedControlSet N) : l1MinusL2Psi u = quadDiscretenessPsi u := by
  rw [l1MinusL2Psi_eq_sum_abs, quadDiscretenessPsi_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [quadDiscretenessComp_apply,
      abs_of_nonneg (mul_nonneg (hu.1 i).1 (sub_nonneg.mpr (hu.1 i).2))]

/-- Explicit separable witness for `l1MinusL2Psi` via `s ↦ |s * (1 - s)|`. -/
theorem isDiscretenessPromotingWith_l1MinusL2Psi {N : ℕ} :
    IsDiscretenessPromotingWith (l1MinusL2Psi (N := N)) (fun _ s ↦ |s * (1 - s)|) :=
  ⟨fun _ ↦ ((continuous_id.mul (continuous_const.sub continuous_id)).abs).measurable,
    l1MinusL2Psi_eq_sum_abs, fun _ ↦ ⟨by simp, by simp⟩,
    fun _ _ hs ↦ abs_pos.mpr (mul_ne_zero hs.1.ne' (sub_pos.mpr hs.2).ne')⟩

/-- `l1MinusL2Psi` satisfies `IsDiscretenessPromoting`. -/
theorem isDiscretenessPromoting_l1MinusL2Psi {N : ℕ} :
    IsDiscretenessPromoting (l1MinusL2Psi (N := N)) :=
  ⟨_, isDiscretenessPromotingWith_l1MinusL2Psi⟩

/-- The SOAV integrand `soavPsi` is not discreteness-promoting for `N ≠ 0` because it takes the
positive value `N` on one-hot vectors rather than `0`. -/
theorem not_isDiscretenessPromoting_soavPsi {N : ℕ} [NeZero N] :
    ¬ IsDiscretenessPromoting (soavPsi (N := N)) := fun hψ ↦
  (Nat.cast_ne_zero.mpr (NeZero.ne N))
    ((soavPsi_eq_card_of_mem_relaxedControlSet (single_mem_relaxedControlSet 0)).symm.trans
      (hψ.apply_single_eq_zero 0))

/-- Shifted SOAV integrand `u ↦ ∑ i, (|u_i| + |1 - u_i| - 1)`. -/
@[expose] def shiftedSoavPsi {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (|u i| + |1 - u i| - 1)

/-- Definitional unfolding of `shiftedSoavPsi`. -/
theorem shiftedSoavPsi_def {N : ℕ} (u : Fin N → ℝ) :
    shiftedSoavPsi u = ∑ i : Fin N, (|u i| + |1 - u i| - 1) := rfl

@[simp, grind =]
theorem shiftedSoavPsi_apply {N : ℕ} (u : Fin N → ℝ) :
    shiftedSoavPsi u = ∑ i : Fin N, (|u i| + |1 - u i| - 1) := rfl

/-- `shiftedSoavPsi` is not discreteness-promoting for `N ≠ 0` (under any putative separable
decomposition `ψComp`), since evaluating along `Pi.single 0 (1 / 2)` forces `ψComp 0 (1 / 2) = 0`,
violating strict positivity on `(0, 1)`. -/
theorem not_isDiscretenessPromoting_shiftedSoavPsi {N : ℕ} [NeZero N] :
    ¬ IsDiscretenessPromoting (shiftedSoavPsi (N := N)) := by
  rintro ⟨ψComp, hψ⟩
  let u₀ : Fin N → ℝ := Pi.single 0 (1 / 2 : ℝ)
  have hlhs : shiftedSoavPsi u₀ = 0 := by
    rw [shiftedSoavPsi_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; simp only [u₀, Pi.single_eq_same]; norm_num
    · simp only [u₀, Pi.single_eq_of_ne hi]; norm_num
  have hrhs : (∑ i : Fin N, ψComp i (u₀ i)) = ψComp 0 (1 / 2 : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [u₀]
    · intro i _ hi; simp [u₀, Pi.single_eq_of_ne hi, (hψ.2.2.1 i).1]
    · intro hnot; exact absurd (Finset.mem_univ 0) hnot
  have heq := hψ.2.1 u₀; rw [hlhs, hrhs] at heq
  linarith [hψ.2.2.2 0 (1 / 2 : ℝ) (by norm_num)]

end Papers.arxiv_2505_01803
