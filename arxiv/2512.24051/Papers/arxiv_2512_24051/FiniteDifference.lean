module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.Semiconcavity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Explicit Semi-Discrete Finite-Difference Scheme and Monotone Numerical Hamiltonians

Section 2.1 discrete difference operators, explicit semi-discrete finite-difference scheme,
numerical Hamiltonian regularity/consistency/monotonicity assumptions `(F1)`–`(F3)`, Remark 2.1 CFL
characterization, and multidimensional Lax–Friedrichs and 1D piecewise-separable numerical
Hamiltonian examples for Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical
approximation of convex Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`,
`Basti_Camilli_accepted.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Discrete difference operators**: `fwdDiffVec`, `bwdDiffVec`, coordinate/periodicity/shift
  lemmas, and discrete Lipschitz slope bounds.
- **Explicit semi-discrete finite-difference scheme**: `fdStep`, `fdScheme`, and scheme equation
  `fdScheme_succ_sub`.
- **Numerical Hamiltonians, CFL characterization, and examples**: `numHamPartialP`,
  `numHamPartialQ`, `numHamBox`, `cflBound`, `IsNumericalHamiltonian`, `IsMonotoneFDScheme`,
  `rem_monotonicity_cfl`, `rem_monotonicity_cflBound`, `laxFriedrichsNumericalHamiltonian`,
  `isNumericalHamiltonian_laxFriedrichs`, `isMonotoneFDScheme_laxFriedrichs`,
  `separable1DNumericalHamiltonian`, and `separable1DNumericalHamiltonian_properties`.

## Source correspondence

- `Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`):
  - Section 2, discrete operators and semi-discrete scheme: `fwdDiffVec`, `bwdDiffVec`,
    `fdStep`, `fdScheme`, `fdScheme_succ_sub`.
  - Assumptions `(F1)`–`(F3)`, Remark 2.1, and examples: `IsNumericalHamiltonian`,
    `IsMonotoneFDScheme`, `rem_monotonicity_cfl`, `rem_monotonicity_cflBound`,
    `laxFriedrichsNumericalHamiltonian`, `isNumericalHamiltonian_laxFriedrichs`,
    `isMonotoneFDScheme_laxFriedrichs`, `separable1DNumericalHamiltonian`,
    `separable1DNumericalHamiltonian_properties`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Vector Forward and Backward Discrete Difference Operators -/

section DiscreteOperators

variable {d : ℕ}

/-- Vector forward finite-difference operator `δ_h v(x) = (δ_h^{(1)} v(x), ..., δ_h^{(d)} v(x))`
in `EuclideanSpace ℝ (Fin d)`. -/
def fwdDiffVec (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ Dynamics.coordFwdDiff i h v x

lemma fwdDiffVec_def (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fwdDiffVec h v x = WithLp.toLp 2 fun i ↦ Dynamics.coordFwdDiff i h v x := by rw [fwdDiffVec]

@[simp, grind =]
lemma fwdDiffVec_apply (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fwdDiffVec h v x i = Dynamics.coordFwdDiff i h v x := by rw [fwdDiffVec_def]

/-- Vector backward finite-difference operator
`δ_{-h} v(x) = (δ_{-h}^{(1)} v(x), ..., δ_{-h}^{(d)} v(x))` in `EuclideanSpace ℝ (Fin d)`. -/
def bwdDiffVec (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ Dynamics.coordBwdDiff i h v x

lemma bwdDiffVec_def (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bwdDiffVec h v x = WithLp.toLp 2 fun i ↦ Dynamics.coordBwdDiff i h v x := by rw [bwdDiffVec]

@[simp, grind =]
lemma bwdDiffVec_apply (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    bwdDiffVec h v x i = Dynamics.coordBwdDiff i h v x := by rw [bwdDiffVec_def]

lemma bwdDiff_eq_fwdDiff_sub (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.coordBwdDiff i h v x =
      Dynamics.coordFwdDiff i h v (x - h • EuclideanSpace.single i 1) := by
  simp [Dynamics.coordFwdDiff_apply, Dynamics.coordBwdDiff_apply, sub_add_cancel]

lemma isLatticePeriodic_fwdDiffVec (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Dynamics.IsLatticePeriodic v) : Dynamics.IsLatticePeriodic (fwdDiffVec h v) :=
  fun x k ↦ by ext i; exact (hv.fwdDiff i h) x k

lemma isLatticePeriodic_bwdDiffVec (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Dynamics.IsLatticePeriodic v) : Dynamics.IsLatticePeriodic (bwdDiffVec h v) :=
  fun x k ↦ by ext i; exact (hv.bwdDiff i h) x k

lemma fwdDiff_add_const (i : Fin d) (h c : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.coordFwdDiff i h (fun y ↦ v y + c) x = Dynamics.coordFwdDiff i h v x := by
  simp [Dynamics.coordFwdDiff_apply, add_sub_add_right_eq_sub]

lemma bwdDiff_add_const (i : Fin d) (h c : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.coordBwdDiff i h (fun y ↦ v y + c) x = Dynamics.coordBwdDiff i h v x := by
  simp [Dynamics.coordBwdDiff_apply, add_sub_add_right_eq_sub]

lemma fwdDiff_const (i : Fin d) (h c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.coordFwdDiff i h (fun _ ↦ c) x = 0 := by simp [Dynamics.coordFwdDiff_apply]

lemma bwdDiff_const (i : Fin d) (h c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.coordBwdDiff i h (fun _ ↦ c) x = 0 := by simp [Dynamics.coordBwdDiff_apply]

@[simp] lemma fwdDiffVec_add_const (h c : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fwdDiffVec h (fun y ↦ v y + c) x = fwdDiffVec h v x := by ext i; simp

@[simp] lemma bwdDiffVec_add_const (h c : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bwdDiffVec h (fun y ↦ v y + c) x = bwdDiffVec h v x := by ext i; simp

@[simp] lemma fwdDiffVec_const (h c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fwdDiffVec h (fun _ ↦ c) x = 0 := by ext i; simp

@[simp] lemma bwdDiffVec_const (h c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bwdDiffVec h (fun _ ↦ c) x = 0 := by ext i; simp

lemma fwdDiff_comp_add_right (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.coordFwdDiff i h (fun y ↦ v (y + z)) x = Dynamics.coordFwdDiff i h v (x + z) := by
  simp [Dynamics.coordFwdDiff_apply, add_right_comm]

lemma bwdDiff_comp_add_right (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    Dynamics.coordBwdDiff i h (fun y ↦ v (y + z)) x = Dynamics.coordBwdDiff i h v (x + z) := by
  simp [Dynamics.coordBwdDiff_apply, sub_add_eq_add_sub]

lemma fwdDiffVec_comp_add_right (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    fwdDiffVec h (fun y ↦ v (y + z)) x = fwdDiffVec h v (x + z) := by
  ext i; exact fwdDiff_comp_add_right i h v z x

lemma bwdDiffVec_comp_add_right (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    bwdDiffVec h (fun y ↦ v (y + z)) x = bwdDiffVec h v (x + z) := by
  ext i; exact bwdDiff_comp_add_right i h v z x

theorem abs_fwdDiff_le_of_lipschitzWith {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |Dynamics.coordFwdDiff i h v x| ≤ K := by
  rw [Dynamics.coordFwdDiff_apply, abs_div, abs_of_pos hh]
  have hd := hv.dist_le_mul (x + h • EuclideanSpace.single i (1 : ℝ)) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
    PiLp.norm_single, norm_one, mul_one] at hd
  exact (div_le_iff₀ hh).mpr (by linarith)

theorem abs_bwdDiff_le_of_lipschitzWith {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |Dynamics.coordBwdDiff i h v x| ≤ K := by
  rw [bwdDiff_eq_fwdDiff_sub]; exact abs_fwdDiff_le_of_lipschitzWith hv hh i _

theorem abs_neg_fwdDiffVec_apply_le_of_lipschitzWith {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : LipschitzWith K v) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |(-fwdDiffVec h v x) i| ≤ K := by
  simpa only [PiLp.neg_apply, fwdDiffVec_apply, abs_neg] using
    abs_fwdDiff_le_of_lipschitzWith hv hh i x

theorem norm_fwdDiffVec_le_of_lipschitzWith {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fwdDiffVec h v x‖ ≤ Real.sqrt d * K := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin d, ‖fwdDiffVec h v x i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin d, (K : ℝ) ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦
        by rw [Real.norm_eq_abs]; gcongr; exact abs_fwdDiff_le_of_lipschitzWith hv hh i x
    _ = Real.sqrt d * K := by simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq K.coe_nonneg]

theorem norm_bwdDiffVec_le_of_lipschitzWith {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    ‖bwdDiffVec h v x‖ ≤ Real.sqrt d * K := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin d, ‖bwdDiffVec h v x i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin d, (K : ℝ) ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦
        by rw [Real.norm_eq_abs]; gcongr; exact abs_bwdDiff_le_of_lipschitzWith hv hh i x
    _ = Real.sqrt d * K := by simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq K.coe_nonneg]

end DiscreteOperators

/-! ### Explicit Semi-Discrete Finite-Difference Scheme -/

section FDScheme

variable {d : ℕ}

/-- Single explicit finite-difference update step
`G(v)(x) = v(x) - Δt F(-δ_h v(x), δ_{-h} v(x))`. -/
def fdStep (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v x - dt * F (-fwdDiffVec h v x, bwdDiffVec h v x)

lemma fdStep_def (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    fdStep F h dt v = fun x ↦ v x - dt * F (-fwdDiffVec h v x, bwdDiffVec h v x) := by
  funext x; rw [fdStep]

@[simp, grind =]
lemma fdStep_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdStep F h dt v x = v x - dt * F (-fwdDiffVec h v x, bwdDiffVec h v x) := by rw [fdStep]

lemma fdStep_add_const (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (h dt c : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdStep F h dt (fun y ↦ v y + c) x = fdStep F h dt v x + c := by
  simp only [fdStep_apply, fwdDiffVec_add_const, bwdDiffVec_add_const]; ring

lemma fdStep_const (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (h dt c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdStep F h dt (fun _ ↦ c) x = c - dt * F (0, 0) := by simp [fdStep_apply]

lemma fdStep_comp_add_right (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (h dt : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    fdStep F h dt (fun y ↦ v (y + z)) x = fdStep F h dt v (x + z) := by
  simp [fdStep_apply, fwdDiffVec_comp_add_right, bwdDiffVec_comp_add_right]

lemma isLatticePeriodic_fdStep (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (h dt : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Dynamics.IsLatticePeriodic v) :
    Dynamics.IsLatticePeriodic (fdStep F h dt v) := fun x k ↦ by
  simp only [fdStep_apply, hv x k, isLatticePeriodic_fwdDiffVec h hv x k,
    isLatticePeriodic_bwdDiffVec h hv x k]

/-- Iterates `u_n^ε` (`n : ℕ`) of the explicit semi-discrete finite-difference scheme
`u_{n+1}^ε(x) - u_n^ε(x) + Δt F(-δ_h u_n^ε(x), δ_{-h} u_n^ε(x)) = 0` with `u_0^ε = g`. -/
def fdScheme (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ) : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0 => g
  | n + 1 => fdStep F h dt (fdScheme F g h dt n)

@[simp, grind =] lemma fdScheme_zero (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ) : fdScheme F g h dt 0 = g := by rw [fdScheme]

@[simp, grind =] lemma fdScheme_succ (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ) (n : ℕ) :
    fdScheme F g h dt (n + 1) = fdStep F h dt (fdScheme F g h dt n) := by rw [fdScheme]

lemma fdScheme_succ_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fdScheme F g h dt (n + 1) x = fdScheme F g h dt n x -
      dt * F (-fwdDiffVec h (fdScheme F g h dt n) x, bwdDiffVec h (fdScheme F g h dt n) x) := by
  rw [fdScheme_succ, fdStep_apply]

/-- Pointwise finite-difference scheme equation matching `\eqref{HJ_app_d}`:
`u_{n+1}^ε(x) - u_n^ε(x) + Δt F(-δ_h u_n^ε(x), δ_{-h} u_n^ε(x)) = 0`. -/
theorem fdScheme_succ_sub (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fdScheme F g h dt (n + 1) x - fdScheme F g h dt n x +
      dt * F (-fwdDiffVec h (fdScheme F g h dt n) x,
        bwdDiffVec h (fdScheme F g h dt n) x) = 0 := by rw [fdScheme_succ_apply]; ring

theorem isLatticePeriodic_fdScheme
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Dynamics.IsLatticePeriodic g)
    (h dt : ℝ) (n : ℕ) : Dynamics.IsLatticePeriodic (fdScheme F g h dt n) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => simpa using isLatticePeriodic_fdStep F h dt ih

end FDScheme

/-! ### Numerical Hamiltonians `(F1)`–`(F3)`, Remark 2.1 CFL Equivalence, and Examples -/

section NumericalHamiltonian

variable {d : ℕ}

/-- Partial derivative `F_{p_i}(p, q)` with respect to `p_i`. -/
def numHamPartialP (i : Fin d)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ F pq (EuclideanSpace.single i 1, 0)

lemma numHamPartialP_def (i : Fin d)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    numHamPartialP i F pq = fderiv ℝ F pq (EuclideanSpace.single i 1, 0) := by rw [numHamPartialP]

/-- Partial derivative `F_{q_i}(p, q)` with respect to `q_i`. -/
def numHamPartialQ (i : Fin d)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ F pq (0, EuclideanSpace.single i 1)

lemma numHamPartialQ_def (i : Fin d)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    numHamPartialQ i F pq = fderiv ℝ F pq (0, EuclideanSpace.single i 1) := by rw [numHamPartialQ]

private lemma continuous_numHamPartialP (i : Fin d)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (numHamPartialP i F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_numHamPartialQ (i : Fin d)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (numHamPartialQ i F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma single_apply_eq (i j : Fin d) (c : ℝ) :
    (EuclideanSpace.single i c : EuclideanSpace ℝ (Fin d)) j = if j = i then c else 0 := by
  simp [EuclideanSpace.single, eq_comm]

/-- Coordinate expansion of `fderiv ℝ F pq (u, v)` in terms of `numHamPartialP` and
`numHamPartialQ`. -/
theorem fderiv_numHam_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (pq uv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ F pq uv =
      ∑ i : Fin d, (numHamPartialP i F pq * uv.1 i + numHamPartialQ i F pq * uv.2 i) := by
  have huv : uv = ∑ i : Fin d,
      (uv.1 i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
        uv.2 i • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single i (1 : ℝ))) :=
    Prod.ext (by ext j; simp [Prod.fst_sum, EuclideanSpace.single, Pi.single_apply])
      (by ext j; simp [Prod.snd_sum, EuclideanSpace.single, Pi.single_apply])
  conv_lhs => rw [huv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← numHamPartialP_def,
    ← numHamPartialQ_def]; ring

/-- Closed coordinate `ℓ^∞`-box `[-R, R]^d × [-R, R]^d` of discrete slopes `(p, q)`. -/
def numHamBox (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {pq | (∀ i : Fin d, |pq.1 i| ≤ R) ∧ (∀ i : Fin d, |pq.2 i| ≤ R)}

lemma mem_numHamBox_iff {R : ℝ}
    {pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    pq ∈ numHamBox d R ↔ (∀ i : Fin d, |pq.1 i| ≤ R) ∧ (∀ i : Fin d, |pq.2 i| ≤ R) := by
  rw [numHamBox]; rfl

lemma zero_mem_numHamBox {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ∈ numHamBox d R := by
  simp [mem_numHamBox_iff, hR]

lemma convex_numHamBox (R : ℝ) : Convex ℝ (numHamBox d R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_numHamBox_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · calc |(a • x + b • y).1 i| ≤ |a * x.1 i| + |b * y.1 i| := abs_add_le _ _
      _ = a * |x.1 i| + b * |y.1 i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr; exacts [hx.1 i, hy.1 i]
      _ = R := by linear_combination R * hab
  · calc |(a • x + b • y).2 i| ≤ |a * x.2 i| + |b * y.2 i| := abs_add_le _ _
      _ = a * |x.2 i| + b * |y.2 i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr; exacts [hx.2 i, hy.2 i]
      _ = R := by linear_combination R * hab

lemma numHamBox_subset_closedBall {R : ℝ} (hR : 0 ≤ R) :
    numHamBox d R ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (Real.sqrt d * R) := by
  intro pq hpq
  rw [mem_numHamBox_iff] at hpq
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_ <;> rw [EuclideanSpace.norm_eq]
  · calc Real.sqrt (∑ i : Fin d, ‖pq.1 i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, R ^ 2) :=
          Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using hpq.1 i)
      _ = Real.sqrt d * R := by simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR]
  · calc Real.sqrt (∑ i : Fin d, ‖pq.2 i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, R ^ 2) :=
          Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using hpq.2 i)
      _ = Real.sqrt d * R := by simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR]

lemma isCompact_numHamBox {R : ℝ} (hR : 0 ≤ R) : IsCompact (numHamBox d R) := by
  refine (isCompact_closedBall 0 (Real.sqrt d * R)).of_isClosed_subset ?_
    (numHamBox_subset_closedBall hR)
  have heq : numHamBox d R = (⋂ i : Fin d, {pq | |pq.1 i| ≤ R}) ∩
      (⋂ i : Fin d, {pq | |pq.2 i| ≤ R}) := by ext pq; simp [mem_numHamBox_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦
    isClosed_le ((PiLp.continuous_apply 2 _ i).comp continuous_fst).abs continuous_const).inter
    (isClosed_iInter fun i ↦
      isClosed_le ((PiLp.continuous_apply 2 _ i).comp continuous_snd).abs continuous_const)

private lemma exists_numHamBox_mvt
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) {R : ℝ}
    {pq pq' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hpq : pq ∈ numHamBox d R) (hpq' : pq' ∈ numHamBox d R) :
    ∃ ξ ∈ numHamBox d R, F pq' - F pq =
      ∑ i : Fin d, (numHamPartialP i F ξ * (pq'.1 i - pq.1 i) +
        numHamPartialQ i F ξ * (pq'.2 i - pq.2 i)) := by
  let gline : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (1 - t) • pq + t • pq'
  let φ : ℝ → ℝ := fun t ↦ F (gline t)
  have hderiv (t : ℝ) : HasDerivAt φ (fderiv ℝ F (gline t) (pq' - pq)) t := by
    have hg : HasDerivAt gline (pq' - pq) t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const pq).add
        ((hasDerivAt_id' t).smul_const pq')).congr_deriv (by ext <;> simp <;> ring)
    exact (hF.differentiable one_ne_zero (gline t)).hasFDerivAt.comp_hasDerivAt t hg
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ fderiv ℝ F (gline t) (pq' - pq))
    zero_lt_one (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
  refine ⟨gline t₀, convex_numHamBox R hpq hpq' (sub_nonneg.mpr ht₀.2.le) ht₀.1.le (by ring), ?_⟩
  have h0 : φ 0 = F pq := by simp [φ, gline]
  have h1 : φ 1 = F pq' := by simp [φ, gline]
  rw [h0, h1, sub_zero, div_one] at hslope
  rw [← hslope, fderiv_numHam_apply]; rfl

/-- CFL partial-derivative supremum
`M_F(R) = sup_{(p, q) ∈ numHamBox d R} ∑_{i=1}^d (F_{p_i}(p, q) + F_{q_i}(p, q))`. -/
def cflBound (R : ℝ) (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun pq ↦ ∑ i : Fin d, (numHamPartialP i F pq + numHamPartialQ i F pq)) '' numHamBox d R)

lemma cflBound_def (R : ℝ) (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    cflBound R F = sSup ((fun pq ↦ ∑ i : Fin d,
      (numHamPartialP i F pq + numHamPartialQ i F pq)) '' numHamBox d R) := by rw [cflBound]

/-- Numerical Hamiltonian assumptions `(F1)` and `(F2)`: `F ∈ C²(ℝ^d × ℝ^d)` is convex and
consistent (`F(-p, p) = H(p)`). -/
def IsNumericalHamiltonian (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ ConvexOn ℝ Set.univ F ∧
    ∀ p : EuclideanSpace ℝ (Fin d), F (-p, p) = H p

lemma isNumericalHamiltonian_def (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNumericalHamiltonian H F = (ContDiff ℝ 2 F ∧ ConvexOn ℝ Set.univ F ∧
      ∀ p : EuclideanSpace ℝ (Fin d), F (-p, p) = H p) := by rw [IsNumericalHamiltonian]

@[simp, grind =] lemma isNumericalHamiltonian_iff {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNumericalHamiltonian H F ↔ ContDiff ℝ 2 F ∧ ConvexOn ℝ Set.univ F ∧
      ∀ p : EuclideanSpace ℝ (Fin d), F (-p, p) = H p := by rw [isNumericalHamiltonian_def]

lemma IsNumericalHamiltonian.contDiff {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsNumericalHamiltonian H F) : ContDiff ℝ 2 F := hF.1

lemma IsNumericalHamiltonian.contDiff_one {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsNumericalHamiltonian H F) : ContDiff ℝ 1 F := hF.1.of_le (by norm_num)

lemma IsNumericalHamiltonian.convexOn {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsNumericalHamiltonian H F) : ConvexOn ℝ Set.univ F := hF.2.1

lemma IsNumericalHamiltonian.consistent {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsNumericalHamiltonian H F) (p : EuclideanSpace ℝ (Fin d)) :
    F (-p, p) = H p := hF.2.2 p

lemma IsNumericalHamiltonian.zero_eq {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsNumericalHamiltonian H F) : F (0, 0) = H 0 := by simpa using hF.consistent 0

/-- Monotonicity condition `(F3)`: `0 < R`, `0 < h`, `0 < dt`, and the stencil update map
`(v₀, vPlus, vMinus) ↦ v₀ - Δt F(-(vPlus - v₀)/h, (v₀ - vMinus)/h)` is nondecreasing in every
stencil value whenever all discrete slopes have magnitude at most `R`. -/
def IsMonotoneFDScheme (R h dt : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < R ∧ 0 < h ∧ 0 < dt ∧
    ∀ (v₀ w₀ : ℝ) (vPlus vMinus wPlus wMinus : Fin d → ℝ),
      (∀ i, |-(vPlus i - v₀) / h| ≤ R) →
      (∀ i, |(v₀ - vMinus i) / h| ≤ R) →
      (∀ i, |-(wPlus i - w₀) / h| ≤ R) →
      (∀ i, |(w₀ - wMinus i) / h| ≤ R) →
      v₀ ≤ w₀ → (∀ i, vPlus i ≤ wPlus i) → (∀ i, vMinus i ≤ wMinus i) →
      v₀ - dt * F (WithLp.toLp 2 (fun i ↦ -(vPlus i - v₀) / h),
          WithLp.toLp 2 (fun i ↦ (v₀ - vMinus i) / h)) ≤
        w₀ - dt * F (WithLp.toLp 2 (fun i ↦ -(wPlus i - w₀) / h),
          WithLp.toLp 2 (fun i ↦ (w₀ - wMinus i) / h))

lemma isMonotoneFDScheme_def (R h dt : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMonotoneFDScheme R h dt F = (0 < R ∧ 0 < h ∧ 0 < dt ∧
      ∀ (v₀ w₀ : ℝ) (vPlus vMinus wPlus wMinus : Fin d → ℝ),
        (∀ i, |-(vPlus i - v₀) / h| ≤ R) → (∀ i, |(v₀ - vMinus i) / h| ≤ R) →
        (∀ i, |-(wPlus i - w₀) / h| ≤ R) → (∀ i, |(w₀ - wMinus i) / h| ≤ R) →
        v₀ ≤ w₀ → (∀ i, vPlus i ≤ wPlus i) → (∀ i, vMinus i ≤ wMinus i) →
        v₀ - dt * F (WithLp.toLp 2 (fun i ↦ -(vPlus i - v₀) / h),
            WithLp.toLp 2 (fun i ↦ (v₀ - vMinus i) / h)) ≤
          w₀ - dt * F (WithLp.toLp 2 (fun i ↦ -(wPlus i - w₀) / h),
            WithLp.toLp 2 (fun i ↦ (w₀ - wMinus i) / h))) := by rw [IsMonotoneFDScheme]

lemma IsMonotoneFDScheme.R_pos {R h dt : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) : 0 < R := hM.1

lemma IsMonotoneFDScheme.h_pos {R h dt : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) : 0 < h := hM.2.1

lemma IsMonotoneFDScheme.dt_pos {R h dt : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) : 0 < dt := hM.2.2.1

/-- Pointwise monotonicity of `fdStep F h dt` on functions `v, w` whose discrete slopes at `x`
lie in `[-R, R]`. -/
theorem IsMonotoneFDScheme.fdStep_mono {R h dt : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hv_p : ∀ i, |Dynamics.coordFwdDiff i h v x| ≤ R)
    (hv_q : ∀ i, |Dynamics.coordBwdDiff i h v x| ≤ R)
    (hw_p : ∀ i, |Dynamics.coordFwdDiff i h w x| ≤ R)
    (hw_q : ∀ i, |Dynamics.coordBwdDiff i h w x| ≤ R)
    (h0 : v x ≤ w x)
    (hPlus : ∀ i, v (x + h • EuclideanSpace.single i 1) ≤
      w (x + h • EuclideanSpace.single i 1))
    (hMinus : ∀ i, v (x - h • EuclideanSpace.single i 1) ≤
      w (x - h • EuclideanSpace.single i 1)) :
    fdStep F h dt v x ≤ fdStep F h dt w x := by
  have heq_p (u : EuclideanSpace ℝ (Fin d) → ℝ) :
      WithLp.toLp 2 (fun i ↦ -(u (x + h • EuclideanSpace.single i 1) - u x) / h) =
        -fwdDiffVec h u x := by
    ext i; simp only [PiLp.neg_apply, fwdDiffVec_apply, Dynamics.coordFwdDiff_apply]; ring
  have heq_q (u : EuclideanSpace ℝ (Fin d) → ℝ) :
      WithLp.toLp 2 (fun i ↦ (u x - u (x - h • EuclideanSpace.single i 1)) / h) =
        bwdDiffVec h u x := by ext i; simp [Dynamics.coordBwdDiff_apply]
  have h_abs_p (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
      |-(u (x + h • EuclideanSpace.single i 1) - u x) / h| = |Dynamics.coordFwdDiff i h u x| := by
    rw [Dynamics.coordFwdDiff_apply, neg_div, abs_neg]
  simpa only [heq_p, heq_q, fdStep_apply] using hM.2.2.2 (v x) (w x)
    (fun i ↦ v (x + h • EuclideanSpace.single i 1))
    (fun i ↦ v (x - h • EuclideanSpace.single i 1))
    (fun i ↦ w (x + h • EuclideanSpace.single i 1))
    (fun i ↦ w (x - h • EuclideanSpace.single i 1))
    (fun i ↦ by rw [h_abs_p]; exact hv_p i)
    (fun i ↦ by simpa only [Dynamics.coordBwdDiff_apply] using hv_q i)
    (fun i ↦ by rw [h_abs_p]; exact hw_p i)
    (fun i ↦ by simpa only [Dynamics.coordBwdDiff_apply] using hw_q i)
    h0 hPlus hMinus

private lemma rem_monotonicity_cfl_interior
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F)
    {R h dt : ℝ} (hM : IsMonotoneFDScheme R h dt F)
    {pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp : ∀ i : Fin d, |pq.1 i| < R) (hq : ∀ i : Fin d, |pq.2 i| < R) :
    (∀ i : Fin d, 0 ≤ numHamPartialP i F pq) ∧
      (∀ i : Fin d, 0 ≤ numHamPartialQ i F pq) ∧
      dt * ∑ i : Fin d, (numHamPartialP i F pq + numHamPartialQ i F pq) ≤ h := by
  have hh : 0 < h := hM.h_pos
  have hp_sl (j : Fin d) : -((-h * pq.1 j) - 0) / h = pq.1 j := by field_simp [hh.ne']; ring
  have hq_sl (j : Fin d) : (0 - (-h * pq.2 j)) / h = pq.2 j := by field_simp [hh.ne']; ring
  have hp_vec : WithLp.toLp 2 (fun j ↦ -((-h * pq.1 j) - 0) / h) = pq.1 := by ext j; exact hp_sl j
  have hq_vec : WithLp.toLp 2 (fun j ↦ (0 - (-h * pq.2 j)) / h) = pq.2 := by ext j; exact hq_sl j
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let φ : ℝ → ℝ := fun s ↦ F (pq.1 - s • ei, pq.2)
    have hderiv : HasDerivAt φ (-numHamPartialP i F pq) 0 := by
      have hg : HasDerivAt (fun s : ℝ ↦ (pq.1 - s • ei, pq.2)) (-ei, 0) 0 :=
        (((hasDerivAt_const (0 : ℝ) pq.1).sub ((hasDerivAt_id' (0 : ℝ)).smul_const ei)).congr_deriv
          (by simp)).prodMk (hasDerivAt_const (0 : ℝ) pq.2)
      refine ((hF.differentiable one_ne_zero (pq.1 - (0 : ℝ) • ei, pq.2))
        |>.hasFDerivAt.comp_hasDerivAt 0 hg).congr_deriv ?_
      have hn : ((-ei, (0 : EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = -(ei, 0) := by ext <;> simp
      rw [zero_smul, sub_zero, hn, map_neg, ← numHamPartialP_def]
    have hmem : {s : ℝ | |pq.1 i - s| < R} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).mem_nhds
        (by simpa using hp i)
    have hneg : -numHamPartialP i F pq ≤ 0 := by
      refine le_of_tendsto hderiv.tendsto_slope_zero_right ?_
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_mem (hs : 0 < s)
      have hsl_w (j : Fin d) :
          -((if j = i then -h * pq.1 j + h * s else -h * pq.1 j) - 0) / h =
            (pq.1 - s • ei) j := by
        change _ = pq.1 j - s * ei j; rw [single_apply_eq i j 1]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, mul_one]; field_simp [hh.ne']; ring
        · simp only [hji, ↓reduceIte, mul_zero, sub_zero]; field_simp [hh.ne']
      have hw_vec : WithLp.toLp 2
          (fun j ↦ -((if j = i then -h * pq.1 j + h * s else -h * pq.1 j) - 0) / h) =
          pq.1 - s • ei := by ext j; exact hsl_w j
      have hineq := hM.2.2.2 0 0 (fun j ↦ -h * pq.1 j) (fun j ↦ -h * pq.2 j)
        (fun j ↦ if j = i then -h * pq.1 j + h * s else -h * pq.1 j) (fun j ↦ -h * pq.2 j)
        (fun j ↦ by rw [hp_sl]; exact (hp j).le) (fun j ↦ by rw [hq_sl]; exact (hq j).le)
        (fun j ↦ by
          rw [hsl_w]; change |pq.1 j - s * ei j| ≤ R; rw [single_apply_eq i j 1]
          by_cases hji : j = i
          · subst hji; simpa using hs_mem.le
          · simp [hji, (hp j).le])
        (fun j ↦ by rw [hq_sl]; exact (hq j).le) le_rfl
        (fun j ↦ by by_cases hji : j = i <;> simp [hji, (mul_pos hh hs).le]) (fun _ ↦ le_rfl)
      rw [hp_vec, hq_vec, hw_vec] at hineq
      have hsub : φ s - φ 0 ≤ 0 := by
        have h0 : φ 0 = F pq := by simp [φ]
        change F (pq.1 - s • ei, pq.2) - φ 0 ≤ 0; rw [h0]; nlinarith [hM.dt_pos]
      simpa only [zero_add, smul_eq_mul] using
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) hsub
    linarith
  · let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let φ : ℝ → ℝ := fun s ↦ F (pq.1, pq.2 - s • ei)
    have hderiv : HasDerivAt φ (-numHamPartialQ i F pq) 0 := by
      have hg : HasDerivAt (fun s : ℝ ↦ (pq.1, pq.2 - s • ei)) (0, -ei) 0 :=
        (hasDerivAt_const (0 : ℝ) pq.1).prodMk
          (((hasDerivAt_const (0 : ℝ) pq.2).sub
            ((hasDerivAt_id' (0 : ℝ)).smul_const ei)).congr_deriv (by simp))
      refine ((hF.differentiable one_ne_zero (pq.1, pq.2 - (0 : ℝ) • ei))
        |>.hasFDerivAt.comp_hasDerivAt 0 hg).congr_deriv ?_
      have hn : (((0 : EuclideanSpace ℝ (Fin d)), -ei) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = -(0, ei) := by ext <;> simp
      rw [zero_smul, sub_zero, hn, map_neg, ← numHamPartialQ_def]
    have hmem : {s : ℝ | |pq.2 i - s| < R} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).mem_nhds
        (by simpa using hq i)
    have hneg : -numHamPartialQ i F pq ≤ 0 := by
      refine le_of_tendsto hderiv.tendsto_slope_zero_right ?_
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_mem (hs : 0 < s)
      have hsl_w (j : Fin d) :
          (0 - (if j = i then -h * pq.2 j + h * s else -h * pq.2 j)) / h =
            (pq.2 - s • ei) j := by
        change _ = pq.2 j - s * ei j; rw [single_apply_eq i j 1]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, mul_one]; field_simp [hh.ne']; ring
        · simp only [hji, ↓reduceIte, mul_zero, sub_zero]; field_simp [hh.ne']; ring
      have hw_vec : WithLp.toLp 2
          (fun j ↦ (0 - (if j = i then -h * pq.2 j + h * s else -h * pq.2 j)) / h) =
          pq.2 - s • ei := by ext j; exact hsl_w j
      have hineq := hM.2.2.2 0 0 (fun j ↦ -h * pq.1 j) (fun j ↦ -h * pq.2 j)
        (fun j ↦ -h * pq.1 j) (fun j ↦ if j = i then -h * pq.2 j + h * s else -h * pq.2 j)
        (fun j ↦ by rw [hp_sl]; exact (hp j).le) (fun j ↦ by rw [hq_sl]; exact (hq j).le)
        (fun j ↦ by rw [hp_sl]; exact (hp j).le)
        (fun j ↦ by
          rw [hsl_w]; change |pq.2 j - s * ei j| ≤ R; rw [single_apply_eq i j 1]
          by_cases hji : j = i
          · subst hji; simpa using hs_mem.le
          · simp [hji, (hq j).le])
        le_rfl (fun _ ↦ le_rfl)
        (fun j ↦ by by_cases hji : j = i <;> simp [hji, (mul_pos hh hs).le])
      rw [hp_vec, hq_vec, hw_vec] at hineq
      have hsub : φ s - φ 0 ≤ 0 := by
        have h0 : φ 0 = F pq := by simp [φ]
        change F (pq.1, pq.2 - s • ei) - φ 0 ≤ 0; rw [h0]; nlinarith [hM.dt_pos]
      simpa only [zero_add, smul_eq_mul] using
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) hsub
    linarith
  · let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let φ : ℝ → ℝ := fun s ↦ F (pq.1 + s • ones, pq.2 + s • ones)
    have hderiv : HasDerivAt φ
        (∑ i : Fin d, (numHamPartialP i F pq + numHamPartialQ i F pq)) 0 := by
      have hg : HasDerivAt (fun s : ℝ ↦ (pq.1 + s • ones, pq.2 + s • ones)) (ones, ones) 0 :=
        (((hasDerivAt_const (0 : ℝ) pq.1).add ((hasDerivAt_id' (0 : ℝ)).smul_const ones))
          |>.congr_deriv (by simp)).prodMk
          (((hasDerivAt_const (0 : ℝ) pq.2).add ((hasDerivAt_id' (0 : ℝ)).smul_const ones))
            |>.congr_deriv (by simp))
      refine ((hF.differentiable one_ne_zero (pq.1 + (0 : ℝ) • ones, pq.2 + (0 : ℝ) • ones))
        |>.hasFDerivAt.comp_hasDerivAt 0 hg).congr_deriv ?_
      simp only [zero_smul, add_zero]; rw [fderiv_numHam_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ones]
    have hmem : (⋂ j : Fin d, {s : ℝ | |pq.1 j + s| < R ∧ |pq.2 j + s| < R}) ∈ 𝓝 (0 : ℝ) :=
      Filter.iInter_mem.mpr fun j ↦
        ((isOpen_lt (continuous_const.add continuous_id).abs continuous_const).inter
          (isOpen_lt (continuous_const.add continuous_id).abs continuous_const)).mem_nhds
          ⟨by simpa using hp j, by simpa using hq j⟩
    refine le_of_tendsto (tendsto_const_nhds.mul hderiv.tendsto_slope_zero_right) ?_
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_mem (hs : 0 < s)
    have hs_j (j : Fin d) : |pq.1 j + s| < R ∧ |pq.2 j + s| < R := Set.mem_iInter.mp hs_mem j
    have hsl_wp (j : Fin d) : -((-h * pq.1 j) - h * s) / h = pq.1 j + s := by
      field_simp [hh.ne']; ring
    have hsl_wq (j : Fin d) : (h * s - (-h * pq.2 j)) / h = pq.2 j + s := by
      field_simp [hh.ne']; ring
    have hwp_vec : WithLp.toLp 2 (fun j ↦ -((-h * pq.1 j) - h * s) / h) = pq.1 + s • ones := by
      ext j; change -((-h * pq.1 j) - h * s) / h = pq.1 j + s * 1; rw [hsl_wp, mul_one]
    have hwq_vec : WithLp.toLp 2 (fun j ↦ (h * s - (-h * pq.2 j)) / h) = pq.2 + s • ones := by
      ext j; change (h * s - (-h * pq.2 j)) / h = pq.2 j + s * 1; rw [hsl_wq, mul_one]
    have hineq := hM.2.2.2 0 (h * s) (fun j ↦ -h * pq.1 j) (fun j ↦ -h * pq.2 j)
      (fun j ↦ -h * pq.1 j) (fun j ↦ -h * pq.2 j)
      (fun j ↦ by rw [hp_sl]; exact (hp j).le) (fun j ↦ by rw [hq_sl]; exact (hq j).le)
      (fun j ↦ by rw [hsl_wp]; exact (hs_j j).1.le) (fun j ↦ by rw [hsl_wq]; exact (hs_j j).2.le)
      (mul_pos hh hs).le (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    rw [hp_vec, hq_vec, hwp_vec, hwq_vec] at hineq
    have hstep : dt * (φ s - φ 0) ≤ h * s := by
      have h0 : φ 0 = F pq := by simp [φ]
      change dt * (F (pq.1 + s • ones, pq.2 + s • ones) - φ 0) ≤ h * s
      rw [h0]; linarith
    have hdiv : dt * (s⁻¹ * (φ s - φ 0)) ≤ h := by
      have h1 : dt * (s⁻¹ * (φ s - φ 0)) = (dt * (φ s - φ 0)) / s := by ring
      rw [h1]; exact (div_le_iff₀ hs).mpr hstep
    simpa only [zero_add, smul_eq_mul] using hdiv

/-- **Remark 2.1 (Equivalence of `(F3)` with nondecreasing partials and the CFL condition)**:
for any `C¹` numerical Hamiltonian `F` and `0 < R`, `0 < h`, `0 < dt`, the scheme satisfies
`IsMonotoneFDScheme R h dt F` if and only if on `numHamBox d R` all partial derivatives
`F_{p_i}, F_{q_i}` are nonnegative and `dt * ∑_i (F_{p_i} + F_{q_i}) ≤ h`. -/
theorem rem_monotonicity_cfl {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) {R h dt : ℝ} (hR : 0 < R) (hh : 0 < h) (hdt : 0 < dt) :
    IsMonotoneFDScheme R h dt F ↔
      ∀ pq ∈ numHamBox d R,
        (∀ i : Fin d, 0 ≤ numHamPartialP i F pq) ∧
          (∀ i : Fin d, 0 ≤ numHamPartialQ i F pq) ∧
          dt * ∑ i : Fin d, (numHamPartialP i F pq + numHamPartialQ i F pq) ≤ h := by
  constructor
  · intro hM pq hpq
    rw [mem_numHamBox_iff] at hpq
    let seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun k ↦ ((k : ℝ) / ((k : ℝ) + 1)) • pq
    have hseq_tendsto : Tendsto seq atTop (𝓝 pq) := by
      have hrat : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        have h1 : (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) =
            fun k : ℕ ↦ (1 : ℝ) - (((k : ℝ) + 1))⁻¹ := funext fun k ↦ by
          field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring
        rw [h1]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using hrat.smul_const pq
    have hseq_int (k : ℕ) : (∀ i : Fin d, |(seq k).1 i| < R) ∧
        (∀ i : Fin d, |(seq k).2 i| < R) := by
      have hk_nn : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
      have hk_lt : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · change |((k : ℝ) / ((k : ℝ) + 1)) * pq.1 i| < R
        rw [abs_mul, abs_of_nonneg hk_nn]
        exact (mul_le_mul_of_nonneg_left (hpq.1 i) hk_nn).trans_lt (by nlinarith)
      · change |((k : ℝ) / ((k : ℝ) + 1)) * pq.2 i| < R
        rw [abs_mul, abs_of_nonneg hk_nn]
        exact (mul_le_mul_of_nonneg_left (hpq.2 i) hk_nn).trans_lt (by nlinarith)
    have hstep (k : ℕ) := rem_monotonicity_cfl_interior hF hM (hseq_int k).1 (hseq_int k).2
    refine ⟨fun i ↦ ge_of_tendsto ((continuous_numHamPartialP i hF).tendsto pq |>.comp hseq_tendsto)
        (Eventually.of_forall fun k ↦ (hstep k).1 i),
      fun i ↦ ge_of_tendsto ((continuous_numHamPartialQ i hF).tendsto pq |>.comp hseq_tendsto)
        (Eventually.of_forall fun k ↦ (hstep k).2.1 i), ?_⟩
    have hc_sum : Continuous (fun w ↦
        dt * ∑ i : Fin d, (numHamPartialP i F w + numHamPartialQ i F w)) := by
      have := fun i : Fin d ↦ continuous_numHamPartialP i hF
      have := fun i : Fin d ↦ continuous_numHamPartialQ i hF
      fun_prop
    exact le_of_tendsto (hc_sum.tendsto pq |>.comp hseq_tendsto)
      (Eventually.of_forall fun k ↦ (hstep k).2.2)
  · intro hcfl
    refine ⟨hR, hh, hdt, fun v₀ w₀ vPlus vMinus wPlus wMinus hvp hvq hwp hwq h0 hPlus hMinus ↦ ?_⟩
    let pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      (WithLp.toLp 2 (fun i ↦ -(vPlus i - v₀) / h), WithLp.toLp 2 (fun i ↦ (v₀ - vMinus i) / h))
    let pq' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      (WithLp.toLp 2 (fun i ↦ -(wPlus i - w₀) / h), WithLp.toLp 2 (fun i ↦ (w₀ - wMinus i) / h))
    have hpq_mem : pq ∈ numHamBox d R := ⟨hvp, hvq⟩
    have hpq'_mem : pq' ∈ numHamBox d R := ⟨hwp, hwq⟩
    obtain ⟨ξ, hξ, hmvt⟩ := exists_numHamBox_mvt hF hpq_mem hpq'_mem
    obtain ⟨hp_nn, hq_nn, hsum_le⟩ := hcfl ξ hξ
    have hdiff : (w₀ - dt * F pq') - (v₀ - dt * F pq) =
        (w₀ - v₀) * (1 - (dt / h) * ∑ i : Fin d, (numHamPartialP i F ξ + numHamPartialQ i F ξ)) +
          (dt / h) * ∑ i : Fin d, (numHamPartialP i F ξ * (wPlus i - vPlus i) +
            numHamPartialQ i F ξ * (wMinus i - vMinus i)) := by
      have hrew : F pq' - F pq = (1 / h) * ∑ i : Fin d,
          ((numHamPartialP i F ξ + numHamPartialQ i F ξ) * (w₀ - v₀) -
            (numHamPartialP i F ξ * (wPlus i - vPlus i) +
              numHamPartialQ i F ξ * (wMinus i - vMinus i))) := by
        rw [hmvt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change numHamPartialP i F ξ * (-(wPlus i - w₀) / h - -(vPlus i - v₀) / h) +
            numHamPartialQ i F ξ * ((w₀ - wMinus i) / h - (v₀ - vMinus i) / h) = _
        field_simp [hh.ne']; ring
      have h1 : (w₀ - dt * F pq') - (v₀ - dt * F pq) = (w₀ - v₀) - dt * (F pq' - F pq) := by ring
      rw [h1, hrew]; simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]; field_simp [hh.ne']; ring
    have hc0 : 0 ≤ 1 - (dt / h) * ∑ i : Fin d, (numHamPartialP i F ξ + numHamPartialQ i F ξ) := by
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hh]; exact hsum_le
    have hcsum : 0 ≤ ∑ i : Fin d, (numHamPartialP i F ξ * (wPlus i - vPlus i) +
        numHamPartialQ i F ξ * (wMinus i - vMinus i)) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg
        (mul_nonneg (hp_nn i) (sub_nonneg.mpr (hPlus i)))
        (mul_nonneg (hq_nn i) (sub_nonneg.mpr (hMinus i)))
    have hnonneg : 0 ≤ (w₀ - dt * F pq') - (v₀ - dt * F pq) := by
      rw [hdiff]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr h0) hc0)
        (mul_nonneg (div_nonneg hdt.le hh.le) hcsum)
    linarith

/-- Formulation of Remark 2.1 in terms of `cflBound R F` (`Δt ≤ h / M_F(R)` when `M_F(R) > 0`). -/
theorem rem_monotonicity_cflBound {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) {R h dt : ℝ} (hR : 0 < R) (hh : 0 < h) (hdt : 0 < dt) :
    (IsMonotoneFDScheme R h dt F ↔
      (∀ pq ∈ numHamBox d R,
        (∀ i : Fin d, 0 ≤ numHamPartialP i F pq) ∧
          (∀ i : Fin d, 0 ≤ numHamPartialQ i F pq)) ∧
        dt * cflBound R F ≤ h) ∧
    (0 < cflBound R F → (dt * cflBound R F ≤ h ↔ dt ≤ h / cflBound R F)) := by
  let S : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun pq ↦ ∑ i : Fin d, (numHamPartialP i F pq + numHamPartialQ i F pq)
  have hS_cont : Continuous S := by
    have := fun i : Fin d ↦ continuous_numHamPartialP i hF
    have := fun i : Fin d ↦ continuous_numHamPartialQ i hF
    fun_prop
  have hne : (S '' numHamBox d R).Nonempty := ⟨S 0, 0, zero_mem_numHamBox hR.le, rfl⟩
  have hbdd : BddAbove (S '' numHamBox d R) :=
    ((isCompact_numHamBox hR.le).image hS_cont).bddAbove
  refine ⟨?_, fun hpos ↦ ⟨fun hle ↦ (le_div_iff₀ hpos).mpr hle,
    fun hle ↦ (le_div_iff₀ hpos).mp hle⟩⟩
  rw [rem_monotonicity_cfl hF hR hh hdt]
  exact ⟨fun h ↦ ⟨fun pq hpq ↦ ⟨(h pq hpq).1, (h pq hpq).2.1⟩, by
      rw [cflBound_def, ← le_div_iff₀' hdt]
      exact csSup_le hne (by rintro _ ⟨pq, hpq, rfl⟩; exact (le_div_iff₀' hdt).mpr (h pq hpq).2.2)⟩,
    fun ⟨hpq_nn, hcfl⟩ pq hpq ↦ ⟨(hpq_nn pq hpq).1, (hpq_nn pq hpq).2,
      (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨pq, hpq, rfl⟩) hdt.le).trans hcfl⟩⟩

/-- Multidimensional Lax–Friedrichs numerical Hamiltonian
`F(p, q) = H((q - p) / 2) + α ∑_{i=1}^d (p_i + q_i)`. -/
def laxFriedrichsNumericalHamiltonian (H : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  H ((1 / 2 : ℝ) • (pq.2 - pq.1)) + α * ∑ i : Fin d, (pq.1 i + pq.2 i)

lemma laxFriedrichsNumericalHamiltonian_def (H : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsNumericalHamiltonian H α pq =
      H ((1 / 2 : ℝ) • (pq.2 - pq.1)) + α * ∑ i : Fin d, (pq.1 i + pq.2 i) := by
  rw [laxFriedrichsNumericalHamiltonian]

@[simp, grind =]
lemma laxFriedrichsNumericalHamiltonian_apply (H : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsNumericalHamiltonian H α pq =
      H ((1 / 2 : ℝ) • (pq.2 - pq.1)) + α * ∑ i : Fin d, (pq.1 i + pq.2 i) := by
  rw [laxFriedrichsNumericalHamiltonian_def]

private def lfMidCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _)

private def lfSumCLM (d : ℕ) (α : ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  α • ∑ i : Fin d, ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _) +
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

private lemma laxFriedrichs_eq_clm (H : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    laxFriedrichsNumericalHamiltonian H α = fun pq ↦ H (lfMidCLM d pq) + lfSumCLM d α pq := by
  ext pq; simp [laxFriedrichsNumericalHamiltonian_apply, lfMidCLM, lfSumCLM]

private lemma hasFDerivAt_laxFriedrichs {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 1 H)
    (α : ℝ) (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (laxFriedrichsNumericalHamiltonian H α)
      ((fderiv ℝ H ((1 / 2 : ℝ) • (pq.2 - pq.1))).comp (lfMidCLM d) + lfSumCLM d α) pq := by
  rw [laxFriedrichs_eq_clm]
  have hm : lfMidCLM d pq = (1 / 2 : ℝ) • (pq.2 - pq.1) := rfl
  exact (((hH.differentiable one_ne_zero (lfMidCLM d pq)).hasFDerivAt.comp pq
    (lfMidCLM d).hasFDerivAt).add (lfSumCLM d α).hasFDerivAt).congr_fderiv (by rw [hm])

/-- `laxFriedrichsNumericalHamiltonian H α` satisfies `(F1)` and `(F2)` whenever `H` is `C²` and
convex. -/
theorem isNumericalHamiltonian_laxFriedrichs {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 H) (hH_conv : ConvexOn ℝ Set.univ H) (α : ℝ) :
    IsNumericalHamiltonian H (laxFriedrichsNumericalHamiltonian H α) := by
  have hcd : ContDiff ℝ 2 (laxFriedrichsNumericalHamiltonian H α) := by
    rw [laxFriedrichs_eq_clm]
    exact (hH_cd.comp (lfMidCLM d).contDiff).add (lfSumCLM d α).contDiff
  have hconv : ConvexOn ℝ Set.univ (laxFriedrichsNumericalHamiltonian H α) := by
    rw [laxFriedrichs_eq_clm]
    exact ((hH_conv.comp_linearMap (lfMidCLM d).toLinearMap).add
      ((lfSumCLM d α).toLinearMap.convexOn convex_univ)).congr fun _ _ ↦ rfl
  refine ⟨hcd, hconv, fun p ↦ ?_⟩
  simp only [laxFriedrichsNumericalHamiltonian_apply, PiLp.neg_apply, neg_add_cancel,
    Finset.sum_const_zero, mul_zero, add_zero]
  congr 1; ext i; simp; ring

lemma numHamPartialP_laxFriedrichs {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 1 H)
    (α : ℝ) (i : Fin d) (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    numHamPartialP i (laxFriedrichsNumericalHamiltonian H α) pq =
      -(1 / 2 : ℝ) * EuclideanSpace.partialDeriv i H ((1 / 2 : ℝ) • (pq.2 - pq.1)) + α := by
  rw [numHamPartialP_def, (hasFDerivAt_laxFriedrichs hH α pq).fderiv,
    EuclideanSpace.partialDeriv_apply]
  have hm : lfMidCLM d (EuclideanSpace.single i 1, 0) =
      -((1 / 2 : ℝ) • EuclideanSpace.single i 1) := by ext j; simp [lfMidCLM]
  have hs : lfSumCLM d α (EuclideanSpace.single i 1, 0) = α := by
    simp [lfSumCLM, EuclideanSpace.single, eq_comm]
  change (fderiv ℝ H ((1 / 2 : ℝ) • (pq.2 - pq.1))) (lfMidCLM d (EuclideanSpace.single i 1, 0)) +
    lfSumCLM d α (EuclideanSpace.single i 1, 0) = _
  rw [hm, hs, map_neg, map_smul, smul_eq_mul]; ring

lemma numHamPartialQ_laxFriedrichs {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 1 H)
    (α : ℝ) (i : Fin d) (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    numHamPartialQ i (laxFriedrichsNumericalHamiltonian H α) pq =
      (1 / 2 : ℝ) * EuclideanSpace.partialDeriv i H ((1 / 2 : ℝ) • (pq.2 - pq.1)) + α := by
  rw [numHamPartialQ_def, (hasFDerivAt_laxFriedrichs hH α pq).fderiv,
    EuclideanSpace.partialDeriv_apply]
  have hm : lfMidCLM d (0, EuclideanSpace.single i 1) = (1 / 2 : ℝ) • EuclideanSpace.single i 1 :=
    by ext j; simp [lfMidCLM]
  have hs : lfSumCLM d α (0, EuclideanSpace.single i 1) = α := by
    simp [lfSumCLM, EuclideanSpace.single, eq_comm]
  change (fderiv ℝ H ((1 / 2 : ℝ) • (pq.2 - pq.1))) (lfMidCLM d (0, EuclideanSpace.single i 1)) +
    lfSumCLM d α (0, EuclideanSpace.single i 1) = _
  rw [hm, hs, map_smul, smul_eq_mul]

/-- `laxFriedrichsNumericalHamiltonian H α` satisfies `(F3)` whenever
`(1 / 2) * |∂_i H(p)| ≤ α` for all `|p|_∞ ≤ R` and `dt * (2 * d * α) ≤ h`. -/
theorem isMonotoneFDScheme_laxFriedrichs {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 1 H) {R h dt α : ℝ} (hR : 0 < R) (hh : 0 < h) (hdt : 0 < dt)
    (hα : ∀ p : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, |p i| ≤ R) →
      ∀ i : Fin d, (1 / 2 : ℝ) * |EuclideanSpace.partialDeriv i H p| ≤ α)
    (hcfl : dt * (2 * (d : ℝ) * α) ≤ h) :
    IsMonotoneFDScheme R h dt (laxFriedrichsNumericalHamiltonian H α) := by
  have hF_cd1 : ContDiff ℝ 1 (laxFriedrichsNumericalHamiltonian H α) := by
    rw [laxFriedrichs_eq_clm]; exact (hH.comp (lfMidCLM d).contDiff).add (lfSumCLM d α).contDiff
  rw [rem_monotonicity_cfl hF_cd1 hR hh hdt]
  intro pq hpq
  rw [mem_numHamBox_iff] at hpq
  have hmid (i : Fin d) : |((1 / 2 : ℝ) • (pq.2 - pq.1)) i| ≤ R := by
    change |(1 / 2 : ℝ) * (pq.2 i - pq.1 i)| ≤ R
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hab : |pq.2 i - pq.1 i| ≤ |pq.2 i| + |pq.1 i| := by simpa using abs_sub_le (pq.2 i) 0 _
    linarith [hpq.1 i, hpq.2 i]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [numHamPartialP_laxFriedrichs hH]
    linarith [hα _ hmid i,
      le_abs_self (EuclideanSpace.partialDeriv i H ((1 / 2 : ℝ) • (pq.2 - pq.1)))]
  · rw [numHamPartialQ_laxFriedrichs hH]
    linarith [hα _ hmid i,
      neg_abs_le (EuclideanSpace.partialDeriv i H ((1 / 2 : ℝ) • (pq.2 - pq.1)))]
  · have hsum : ∑ i : Fin d, (numHamPartialP i (laxFriedrichsNumericalHamiltonian H α) pq +
        numHamPartialQ i (laxFriedrichsNumericalHamiltonian H α) pq) = 2 * (d : ℝ) * α := by
      calc ∑ i : Fin d, (numHamPartialP i (laxFriedrichsNumericalHamiltonian H α) pq +
            numHamPartialQ i (laxFriedrichsNumericalHamiltonian H α) pq)
          = ∑ _i : Fin d, (2 * α) := Finset.sum_congr rfl fun i _ ↦ by
            rw [numHamPartialP_laxFriedrichs hH, numHamPartialQ_laxFriedrichs hH]; ring
        _ = 2 * (d : ℝ) * α := by simp; ring
    rwa [hsum]

/-- One-dimensional piecewise separable numerical Hamiltonian
`F(p, q) = F₁(p) + F₂(q)` with `F₁(p) = 0` for `p ≤ 0`, `H(-p)` for `p > 0`, and
`F₂(q) = 0` for `q ≤ 0`, `H(q)` for `q > 0`. -/
def separable1DNumericalHamiltonian (H : EuclideanSpace ℝ (Fin 1) → ℝ)
    (pq : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (if pq.1 0 ≤ 0 then 0 else H (-pq.1)) + (if pq.2 0 ≤ 0 then 0 else H pq.2)

lemma separable1DNumericalHamiltonian_def (H : EuclideanSpace ℝ (Fin 1) → ℝ)
    (pq : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    separable1DNumericalHamiltonian H pq =
      (if pq.1 0 ≤ 0 then 0 else H (-pq.1)) + (if pq.2 0 ≤ 0 then 0 else H pq.2) := by
  rw [separable1DNumericalHamiltonian]

@[simp, grind =]
lemma separable1DNumericalHamiltonian_apply (H : EuclideanSpace ℝ (Fin 1) → ℝ)
    (pq : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    separable1DNumericalHamiltonian H pq =
      (if pq.1 0 ≤ 0 then 0 else H (-pq.1)) + (if pq.2 0 ≤ 0 then 0 else H pq.2) := by
  rw [separable1DNumericalHamiltonian_def]

private lemma fin1_eq_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = EuclideanSpace.single 0 (v 0) := by ext i; fin_cases i; simp

private lemma single_zero_zero_fin1 :
    (EuclideanSpace.single (0 : Fin 1) (0 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := by
  ext i; fin_cases i; simp

private lemma single_eq_smul_fin1 (s : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) s : EuclideanSpace ℝ (Fin 1)) =
      s • EuclideanSpace.single 0 1 := by ext i; fin_cases i; simp

private lemma halfLine1D_properties {H : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH_cd : ContDiff ℝ 1 H) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH0 : H 0 = 0) (hH_min : IsMinOn H Set.univ 0) :
    let F₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun q ↦ if q 0 ≤ 0 then 0 else H q
    ContDiff ℝ 1 F₂ ∧ ConvexOn ℝ Set.univ F₂ ∧
      ∀ q : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ F₂ q (EuclideanSpace.single 0 1) =
          (if q 0 ≤ 0 then 0 else EuclideanSpace.partialDeriv 0 H q) ∧
          0 ≤ fderiv ℝ F₂ q (EuclideanSpace.single 0 1) := by
  intro F₂
  let h : ℝ → ℝ := fun s ↦ H (EuclideanSpace.single 0 s)
  have hh0 : h 0 = 0 := by simp [h, single_zero_zero_fin1, hH0]
  have hh_nn (s : ℝ) : 0 ≤ h s := by
    have hm : H 0 ≤ H (EuclideanSpace.single 0 s) := hH_min (Set.mem_univ _)
    linarith [hH0]
  have hh_conv : ConvexOn ℝ Set.univ h := by
    let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    exact (hH_conv.comp_linearMap L).congr fun s _ ↦ by
      simp only [Function.comp_apply, L, LinearMap.toSpanSingleton_apply, ← single_eq_smul_fin1, h]
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    have hb_pos : 0 < b := ha.trans_lt hlt
    have hc : h a ≤ (a / b) * h b := by
      simpa only [smul_eq_mul, hh0, mul_zero, zero_add, div_mul_cancel₀ a hb_pos.ne'] using
        hh_conv.2 (x := 0) (y := b) trivial trivial
          (sub_nonneg.mpr ((div_le_one hb_pos).mpr hab)) (div_nonneg ha hb_pos.le) (by ring)
    exact hc.trans (mul_le_of_le_one_left (hh_nn b) ((div_le_one hb_pos).mpr hab))
  have hF₂_eq (q : EuclideanSpace ℝ (Fin 1)) : F₂ q = h (max (q 0) 0) := by
    dsimp [F₂]; split_ifs with hq
    · rw [max_eq_right hq, hh0]
    · push Not at hq; rw [max_eq_left hq.le]; dsimp [h]; rw [← fin1_eq_single q]
  have hF₂_conv : ConvexOn ℝ Set.univ F₂ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [hF₂_eq, hF₂_eq, hF₂_eq]
    have hmax_le : max ((a • x + b • y) 0) 0 ≤ a * max (x 0) 0 + b * max (y 0) 0 :=
      max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    exact (hh_mono (le_max_right _ _) (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _))) hmax_le).trans (hh_conv.2 trivial trivial ha hb hab)
  let h' : ℝ → ℝ := fun s ↦ EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 s)
  have hh_deriv (s : ℝ) : HasDerivAt h (h' s) s := by
    have hg : HasDerivAt (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t)
        (EuclideanSpace.single 0 1) s := by
      rw [funext single_eq_smul_fin1]
      simpa [one_smul] using (hasDerivAt_id' s).smul_const (EuclideanSpace.single (0 : Fin 1) 1)
    simpa only [Function.comp_def, h', EuclideanSpace.partialDeriv_apply] using
      (hH_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hg
  have hh'_cont : Continuous h' := by
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.partialDeriv 0 H q) :=
      by simpa only [funext (EuclideanSpace.partialDeriv_apply 0 H)] using
        (hH_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hc1.comp (by rw [funext single_eq_smul_fin1]; exact continuous_id.smul continuous_const)
  have hh'0 : h' 0 = 0 := by
    have hmin_h : IsMinOn h Set.univ 0 := fun s _ ↦ by change h 0 ≤ h s; rw [hh0]; exact hh_nn s
    exact (hmin_h.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hh_deriv 0)
  let ψ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else h s
  let ψ' : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else h' s
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_ |> fun hd ↦ by
        simpa [ψ', hlt.le] using hd
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt] with t (ht : t < 0)
      simp [ψ, ht.le]
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hlim := hasDerivAt_iff_tendsto_slope_zero.mp (hh_deriv 0)
      simp only [zero_add, hh0, hh'0, sub_zero, ψ, ψ', le_refl, ↓reduceIte] at hlim ⊢
      have hlim' : Tendsto (fun t ↦ ‖t⁻¹ • h t‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [norm_zero] using hlim.norm
      refine squeeze_zero_norm (fun t ↦ ?_) hlim'
      split_ifs
      · rw [smul_zero, norm_zero]; exact norm_nonneg _
      · exact le_rfl
    · refine (hh_deriv s).congr_of_eventuallyEq ?_ |> fun hd ↦ by
        simpa [ψ', not_le.mpr hgt] using hd
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt] with t (ht : 0 < t)
      simp [ψ, not_le.mpr ht]
  have hψ'_cont : Continuous ψ' :=
    continuous_if_le continuous_id continuous_const continuous_const.continuousOn
      hh'_cont.continuousOn fun s hs ↦ by subst hs; exact hh'0.symm
  have hψ_cd1 : ContDiff ℝ 1 ψ :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hψ_deriv s).differentiableAt,
      by simpa [show deriv ψ = ψ' from funext fun s ↦ (hψ_deriv s).deriv] using hψ'_cont⟩
  let P₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hP₀_apply (q : EuclideanSpace ℝ (Fin 1)) : P₀ q = q 0 := rfl
  have hF₂_comp : F₂ = ψ ∘ P₀ := by
    ext q; simp only [F₂, ψ, Function.comp_apply, hP₀_apply]
    split_ifs with hq
    · rfl
    · dsimp [h]; rw [← fin1_eq_single q]
  refine ⟨by rw [hF₂_comp]; exact hψ_cd1.comp P₀.contDiff, hF₂_conv, fun q ↦ ?_⟩
  have hfd_q : HasFDerivAt F₂ ((ψ' (q 0)) • P₀) q := by
    rw [hF₂_comp]
    exact ((hψ_deriv (P₀ q)).hasFDerivAt.comp q P₀.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [hP₀_apply, smul_eq_mul, mul_comm])
  have hval : fderiv ℝ F₂ q (EuclideanSpace.single 0 1) =
      if q 0 ≤ 0 then 0 else EuclideanSpace.partialDeriv 0 H q := by
    rw [hfd_q.fderiv]
    change (ψ' (q 0)) * P₀ (EuclideanSpace.single 0 1) = _
    rw [hP₀_apply, single_apply_eq 0 0 1]; simp only [↓reduceIte, mul_one]
    dsimp [ψ', h']; split_ifs with hq
    · rfl
    · rw [← fin1_eq_single q]
  refine ⟨hval, ?_⟩
  rw [hval]; split_ifs with hq
  · exact le_rfl
  · push Not at hq
    have heq_h' : EuclideanSpace.partialDeriv 0 H q = h' (q 0) := by
      dsimp [h']; rw [← fin1_eq_single q]
    rw [heq_h']
    refine ge_of_tendsto (hh_deriv (q 0)).tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hm : h (q 0) ≤ h (q 0 + t) :=
      hh_mono (Set.mem_Ici.mpr hq.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    simpa only [smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hm)

/-- Properties of the 1D piecewise separable numerical Hamiltonian (L319–326): for any convex `C¹`
`H : EuclideanSpace ℝ (Fin 1) → ℝ` with `H 0 = 0` and global minimum at `0`,
`separable1DNumericalHamiltonian H` is `C¹`, convex, consistent (`F(-p, p) = H(p)`), and satisfies
`IsMonotoneFDScheme R h dt` whenever its partial-derivative bound on `[-R, R]` satisfies the CFL
inequality. -/
theorem separable1DNumericalHamiltonian_properties {H : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH_cd : ContDiff ℝ 1 H) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH0 : H 0 = 0) (hH_min : IsMinOn H Set.univ 0) :
    ContDiff ℝ 1 (separable1DNumericalHamiltonian H) ∧
      ConvexOn ℝ Set.univ (separable1DNumericalHamiltonian H) ∧
      (∀ p : EuclideanSpace ℝ (Fin 1), separable1DNumericalHamiltonian H (-p, p) = H p) ∧
      (∀ {R h dt : ℝ}, 0 < R → 0 < h → 0 < dt →
        dt * (EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 R) -
          EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 (-R))) ≤ h →
        IsMonotoneFDScheme R h dt (separable1DNumericalHamiltonian H)) := by
  let Hneg : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ H (-p)
  have hHneg_cd : ContDiff ℝ 1 Hneg := hH_cd.comp contDiff_neg
  have hHneg_conv : ConvexOn ℝ Set.univ Hneg :=
    (hH_conv.comp_linearMap (-LinearMap.id)).congr fun _ _ ↦ rfl
  have hHneg0 : Hneg 0 = 0 := by simp [Hneg, hH0]
  have hHneg_min : IsMinOn Hneg Set.univ 0 := fun p _ ↦ by
    change H (-0) ≤ H (-p); rw [neg_zero]; exact hH_min (Set.mem_univ (-p))
  obtain ⟨hF₁_cd, hF₁_conv, hF₁_der⟩ := halfLine1D_properties hHneg_cd hHneg_conv hHneg0 hHneg_min
  obtain ⟨hF₂_cd, hF₂_conv, hF₂_der⟩ := halfLine1D_properties hH_cd hH_conv hH0 hH_min
  let F₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ if p 0 ≤ 0 then 0 else H (-p)
  let F₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun q ↦ if q 0 ≤ 0 then 0 else H q
  have hsep : separable1DNumericalHamiltonian H = fun pq ↦ F₁ pq.1 + F₂ pq.2 := rfl
  have hcd : ContDiff ℝ 1 (separable1DNumericalHamiltonian H) :=
    (hF₁_cd.comp contDiff_fst).add (hF₂_cd.comp contDiff_snd)
  have hconv : ConvexOn ℝ Set.univ (separable1DNumericalHamiltonian H) :=
    ((hF₁_conv.comp_linearMap (LinearMap.fst ℝ _ _)).add
      (hF₂_conv.comp_linearMap (LinearMap.snd ℝ _ _))).congr fun _ _ ↦ rfl
  have hcons (p : EuclideanSpace ℝ (Fin 1)) :
      separable1DNumericalHamiltonian H (-p, p) = H p := by
    rw [separable1DNumericalHamiltonian_apply, PiLp.neg_apply, neg_neg]
    rcases lt_trichotomy (p 0) 0 with hlt | heq0 | hgt
    · have h1 : ¬ -p 0 ≤ 0 := by linarith
      simp only [h1, ↓reduceIte, hlt.le, add_zero]
    · have hp0 : p = 0 := by rw [fin1_eq_single p, heq0, single_zero_zero_fin1]
      subst hp0; simp [hH0]
    · have h1 : -p 0 ≤ 0 := by linarith
      have h2 : ¬ p 0 ≤ 0 := by linarith
      simp only [h1, ↓reduceIte, h2, zero_add]
  refine ⟨hcd, hconv, hcons, fun {R h dt} hR hh hdt hcfl ↦ ?_⟩
  rw [rem_monotonicity_cfl hcd hR hh hdt]
  intro pq hpq
  rw [mem_numHamBox_iff] at hpq
  let Lfst : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.fst ℝ _ _
  let Lsnd : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.snd ℝ _ _
  have hfd_sep : HasFDerivAt (separable1DNumericalHamiltonian H)
      ((fderiv ℝ F₁ pq.1).comp Lfst + (fderiv ℝ F₂ pq.2).comp Lsnd) pq :=
    ((hF₁_cd.differentiable one_ne_zero (Lfst pq)).hasFDerivAt.comp pq Lfst.hasFDerivAt).add
      ((hF₂_cd.differentiable one_ne_zero (Lsnd pq)).hasFDerivAt.comp pq Lsnd.hasFDerivAt)
  have hp_der : numHamPartialP 0 (separable1DNumericalHamiltonian H) pq =
      fderiv ℝ F₁ pq.1 (EuclideanSpace.single 0 1) := by
    rw [numHamPartialP_def, hfd_sep.fderiv]; simp [Lfst, Lsnd]
  have hq_der : numHamPartialQ 0 (separable1DNumericalHamiltonian H) pq =
      fderiv ℝ F₂ pq.2 (EuclideanSpace.single 0 1) := by
    rw [numHamPartialQ_def, hfd_sep.fderiv]; simp [Lfst, Lsnd]
  let hs : ℝ → ℝ := fun s ↦ H (EuclideanSpace.single 0 s)
  have hhs_der (s : ℝ) : HasDerivAt hs
      (EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 s)) s := by
    have hg : HasDerivAt (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t)
        (EuclideanSpace.single 0 1) s := by
      rw [funext single_eq_smul_fin1]
      simpa [one_smul] using (hasDerivAt_id' s).smul_const (EuclideanSpace.single (0 : Fin 1) 1)
    simpa only [Function.comp_def, EuclideanSpace.partialDeriv_apply] using
      (hH_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hg
  have h1d_mono : Monotone (fun s : ℝ ↦
      EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 s)) := by
    have hhs_conv : ConvexOn ℝ Set.univ hs := by
      let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
        LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      exact (hH_conv.comp_linearMap L).congr fun s _ ↦ by
        simp only [Function.comp_apply, L, LinearMap.toSpanSingleton_apply, ← single_eq_smul_fin1,
          hs]
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    have hleft : EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 a) ≤
        (hs b - hs a) / (b - a) := by
      refine le_of_tendsto (hhs_der a).tendsto_slope_zero_right ?_
      have hmem : {t : ℝ | t < b - a} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_lt continuous_id continuous_const).mem_nhds (sub_pos.mpr hlt)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht_lt (ht : 0 < t)
      have hsec := hhs_conv.secant_mono (a := a) (x := a + t) (y := b) trivial trivial trivial
        (by linarith) hlt.ne' (by linarith)
      simpa [smul_eq_mul, div_eq_inv_mul] using hsec
    have hright : (hs b - hs a) / (b - a) ≤
        EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 b) := by
      refine ge_of_tendsto (hhs_der b).tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsec := hhs_conv.secant_mono (a := b) (x := a) (y := b + t) trivial trivial trivial
        hlt.ne (by linarith) (by linarith)
      have hrew : (hs a - hs b) / (a - b) = (hs b - hs a) / (b - a) := by
        field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring
      rw [hrew] at hsec
      simpa [smul_eq_mul, div_eq_inv_mul] using hsec
    exact hleft.trans hright
  have hd0 : EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 0) = 0 := by
    have hmin0 : IsMinOn hs Set.univ 0 := fun s _ ↦ by
      change H (EuclideanSpace.single 0 0) ≤ H (EuclideanSpace.single 0 s)
      rw [single_zero_zero_fin1]; exact hH_min (Set.mem_univ _)
    exact (hmin0.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hhs_der 0)
  refine ⟨fun i ↦ by rw [Fin.eq_zero i, hp_der]; exact (hF₁_der pq.1).2,
    fun i ↦ by rw [Fin.eq_zero i, hq_der]; exact (hF₂_der pq.2).2, ?_⟩
  rw [Fin.sum_univ_one, hp_der, hq_der]
  have hp_le : fderiv ℝ F₁ pq.1 (EuclideanSpace.single 0 1) ≤
      -EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 (-R)) := by
    rw [(hF₁_der pq.1).1]; split_ifs with hp0
    · linarith [h1d_mono (neg_nonpos.mpr hR.le)]
    · rw [EuclideanSpace.partialDeriv_comp_neg, fin1_eq_single (-pq.1), PiLp.neg_apply]
      linarith [h1d_mono (show -R ≤ -pq.1 0 by linarith [(abs_le.mp (hpq.1 0)).2])]
  have hq_le : fderiv ℝ F₂ pq.2 (EuclideanSpace.single 0 1) ≤
      EuclideanSpace.partialDeriv 0 H (EuclideanSpace.single 0 R) := by
    rw [(hF₂_der pq.2).1]; split_ifs with hq0
    · linarith [h1d_mono hR.le]
    · rw [fin1_eq_single pq.2]; exact h1d_mono (abs_le.mp (hpq.2 0)).2
  exact (mul_le_mul_of_nonneg_left (by linarith) hdt.le).trans hcfl

end NumericalHamiltonian

end Papers.arxiv_2512_24051
