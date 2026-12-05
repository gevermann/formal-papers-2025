module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efrain Cruz-Mullisaca, Victor H.
   Patty-Yujra, "Lie algebra rank condition for bilinear control systems on $\mathbb{R}^2$",
   arXiv:2506.02428, https://arxiv.org/abs/2506.02428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_02428/README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2506_02428.BilinearFlow
public import Papers.arxiv_2506_02428.LieAlgebraRank
public import Papers.arxiv_2506_02428.LyapunovSpectrum
public import Papers.arxiv_2506_02428.ProjectiveControllability

import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Controllability Criteria on $\mathbb{R}^2 \setminus \{0\}$ and Concrete Witnesses

This module formalizes under standard Lean axioms the spectral interior characterizations under
projective controllability, the explicit Lie-algebraic controllability criteria for planar
bilinear control systems
$$\dot{x}(t) = (A + u(t) B) x(t), \qquad x(t) \in \mathbb{R}^2 \setminus \{0\},$$
and the non-vacuity and sharpness benchmarks from Section 4 of Cruz-Mullisaca and Patty-Yujra
(`arXiv:2506.02428v1`):

1. **Admissible-control equivalences for $\Delta(u) < 0$**: equivalence between existence of an
   admissible piecewise-constant control attaining $\Delta(u(t)) < 0$ at some time $t$, existence
   of a constant admissible control with $\Delta(c) < 0$, and existence of a scalar $u \in
   \mathbb{R}$ with $\Delta(u) < 0$.
2. **Projective-controllable spectral interior criteria**: $0 \in \mathrm{int}(\Sigma_{Re})$ (and
   hence $0 \in \mathrm{int}(\Sigma_{Ly})$) whenever $\mathbb{P}\Sigma$ is controllable on
   $\mathbb{P}^1$ and $\mathrm{tr}(B) \neq 0$, together with the exact trace-zero equivalence
   $0 \in \mathrm{int}(\Sigma_{Re}) \iff 0 < \mathrm{tr}(A B)^2 - 4 \det(A B)$.
3. **Concrete spectral calculation and adjugate-trace observation**: exact evaluation of
   $\Sigma_{Re} = [(3 - \sqrt{2}) / 2, (3 + \sqrt{2}) / 2]$ and $0 \notin
   \mathrm{int}(\Sigma_{Re})$ (together with non-controllability on $\mathbb{R}^2 \setminus \{0\}$)
   for `(example31A, example31B)`, plus the trace-zero adjugate identity
   $\mathrm{tr}(A B)^2 - 4 \det(A B) = \mathrm{tr}(\mathrm{adj}(A) B)^2 -
   4 \det(\mathrm{adj}(A) B)$.
4. **Main algebraic controllability criteria on $\mathbb{R}^2 \setminus \{0\}$**: the planar
   Colonius–Kliemann criterion under `SatisfiesLARC` and `IsProjectiveControllable`, the nonzero
   control-trace criterion via $\tilde{A}, \tilde{B} \in \mathcal{L}_{\Sigma}$, and the trace-zero
   commutator-determinant criterion via $\det(A) \det[A, B] > 0 \lor \det(B) \det[A, B] > 0$.
5. **Intended-domain non-vacuity witnesses and non-controllability benchmarks**: concrete
   non-commuting planar bilinear systems simultaneously satisfying all hypotheses of each main
   theorem, together with non-controllability of `(example23A, example23B)` on
   $\mathbb{R}^2 \setminus \{0\}$.

## Main declarations

- `exists_admissibleControl_angularDiscriminant_lt_zero_iff`,
  `exists_const_admissibleControl_angularDiscriminant_lt_zero_iff`
- `zero_mem_interior_realEigenvalueSpectrum_of_isProjectiveControllable`,
  `zero_mem_interior_lyapunovSpectrum_of_isProjectiveControllable`,
  `zero_mem_interior_realEigenvalueSpectrum_iff_of_isProjectiveControllable`
- `example41_realEigenvalueSpectrum`,
  `example41_zero_notMem_interior_realEigenvalueSpectrum`,
  `example41_not_isControllableOnNonzero`
- `trace_adjugate_mul_eq_neg_of_trace_eq_zero`,
  `disc_mul_eq_disc_adjugate_mul_of_trace_eq_zero`,
  `zero_notMem_interior_realEigenvalueSpectrum_of_adjugate_disc_lt_zero`
- `isControllableOnNonzero_of_larc_projective_zero_mem_interior_lyapunovSpectrum`,
  `isControllableOnNonzero_of_larc_projective_zero_mem_interior`,
  `isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero`,
  `isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_hasComplexEigenvalue`,
  `isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero`,
  `isControllableOnNonzero_of_det_lie_pos_of_hasComplexEigenvalue_of_trace_eq_zero`
- `witnessThm41A`, `witnessThm41B`, `witnessThm41_zero_mem_interior_lyapunovSpectrum`,
  `witnessThm42FirstA`, `witnessThm42FirstB`,
  `witnessThm42First_zero_mem_interior_lyapunovSpectrum`, `witnessThm42SecondA`,
  `witnessThm42SecondB`, `example23_not_isControllableOnNonzero`

## Source correspondence

- Section 4, Colonius–Kliemann setup (`\cite[Corollary 12.2.6]{CK}`, line 740):
  `isControllableOnNonzero_of_larc_projective_zero_mem_interior_lyapunovSpectrum`,
  `isControllableOnNonzero_of_larc_projective_zero_mem_interior`.
- Section 4, Lemma 4.1 (`\label{prop1}`, lines 751–752):
  `zero_mem_interior_realEigenvalueSpectrum_of_isProjectiveControllable`,
  `zero_mem_interior_lyapunovSpectrum_of_isProjectiveControllable`.
- Section 4, Lemma 4.2 (`\label{prop2}`, lines 754–755):
  `zero_mem_interior_realEigenvalueSpectrum_iff_of_isProjectiveControllable`,
  `zero_mem_interior_lyapunovSpectrum_of_isProjectiveControllable_of_trace_eq_zero`.
- Section 4, Example 4.1 (lines 756–773): `example41_trace_B`,
  `example41_angularDiscriminant_nonneg_iff`, `example41_max_angularDiscriminant`,
  `example41_realEigenvalueSpectrum`, `example41_zero_notMem_interior_realEigenvalueSpectrum`,
  `example41_not_isControllableOnNonzero`.
- Section 4, Observation 4.1 (lines 775–779): `trace_adjugate_mul_eq_neg_of_trace_eq_zero`,
  `disc_mul_eq_disc_adjugate_mul_of_trace_eq_zero`,
  `zero_notMem_interior_realEigenvalueSpectrum_of_adjugate_disc_lt_zero`.
- Section 4, Theorem 4.1 (`\label{critcontrol}`, lines 782–788):
  `exists_admissibleControl_angularDiscriminant_lt_zero_iff`,
  `exists_const_admissibleControl_angularDiscriminant_lt_zero_iff`,
  `isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero`,
  `isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_hasComplexEigenvalue`,
  `isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_admissibleControl`.
- Section 4, Theorem 4.2 (`\label{critcontrol1}`, lines 792–798):
  `isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero`,
  `isControllableOnNonzero_of_det_lie_pos_of_hasComplexEigenvalue_of_trace_eq_zero`,
  `isControllableOnNonzero_of_det_lie_pos_of_admissibleControl_of_trace_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_02428

open scoped Matrix

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. Admissible-control equivalences for $\Delta(u) < 0$ -/

/-- Equivalence between existence of an admissible piecewise-constant control $u \in \mathcal{U}$
attaining $\Delta(u(t)) < 0$ at some time $t \in \mathbb{R}$ and existence of a scalar control
value $u \in \mathbb{R}$ satisfying $\Delta(u) < 0$. -/
theorem exists_admissibleControl_angularDiscriminant_lt_zero_iff
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ u ∈ admissibleControls, ∃ t : ℝ, angularDiscriminant A B (u t) < 0) ↔
      ∃ u : ℝ, angularDiscriminant A B u < 0 :=
  ⟨fun ⟨u, _, t, ht⟩ ↦ ⟨u t, ht⟩,
    fun ⟨c, hc⟩ ↦ ⟨Function.const ℝ c, const_mem_admissibleControls c, 0, hc⟩⟩

/-- Equivalence between existence of a constant admissible control $u \equiv c$ in $\mathcal{U}$
satisfying $\Delta(c) < 0$ and existence of a scalar control value $u \in \mathbb{R}$ satisfying
$\Delta(u) < 0$. -/
theorem exists_const_admissibleControl_angularDiscriminant_lt_zero_iff
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ c : ℝ, Function.const ℝ c ∈ admissibleControls ∧ angularDiscriminant A B c < 0) ↔
      ∃ u : ℝ, angularDiscriminant A B u < 0 :=
  ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, const_mem_admissibleControls c, hc⟩⟩

/-! ### 2. Spectral interior criteria under projective controllability -/

/-- If the induced angular system $\mathbb{P}\Sigma$ is controllable on $\mathbb{P}^1$ and
$\mathrm{tr}(B) \neq 0$, then $0$ lies in the interior of the real-part eigenvalue spectrum
$\Sigma_{Re}$. -/
theorem zero_mem_interior_realEigenvalueSpectrum_of_isProjectiveControllable
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hproj : IsProjectiveControllable A B)
    (htr : B.trace ≠ 0) :
    0 ∈ interior (realEigenvalueSpectrum A B) := by
  obtain ⟨u, hu⟩ := (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).mp hproj
  exact zero_mem_interior_realEigenvalueSpectrum_of_trace_ne_zero ⟨u, by simpa using hu⟩ htr

/-- If the induced angular system $\mathbb{P}\Sigma$ is controllable on $\mathbb{P}^1$ and
$\mathrm{tr}(B) \neq 0$, then $0$ lies in the interior of the Lyapunov spectrum $\Sigma_{Ly}$. -/
theorem zero_mem_interior_lyapunovSpectrum_of_isProjectiveControllable
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hproj : IsProjectiveControllable A B)
    (htr : B.trace ≠ 0) :
    0 ∈ interior (lyapunovSpectrum A B) :=
  interior_mono (realEigenvalueSpectrum_subset_lyapunovSpectrum A B)
    (zero_mem_interior_realEigenvalueSpectrum_of_isProjectiveControllable hproj htr)

/-- If the induced angular system $\mathbb{P}\Sigma$ is controllable on $\mathbb{P}^1$ and
$\mathrm{tr}(B) = 0$, then $0 \in \mathrm{int}(\Sigma_{Re})$ if and only if
$0 < \mathrm{tr}(A B)^2 - 4 \det(A B)$. -/
theorem zero_mem_interior_realEigenvalueSpectrum_iff_of_isProjectiveControllable
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hproj : IsProjectiveControllable A B)
    (htr : B.trace = 0) :
    0 ∈ interior (realEigenvalueSpectrum A B) ↔ 0 < (A * B).trace ^ 2 - 4 * (A * B).det := by
  obtain ⟨u, hu⟩ := (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).mp hproj
  exact zero_mem_interior_realEigenvalueSpectrum_iff_of_trace_eq_zero ⟨u, by simpa using hu⟩ htr

/-- If the induced angular system $\mathbb{P}\Sigma$ is controllable on $\mathbb{P}^1$,
$\mathrm{tr}(B) = 0$, and $0 < \mathrm{tr}(A B)^2 - 4 \det(A B)$, then $0$ lies in the interior of
the Lyapunov spectrum $\Sigma_{Ly}$. -/
theorem zero_mem_interior_lyapunovSpectrum_of_isProjectiveControllable_of_trace_eq_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hproj : IsProjectiveControllable A B)
    (htr : B.trace = 0) (hdisc : 0 < (A * B).trace ^ 2 - 4 * (A * B).det) :
    0 ∈ interior (lyapunovSpectrum A B) :=
  interior_mono (realEigenvalueSpectrum_subset_lyapunovSpectrum A B)
    ((zero_mem_interior_realEigenvalueSpectrum_iff_of_isProjectiveControllable hproj htr).mpr
      hdisc)

/-! ### 3. Concrete spectral evaluation for `(example31A, example31B)` -/

private lemma example31A_eq : example31A = Matrix.of ![![2, -1], ![0, 1]] := rfl

private lemma example31B_eq : example31B = Matrix.of ![![0, 1], ![-1, 0]] := rfl

/-- The skew-symmetric control matrix `example31B` has vanishing trace. -/
theorem example41_trace_B : example31B.trace = 0 := by
  rw [example31B_eq]; simp [Matrix.trace, Fin.sum_univ_two]

/-- Nonnegativity locus $\Delta(u) \geq 0 \iff u \in [(1 - \sqrt{2}) / 2, (1 + \sqrt{2}) / 2]$ for
`(example31A, example31B)`. -/
theorem example41_angularDiscriminant_nonneg_iff (u : ℝ) :
    0 ≤ angularDiscriminant example31A example31B u ↔
      u ∈ Set.Icc ((1 - Real.sqrt 2) / 2) ((1 + Real.sqrt 2) / 2) := by
  rw [← not_lt, example31_angularDiscriminant_lt_zero_iff, not_or, not_lt, not_lt, Set.mem_Icc]

/-- Global maximum of `angularDiscriminant example31A example31B`: $\Delta(u) \leq 2$ for all
$u \in \mathbb{R}$, attained at $u = 1 / 2$, matching the critical formula
$4 \det[A, B] / (-4) = 2$. -/
theorem example41_max_angularDiscriminant :
    (∀ u : ℝ, angularDiscriminant example31A example31B u ≤ 2) ∧
      angularDiscriminant example31A example31B (1 / 2) = 2 ∧
      4 * ⁅example31A, example31B⁆.det / (-4 : ℝ) = 2 := by
  refine ⟨fun u ↦ ?_, ?_, ?_⟩
  · rw [example31_angularDiscriminant]
    nlinarith [sq_nonneg (2 * u - 1)]
  · rw [example31_angularDiscriminant]; norm_num
  · rw [example31A_eq, example31B_eq]
    norm_num [LieRing.of_associative_ring_bracket, Matrix.det_fin_two, Matrix.vecMul, dotProduct]

/-- Exact real-part eigenvalue spectrum
$\Sigma_{Re} = [(3 - \sqrt{2}) / 2, (3 + \sqrt{2}) / 2]$ of `(example31A, example31B)`. -/
theorem example41_realEigenvalueSpectrum :
    realEigenvalueSpectrum example31A example31B =
      Set.Icc ((3 - Real.sqrt 2) / 2) ((3 + Real.sqrt 2) / 2) := by
  have htr : ∀ u : ℝ, (example31A + u • example31B).trace = 3 := fun u ↦ by
    rw [example31A_eq, example31B_eq]
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have hmax_le : ∀ u : ℝ,
      max (charDiscriminant (example31A + u • example31B)) 0 ≤ 2 := fun u ↦ by
    rw [charDiscriminant_add_smul_eq_angularDiscriminant]
    exact max_le (example41_max_angularDiscriminant.1 u) (by norm_num)
  refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
  · rw [realEigenvalueSpectrum_eq_range_union]
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · have hs_nonneg : 0 ≤ Real.sqrt (max (charDiscriminant (example31A + u • example31B)) 0) :=
        Real.sqrt_nonneg _
      have hs_le : Real.sqrt (max (charDiscriminant (example31A + u • example31B)) 0) ≤
          Real.sqrt 2 := Real.sqrt_le_sqrt (hmax_le u)
      rw [realEigenBranchPos_def, htr u, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · have hs_nonneg : 0 ≤ Real.sqrt (max (charDiscriminant (example31A + u • example31B)) 0) :=
        Real.sqrt_nonneg _
      have hs_le : Real.sqrt (max (charDiscriminant (example31A + u • example31B)) 0) ≤
          Real.sqrt 2 := Real.sqrt_le_sqrt (hmax_le u)
      rw [realEigenBranchNeg_def, htr u, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
  · rw [realEigenvalueSpectrum_eq_range_union]
    have hd_half : max (charDiscriminant (example31A + (1 / 2 : ℝ) • example31B)) 0 = 2 := by
      rw [charDiscriminant_add_smul_eq_angularDiscriminant,
        example41_max_angularDiscriminant.2.1]
      norm_num
    have hd_two : max (charDiscriminant (example31A + (2 : ℝ) • example31B)) 0 = 0 := by
      rw [charDiscriminant_add_smul_eq_angularDiscriminant, example31_angularDiscriminant]
      norm_num
    rcases le_total (3 / 2 : ℝ) y with hy_hi | hy_lo
    · left
      have hpos_half : realEigenBranchPos example31A example31B (1 / 2) =
          (3 + Real.sqrt 2) / 2 := by rw [realEigenBranchPos_def, htr, hd_half]
      have hpos_two : realEigenBranchPos example31A example31B 2 = 3 / 2 := by
        rw [realEigenBranchPos_def, htr, hd_two, Real.sqrt_zero, add_zero]
      exact (intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 2)
        (continuous_realEigenBranchPos example31A example31B).continuousOn
        ⟨by rw [hpos_two]; exact hy_hi, by rw [hpos_half]; exact hy.2⟩).elim
        fun u ⟨_, hu⟩ ↦ ⟨u, hu⟩
    · right
      have hneg_half : realEigenBranchNeg example31A example31B (1 / 2) =
          (3 - Real.sqrt 2) / 2 := by rw [realEigenBranchNeg_def, htr, hd_half]
      have hneg_two : realEigenBranchNeg example31A example31B 2 = 3 / 2 := by
        rw [realEigenBranchNeg_def, htr, hd_two, Real.sqrt_zero, sub_zero]
      exact (intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2)
        (continuous_realEigenBranchNeg example31A example31B).continuousOn
        ⟨by rw [hneg_half]; exact hy.1, by rw [hneg_two]; exact hy_lo⟩).elim
        fun u ⟨_, hu⟩ ↦ ⟨u, hu⟩

/-- The origin does not belong to the interior of $\Sigma_{Re}$ for `(example31A, example31B)`. -/
theorem example41_zero_notMem_interior_realEigenvalueSpectrum :
    (0 : ℝ) ∉ interior (realEigenvalueSpectrum example31A example31B) := by
  rw [example41_realEigenvalueSpectrum, interior_Icc, Set.mem_Ioo]
  have hlt3 : Real.sqrt 2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro h; linarith [h.1]

private lemma norm_sq_le_exp_example31 {s : ℝ} (hs : 0 ≤ s) (c : ℝ) (v : Fin 2 → ℝ) :
    v 0 ^ 2 + v 1 ^ 2 ≤
      (NormedSpace.exp (s • (example31A + c • example31B)) *ᵥ v) 0 ^ 2 +
        (NormedSpace.exp (s • (example31A + c • example31B)) *ᵥ v) 1 ^ 2 := by
  let φ : ℝ → Fin 2 → ℝ := bilinearTrajectory example31A example31B (Function.const ℝ c) v
  let f : ℝ → ℝ := fun t ↦ φ t 0 ^ 2 + φ t 1 ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt f
      (4 * φ t 0 ^ 2 - 2 * φ t 0 * φ t 1 + 2 * φ t 1 ^ 2) t := fun t ↦ by
    have hφ : HasDerivAt φ ((example31A + c • example31B) *ᵥ φ t) t :=
      (isBilinearTrajectory_bilinearTrajectory example31A example31B
        (const_mem_admissibleControls c) v).2.2 (t - 1) (t + 1) c (fun _ _ ↦ rfl) t
        ⟨by linarith, by linarith⟩
    have hφi := hasDerivAt_pi.mp hφ
    refine (((hφi 0).pow 2).add ((hφi 1).pow 2)).congr_deriv ?_
    rw [example31A_eq, example31B_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ by
      rw [(hderiv t).deriv]
      nlinarith [sq_nonneg (φ t 0 - φ t 1), sq_nonneg (φ t 0), sq_nonneg (φ t 1)])
  have hle := hmono hs
  simpa [f, φ, bilinearTrajectory_const] using hle

/-- Sharpness benchmark: although `(example31A, example31B)` satisfies both `SatisfiesLARC` and
`IsProjectiveControllable`, it is not controllable on $\mathbb{R}^2 \setminus \{0\}$ because
Euclidean norms are nondecreasing along all forward trajectories ($0 \notin
\mathrm{int}(\Sigma_{Re})$). -/
theorem example41_not_isControllableOnNonzero :
    ¬ IsControllableOnNonzero example31A example31B := fun hctrl ↦ by
  have hmon_norm : ∀ M ∈ forwardPropagatorSubmonoid example31A example31B, ∀ v : Fin 2 → ℝ,
      v 0 ^ 2 + v 1 ^ 2 ≤ (M *ᵥ v) 0 ^ 2 + (M *ᵥ v) 1 ^ 2 := fun M hM ↦
    Submonoid.closure_induction
      (fun _ ⟨s, hs, c, hX⟩ v ↦ hX ▸ norm_sq_le_exp_example31 hs c v)
      (fun v ↦ by simp)
      (fun X Y _ _ hX hY v ↦ by
        rw [← Matrix.mulVec_mulVec]; exact (hY v).trans (hX (Y *ᵥ v))) hM
  have hx₀ : (![2, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by norm_num at h
  have hy : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  obtain ⟨M, hM, hMy⟩ :=
    (isControllableOnNonzero_iff_forwardPropagatorSubmonoid example31A example31B).mp
      hctrl ![2, 0] ![1, 0] hx₀ hy
  have hle := hmon_norm M hM ![2, 0]
  rw [hMy] at hle
  norm_num at hle

/-! ### 4. Adjugate-trace identity and interior exclusion when $\mathrm{tr}(B) = 0$ -/

/-- When $\mathrm{tr}(B) = 0$, the trace of $\mathrm{adj}(A) B$ satisfies
$\mathrm{tr}(\mathrm{adj}(A) B) = -\mathrm{tr}(A B)$. -/
theorem trace_adjugate_mul_eq_neg_of_trace_eq_zero {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : B.trace = 0) :
    (A.adjugate * B).trace = -(A * B).trace := by
  rw [trace_adjugate_mul_eq, htr, mul_zero, zero_sub]

/-- When $\mathrm{tr}(B) = 0$, the characteristic discriminants of $A B$ and $\mathrm{adj}(A) B$
coincide:
$\mathrm{tr}(A B)^2 - 4 \det(A B) = \mathrm{tr}(\mathrm{adj}(A) B)^2 - 4 \det(\mathrm{adj}(A) B)$.
-/
theorem disc_mul_eq_disc_adjugate_mul_of_trace_eq_zero {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : B.trace = 0) :
    (A * B).trace ^ 2 - 4 * (A * B).det =
      (A.adjugate * B).trace ^ 2 - 4 * (A.adjugate * B).det := by
  rw [trace_adjugate_mul_eq_neg_of_trace_eq_zero htr, neg_sq, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_adjugate, Fintype.card_fin]
  simp

/-- When $\mathbb{P}\Sigma$ is controllable on $\mathbb{P}^1$, $\mathrm{tr}(B) = 0$, and
$\mathrm{tr}(\mathrm{adj}(A) B)^2 - 4 \det(\mathrm{adj}(A) B) < 0$, the origin does not lie in the
interior of $\Sigma_{Re}$. -/
theorem zero_notMem_interior_realEigenvalueSpectrum_of_adjugate_disc_lt_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hproj : IsProjectiveControllable A B)
    (htr : B.trace = 0)
    (hdisc : (A.adjugate * B).trace ^ 2 - 4 * (A.adjugate * B).det < 0) :
    (0 : ℝ) ∉ interior (realEigenvalueSpectrum A B) := by
  rw [zero_mem_interior_realEigenvalueSpectrum_iff_of_isProjectiveControllable hproj htr,
    disc_mul_eq_disc_adjugate_mul_of_trace_eq_zero htr]
  linarith

/-! ### 5. Planar Colonius–Kliemann criterion and main algebraic controllability theorems -/

/-- Planar Colonius–Kliemann controllability criterion on $\mathbb{R}^2 \setminus \{0\}$
(`Corollary 12.2.6` of Colonius–Kliemann): if the bilinear control system satisfies the Lie
algebra rank condition, its induced angular system is controllable on $\mathbb{P}^1$, and
$0 \in \mathrm{int}(\Sigma_{Ly})$, then it is globally controllable on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem isControllableOnNonzero_of_larc_projective_zero_mem_interior_lyapunovSpectrum
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hLARC : SatisfiesLARC A B)
    (hproj : IsProjectiveControllable A B)
    (h0 : 0 ∈ interior (lyapunovSpectrum A B)) :
    IsControllableOnNonzero A B := by
  obtain ⟨u, hu⟩ := (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).mp hproj
  exact isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior_lyapunovSpectrum
    hLARC ⟨u, by simpa using hu⟩ h0

/-- Planar Colonius–Kliemann controllability criterion on $\mathbb{R}^2 \setminus \{0\}$: if the
bilinear control system satisfies the Lie algebra rank condition, its induced angular system is
controllable on $\mathbb{P}^1$, and $0 \in \mathrm{int}(\Sigma_{Re})$, then it is globally
controllable on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isControllableOnNonzero_of_larc_projective_zero_mem_interior
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hLARC : SatisfiesLARC A B)
    (hproj : IsProjectiveControllable A B)
    (h0 : 0 ∈ interior (realEigenvalueSpectrum A B)) :
    IsControllableOnNonzero A B :=
  isControllableOnNonzero_of_larc_projective_zero_mem_interior_lyapunovSpectrum hLARC hproj
    (interior_mono (realEigenvalueSpectrum_subset_lyapunovSpectrum A B) h0)

/-- Algebraic controllability criterion on $\mathbb{R}^2 \setminus \{0\}$ for $\mathrm{tr}(B) \neq
0$: the planar bilinear system is controllable on $\mathbb{R}^2 \setminus \{0\}$ if there exist
$\tilde{A}, \tilde{B} \in \mathcal{L}_{\Sigma}$ with $\mathrm{tr}(\mathrm{adj}(\tilde{A})
\tilde{B})^2 - 4 \det(\mathrm{adj}(\tilde{A})\tilde{B}) < 0$, there exists $u \in \mathbb{R}$ with
$\Delta(u) < 0$, and $\mathrm{tr}(B) \neq 0$. -/
theorem isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : ∃ A' ∈ systemLieAlgebra A B, ∃ B' ∈ systemLieAlgebra A B,
      (A'.adjugate * B').trace ^ 2 - 4 * (A'.adjugate * B').det < 0)
    (hΔ : ∃ u : ℝ, angularDiscriminant A B u < 0)
    (htr : B.trace ≠ 0) :
    IsControllableOnNonzero A B := by
  have hlarc : SatisfiesLARC A B := (satisfiesLARC_iff_exists_mem_systemLieAlgebra A B).mpr hLARC
  have hproj : IsProjectiveControllable A B :=
    (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).mpr hΔ
  exact isControllableOnNonzero_of_larc_projective_zero_mem_interior hlarc hproj
    (zero_mem_interior_realEigenvalueSpectrum_of_isProjectiveControllable hproj htr)

/-- Spectral formulation of the $\mathrm{tr}(B) \neq 0$ controllability criterion on
$\mathbb{R}^2 \setminus \{0\}$ using `HasComplexEigenvalue (A + u • B)`. -/
theorem isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_hasComplexEigenvalue
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : ∃ A' ∈ systemLieAlgebra A B, ∃ B' ∈ systemLieAlgebra A B,
      (A'.adjugate * B').trace ^ 2 - 4 * (A'.adjugate * B').det < 0)
    (hΔ : ∃ u : ℝ, HasComplexEigenvalue (A + u • B))
    (htr : B.trace ≠ 0) :
    IsControllableOnNonzero A B :=
  isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero hLARC
    ((exists_angularDiscriminant_lt_zero_iff_exists_hasComplexEigenvalue A B).mpr hΔ) htr

/-- Admissible-control formulation of the $\mathrm{tr}(B) \neq 0$ controllability criterion on
$\mathbb{R}^2 \setminus \{0\}$ quantifying over $u \in \mathcal{U}$. -/
theorem isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_admissibleControl
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : ∃ A' ∈ systemLieAlgebra A B, ∃ B' ∈ systemLieAlgebra A B,
      (A'.adjugate * B').trace ^ 2 - 4 * (A'.adjugate * B').det < 0)
    (hΔ : ∃ u ∈ admissibleControls, ∃ t : ℝ, angularDiscriminant A B (u t) < 0)
    (htr : B.trace ≠ 0) :
    IsControllableOnNonzero A B :=
  isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero hLARC
    ((exists_admissibleControl_angularDiscriminant_lt_zero_iff A B).mp hΔ) htr

private lemma det_lie_rotScaleMatrix_zero_nonpos (M : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    ⁅M, rotScaleMatrix 0 ω⁆.det ≤ 0 := by
  have heq : ⁅M, rotScaleMatrix 0 ω⁆.det =
      -ω ^ 2 * ((M 0 1 + M 1 0) ^ 2 + (M 1 1 - M 0 0) ^ 2) := by
    simp only [LieRing.of_associative_ring_bracket, rotScaleMatrix_def, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [heq]
  nlinarith [sq_nonneg ω, sq_nonneg (M 0 1 + M 1 0), sq_nonneg (M 1 1 - M 0 0)]

private lemma det_lie_nonpos_of_trace_eq_zero_of_det_pos {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : B.trace = 0) (hBdet : 0 < B.det) :
    ⁅A, B⁆.det ≤ 0 := by
  have hdisc : B.trace ^ 2 - 4 * B.det < 0 := by rw [htr]; linarith
  obtain ⟨P, hP⟩ := exists_units_conj_rotScaleMatrix hdisc
  let ω : ℝ := Real.sqrt (-(B.trace ^ 2 - 4 * B.det)) / 2
  have hP' : P⁻¹.val * B * P.val = rotScaleMatrix 0 ω := by
    simpa [htr, ω] using hP
  let A' : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹.val * A * P.val
  have hconj_lie : P⁻¹.val * ⁅A, B⁆ * P.val = ⁅A', P⁻¹.val * B * P.val⁆ := by
    simp only [A', LieRing.of_associative_ring_bracket, Matrix.mul_sub, Matrix.sub_mul]
    congr 1 <;> simp [mul_assoc]
  have hdet_conj : (P⁻¹.val * ⁅A, B⁆ * P.val).det = ⁅A, B⁆.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (P⁻¹.val.det), mul_assoc, ← Matrix.det_mul,
      Units.inv_mul, Matrix.det_one, mul_one]
  rw [← hdet_conj, hconj_lie, hP']
  exact det_lie_rotScaleMatrix_zero_nonpos A' ω

private lemma disc_mul_pos_of_det_lie_pos_of_trace_eq_zero {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < A.det * ⁅A, B⁆.det ∨ 0 < B.det * ⁅A, B⁆.det)
    (hΔ : ∃ u : ℝ, angularDiscriminant A B u < 0)
    (htr : B.trace = 0) :
    0 < (A * B).trace ^ 2 - 4 * (A * B).det := by
  rcases lt_trichotomy B.det 0 with hB_neg | hB_zero | hB_pos
  · rcases hΔ with ⟨u₀, hu₀⟩
    rw [angularDiscriminant_eq_quad] at hu₀
    have hα_pos : 0 < quadAlpha B := by rw [quadAlpha_def, htr]; linarith
    have hq_pos : 0 < quadBeta A B ^ 2 - 4 * quadAlpha B * quadGamma A := by
      nlinarith [mul_neg_of_pos_of_neg (show 0 < 4 * quadAlpha B by linarith) hu₀,
        sq_nonneg (2 * quadAlpha B * u₀ + quadBeta A B)]
    have hid : 16 * ((A * B).trace ^ 2 - 4 * (A * B).det) =
        (quadBeta A B ^ 2 - 4 * quadAlpha B * quadGamma A) +
          4 * quadAlpha B * A.trace ^ 2 := by
      rw [quadAlpha_def, quadBeta_def, quadGamma_def, htr, Matrix.det_mul]; ring
    linarith [hid, mul_nonneg (by linarith : 0 ≤ 4 * quadAlpha B) (sq_nonneg A.trace)]
  · have hlie_ne : ⁅A, B⁆.det ≠ 0 := by
      rcases hdet with hA | hB
      · exact fun h0 ↦ by rw [h0, mul_zero] at hA; exact lt_irrefl 0 hA
      · exact fun h0 ↦ by rw [h0, mul_zero] at hB; exact lt_irrefl 0 hB
    have hα_zero : quadAlpha B = 0 := by simp [quadAlpha_def, htr, hB_zero]
    have hβ_eq : quadBeta A B = 4 * (A * B).trace := by
      rw [quadBeta_def, htr]; ring
    have hsq := quadBeta_sq_sub_four_quadAlpha_quadGamma A B
    rw [hα_zero, hβ_eq] at hsq
    have htr_ne : (A * B).trace ≠ 0 := fun h0 ↦ hlie_ne (by rw [h0] at hsq; linarith)
    rw [Matrix.det_mul, hB_zero, mul_zero, mul_zero, sub_zero]
    exact sq_pos_of_ne_zero htr_ne
  · have hlie_le : ⁅A, B⁆.det ≤ 0 := det_lie_nonpos_of_trace_eq_zero_of_det_pos htr hB_pos
    have hA_pos : 0 < A.det * ⁅A, B⁆.det :=
      hdet.resolve_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hB_pos.le hlie_le))
    have hlie_neg : ⁅A, B⁆.det < 0 := lt_of_le_of_ne hlie_le fun h0 ↦ by
      rw [h0, mul_zero] at hA_pos; exact lt_irrefl 0 hA_pos
    have hA_neg : A.det < 0 := by
      by_contra hA_nonneg; push Not at hA_nonneg
      linarith [mul_nonpos_of_nonneg_of_nonpos hA_nonneg hlie_neg.le]
    rw [Matrix.det_mul]
    nlinarith [sq_nonneg (A * B).trace, mul_neg_of_neg_of_pos hA_neg hB_pos]

/-- Algebraic controllability criterion on $\mathbb{R}^2 \setminus \{0\}$ for $\mathrm{tr}(B) = 0$:
the planar bilinear system is controllable on $\mathbb{R}^2 \setminus \{0\}$ if
$\det(A) \det[A, B] > 0 \lor \det(B) \det[A, B] > 0$, there exists $u \in \mathbb{R}$ with
$\Delta(u) < 0$, and $\mathrm{tr}(B) = 0$. -/
theorem isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < A.det * ⁅A, B⁆.det ∨ 0 < B.det * ⁅A, B⁆.det)
    (hΔ : ∃ u : ℝ, angularDiscriminant A B u < 0)
    (htr : B.trace = 0) :
    IsControllableOnNonzero A B := by
  have hlarc : SatisfiesLARC A B := satisfiesLARC_of_adjugate_or_det_lie (Or.inr hdet)
  have hproj : IsProjectiveControllable A B :=
    (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).mpr hΔ
  have h0 : 0 ∈ interior (realEigenvalueSpectrum A B) :=
    (zero_mem_interior_realEigenvalueSpectrum_iff_of_isProjectiveControllable hproj htr).mpr
      (disc_mul_pos_of_det_lie_pos_of_trace_eq_zero hdet hΔ htr)
  exact isControllableOnNonzero_of_larc_projective_zero_mem_interior hlarc hproj h0

/-- Spectral formulation of the $\mathrm{tr}(B) = 0$ controllability criterion on
$\mathbb{R}^2 \setminus \{0\}$ using `HasComplexEigenvalue (A + u • B)`. -/
theorem isControllableOnNonzero_of_det_lie_pos_of_hasComplexEigenvalue_of_trace_eq_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < A.det * ⁅A, B⁆.det ∨ 0 < B.det * ⁅A, B⁆.det)
    (hΔ : ∃ u : ℝ, HasComplexEigenvalue (A + u • B))
    (htr : B.trace = 0) :
    IsControllableOnNonzero A B :=
  isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero hdet
    ((exists_angularDiscriminant_lt_zero_iff_exists_hasComplexEigenvalue A B).mpr hΔ) htr

/-- Admissible-control formulation of the $\mathrm{tr}(B) = 0$ controllability criterion on
$\mathbb{R}^2 \setminus \{0\}$ quantifying over $u \in \mathcal{U}$. -/
theorem isControllableOnNonzero_of_det_lie_pos_of_admissibleControl_of_trace_eq_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < A.det * ⁅A, B⁆.det ∨ 0 < B.det * ⁅A, B⁆.det)
    (hΔ : ∃ u ∈ admissibleControls, ∃ t : ℝ, angularDiscriminant A B (u t) < 0)
    (htr : B.trace = 0) :
    IsControllableOnNonzero A B :=
  isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero hdet
    ((exists_admissibleControl_angularDiscriminant_lt_zero_iff A B).mp hΔ) htr

/-! ### 6. Intended-domain non-vacuity witnesses and non-controllability benchmark -/

/-- Drift matrix $A = \begin{pmatrix} 1 & -2 \\ 2 & 1 \end{pmatrix}$ of the non-commuting planar
witness for the $\mathrm{tr}(B) \neq 0$ controllability criterion. -/
def witnessThm41A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![2, 1]]

/-- Definitional expansion of `witnessThm41A`. -/
theorem witnessThm41A_def : witnessThm41A = Matrix.of ![![1, -2], ![2, 1]] := rfl

/-- Control matrix $B = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$ paired with `witnessThm41A`.
-/
def witnessThm41B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]

/-- Definitional expansion of `witnessThm41B`. -/
theorem witnessThm41B_def : witnessThm41B = Matrix.of ![![1, 0], ![0, 2]] := rfl

/-- Non-commutativity `[witnessThm41A, witnessThm41B] ≠ 0`. -/
theorem witnessThm41_lie_ne_zero : ⁅witnessThm41A, witnessThm41B⁆ ≠ 0 := fun h ↦ by
  have h01 := congrFun (congrFun h 0) 1
  norm_num [witnessThm41A, witnessThm41B, LieRing.of_associative_ring_bracket,
    Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Joint satisfiability of all three hypotheses of
`isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero` on
`(witnessThm41A, witnessThm41B)`. -/
theorem witnessThm41_hypotheses :
    (∃ A' ∈ systemLieAlgebra witnessThm41A witnessThm41B,
      ∃ B' ∈ systemLieAlgebra witnessThm41A witnessThm41B,
        (A'.adjugate * B').trace ^ 2 - 4 * (A'.adjugate * B').det < 0) ∧
      (∃ u : ℝ, angularDiscriminant witnessThm41A witnessThm41B u < 0) ∧
      witnessThm41B.trace ≠ 0 := by
  refine ⟨⟨witnessThm41A, mem_systemLieAlgebra_left _ _, witnessThm41B,
    mem_systemLieAlgebra_right _ _, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · norm_num [witnessThm41A, witnessThm41B, Matrix.adjugate_fin_two, Matrix.trace,
      Matrix.det_fin_two, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · rw [← trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]
    norm_num [witnessThm41A, witnessThm41B, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  · norm_num [witnessThm41B, Matrix.trace, Fin.sum_univ_two]

/-- Global controllability of `(witnessThm41A, witnessThm41B)` on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem witnessThm41_isControllableOnNonzero :
    IsControllableOnNonzero witnessThm41A witnessThm41B :=
  isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero
    witnessThm41_hypotheses.1 witnessThm41_hypotheses.2.1 witnessThm41_hypotheses.2.2

/-- Membership $0 \in \mathrm{int}(\Sigma_{Ly})$ for `(witnessThm41A, witnessThm41B)`. -/
theorem witnessThm41_zero_mem_interior_lyapunovSpectrum :
    0 ∈ interior (lyapunovSpectrum witnessThm41A witnessThm41B) :=
  zero_mem_interior_lyapunovSpectrum_of_isProjectiveControllable
    ((isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero
      witnessThm41A witnessThm41B).mpr witnessThm41_hypotheses.2.1)
    witnessThm41_hypotheses.2.2

/-- Drift matrix $A = \begin{pmatrix} 2 & 0 \\ 0 & -1 \end{pmatrix}$ of the first trace-zero
controllability witness ($\det(A) \det[A, B] > 0$ branch). -/
def witnessThm42FirstA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, -1]]

/-- Definitional expansion of `witnessThm42FirstA`. -/
theorem witnessThm42FirstA_def : witnessThm42FirstA = Matrix.of ![![2, 0], ![0, -1]] := rfl

/-- Skew-symmetric control matrix $B = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ paired with
`witnessThm42FirstA`. -/
def witnessThm42FirstB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional expansion of `witnessThm42FirstB`. -/
theorem witnessThm42FirstB_def : witnessThm42FirstB = Matrix.of ![![0, -1], ![1, 0]] := rfl

/-- Positivity $\det(A) \det[A, B] > 0$ for `(witnessThm42FirstA, witnessThm42FirstB)`. -/
theorem witnessThm42First_det_mul_det_lie_pos :
    0 < witnessThm42FirstA.det * ⁅witnessThm42FirstA, witnessThm42FirstB⁆.det := by
  norm_num [witnessThm42FirstA, witnessThm42FirstB, LieRing.of_associative_ring_bracket,
    Matrix.det_fin_two, Matrix.vecMul, dotProduct]

/-- Existence of $u \in \mathbb{R}$ with $\Delta(u) < 0$ for
`(witnessThm42FirstA, witnessThm42FirstB)`. -/
theorem witnessThm42First_exists_angularDiscriminant_lt_zero :
    ∃ u : ℝ, angularDiscriminant witnessThm42FirstA witnessThm42FirstB u < 0 := by
  refine ⟨3, ?_⟩
  rw [← trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]
  norm_num [witnessThm42FirstA, witnessThm42FirstB, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two]

/-- Vanishing control trace $\mathrm{tr}(B) = 0$ for `witnessThm42FirstB`. -/
theorem witnessThm42First_trace_B : witnessThm42FirstB.trace = 0 := by
  simp [witnessThm42FirstB, Matrix.trace, Fin.sum_univ_two]

/-- Global controllability of `(witnessThm42FirstA, witnessThm42FirstB)` on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem witnessThm42First_isControllableOnNonzero :
    IsControllableOnNonzero witnessThm42FirstA witnessThm42FirstB :=
  isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero
    (Or.inl witnessThm42First_det_mul_det_lie_pos)
    witnessThm42First_exists_angularDiscriminant_lt_zero witnessThm42First_trace_B

/-- Membership $0 \in \mathrm{int}(\Sigma_{Ly})$ for `(witnessThm42FirstA, witnessThm42FirstB)`. -/
theorem witnessThm42First_zero_mem_interior_lyapunovSpectrum :
    0 ∈ interior (lyapunovSpectrum witnessThm42FirstA witnessThm42FirstB) :=
  zero_mem_interior_lyapunovSpectrum_of_isProjectiveControllable_of_trace_eq_zero
    ((isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero
      witnessThm42FirstA witnessThm42FirstB).mpr
      witnessThm42First_exists_angularDiscriminant_lt_zero)
    witnessThm42First_trace_B
    (disc_mul_pos_of_det_lie_pos_of_trace_eq_zero
      (Or.inl witnessThm42First_det_mul_det_lie_pos)
      witnessThm42First_exists_angularDiscriminant_lt_zero
      witnessThm42First_trace_B)

/-- Drift matrix $A = \begin{pmatrix} 0 & -2 \\ 2 & 1 \end{pmatrix}$ of the second trace-zero
controllability witness ($\det(B) \det[A, B] > 0$ branch). -/
def witnessThm42SecondA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -2], ![2, 1]]

/-- Definitional expansion of `witnessThm42SecondA`. -/
theorem witnessThm42SecondA_def : witnessThm42SecondA = Matrix.of ![![0, -2], ![2, 1]] := rfl

/-- Hyperbolic trace-zero control matrix $B = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ paired
with `witnessThm42SecondA`. -/
def witnessThm42SecondB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]

/-- Definitional expansion of `witnessThm42SecondB`. -/
theorem witnessThm42SecondB_def : witnessThm42SecondB = Matrix.of ![![1, 0], ![0, -1]] := rfl

/-- Positivity $\det(B) \det[A, B] > 0$ for `(witnessThm42SecondA, witnessThm42SecondB)`. -/
theorem witnessThm42Second_det_mul_det_lie_pos :
    0 < witnessThm42SecondB.det * ⁅witnessThm42SecondA, witnessThm42SecondB⁆.det := by
  norm_num [witnessThm42SecondA, witnessThm42SecondB, LieRing.of_associative_ring_bracket,
    Matrix.det_fin_two, Matrix.vecMul, dotProduct]

/-- Existence of $u \in \mathbb{R}$ with $\Delta(u) < 0$ for
`(witnessThm42SecondA, witnessThm42SecondB)`. -/
theorem witnessThm42Second_exists_angularDiscriminant_lt_zero :
    ∃ u : ℝ, angularDiscriminant witnessThm42SecondA witnessThm42SecondB u < 0 := by
  refine ⟨0, ?_⟩
  rw [← trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]
  norm_num [witnessThm42SecondA, witnessThm42SecondB, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two]

/-- Vanishing control trace $\mathrm{tr}(B) = 0$ for `witnessThm42SecondB`. -/
theorem witnessThm42Second_trace_B : witnessThm42SecondB.trace = 0 := by
  simp [witnessThm42SecondB, Matrix.trace, Fin.sum_univ_two]

/-- Global controllability of `(witnessThm42SecondA, witnessThm42SecondB)` on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem witnessThm42Second_isControllableOnNonzero :
    IsControllableOnNonzero witnessThm42SecondA witnessThm42SecondB :=
  isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero
    (Or.inr witnessThm42Second_det_mul_det_lie_pos)
    witnessThm42Second_exists_angularDiscriminant_lt_zero witnessThm42Second_trace_B

private lemma example23A_eq : example23A = Matrix.of ![![1, 2], ![0, 1]] := rfl

private lemma example23B_eq : example23B = Matrix.of ![![2, 3], ![0, 2]] := rfl

/-- Identically vanishing angular discriminant $\Delta(u) = 0$ for the commuting upper-triangular
benchmark `(example23A, example23B)`. -/
theorem example23_angularDiscriminant_eq_zero (u : ℝ) :
    angularDiscriminant example23A example23B u = 0 := by
  rw [← trace_sq_sub_four_det_add_smul_eq_angularDiscriminant, example23A_eq, example23B_eq]
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Non-controllability of the commuting upper-triangular benchmark `(example23A, example23B)` on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem example23_not_isControllableOnNonzero :
    ¬ IsControllableOnNonzero example23A example23B := fun hctrl ↦ by
  obtain ⟨u, hu⟩ := (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero
    example23A example23B).mp hctrl.isProjectiveControllable
  rw [example23_angularDiscriminant_eq_zero] at hu
  exact lt_irrefl 0 hu

end Papers.arxiv_2506_02428
