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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Basic
public import Papers.arxiv_2506_02428.BilinearFlow
public import Papers.arxiv_2506_02428.LieAlgebraRank

import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Lyapunov Spectrum, Real-Part Eigenvalue Spectrum, and Planar Steering Engine

This module formalizes under standard Lean axioms the spectral definitions, interior
characterizations, and complete Colonius–Kliemann planar controllability engine on
$\mathbb{R}^2 \setminus \{0\}$ from Section 4 of Cruz-Mullisaca and Patty-Yujra
(`arXiv:2506.02428v1`):

1. **Lyapunov spectrum $\Sigma_{Ly}$ and real-part eigenvalue spectrum $\Sigma_{Re}$**:
   extended-real Lyapunov exponents `lyapunovExponent` (valued in `EReal` so unbounded growth rates
   are never conflated with $0$), the finite Lyapunov spectrum `lyapunovSpectrum`, the real-part
   eigenvalue spectrum `realEigenvalueSpectrum` defined via genuine complex eigenvalues of
   $A + u B$, its closed-form branch representation `realEigenBranchPos` and `realEigenBranchNeg`
   (`realEigenvalueSpectrum_eq_range_union`), and the spectral inclusion
   $\Sigma_{Re} \subseteq \Sigma_{Ly}$ (`realEigenvalueSpectrum_subset_lyapunovSpectrum`).
2. **Spectral interior characterizations for $0 \in \mathrm{int}(\Sigma_{Re})$**:
   unconditional interior containment $0 \in \mathrm{int}(\Sigma_{Re})$ whenever
   $\mathrm{tr}(B) \neq 0$ and $A + u B$ admits a complex eigenvalue
   (`zero_mem_interior_realEigenvalueSpectrum_of_trace_ne_zero`), together with the exact
   iff criterion $0 \in \mathrm{int}(\Sigma_{Re}) \iff 0 < \mathrm{tr}(A B)^2 - 4 \det(A B)$ when
   $\mathrm{tr}(B) = 0$ (`zero_mem_interior_realEigenvalueSpectrum_iff_of_trace_eq_zero`).
3. **Self-contained planar controllability engine on $\mathbb{R}^2 \setminus \{0\}$**:
   complete proof under standard Lean axioms that the Lie algebra rank condition, existence of a
   control with negative characteristic discriminant, and $0 \in \mathrm{int}(\Sigma_{Ly})$ imply
   global controllability on $\mathbb{R}^2 \setminus \{0\}$
   (`isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior_lyapunovSpectrum`), together
   with the real-part spectrum corollary
   (`isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior`).

## Main declarations

- `Papers.arxiv_2506_02428.lyapunovExponent`, `Papers.arxiv_2506_02428.lyapunovSpectrum`,
  `Papers.arxiv_2506_02428.realEigenvalueSpectrum`
- `Papers.arxiv_2506_02428.realEigenBranchPos`, `Papers.arxiv_2506_02428.realEigenBranchNeg`,
  `Papers.arxiv_2506_02428.realEigenvalueSpectrum_eq_range_union`,
  `Papers.arxiv_2506_02428.realEigenvalueSpectrum_subset_lyapunovSpectrum`
- `Papers.arxiv_2506_02428.zero_mem_interior_realEigenvalueSpectrum_of_trace_ne_zero`,
  `Papers.arxiv_2506_02428.zero_mem_interior_realEigenvalueSpectrum_iff_of_trace_eq_zero`
- `isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior_lyapunovSpectrum`,
  `Papers.arxiv_2506_02428.isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior`

## Source correspondence

- Section 4, opening definitions (lines 734–749): `lyapunovExponent`, `lyapunovSpectrum`,
  `realEigenvalueSpectrum`, `realEigenBranchPos`, `realEigenBranchNeg`,
  `realEigenvalueSpectrum_eq_range_union`, `realEigenvalueSpectrum_subset_lyapunovSpectrum`.
- Section 4, spectral interior lemmas:
  `zero_mem_interior_realEigenvalueSpectrum_of_trace_ne_zero`,
  `zero_mem_interior_realEigenvalueSpectrum_iff_of_trace_eq_zero`.
- Section 4, Colonius–Kliemann planar controllability criterion (`\cite[Corollary 12.2.6]{CK}`):
  `isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior_lyapunovSpectrum`,
  `isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_02428

open scoped Matrix
open Filter Topology

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. Lyapunov spectrum $\Sigma_{Ly}$ and real-part eigenvalue spectrum $\Sigma_{Re}$ -/

/-- Extended-real forward Lyapunov exponent
$\lambda(u, x) = \limsup_{t \to \infty} \frac{1}{t} \log |\phi(t, x, u)| \in [-\infty, +\infty]$
of the planar bilinear trajectory starting at $x$ under control $u$. -/
noncomputable def lyapunovExponent (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (x : Fin 2 → ℝ) : EReal :=
  Filter.limsup
    (fun t : ℝ ↦ (((Real.log (euclidNorm (bilinearTrajectory A B u x t))) / t : ℝ) : EReal))
    Filter.atTop

/-- Definitional expansion of `lyapunovExponent`. -/
theorem lyapunovExponent_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) (x : Fin 2 → ℝ) :
    lyapunovExponent A B u x =
      Filter.limsup
        (fun t : ℝ ↦ (((Real.log (euclidNorm (bilinearTrajectory A B u x t))) / t : ℝ) : EReal))
        Filter.atTop := rfl

/-- Real Lyapunov spectrum $\Sigma_{Ly} \subset \mathbb{R}$ consisting of finite Lyapunov exponents
attained by admissible piecewise-constant controls and nonzero initial states in
$\mathbb{R}^2 \setminus \{0\}$. -/
def lyapunovSpectrum (A B : Matrix (Fin 2) (Fin 2) ℝ) : Set ℝ :=
  {μ : ℝ | ∃ u ∈ admissibleControls,
    ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ lyapunovExponent A B u x = (μ : EReal)}

/-- Definitional expansion of `lyapunovSpectrum`. -/
theorem lyapunovSpectrum_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    lyapunovSpectrum A B =
      {μ : ℝ | ∃ u ∈ admissibleControls,
        ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ lyapunovExponent A B u x = (μ : EReal)} := rfl

/-- Membership characterization for `lyapunovSpectrum`. -/
@[simp, grind =]
theorem mem_lyapunovSpectrum_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ} :
    μ ∈ lyapunovSpectrum A B ↔
      ∃ u ∈ admissibleControls,
        ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ lyapunovExponent A B u x = (μ : EReal) := Iff.rfl

/-- Real-part eigenvalue spectrum $\Sigma_{Re} \subset \mathbb{R}$ consisting of real parts of
complex eigenvalues of $A + u B$ as $u$ ranges over $\mathbb{R}$. -/
def realEigenvalueSpectrum (A B : Matrix (Fin 2) (Fin 2) ℝ) : Set ℝ :=
  {r : ℝ | ∃ u : ℝ, ∃ z : ℂ,
    Module.End.HasEigenvalue (Matrix.toLin' ((A + u • B).map Complex.ofReal)) z ∧ z.re = r}

/-- Definitional expansion of `realEigenvalueSpectrum`. -/
theorem realEigenvalueSpectrum_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    realEigenvalueSpectrum A B =
      {r : ℝ | ∃ u : ℝ, ∃ z : ℂ,
        Module.End.HasEigenvalue (Matrix.toLin' ((A + u • B).map Complex.ofReal)) z ∧ z.re = r} :=
  rfl

/-- Membership characterization for `realEigenvalueSpectrum`. -/
@[simp, grind =]
theorem mem_realEigenvalueSpectrum_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} :
    r ∈ realEigenvalueSpectrum A B ↔
      ∃ u : ℝ, ∃ z : ℂ,
        Module.End.HasEigenvalue (Matrix.toLin' ((A + u • B).map Complex.ofReal)) z ∧ z.re = r :=
  Iff.rfl

/-- Upper real-part eigenvalue branch
$\frac{1}{2}\left(\mathrm{tr}(A + u B) + \sqrt{\max(\Delta(u), 0)}\right)$. -/
noncomputable def realEigenBranchPos (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : ℝ :=
  ((A + u • B).trace + Real.sqrt (max (charDiscriminant (A + u • B)) 0)) / 2

/-- Definitional expansion of `realEigenBranchPos`. -/
theorem realEigenBranchPos_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    realEigenBranchPos A B u =
      ((A + u • B).trace + Real.sqrt (max (charDiscriminant (A + u • B)) 0)) / 2 := rfl

/-- Lower real-part eigenvalue branch
$\frac{1}{2}\left(\mathrm{tr}(A + u B) - \sqrt{\max(\Delta(u), 0)}\right)$. -/
noncomputable def realEigenBranchNeg (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : ℝ :=
  ((A + u • B).trace - Real.sqrt (max (charDiscriminant (A + u • B)) 0)) / 2

/-- Definitional expansion of `realEigenBranchNeg`. -/
theorem realEigenBranchNeg_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    realEigenBranchNeg A B u =
      ((A + u • B).trace - Real.sqrt (max (charDiscriminant (A + u • B)) 0)) / 2 := rfl

private lemma continuous_trace_add_smul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun u : ℝ ↦ (A + u • B).trace) := by
  have heq : (fun u : ℝ ↦ (A + u • B).trace) = fun u ↦ A.trace + u * B.trace := by
    funext u; simp [Matrix.trace_add, Matrix.trace_smul]
  exact heq ▸ continuous_const.add (continuous_id.mul continuous_const)

private lemma continuous_charDiscriminant_add_smul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun u : ℝ ↦ charDiscriminant (A + u • B)) := by
  have heq : (fun u : ℝ ↦ charDiscriminant (A + u • B)) = fun u ↦
      (A + u • B).trace ^ 2 -
        4 * (A.det + (A.trace * B.trace - (A * B).trace) * u + B.det * u ^ 2) := by
    funext u; rw [charDiscriminant_def, det_add_smul_eq]
  exact heq ▸ ((continuous_trace_add_smul A B).pow 2).sub
    (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))))

/-- Continuity of the upper real-part eigenvalue branch `realEigenBranchPos A B` on $\mathbb{R}$. -/
theorem continuous_realEigenBranchPos (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (realEigenBranchPos A B) :=
  ((continuous_trace_add_smul A B).add
    (Real.continuous_sqrt.comp
      ((continuous_charDiscriminant_add_smul A B).max continuous_const))).div_const 2

/-- Continuity of the lower real-part eigenvalue branch `realEigenBranchNeg A B` on $\mathbb{R}$. -/
theorem continuous_realEigenBranchNeg (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (realEigenBranchNeg A B) :=
  ((continuous_trace_add_smul A B).sub
    (Real.continuous_sqrt.comp
      ((continuous_charDiscriminant_add_smul A B).max continuous_const))).div_const 2

private lemma hasEigenvalue_map_ofReal_iff_quad (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) z ↔
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
  have htr : (M.map Complex.ofReal).trace = (M.trace : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) := by simp [Matrix.det_fin_two]
  simp [Polynomial.IsRoot, htr, hdet]

private lemma re_eq_half_trace_of_neg_disc {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : charDiscriminant M < 0) {z : ℂ}
    (hz : Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) z) :
    z.re = M.trace / 2 := by
  rw [hasEigenvalue_map_ofReal_iff_quad] at hz
  have hre_eq := congrArg Complex.re hz
  have him_eq := congrArg Complex.im hz
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, add_zero, Complex.zero_im] at hre_eq him_eq
  have hzim_ne : z.im ≠ 0 := fun h0 ↦ by
    rw [h0] at hre_eq
    have hd_lt : M.trace ^ 2 - 4 * M.det < 0 := hd
    nlinarith [sq_nonneg (2 * z.re - M.trace)]
  have htr2 : 2 * z.re - M.trace = 0 :=
    (mul_eq_zero.mp (show (2 * z.re - M.trace) * z.im = 0 by linarith)).resolve_right hzim_ne
  linarith

private lemma exists_complex_eigenvalue_re_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    (∃ z : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) z ∧ z.re = r) ↔
      r = (M.trace + Real.sqrt (max (charDiscriminant M) 0)) / 2 ∨
        r = (M.trace - Real.sqrt (max (charDiscriminant M) 0)) / 2 := by
  rcases le_or_gt 0 (charDiscriminant M) with hd | hd
  · have hmax : max (charDiscriminant M) 0 = charDiscriminant M := max_eq_left hd
    have hsq : Real.sqrt (charDiscriminant M) ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hd
    refine ⟨fun ⟨z, hz, hre⟩ ↦ ?_, fun hbranch ↦ ?_⟩
    · rw [hasEigenvalue_map_ofReal_iff_quad] at hz
      have hsq_c : (2 * z - (M.trace : ℂ)) ^ 2 = ((Real.sqrt (charDiscriminant M) : ℂ)) ^ 2 := by
        have hd_c : ((Real.sqrt (charDiscriminant M) : ℂ)) ^ 2 =
            (M.trace : ℂ) ^ 2 - 4 * (M.det : ℂ) := by exact_mod_cast hsq
        rw [hd_c]; linear_combination 4 * hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_c with hpos | hneg
      · left
        have h1 := congrArg Complex.re hpos
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero] at h1
        rw [hmax]; linarith
      · right
        have h1 := congrArg Complex.re hneg
        simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h1
        rw [hmax]; linarith
    · rcases hbranch with rfl | rfl
      · refine ⟨(((M.trace + Real.sqrt (max (charDiscriminant M) 0)) / 2 : ℝ) : ℂ), ?_,
          Complex.ofReal_re _⟩
        rw [hasEigenvalue_map_ofReal_iff_quad, hmax]
        exact_mod_cast (show ((M.trace + Real.sqrt (charDiscriminant M)) / 2) ^ 2 -
          M.trace * ((M.trace + Real.sqrt (charDiscriminant M)) / 2) + M.det = 0 by
            linear_combination hsq / 4)
      · refine ⟨(((M.trace - Real.sqrt (max (charDiscriminant M) 0)) / 2 : ℝ) : ℂ), ?_,
          Complex.ofReal_re _⟩
        rw [hasEigenvalue_map_ofReal_iff_quad, hmax]
        exact_mod_cast (show ((M.trace - Real.sqrt (charDiscriminant M)) / 2) ^ 2 -
          M.trace * ((M.trace - Real.sqrt (charDiscriminant M)) / 2) + M.det = 0 by
            linear_combination hsq / 4)
  · have hmax : max (charDiscriminant M) 0 = 0 := max_eq_right hd.le
    refine ⟨fun ⟨z, hz, hre⟩ ↦ ?_, fun hbranch ↦ ?_⟩
    · left; rw [hmax, Real.sqrt_zero, add_zero, ← hre, re_eq_half_trace_of_neg_disc hd hz]
    · obtain ⟨z, -, hz⟩ := (hasComplexEigenvalue_iff M).mpr hd
      refine ⟨z, hz, (re_eq_half_trace_of_neg_disc hd hz).trans ?_⟩
      rcases hbranch with rfl | rfl <;> rw [hmax, Real.sqrt_zero] <;> ring

/-- Decomposition of `realEigenvalueSpectrum A B` as the union of the ranges of the two continuous
eigenvalue branches `realEigenBranchPos A B` and `realEigenBranchNeg A B`. -/
theorem realEigenvalueSpectrum_eq_range_union (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    realEigenvalueSpectrum A B =
      Set.range (realEigenBranchPos A B) ∪ Set.range (realEigenBranchNeg A B) := by
  ext r
  simp only [mem_realEigenvalueSpectrum_iff, exists_complex_eigenvalue_re_iff, Set.mem_union,
    Set.mem_range, realEigenBranchPos_def, realEigenBranchNeg_def]
  exact ⟨fun ⟨u, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨u, h1.symm⟩) (fun h2 ↦ Or.inr ⟨u, h2.symm⟩),
    fun h ↦ h.elim (fun ⟨u, h1⟩ ↦ ⟨u, Or.inl h1.symm⟩) (fun ⟨u, h2⟩ ↦ ⟨u, Or.inr h2.symm⟩)⟩

private lemma exp_smul_mulVec_of_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    {x₀ : Fin 2 → ℝ} (hx : M *ᵥ x₀ = r • x₀) (t : ℝ) :
    NormedSpace.exp (t • M) *ᵥ x₀ = Real.exp (r * t) • x₀ := by
  let φ : ℝ → Fin 2 → ℝ := fun s ↦ Real.exp (r * s) • x₀
  have htraj : IsBilinearTrajectory M 0 (Function.const ℝ 0) x₀ φ := by
    refine ⟨by simp [φ], (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      continuous_const, fun a b c _ s _ ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (r * τ) * x₀ i) ((Real.exp (r * s) * r) * x₀ i) s :=
      (((hasDerivAt_id s).const_mul r).congr_deriv (mul_one r)).exp.mul_const (x₀ i)
    have hMx : (M + c • (0 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ φ s = (Real.exp (r * s) * r) • x₀ := by
      simp [φ, Matrix.mulVec_smul, hx, smul_smul]
    exact hd.congr_deriv (by simpa [Pi.smul_apply] using (congrFun hMx i).symm)
  have heq := congrFun (eq_bilinearTrajectory_of_isBilinearTrajectory
    (const_mem_admissibleControls 0) htraj) t
  have hb := bilinearTrajectory_const M 0 0 x₀ t
  simp only [zero_smul, add_zero] at hb
  exact hb.symm.trans heq.symm

private noncomputable def frobeniusUpper (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2 + 1)

private lemma frobeniusUpper_pos (X : Matrix (Fin 2) (Fin 2) ℝ) : 0 < frobeniusUpper X :=
  Real.sqrt_pos.mpr (by positivity)

private lemma euclidNorm_mulVec_le_frobeniusUpper (X : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    euclidNorm (X *ᵥ v) ≤ frobeniusUpper X * euclidNorm v := by
  rw [euclidNorm_def, euclidNorm_def, frobeniusUpper,
    ← Real.sqrt_mul (by positivity : 0 ≤ X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2 + 1)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X 0 0 * v 1 - X 0 1 * v 0), sq_nonneg (X 1 0 * v 1 - X 1 1 * v 0),
    sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma tendsto_add_const_div_atTop (r C : ℝ) :
    Tendsto (fun t : ℝ ↦ r + C / t) atTop (𝓝 r) := by
  simpa using tendsto_const_nhds.add (tendsto_id.const_div_atTop C)

/-- Spectral inclusion $\Sigma_{Re} \subseteq \Sigma_{Ly}$: every real part of an eigenvalue of
$A + c B$ is attained as the Lyapunov exponent of a constant-control trajectory on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem realEigenvalueSpectrum_subset_lyapunovSpectrum (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    realEigenvalueSpectrum A B ⊆ lyapunovSpectrum A B := by
  intro r hr
  rw [realEigenvalueSpectrum_eq_range_union] at hr
  have hex_c : ∃ c : ℝ, r = realEigenBranchPos A B c ∨ r = realEigenBranchNeg A B c :=
    hr.elim (fun ⟨c, hc⟩ ↦ ⟨c, Or.inl hc.symm⟩) (fun ⟨c, hc⟩ ↦ ⟨c, Or.inr hc.symm⟩)
  rcases hex_c with ⟨c, hrc⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := A + c • B
  rcases le_or_gt 0 (charDiscriminant M) with hd | hd
  · have hmax : max (charDiscriminant M) 0 = charDiscriminant M := max_eq_left hd
    have heig : Module.End.HasEigenvalue (Matrix.toLin' M) r := by
      have ⟨h₁, h₂⟩ := hasEigenvalue_of_discriminant_nonneg (M := M) hd
      rcases hrc with rfl | rfl
      · rw [realEigenBranchPos_def, hmax, charDiscriminant_def]; exact h₁
      · rw [realEigenBranchNeg_def, hmax, charDiscriminant_def]; exact h₂
    obtain ⟨x₀, hx₀, hMx₀⟩ := exists_mulVec_eq_smul_of_hasEigenvalue heig
    refine ⟨Function.const ℝ c, const_mem_admissibleControls c, x₀, hx₀, ?_⟩
    have hx₀_pos : 0 < euclidNorm x₀ := euclidNorm_pos_iff.mpr hx₀
    have hev : (fun t : ℝ ↦ Real.log (euclidNorm
        (bilinearTrajectory A B (Function.const ℝ c) x₀ t)) / t) =ᶠ[atTop]
          fun t : ℝ ↦ r + Real.log (euclidNorm x₀) / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [bilinearTrajectory_const, exp_smul_mulVec_of_eigenvector hMx₀ t,
        euclidNorm_smul_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' hx₀_pos.ne', Real.log_exp]
      field_simp [ht.ne']
    exact (EReal.tendsto_coe.mpr
      ((tendsto_add_const_div_atTop r (Real.log (euclidNorm x₀))).congr' hev.symm)).limsup_eq
  · have hmax : max (charDiscriminant M) 0 = 0 := max_eq_right hd.le
    have hr_eq : r = M.trace / 2 := by
      rcases hrc with rfl | rfl <;> simp [realEigenBranchPos_def, realEigenBranchNeg_def, M, hmax]
    obtain ⟨P, hP⟩ := exists_units_conj_rotScaleMatrix (M := M) hd
    let ω : ℝ := Real.sqrt (-(M.trace ^ 2 - 4 * M.det)) / 2
    have hM_conj : M = P.val * rotScaleMatrix r ω * P⁻¹.val := by
      have hP' : P⁻¹.val * M * P.val = rotScaleMatrix r ω := by simpa [hr_eq, ω] using hP
      calc M = P.val * (P⁻¹.val * M * P.val) * P⁻¹.val := by simp [mul_assoc]
        _ = P.val * rotScaleMatrix r ω * P⁻¹.val := by rw [hP']
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    let x₀ : Fin 2 → ℝ := P.val *ᵥ e₀
    have hx₀ : x₀ ≠ 0 := fun h0 ↦ he₀ (by
      have h1 := congrArg (P⁻¹.val *ᵥ ·) h0
      simpa [x₀, Matrix.mulVec_mulVec] using h1)
    refine ⟨Function.const ℝ c, const_mem_admissibleControls c, x₀, hx₀, ?_⟩
    let m : ℝ := (frobeniusUpper P⁻¹.val)⁻¹
    let K : ℝ := frobeniusUpper P.val
    have hm_pos : 0 < m := inv_pos.mpr (frobeniusUpper_pos P⁻¹.val)
    have htraj_norm : ∀ t : ℝ,
        m ≤ euclidNorm (P.val *ᵥ ![Real.cos (ω * t), Real.sin (ω * t)]) ∧
          euclidNorm (P.val *ᵥ ![Real.cos (ω * t), Real.sin (ω * t)]) ≤ K := fun t ↦ by
      let s : Fin 2 → ℝ := ![Real.cos (ω * t), Real.sin (ω * t)]
      have hs_norm : euclidNorm s = 1 := by rw [euclidNorm_def]; simp [s, Real.cos_sq_add_sin_sq]
      have hlow_mul : 1 ≤ frobeniusUpper P⁻¹.val * euclidNorm (P.val *ᵥ s) := by
        simpa [Matrix.mulVec_mulVec, hs_norm] using
          euclidNorm_mulVec_le_frobeniusUpper P⁻¹.val (P.val *ᵥ s)
      refine ⟨?_, by simpa [K, hs_norm] using euclidNorm_mulVec_le_frobeniusUpper P.val s⟩
      rw [show m = 1 / frobeniusUpper P⁻¹.val from (one_div _).symm]
      exact (div_le_iff₀ (frobeniusUpper_pos P⁻¹.val)).mpr
        (by linarith [mul_comm (frobeniusUpper P⁻¹.val) (euclidNorm (P.val *ᵥ s))])
    have htraj_eq : ∀ t : ℝ, euclidNorm (bilinearTrajectory A B (Function.const ℝ c) x₀ t) =
        Real.exp (r * t) * euclidNorm (P.val *ᵥ ![Real.cos (ω * t), Real.sin (ω * t)]) := by
      intro t
      have hexpM : NormedSpace.exp (t • M) =
          P.val * NormedSpace.exp (t • rotScaleMatrix r ω) * P⁻¹.val := by
        rw [show t • M = P.val * (t • rotScaleMatrix r ω) * P⁻¹.val by
          rw [hM_conj]; simp only [Matrix.smul_mul, Matrix.mul_smul],
          Matrix.exp_units_conj P (t • rotScaleMatrix r ω)]
      have hvec : NormedSpace.exp (t • rotScaleMatrix r ω) *ᵥ e₀ =
          Real.exp (r * t) • ![Real.cos (ω * t), Real.sin (ω * t)] := by
        rw [exp_smul_rotScaleMatrix]
        ext i; fin_cases i <;> simp [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc euclidNorm (bilinearTrajectory A B (Function.const ℝ c) x₀ t)
          = euclidNorm ((P.val * NormedSpace.exp (t • rotScaleMatrix r ω) * P⁻¹.val) *ᵥ
              (P.val *ᵥ e₀)) := by rw [bilinearTrajectory_const, ← hexpM]
        _ = euclidNorm (P.val *ᵥ (NormedSpace.exp (t • rotScaleMatrix r ω) *ᵥ e₀)) := by
              simp [Matrix.mulVec_mulVec]
        _ = Real.exp (r * t) * euclidNorm (P.val *ᵥ ![Real.cos (ω * t), Real.sin (ω * t)]) := by
              rw [hvec, Matrix.mulVec_smul, euclidNorm_smul_of_nonneg (Real.exp_pos _).le]
    have hlow_ev : ∀ᶠ t : ℝ in atTop, r + Real.log m / t ≤
        Real.log (euclidNorm (bilinearTrajectory A B (Function.const ℝ c) x₀ t)) / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ⟨hm_le, _⟩ := htraj_norm t
      have hpos_s := hm_pos.trans_le hm_le
      rw [htraj_eq t, Real.log_mul (Real.exp_pos _).ne' hpos_s.ne', Real.log_exp, add_div,
        mul_div_cancel_right₀ r ht.ne']
      exact add_le_add_right (div_le_div_of_nonneg_right (Real.log_le_log hm_pos hm_le) ht.le) r
    have hhigh_ev : ∀ᶠ t : ℝ in atTop,
        Real.log (euclidNorm (bilinearTrajectory A B (Function.const ℝ c) x₀ t)) / t ≤
          r + Real.log K / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ⟨hm_le, hK_le⟩ := htraj_norm t
      have hpos_s := hm_pos.trans_le hm_le
      rw [htraj_eq t, Real.log_mul (Real.exp_pos _).ne' hpos_s.ne', Real.log_exp, add_div,
        mul_div_cancel_right₀ r ht.ne']
      exact add_le_add_right (div_le_div_of_nonneg_right (Real.log_le_log hpos_s hK_le) ht.le) r
    exact (EReal.tendsto_coe.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_add_const_div_atTop r (Real.log m)) (tendsto_add_const_div_atTop r (Real.log K))
      hlow_ev hhigh_ev)).limsup_eq

/-! ### 2. Spectral interior characterizations for $0 \in \mathrm{int}(\Sigma_{Re})$ -/

private lemma ivt_range_subset {f : ℝ → ℝ} (hf : Continuous f) (u₀ u₁ : ℝ) :
    Set.Icc (f u₀) (f u₁) ⊆ Set.range f := by
  rcases le_total u₀ u₁ with hle | hle
  · exact (intermediate_value_Icc hle hf.continuousOn).trans (Set.image_subset_range f _)
  · exact (intermediate_value_Icc' hle hf.continuousOn).trans (Set.image_subset_range f _)

private lemma zero_mem_interior_of_neg_disc_and_trace_ne_zero {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ : ℝ} (hu₀ : charDiscriminant (A + u₀ • B) < 0) (htr : B.trace ≠ 0)
    (hy₀ : (A.trace + u₀ * B.trace) / 2 ≠ 0) :
    0 ∈ interior (realEigenvalueSpectrum A B) := by
  have hmax₀ : max (charDiscriminant (A + u₀ • B)) 0 = 0 := max_eq_right hu₀.le
  have htr_u : ∀ u : ℝ, (A + u • B).trace = A.trace + u * B.trace := fun u ↦ by
    simp [Matrix.trace_add, Matrix.trace_smul]
  rcases lt_or_gt_of_ne hy₀ with hlt | hgt
  · let u₁ : ℝ := (2 - A.trace) / B.trace
    have hpos_u₀ : realEigenBranchPos A B u₀ = (A.trace + u₀ * B.trace) / 2 := by
      simp [realEigenBranchPos_def, hmax₀, htr_u]
    have hpos_u₁ : 1 ≤ realEigenBranchPos A B u₁ := by
      rw [realEigenBranchPos_def, htr_u, show A.trace + u₁ * B.trace = 2 by
        dsimp [u₁]; field_simp [htr]; ring]
      linarith [Real.sqrt_nonneg (max (charDiscriminant (A + u₁ • B)) 0)]
    have hsub : Set.Ioo ((A.trace + u₀ * B.trace) / 2) 1 ⊆ realEigenvalueSpectrum A B := by
      rw [← hpos_u₀, realEigenvalueSpectrum_eq_range_union]
      exact (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hpos_u₁)).trans
        ((ivt_range_subset (continuous_realEigenBranchPos A B) u₀ u₁).trans Set.subset_union_left)
    exact mem_interior.mpr ⟨_, hsub, isOpen_Ioo, hlt, zero_lt_one⟩
  · let u₁ : ℝ := (-2 - A.trace) / B.trace
    have hneg_u₀ : realEigenBranchNeg A B u₀ = (A.trace + u₀ * B.trace) / 2 := by
      simp [realEigenBranchNeg_def, hmax₀, htr_u]
    have hneg_u₁ : realEigenBranchNeg A B u₁ ≤ -1 := by
      rw [realEigenBranchNeg_def, htr_u, show A.trace + u₁ * B.trace = -2 by
        dsimp [u₁]; field_simp [htr]; ring]
      linarith [Real.sqrt_nonneg (max (charDiscriminant (A + u₁ • B)) 0)]
    have hsub : Set.Ioo (-1) ((A.trace + u₀ * B.trace) / 2) ⊆ realEigenvalueSpectrum A B := by
      rw [← hneg_u₀, realEigenvalueSpectrum_eq_range_union]
      exact (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hneg_u₁ le_rfl)).trans
        ((ivt_range_subset (continuous_realEigenBranchNeg A B) u₁ u₀).trans Set.subset_union_right)
    exact mem_interior.mpr ⟨_, hsub, isOpen_Ioo, by norm_num, hgt⟩

/-- When $\mathrm{tr}(B) \neq 0$ and $A + u B$ has negative characteristic discriminant for some
$u \in \mathbb{R}$, the origin lies in the interior of $\Sigma_{Re}$. -/
theorem zero_mem_interior_realEigenvalueSpectrum_of_trace_ne_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hΔ : ∃ u : ℝ, charDiscriminant (A + u • B) < 0) (htr : B.trace ≠ 0) :
    0 ∈ interior (realEigenvalueSpectrum A B) := by
  rcases hΔ with ⟨u₀, hu₀⟩
  by_cases hy₀ : (A.trace + u₀ * B.trace) / 2 = 0
  · have hopen : IsOpen {u : ℝ | charDiscriminant (A + u • B) < 0} :=
      isOpen_lt (continuous_charDiscriminant_add_smul A B) continuous_const
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hu₀)
    let u' : ℝ := u₀ + δ / 2
    have hu'_mem : u' ∈ Metric.ball u₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, show u' - u₀ = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith
    have hy' : (A.trace + u' * B.trace) / 2 ≠ 0 := by
      rw [show (A.trace + u' * B.trace) / 2 =
        (A.trace + u₀ * B.trace) / 2 + δ * B.trace / 4 by dsimp [u']; ring, hy₀, zero_add]
      exact div_ne_zero (mul_ne_zero hδ.ne' htr) (by norm_num)
    exact zero_mem_interior_of_neg_disc_and_trace_ne_zero (hball hu'_mem) htr hy'
  · exact zero_mem_interior_of_neg_disc_and_trace_ne_zero hu₀ htr hy₀

private lemma not_zero_mem_interior_of_subset_singleton {S : Set ℝ} {c : ℝ}
    (hS : S ⊆ {c}) : 0 ∉ interior S := fun h0 ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have h1 : δ / 2 = c := Set.mem_singleton_iff.mp <| hS <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  have h2 : -(δ / 2) = c := Set.mem_singleton_iff.mp <| hS <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith
  linarith

/-- When $\mathrm{tr}(B) = 0$ and $A + u B$ has negative characteristic discriminant for some
$u \in \mathbb{R}$, the origin lies in the interior of $\Sigma_{Re}$ if and only if
$0 < \mathrm{tr}(A B)^2 - 4 \det(A B)$. -/
theorem zero_mem_interior_realEigenvalueSpectrum_iff_of_trace_eq_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hΔ : ∃ u : ℝ, charDiscriminant (A + u • B) < 0) (htr : B.trace = 0) :
    0 ∈ interior (realEigenvalueSpectrum A B) ↔ 0 < (A * B).trace ^ 2 - 4 * (A * B).det := by
  rcases hΔ with ⟨u₀, hu₀⟩
  let c : ℝ := A.trace / 2
  let α : ℝ := -4 * B.det
  let β : ℝ := 4 * (A * B).trace
  let γ : ℝ := A.trace ^ 2 - 4 * A.det
  let s : ℝ → ℝ := fun u ↦ Real.sqrt (max (charDiscriminant (A + u • B)) 0) / 2
  have hs_cont : Continuous s :=
    (Real.continuous_sqrt.comp
      ((continuous_charDiscriminant_add_smul A B).max continuous_const)).div_const 2
  have hs_u₀ : s u₀ = 0 := by simp [s, max_eq_right hu₀.le]
  have htr_const : ∀ u : ℝ, (A + u • B).trace = A.trace := fun u ↦ by
    simp [Matrix.trace_add, Matrix.trace_smul, htr]
  have hbranch_pos : ∀ u : ℝ, realEigenBranchPos A B u = c + s u := fun u ↦ by
    simp only [realEigenBranchPos_def, htr_const, c, s]; ring
  have hbranch_neg : ∀ u : ℝ, realEigenBranchNeg A B u = c - s u := fun u ↦ by
    simp only [realEigenBranchNeg_def, htr_const, c, s]; ring
  have hdisc_quad : ∀ u : ℝ, charDiscriminant (A + u • B) = α * u ^ 2 + β * u + γ := fun u ↦ by
    rw [charDiscriminant_def, htr_const, det_add_smul_eq, htr]; dsimp [α, β, γ]; ring
  have hid16 : 16 * ((A * B).trace ^ 2 - 4 * (A * B).det) =
      (β ^ 2 - 4 * α * γ) + 4 * α * A.trace ^ 2 := by
    rw [Matrix.det_mul]; dsimp [α, β, γ]; ring
  have hmem_of_s_eq : ∀ {y : ℝ} {u : ℝ}, s u = |y - c| → y ∈ realEigenvalueSpectrum A B := by
    intro y u hsu
    rw [realEigenvalueSpectrum_eq_range_union]
    rcases le_or_gt c y with hcy | hcy
    · exact Or.inl ⟨u, by rw [hbranch_pos, hsu, abs_of_nonneg (sub_nonneg.mpr hcy)]; ring⟩
    · exact Or.inr ⟨u, by rw [hbranch_neg, hsu, abs_of_neg (sub_neg.mpr hcy)]; ring⟩
  have hsub_of_s_zero : (∀ u : ℝ, s u = 0) → realEigenvalueSpectrum A B ⊆ {c} := by
    intro hsz; rw [realEigenvalueSpectrum_eq_range_union]
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> simp [hbranch_pos, hbranch_neg, hsz]
  rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
  · let M_max : ℝ := (β ^ 2 - 4 * α * γ) / (-4 * α)
    let u_v : ℝ := -β / (2 * α)
    have h4α_pos : 0 < -4 * α := by linarith
    have hquad_compl : ∀ u : ℝ,
        α * u ^ 2 + β * u + γ = α * (u + β / (2 * α)) ^ 2 + M_max := fun u ↦ by
      dsimp [M_max]; field_simp [hα_neg.ne]; ring
    have hdisc_le : ∀ u : ℝ, charDiscriminant (A + u • B) ≤ M_max := fun u ↦ by
      rw [hdisc_quad, hquad_compl]; nlinarith [sq_nonneg (u + β / (2 * α))]
    have hdisc_uv : charDiscriminant (A + u_v • B) = M_max := by
      rw [hdisc_quad, hquad_compl]; dsimp [u_v]; ring_nf
    rcases le_or_gt M_max 0 with hM_le | hM_pos
    · have hs_zero : ∀ u : ℝ, s u = 0 := fun u ↦ by
        simp [s, max_eq_right ((hdisc_le u).trans hM_le)]
      have hrhs_le : (A * B).trace ^ 2 - 4 * (A * B).det ≤ 0 := by
        have hnum_le : β ^ 2 - 4 * α * γ ≤ 0 := by
          have h1 := mul_nonpos_of_nonpos_of_nonneg hM_le h4α_pos.le
          dsimp [M_max] at h1; rwa [div_mul_cancel₀ _ h4α_pos.ne'] at h1
        linarith [hid16, show 4 * α * A.trace ^ 2 ≤ 0 by nlinarith [sq_nonneg A.trace]]
      exact ⟨fun h0 ↦ absurd h0 (not_zero_mem_interior_of_subset_singleton
          (hsub_of_s_zero hs_zero)), fun hrhs ↦ absurd hrhs (not_lt.mpr hrhs_le)⟩
    · let R_max : ℝ := Real.sqrt M_max / 2
      have hR_pos : 0 < R_max := div_pos (Real.sqrt_pos.mpr hM_pos) zero_lt_two
      have hs_uv : s u_v = R_max := by simp [s, R_max, hdisc_uv, max_eq_left hM_pos.le]
      have hspec_eq : realEigenvalueSpectrum A B = Set.Icc (c - R_max) (c + R_max) := by
        refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
        · rw [realEigenvalueSpectrum_eq_range_union]
          rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;>
          · have hs_nonneg : 0 ≤ s u := div_nonneg (Real.sqrt_nonneg _) zero_le_two
            have hs_le : s u ≤ R_max := div_le_div_of_nonneg_right
              (Real.sqrt_le_sqrt (max_le (hdisc_le u) hM_pos.le)) zero_le_two
            simp only [hbranch_pos, hbranch_neg]; exact ⟨by linarith, by linarith⟩
        · have habs_le : |y - c| ≤ R_max := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          obtain ⟨u, hu⟩ := ivt_range_subset hs_cont u₀ u_v
            ⟨by rw [hs_u₀]; exact abs_nonneg _, hs_uv ▸ habs_le⟩
          exact hmem_of_s_eq hu
      rw [hspec_eq, interior_Icc, Set.mem_Ioo]
      have hR_sq : R_max ^ 2 = M_max / 4 := by
        dsimp [R_max]; rw [div_pow, Real.sq_sqrt hM_pos.le]; ring
      refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun hrhs ↦ ?_⟩
      · have hc_sq : c ^ 2 < M_max / 4 := hR_sq ▸ (by nlinarith : c ^ 2 < R_max ^ 2)
        have hmul := (lt_div_iff₀ h4α_pos).mp (show A.trace ^ 2 < M_max by
          dsimp [c] at hc_sq; linarith)
        linarith [hid16]
      · have hM_gt : A.trace ^ 2 < M_max :=
          (lt_div_iff₀ h4α_pos).mpr (by linarith [hid16])
        have hc_sq : c ^ 2 < R_max ^ 2 := by rw [hR_sq]; dsimp [c]; linarith
        exact ⟨by nlinarith [hR_pos], by nlinarith [hR_pos]⟩
  · by_cases hβ : β = 0
    · have hγ_neg : γ < 0 := by simpa [hdisc_quad, hα_zero, hβ] using hu₀
      have hs_zero : ∀ u : ℝ, s u = 0 := fun u ↦ by
        simp [s, hdisc_quad, hα_zero, hβ, max_eq_right hγ_neg.le]
      have hrhs_zero : (A * B).trace ^ 2 - 4 * (A * B).det = 0 := by
        linarith [show 16 * ((A * B).trace ^ 2 - 4 * (A * B).det) = 0 by
          simpa [hα_zero, hβ] using hid16]
      exact ⟨fun h0 ↦ absurd h0 (not_zero_mem_interior_of_subset_singleton
          (hsub_of_s_zero hs_zero)), fun hrhs ↦ absurd hrhs (by rw [hrhs_zero]; exact lt_irrefl 0)⟩
    · have hspec_univ : realEigenvalueSpectrum A B = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ by
          let u₁ : ℝ := ((2 * |y - c|) ^ 2 - γ) / β
          have hdisc_u₁ : charDiscriminant (A + u₁ • B) = (2 * |y - c|) ^ 2 := by
            rw [hdisc_quad, hα_zero]; dsimp [u₁]; field_simp [hβ]; ring
          exact hmem_of_s_eq (u := u₁) (by
            dsimp [s]; rw [hdisc_u₁, max_eq_left (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring)
      have hrhs_pos : 0 < (A * B).trace ^ 2 - 4 * (A * B).det := by
        linarith [show 16 * ((A * B).trace ^ 2 - 4 * (A * B).det) = β ^ 2 by
          simpa [hα_zero] using hid16, sq_pos_of_ne_zero hβ]
      rw [hspec_univ, interior_univ]; exact ⟨fun _ ↦ hrhs_pos, fun _ ↦ Set.mem_univ 0⟩
  · have hspec_univ : realEigenvalueSpectrum A B = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ by
        let q₀ : ℝ := γ - β ^ 2 / (4 * α)
        let u₁ : ℝ := -β / (2 * α) + Real.sqrt ((|q₀| + (2 * |y - c|) ^ 2) / α)
        have hrad_nonneg : 0 ≤ (|q₀| + (2 * |y - c|) ^ 2) / α :=
          div_nonneg (by positivity) hα_pos.le
        have hdisc_u₁ : (2 * |y - c|) ^ 2 ≤ charDiscriminant (A + u₁ • B) := by
          have hcompl : charDiscriminant (A + u₁ • B) = α * (u₁ + β / (2 * α)) ^ 2 + q₀ := by
            rw [hdisc_quad]; dsimp [q₀]; field_simp [hα_pos.ne']; ring
          have hsq : α * (u₁ + β / (2 * α)) ^ 2 = |q₀| + (2 * |y - c|) ^ 2 := by
            rw [show u₁ + β / (2 * α) = Real.sqrt ((|q₀| + (2 * |y - c|) ^ 2) / α) by
              dsimp [u₁]; ring, Real.sq_sqrt hrad_nonneg, mul_div_cancel₀ _ hα_pos.ne']
          rw [hcompl, hsq]; linarith [neg_abs_le q₀]
        have hs_u₁ : |y - c| ≤ s u₁ := by
          have h1 := Real.sqrt_le_sqrt (hdisc_u₁.trans (le_max_left _ 0))
          rw [Real.sqrt_sq (by positivity)] at h1; dsimp [s]; linarith
        obtain ⟨u, hu⟩ := ivt_range_subset hs_cont u₀ u₁
          ⟨by rw [hs_u₀]; exact abs_nonneg _, hs_u₁⟩
        exact hmem_of_s_eq hu
    have hrhs_pos : 0 < (A * B).trace ^ 2 - 4 * (A * B).det := by
      have hu₀_quad : α * u₀ ^ 2 + β * u₀ + γ < 0 := by rwa [← hdisc_quad]
      have hdisc_pos : 0 < β ^ 2 - 4 * α * γ := by
        nlinarith [mul_neg_of_pos_of_neg (show 0 < 4 * α by linarith) hu₀_quad,
          sq_nonneg (2 * α * u₀ + β)]
      linarith [hid16, (by positivity : 0 ≤ 4 * α * A.trace ^ 2)]
    rw [hspec_univ, interior_univ]; exact ⟨fun _ ↦ hrhs_pos, fun _ ↦ Set.mem_univ 0⟩

/-! ### 3. Planar Colonius–Kliemann controllability engine on $\mathbb{R}^2 \setminus \{0\}$ -/

private lemma addSubmonoid_eq_top_of_Ioo_and_pos_neg (H : AddSubmonoid ℝ)
    (hIoo : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ (H : Set ℝ))
    (hpos : ∃ p : ℝ, 0 < p ∧ p ∈ H) (hneg : ∃ q : ℝ, q < 0 ∧ q ∈ H) :
    ∀ x : ℝ, x ∈ H := by
  rcases hIoo with ⟨a, b, hab, hsub_ab⟩
  rcases hpos with ⟨p, hp_pos, hpH⟩
  rcases hneg with ⟨q, hq_neg, hqH⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((-a + 1) / p)
  have hNp : -a + 1 < (N : ℝ) * p := (div_lt_iff₀ hp_pos).mp hN
  let a' : ℝ := a + (N : ℝ) * p
  let b' : ℝ := b + (N : ℝ) * p
  have ha'_pos : 0 < a' := by dsimp [a']; linarith
  have hab' : a' < b' := by dsimp [a', b']; linarith
  have hsub_a'b' : Set.Ioo a' b' ⊆ (H : Set ℝ) := fun y hy ↦ by
    have hy_sub : y - (N : ℝ) * p ∈ H :=
      hsub_ab ⟨by dsimp [a'] at hy; linarith [hy.1], by dsimp [b'] at hy; linarith [hy.2]⟩
    have hNp_mem : (N : ℝ) * p ∈ H := by simpa [nsmul_eq_mul] using H.nsmul_mem hpH N
    simpa using H.add_mem hy_sub hNp_mem
  have hmult : ∀ k : ℕ, Set.Ioo (((k : ℝ) + 1) * a') (((k : ℝ) + 1) * b') ⊆ (H : Set ℝ) := by
    intro k; induction k with
    | zero => simpa using hsub_a'b'
    | succ k ih =>
      intro y hy
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      set L : ℝ := max a' (y - ((k : ℝ) + 1) * b')
      set R : ℝ := min b' (y - ((k : ℝ) + 1) * a')
      have hLR : L < R := by
        refine max_lt (lt_min hab' ?_) (lt_min ?_ ?_)
        · push_cast at hy; linarith [hy.1]
        · push_cast at hy; linarith [hy.2]
        · nlinarith
      have hy₂ : (L + R) / 2 ∈ Set.Ioo a' b' :=
        ⟨by linarith [le_max_left a' (y - ((k : ℝ) + 1) * b')],
         by linarith [min_le_left b' (y - ((k : ℝ) + 1) * a')]⟩
      have hy₁ : y - (L + R) / 2 ∈ Set.Ioo (((k : ℝ) + 1) * a') (((k : ℝ) + 1) * b') :=
        ⟨by linarith [min_le_right b' (y - ((k : ℝ) + 1) * a')],
         by linarith [le_max_right a' (y - ((k : ℝ) + 1) * b')]⟩
      simpa using H.add_mem (ih hy₁) (hsub_a'b' hy₂)
  obtain ⟨K, hK⟩ := exists_nat_gt (a' / (b' - a'))
  have hK_gap : a' < (K : ℝ) * (b' - a') := (div_lt_iff₀ (sub_pos.mpr hab')).mp hK
  have hray_step : ∀ d : ℕ,
      Set.Ioo (((K : ℝ) + 1) * a') ((((K + d : ℕ) : ℝ) + 1) * b') ⊆ (H : Set ℝ) := by
    intro d; induction d with
    | zero => simpa using hmult K
    | succ d ih =>
      intro z hz
      by_cases hlt : z < ((((K + d : ℕ) : ℝ) + 1) * b')
      · exact ih ⟨hz.1, hlt⟩
      · have hoverlap : ((((K + (d + 1) : ℕ) : ℝ) + 1) * a') <
            ((((K + d : ℕ) : ℝ) + 1) * b') := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d, sub_pos.mpr hab']
        exact hmult (K + (d + 1)) ⟨hoverlap.trans_le (not_lt.mp hlt), hz.2⟩
  have hIoi : Set.Ioi (((K : ℝ) + 1) * a') ⊆ (H : Set ℝ) := fun z hz ↦ by
    have hb'_pos : 0 < b' := ha'_pos.trans hab'
    obtain ⟨d, hd⟩ := exists_nat_gt ((z - ((K : ℝ) + 1) * b') / b')
    have hzd : z < ((((K + d : ℕ) : ℝ) + 1) * b') := by
      have h1 := (div_lt_iff₀ hb'_pos).mp hd; push_cast; linarith
    exact hray_step d ⟨hz, hzd⟩
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt ((((K : ℝ) + 1) * a' - x) / (-q))
  have hmq : ((K : ℝ) + 1) * a' - x < (m : ℝ) * (-q) :=
    (div_lt_iff₀ (neg_pos.mpr hq_neg)).mp hm
  have hx_shift : x - (m : ℝ) * q ∈ H := hIoi (show ((K : ℝ) + 1) * a' < x - (m : ℝ) * q by
    linarith)
  have hmq_mem : (m : ℝ) * q ∈ H := by simpa [nsmul_eq_mul] using H.nsmul_mem hqH m
  simpa using H.add_mem hx_shift hmq_mem

private lemma conj_add_smul (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (u : ℝ) :
    U⁻¹.val * A * U.val + u • (U⁻¹.val * B * U.val) = U⁻¹.val * (A + u • B) * U.val := by
  simp [Matrix.mul_add, Matrix.add_mul]

private lemma satisfiesLARC_conj_units_priv (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hLARC : SatisfiesLARC A B) :
    SatisfiesLARC (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val) := by
  let A' := U⁻¹.val * A * U.val
  let B' := U⁻¹.val * B * U.val
  let K : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    { carrier := {X | U⁻¹.val * X * U.val ∈ systemLieAlgebra A' B'}
      add_mem' := fun {X Y} hX hY ↦ by
        rw [Set.mem_ofPred_eq, Matrix.mul_add, Matrix.add_mul]
        exact (systemLieAlgebra A' B').add_mem hX hY
      zero_mem' := by simp [(systemLieAlgebra A' B').zero_mem]
      smul_mem' := fun r {X} hX ↦ by
        rw [Set.mem_ofPred_eq, Matrix.mul_smul, Matrix.smul_mul]
        exact (systemLieAlgebra A' B').smul_mem r hX
      lie_mem' := fun {X Y} hX hY ↦ by
        have hcomm : U⁻¹.val * ⁅X, Y⁆ * U.val =
            ⁅U⁻¹.val * X * U.val, U⁻¹.val * Y * U.val⁆ := by
          simp only [LieRing.of_associative_ring_bracket, Matrix.mul_sub, Matrix.sub_mul]
          congr 1 <;> simp [mul_assoc]
        rw [Set.mem_ofPred_eq, hcomm]
        exact (systemLieAlgebra A' B').lie_mem hX hY }
  have hle : systemLieAlgebra A B ≤ K := by
    rw [systemLieAlgebra_def, LieSubalgebra.lieSpan_le]
    rintro _ ⟨u, rfl⟩
    change U⁻¹.val * (A + u • B) * U.val ∈ systemLieAlgebra A' B'
    rw [← conj_add_smul]; exact mem_systemLieAlgebra_add_smul A' B' u
  rw [satisfiesLARC_iff_eq_top] at hLARC ⊢
  intro x hx
  have hUx : U.val *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    simpa [Matrix.mulVec_mulVec] using congrArg (U⁻¹.val *ᵥ ·) h0)
  rw [eq_top_iff]
  intro y _
  have hUy_mem : U.val *ᵥ y ∈ lieEvalSubspace A B (U.val *ᵥ x) := by
    rw [hLARC (U.val *ᵥ x) hUx]; trivial
  obtain ⟨M, hM, hMy⟩ := mem_lieEvalSubspace_iff.mp hUy_mem
  refine mem_lieEvalSubspace_iff.mpr ⟨U⁻¹.val * M * U.val, hle hM, ?_⟩
  simpa [Matrix.mulVec_mulVec, mul_assoc] using congrArg (U⁻¹.val *ᵥ ·) hMy

private lemma limsup_coe_eq_of_tendsto_sub_zero {f g : ℝ → ℝ}
    (hsub : Tendsto (fun t ↦ g t - f t) atTop (𝓝 0)) :
    Filter.limsup (fun t ↦ (g t : EReal)) atTop =
      Filter.limsup (fun t ↦ (f t : EReal)) atTop := by
  have hle : ∀ {a b : ℝ → ℝ}, Tendsto (fun t ↦ b t - a t) atTop (𝓝 0) →
      Filter.limsup (fun t ↦ (b t : EReal)) atTop ≤
        Filter.limsup (fun t ↦ (a t : EReal)) atTop := by
    intro a b hab
    refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    obtain ⟨w₁, hzw₁, hw₁⟩ := exists_between hz
    obtain ⟨w₂, hw₁w₂, hw₂⟩ := exists_between hw₁
    induction w₁ using EReal.rec with
    | bot => exact absurd hzw₁ not_lt_bot
    | top => exact absurd hw₁w₂ not_top_lt
    | coe r₁ =>
      induction w₂ using EReal.rec with
      | bot => exact absurd hw₁w₂ not_lt_bot
      | top => exact absurd hw₂ not_top_lt
      | coe r₂ =>
        have hr : r₁ < r₂ := EReal.coe_lt_coe_iff.mp hw₁w₂
        have hev_a : ∀ᶠ t in atTop, (a t : EReal) < (r₁ : EReal) :=
          Filter.eventually_lt_of_limsup_lt hzw₁
        have hev_sub : ∀ᶠ t in atTop, b t - a t < r₂ - r₁ :=
          (tendsto_order.mp hab).2 (r₂ - r₁) (sub_pos.mpr hr)
        have hev_b : ∀ᶠ t in atTop, (b t : EReal) ≤ (r₂ : EReal) := by
          filter_upwards [hev_a, hev_sub] with t hat hst
          have hat' : a t < r₁ := EReal.coe_lt_coe_iff.mp hat
          exact EReal.coe_le_coe_iff.mpr (by linarith)
        exact (Filter.limsup_le_of_le (by isBoundedDefault) hev_b).trans hw₂.le
  exact le_antisymm (hle hsub) (hle (by simpa using hsub.neg))

private lemma lyapunovSpectrum_conj_units (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    lyapunovSpectrum (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val) = lyapunovSpectrum A B := by
  have hsub : ∀ (V : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (X Y : Matrix (Fin 2) (Fin 2) ℝ),
      lyapunovSpectrum X Y ⊆ lyapunovSpectrum (V⁻¹.val * X * V.val) (V⁻¹.val * Y * V.val) := by
    rintro V X Y μ ⟨u, hu, x, hx, hexp⟩
    let X' : Matrix (Fin 2) (Fin 2) ℝ := V⁻¹.val * X * V.val
    let Y' : Matrix (Fin 2) (Fin 2) ℝ := V⁻¹.val * Y * V.val
    let x' : Fin 2 → ℝ := V⁻¹.val *ᵥ x
    have hx' : x' ≠ 0 := fun h0 ↦ hx (by
      simpa [x', Matrix.mulVec_mulVec] using congrArg (V.val *ᵥ ·) h0)
    have htraj' : IsBilinearTrajectory X' Y' u x'
        (fun t ↦ V⁻¹.val *ᵥ bilinearTrajectory X Y u x t) := by
      have hbt := isBilinearTrajectory_bilinearTrajectory X Y hu x
      refine ⟨by simp [x', hbt.1], continuous_const.matrix_mulVec hbt.2.1,
        fun a b c hc t ht ↦ ?_⟩
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hφ := hasDerivAt_pi.mp (hbt.2.2 a b c hc t ht)
      have hsum := ((hφ 0).const_mul (V⁻¹.val i 0)).add ((hφ 1).const_mul (V⁻¹.val i 1))
      have hfun : (fun s ↦ (V⁻¹.val *ᵥ bilinearTrajectory X Y u x s) i) = fun s ↦
          V⁻¹.val i 0 * bilinearTrajectory X Y u x s 0 +
            V⁻¹.val i 1 * bilinearTrajectory X Y u x s 1 := by
        funext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hfun]
      refine hsum.congr_deriv ?_
      have hmat : (X' + c • Y') *ᵥ (V⁻¹.val *ᵥ bilinearTrajectory X Y u x t) =
          V⁻¹.val *ᵥ ((X + c • Y) *ᵥ bilinearTrajectory X Y u x t) := by
        dsimp [X', Y']; rw [conj_add_smul]; simp [Matrix.mulVec_mulVec, mul_assoc]
      rw [hmat]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hφ_eq : bilinearTrajectory X' Y' u x' =
        fun t ↦ V⁻¹.val *ᵥ bilinearTrajectory X Y u x t :=
      (eq_bilinearTrajectory_of_isBilinearTrajectory hu htraj').symm
    refine ⟨u, hu, x', hx', ?_⟩
    rw [lyapunovExponent_def]
    have hsub_tendsto : Tendsto (fun t : ℝ ↦
        Real.log (euclidNorm (bilinearTrajectory X' Y' u x' t)) / t -
          Real.log (euclidNorm (bilinearTrajectory X Y u x t)) / t) atTop (𝓝 0) := by
      have hlow : ∀ᶠ t : ℝ in atTop,
          Real.log (frobeniusUpper V.val)⁻¹ / t ≤
            Real.log (euclidNorm (bilinearTrajectory X' Y' u x' t)) / t -
              Real.log (euclidNorm (bilinearTrajectory X Y u x t)) / t := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        let φt := bilinearTrajectory X Y u x t
        have hφt_ne : φt ≠ 0 := (bilinearTrajectory_ne_zero_iff X Y u x t).mpr hx
        have hφt_pos : 0 < euclidNorm φt := euclidNorm_pos_iff.mpr hφt_ne
        have hφt'_eq : bilinearTrajectory X' Y' u x' t = V⁻¹.val *ᵥ φt := congrFun hφ_eq t
        have hφt'_pos : 0 < euclidNorm (bilinearTrajectory X' Y' u x' t) :=
          euclidNorm_pos_iff.mpr ((bilinearTrajectory_ne_zero_iff X' Y' u x' t).mpr hx')
        have hmul_le : (frobeniusUpper V.val)⁻¹ * euclidNorm φt ≤
            euclidNorm (bilinearTrajectory X' Y' u x' t) := by
          have h1 : euclidNorm φt ≤
              frobeniusUpper V.val * euclidNorm (bilinearTrajectory X' Y' u x' t) := by
            have hback : V.val *ᵥ bilinearTrajectory X' Y' u x' t = φt := by
              rw [hφt'_eq]; simp [Matrix.mulVec_mulVec]
            simpa [hback] using
              euclidNorm_mulVec_le_frobeniusUpper V.val (bilinearTrajectory X' Y' u x' t)
          rw [show (frobeniusUpper V.val)⁻¹ * euclidNorm φt =
            euclidNorm φt / frobeniusUpper V.val by ring]
          exact (div_le_iff₀ (frobeniusUpper_pos V.val)).mpr (by linarith)
        have hlog_le : Real.log (frobeniusUpper V.val)⁻¹ + Real.log (euclidNorm φt) ≤
            Real.log (euclidNorm (bilinearTrajectory X' Y' u x' t)) := by
          rw [← Real.log_mul (inv_pos.mpr (frobeniusUpper_pos V.val)).ne' hφt_pos.ne']
          exact Real.log_le_log (mul_pos (inv_pos.mpr (frobeniusUpper_pos V.val)) hφt_pos) hmul_le
        have hdiv_le := div_le_div_of_nonneg_right hlog_le ht.le
        rw [add_div] at hdiv_le; dsimp [φt] at hdiv_le; linarith
      have hhigh : ∀ᶠ t : ℝ in atTop,
          Real.log (euclidNorm (bilinearTrajectory X' Y' u x' t)) / t -
            Real.log (euclidNorm (bilinearTrajectory X Y u x t)) / t ≤
              Real.log (frobeniusUpper V⁻¹.val) / t := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        let φt := bilinearTrajectory X Y u x t
        have hφt_ne : φt ≠ 0 := (bilinearTrajectory_ne_zero_iff X Y u x t).mpr hx
        have hφt_pos : 0 < euclidNorm φt := euclidNorm_pos_iff.mpr hφt_ne
        have hφt'_eq : bilinearTrajectory X' Y' u x' t = V⁻¹.val *ᵥ φt := congrFun hφ_eq t
        have hφt'_pos : 0 < euclidNorm (bilinearTrajectory X' Y' u x' t) :=
          euclidNorm_pos_iff.mpr ((bilinearTrajectory_ne_zero_iff X' Y' u x' t).mpr hx')
        have hmul_le : euclidNorm (bilinearTrajectory X' Y' u x' t) ≤
            frobeniusUpper V⁻¹.val * euclidNorm φt := by
          rw [hφt'_eq]; exact euclidNorm_mulVec_le_frobeniusUpper V⁻¹.val φt
        have hlog_le : Real.log (euclidNorm (bilinearTrajectory X' Y' u x' t)) ≤
            Real.log (frobeniusUpper V⁻¹.val) + Real.log (euclidNorm φt) := by
          rw [← Real.log_mul (frobeniusUpper_pos V⁻¹.val).ne' hφt_pos.ne']
          exact Real.log_le_log hφt'_pos hmul_le
        have hdiv_le := div_le_div_of_nonneg_right hlog_le ht.le
        rw [add_div] at hdiv_le; dsimp [φt] at hdiv_le; linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_id.const_div_atTop (Real.log (frobeniusUpper V.val)⁻¹))
        (by simpa using tendsto_id.const_div_atTop (Real.log (frobeniusUpper V⁻¹.val)))
        hlow hhigh
    exact (limsup_coe_eq_of_tendsto_sub_zero hsub_tendsto).trans hexp
  refine Set.Subset.antisymm ?_ (hsub U A B)
  have hback := hsub U⁻¹ (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val)
  simpa [mul_assoc] using hback

private lemma isControllableOnNonzero_of_conj_units_priv (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hctrl : IsControllableOnNonzero (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val)) :
    IsControllableOnNonzero A B := by
  let A' := U⁻¹.val * A * U.val
  let B' := U⁻¹.val * B * U.val
  have hsub : ∀ G' ∈ forwardPropagatorSubmonoid A' B',
      U.val * G' * U⁻¹.val ∈ forwardPropagatorSubmonoid A B := fun G' hG' ↦
    Submonoid.closure_induction
      (fun _ ⟨s, hs, c, hEq⟩ ↦ by
        have hcancel : U.val * (s • (A' + c • B')) * U⁻¹.val = s • (A + c • B) := by
          dsimp [A', B']
          rw [conj_add_smul]
          simp [mul_assoc]
        rw [← hEq, ← Matrix.exp_units_conj U (s • (A' + c • B')), hcancel]
        exact exp_smul_mem_forwardPropagatorSubmonoid hs c)
      (by simp)
      (fun X Y _ _ hX hY ↦ by
        rw [show U.val * (X * Y) * U⁻¹.val = (U.val * X * U⁻¹.val) * (U.val * Y * U⁻¹.val) by
          simp [mul_assoc]]
        exact (forwardPropagatorSubmonoid A B).mul_mem hX hY)
      hG'
  rw [isControllableOnNonzero_iff_forwardPropagatorSubmonoid] at hctrl ⊢
  intro x₀ y hx₀ hy
  have hx₀' : U⁻¹.val *ᵥ x₀ ≠ 0 := fun h0 ↦ hx₀ (by
    simpa [Matrix.mulVec_mulVec] using congrArg (U.val *ᵥ ·) h0)
  have hy' : U⁻¹.val *ᵥ y ≠ 0 := fun h0 ↦ hy (by
    simpa [Matrix.mulVec_mulVec] using congrArg (U.val *ᵥ ·) h0)
  obtain ⟨G', hG', hG'xy⟩ := hctrl (U⁻¹.val *ᵥ x₀) (U⁻¹.val *ᵥ y) hx₀' hy'
  refine ⟨U.val * G' * U⁻¹.val, hsub G' hG', ?_⟩
  simpa [Matrix.mulVec_mulVec, mul_assoc] using congrArg (U.val *ᵥ ·) hG'xy

private lemma exists_add_smul_not_mem_span_of_larc {A B M₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : SatisfiesLARC A B) :
    ∃ u₁ : ℝ, A + u₁ • B ∉ Submodule.span ℝ {M₀} := by
  by_contra hall; push Not at hall
  have hA : A ∈ Submodule.span ℝ {M₀} := by simpa using hall 0
  have hB : B ∈ Submodule.span ℝ {M₀} := by
    simpa using (Submodule.span ℝ {M₀}).sub_mem (hall 1) hA
  let K : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    { Submodule.span ℝ {M₀} with
      lie_mem' := fun {X Y} hX hY ↦ by
        rcases Submodule.mem_span_singleton.mp hX with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hY with ⟨b, rfl⟩
        rw [show ⁅a • M₀, b • M₀⁆ = 0 by
          simp only [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm a b, sub_self]]
        exact (Submodule.span ℝ {M₀}).zero_mem }
  have hle_sub : (systemLieAlgebra A B).toSubmodule ≤ Submodule.span ℝ {M₀} := by
    rw [systemLieAlgebra_eq_lieSpan_pair]
    refine (LieSubalgebra.lieSpan_le (K := K)).mpr fun X hX ↦ ?_
    rcases Set.mem_insert_iff.mp hX with rfl | hXB
    · exact hA
    · rw [Set.mem_singleton_iff.mp hXB]; exact hB
  let e₀ : Fin 2 → ℝ := ![1, 0]
  have heval_le : lieEvalSubspace A B e₀ ≤ Submodule.span ℝ {M₀ *ᵥ e₀} := by
    rw [lieEvalSubspace_def]
    refine (Submodule.map_mono hle_sub).trans ?_
    rw [Submodule.map_span, Set.image_singleton]; rfl
  have hfin_le : Module.finrank ℝ (lieEvalSubspace A B e₀) ≤ 1 :=
    (Submodule.finrank_mono heval_le).trans (finrank_span_le_card {M₀ *ᵥ e₀} |>.trans (by simp))
  have hfin2 := hLARC e₀ (fun h ↦ one_ne_zero (congrFun h 0))
  omega

private lemma exists_unit_vec_det_colPair_ne_zero {N : Matrix (Fin 2) (Fin 2) ℝ} {σ ω : ℝ}
    (hω : 0 < ω) (hN : N ∉ Submodule.span ℝ {rotScaleMatrix σ ω}) :
    ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 = 1 ∧
      (colPair (N *ᵥ w) (rotScaleMatrix σ ω *ᵥ w)).det ≠ 0 := by
  let M₀ := rotScaleMatrix σ ω
  by_cases h10 : (colPair (N *ᵥ ![1, 0]) (M₀ *ᵥ ![1, 0])).det ≠ 0
  · exact ⟨![1, 0], by simp, h10⟩
  by_cases h01 : (colPair (N *ᵥ ![0, 1]) (M₀ *ᵥ ![0, 1])).det ≠ 0
  · exact ⟨![0, 1], by simp, h01⟩
  by_cases h11 : (colPair (N *ᵥ ![1, 1]) (M₀ *ᵥ ![1, 1])).det ≠ 0
  · let r : ℝ := (Real.sqrt 2)⁻¹
    have hr2 : r ^ 2 = 1 / 2 := by dsimp [r]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    refine ⟨![r, r], by simp [hr2]; norm_num, ?_⟩
    have hsmul : (![r, r] : Fin 2 → ℝ) = r • ![1, 1] := by ext i; fin_cases i <;> simp
    have hdet_r : (colPair (N *ᵥ (r • ![1, 1])) (M₀ *ᵥ (r • ![1, 1]))).det =
        r ^ 2 * (colPair (N *ᵥ ![1, 1]) (M₀ *ᵥ ![1, 1])).det := by
      simp only [Matrix.mulVec_smul, det_colPair, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul, hdet_r, hr2]; exact mul_ne_zero (by norm_num) h11
  push Not at h10 h01 h11; exfalso
  have hd1 : N 0 0 * ω - σ * N 1 0 = 0 := by
    simpa [M₀, rotScaleMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h10
  have hd2 : N 0 1 * σ + ω * N 1 1 = 0 := by
    simpa [M₀, rotScaleMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h01
  have hd3 : (N 0 0 + N 0 1) * (ω + σ) - (σ - ω) * (N 1 0 + N 1 1) = 0 := by
    simp [M₀, rotScaleMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h11; linarith
  have heqA : σ * (N 0 0 - N 1 1) + ω * (N 0 1 + N 1 0) = 0 := by
    linear_combination hd3 - hd1 - hd2
  have heqB : ω * (N 0 0 - N 1 1) - σ * (N 0 1 + N 1 0) = 0 := by
    linear_combination hd1 - hd2
  have hσω_pos : 0 < σ ^ 2 + ω ^ 2 := by positivity
  have hdiag : N 0 0 = N 1 1 := by
    linarith [(mul_eq_zero.mp (show (σ ^ 2 + ω ^ 2) * (N 0 0 - N 1 1) = 0 by
      linear_combination σ * heqA + ω * heqB)).resolve_left hσω_pos.ne']
  have hoff : N 0 1 = -N 1 0 := by
    linarith [(mul_eq_zero.mp (show (σ ^ 2 + ω ^ 2) * (N 0 1 + N 1 0) = 0 by
      linear_combination ω * heqA - σ * heqB)).resolve_left hσω_pos.ne']
  apply hN; rw [Submodule.mem_span_singleton]; refine ⟨N 1 0 / ω, ?_⟩
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, rotScaleMatrix_def, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp [hω.ne']; linear_combination -hd1
  · field_simp [hω.ne']; linear_combination -hoff
  · exact div_mul_cancel₀ _ hω.ne'
  · field_simp [hω.ne']; linear_combination ω * hdiag - hd1

private lemma cos_sin_arctan_div {z : Fin 2 → ℝ} (hz0 : 0 < z 0) :
    Real.cos (Real.arctan (z 1 / z 0)) = z 0 / euclidNorm z ∧
      Real.sin (Real.arctan (z 1 / z 0)) = z 1 / euclidNorm z := by
  have hz_ne : z ≠ 0 := fun h ↦ hz0.ne' (congrFun h 0)
  have hnorm_pos : 0 < euclidNorm z := euclidNorm_pos_iff.mpr hz_ne
  have hsqrt : Real.sqrt (1 + (z 1 / z 0) ^ 2) = euclidNorm z / z 0 := by
    rw [show 1 + (z 1 / z 0) ^ 2 = (euclidNorm z / z 0) ^ 2 by
      rw [div_pow, div_pow, euclidNorm_sq]; field_simp [hz0.ne'],
      Real.sqrt_sq (div_nonneg hnorm_pos.le hz0.le)]
  exact ⟨by rw [Real.cos_arctan, hsqrt, one_div_div],
    by rw [Real.sin_arctan, hsqrt, div_div_div_cancel_right₀ hz0.ne']⟩

private lemma exists_angle_of_unit_vec {s : Fin 2 → ℝ} (hs : s 0 ^ 2 + s 1 ^ 2 = 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 2 * Real.pi ∧ Real.cos α = s 0 ∧ Real.sin α = s 1 := by
  have hnorm : euclidNorm s = 1 := by rw [euclidNorm_def, hs, Real.sqrt_one]
  rcases lt_trichotomy (s 0) 0 with hs0_neg | hs0_zero | hs0_pos
  · have hnorm_neg : euclidNorm (-s) = 1 := by rw [euclidNorm_def]; simp [hs]
    have ⟨hcos, hsin⟩ := cos_sin_arctan_div (z := -s) (neg_pos.mpr hs0_neg)
    simp only [Pi.neg_apply, neg_div_neg_eq, hnorm_neg, div_one] at hcos hsin
    refine ⟨Real.arctan (s 1 / s 0) + Real.pi,
      by linarith [Real.neg_pi_div_two_lt_arctan (s 1 / s 0), Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two (s 1 / s 0), Real.pi_pos],
      by rw [Real.cos_add_pi, hcos, neg_neg], by rw [Real.sin_add_pi, hsin, neg_neg]⟩
  · have hs1_sq : s 1 ^ 2 = 1 := by rw [hs0_zero] at hs; linarith
    rcases sq_eq_one_iff.mp hs1_sq with hs1 | hs1
    · exact ⟨Real.pi / 2, by positivity, by linarith [Real.pi_pos],
        by simp [hs0_zero], by simp [hs1]⟩
    · exact ⟨Real.pi / 2 + Real.pi, by positivity, by linarith [Real.pi_pos],
        by rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, hs0_zero],
        by rw [Real.sin_add_pi, Real.sin_pi_div_two, hs1]⟩
  · have ⟨hcos, hsin⟩ := cos_sin_arctan_div hs0_pos
    rw [hnorm, div_one] at hcos hsin
    let θ := Real.arctan (s 1 / s 0)
    rcases le_or_gt 0 θ with hθ | hθ
    · exact ⟨θ, hθ, by linarith [Real.arctan_lt_pi_div_two (s 1 / s 0), Real.pi_pos], hcos, hsin⟩
    · exact ⟨θ + 2 * Real.pi, by linarith [Real.neg_pi_div_two_lt_arctan (s 1 / s 0), Real.pi_pos],
        by linarith, by rw [Real.cos_add_two_pi, hcos], by rw [Real.sin_add_two_pi, hsin]⟩

private lemma exists_exp_rotScaleMatrix_pos_ray_spec {σ ω : ℝ} (hω : 0 < ω)
    {v y : Fin 2 → ℝ} (hv : v ≠ 0) (hy : y ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 * Real.pi / ω ∧
      NormedSpace.exp (t • rotScaleMatrix σ ω) *ᵥ v =
        (euclidNorm v * Real.exp (σ * t) / euclidNorm y) • y := by
  have hv_pos : 0 < euclidNorm v := euclidNorm_pos_iff.mpr hv
  have hy_pos : 0 < euclidNorm y := euclidNorm_pos_iff.mpr hy
  let sv : Fin 2 → ℝ := (euclidNorm v)⁻¹ • v
  let sy : Fin 2 → ℝ := (euclidNorm y)⁻¹ • y
  have hsv : sv 0 ^ 2 + sv 1 ^ 2 = 1 := by
    dsimp [sv]; field_simp [hv_pos.ne']; linarith [euclidNorm_sq v]
  have hsy : sy 0 ^ 2 + sy 1 ^ 2 = 1 := by
    dsimp [sy]; field_simp [hy_pos.ne']; linarith [euclidNorm_sq y]
  obtain ⟨αv, hαv0, hαv2, hcos_v, hsin_v⟩ := exists_angle_of_unit_vec hsv
  obtain ⟨αy, hαy0, hαy2, hcos_y, hsin_y⟩ := exists_angle_of_unit_vec hsy
  let Δα : ℝ := if αv ≤ αy then αy - αv else αy - αv + 2 * Real.pi
  have hΔα_nonneg : 0 ≤ Δα := by dsimp [Δα]; split_ifs <;> linarith
  have hΔα_le : Δα ≤ 2 * Real.pi := by dsimp [Δα]; split_ifs <;> linarith
  have hcos_Δ : Real.cos (Δα + αv) = sy 0 := by
    dsimp [Δα]; split_ifs
    · rw [sub_add_cancel, hcos_y]
    · rw [show αy - αv + 2 * Real.pi + αv = αy + 2 * Real.pi by ring,
        Real.cos_add_two_pi, hcos_y]
  have hsin_Δ : Real.sin (Δα + αv) = sy 1 := by
    dsimp [Δα]; split_ifs
    · rw [sub_add_cancel, hsin_y]
    · rw [show αy - αv + 2 * Real.pi + αv = αy + 2 * Real.pi by ring,
        Real.sin_add_two_pi, hsin_y]
  let t : ℝ := Δα / ω
  have hωt : ω * t = Δα := mul_div_cancel₀ Δα hω.ne'
  have hrot_sv : Matrix.of ![![Real.cos (ω * t), -Real.sin (ω * t)],
      ![Real.sin (ω * t), Real.cos (ω * t)]] *ᵥ sv = sy := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hωt, ← hcos_v, ← hsin_v]
    exact ⟨by rw [← hcos_Δ, Real.cos_add]; ring, by rw [← hsin_Δ, Real.sin_add]⟩
  refine ⟨t, div_nonneg hΔα_nonneg hω.le, div_le_div_of_nonneg_right hΔα_le hω.le, ?_⟩
  conv_lhs => rw [show v = euclidNorm v • sv by simp [sv, smul_smul, hv_pos.ne']]
  rw [Matrix.mulVec_smul, exp_smul_rotScaleMatrix, Matrix.smul_mulVec, hrot_sv]
  ext i; simp only [sy, Pi.smul_apply, smul_eq_mul]; field_simp [hy_pos.ne']

private lemma exists_exp_rotScaleMatrix_pos_ray {σ ω : ℝ} (hω : 0 < ω)
    {v y : Fin 2 → ℝ} (hv : v ≠ 0) (hy : y ≠ 0) :
    ∃ t ≥ (0 : ℝ), ∃ c > (0 : ℝ), NormedSpace.exp (t • rotScaleMatrix σ ω) *ᵥ v = c • y := by
  obtain ⟨t, ht0, _, heq⟩ := exists_exp_rotScaleMatrix_pos_ray_spec (σ := σ) hω hv hy
  have hv_pos : 0 < euclidNorm v := euclidNorm_pos_iff.mpr hv
  have hy_pos : 0 < euclidNorm y := euclidNorm_pos_iff.mpr hy
  exact ⟨t, ht0, euclidNorm v * Real.exp (σ * t) / euclidNorm y, by positivity, heq⟩

private def radialLogSubmonoid (A B : Matrix (Fin 2) (Fin 2) ℝ) : AddSubmonoid ℝ where
  carrier := {L : ℝ | ∃ G ∈ forwardPropagatorSubmonoid A B, G *ᵥ ![1, 0] = Real.exp L • ![1, 0]}
  zero_mem' := ⟨1, (forwardPropagatorSubmonoid A B).one_mem, by simp⟩
  add_mem' := fun {L₁ L₂} ⟨G₁, hG₁, h₁⟩ ⟨G₂, hG₂, h₂⟩ ↦
    ⟨G₁ * G₂, (forwardPropagatorSubmonoid A B).mul_mem hG₁ hG₂, by
      rw [← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_smul, h₁, smul_smul, Real.exp_add,
        mul_comm (Real.exp L₂) (Real.exp L₁)]⟩

private lemma exists_Ioo_subset_radialLogSubmonoid {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {u_rot u₁ σ ω : ℝ} (hω : 0 < ω) (hM₀ : A + u_rot • B = rotScaleMatrix σ ω)
    (hdet : (colPair ((A + u₁ • B) *ᵥ ![1, 0]) (rotScaleMatrix σ ω *ᵥ ![1, 0])).det ≠ 0) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ (radialLogSubmonoid A B : Set ℝ) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := A + u₁ • B
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let z : ℝ → Fin 2 → ℝ := bilinearTrajectory A B (Function.const ℝ u₁) e₀
  have hz_traj := isBilinearTrajectory_bilinearTrajectory A B (const_mem_admissibleControls u₁) e₀
  have hz0_eq : z 0 = e₀ := hz_traj.1
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (N *ᵥ z s) s := fun s ↦
    hz_traj.2.2 (s - 1) (s + 1) u₁ (fun _ _ ↦ rfl) s ⟨by linarith, by linarith⟩
  have hopen : IsOpen {s : ℝ | 0 < z s 0} :=
    isOpen_lt continuous_const ((continuous_apply 0).comp hz_traj.2.1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (by simp [hz0_eq, e₀] :
    (0 : ℝ) ∈ {s : ℝ | 0 < z s 0}))
  let θ : ℝ → ℝ := fun s ↦ Real.arctan (z s 1 / z s 0)
  let t : ℝ → ℝ := fun s ↦ (2 * Real.pi - θ s) / ω
  let h : ℝ → ℝ := fun s ↦ σ * t s + Real.log (euclidNorm (z s))
  have hz0_pos_on : ∀ s ∈ Set.Icc 0 (ε / 2), 0 < z s 0 := fun s hs ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
  have hh_mem : ∀ s ∈ Set.Icc 0 (ε / 2), h s ∈ radialLogSubmonoid A B := fun s hs ↦ by
    have hz0s : 0 < z s 0 := hz0_pos_on s hs
    have hnorm_pos : 0 < euclidNorm (z s) :=
      euclidNorm_pos_iff.mpr fun h0 ↦ hz0s.ne' (congrFun h0 0)
    have ht_nonneg : 0 ≤ t s := div_nonneg
      (by linarith [Real.arctan_lt_pi_div_two (z s 1 / z s 0), Real.pi_pos]) hω.le
    refine ⟨NormedSpace.exp (t s • (A + u_rot • B)) * NormedSpace.exp (s • (A + u₁ • B)),
      (forwardPropagatorSubmonoid A B).mul_mem
        (exp_smul_mem_forwardPropagatorSubmonoid (A := A) (B := B) ht_nonneg u_rot)
        (exp_smul_mem_forwardPropagatorSubmonoid (A := A) (B := B) hs.1 u₁), ?_⟩
    have hzs_exp : NormedSpace.exp (s • (A + u₁ • B)) *ᵥ e₀ = z s := by
      simp [z, bilinearTrajectory_const]
    have hωt : ω * t s = 2 * Real.pi - θ s := mul_div_cancel₀ _ hω.ne'
    have ⟨hcos_θ, hsin_θ⟩ := cos_sin_arctan_div hz0s
    have hcos_t : Real.cos (ω * t s) = z s 0 / euclidNorm (z s) := by
      rw [hωt, show 2 * Real.pi - θ s = -θ s + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, hcos_θ]
    have hsin_t : Real.sin (ω * t s) = -(z s 1 / euclidNorm (z s)) := by
      rw [hωt, show 2 * Real.pi - θ s = -θ s + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, hsin_θ]
    rw [← Matrix.mulVec_mulVec, hzs_exp, hM₀, exp_smul_rotScaleMatrix, Matrix.smul_mulVec,
      funext_iff, Fin.forall_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      mul_one, mul_zero, hcos_t, hsin_t]
    refine ⟨?_, by ring⟩
    have hrad : z s 0 / euclidNorm (z s) * z s 0 + - -(z s 1 / euclidNorm (z s)) * z s 1 =
        euclidNorm (z s) := by
      field_simp [hnorm_pos.ne']; linarith [euclidNorm_sq (z s)]
    dsimp [h]; rw [hrad, Real.exp_add, Real.exp_log hnorm_pos]
  have hh_cont : ContinuousOn h (Set.Icc 0 (ε / 2)) := by
    have hz0_cont : ContinuousOn (fun s ↦ z s 0) (Set.Icc 0 (ε / 2)) :=
      ((continuous_apply 0).comp hz_traj.2.1).continuousOn
    have hz1_cont : ContinuousOn (fun s ↦ z s 1) (Set.Icc 0 (ε / 2)) :=
      ((continuous_apply 1).comp hz_traj.2.1).continuousOn
    have hθ_cont : ContinuousOn θ (Set.Icc 0 (ε / 2)) :=
      Real.continuous_arctan.comp_continuousOn
        (hz1_cont.div hz0_cont fun s hs ↦ (hz0_pos_on s hs).ne')
    have hnorm_cont : Continuous (fun s ↦ euclidNorm (z s)) :=
      Real.continuous_sqrt.comp ((((continuous_apply 0).comp hz_traj.2.1).pow 2).add
        (((continuous_apply 1).comp hz_traj.2.1).pow 2))
    exact (continuousOn_const.mul ((continuousOn_const.sub hθ_cont).div_const ω)).add
      (Real.continuousOn_log.comp hnorm_cont.continuousOn fun s hs ↦
        (euclidNorm_pos_iff.mpr fun h0 ↦ (hz0_pos_on s hs).ne' (congrFun h0 0)).ne')
  let D₀ : ℝ := (colPair (N *ᵥ e₀) (rotScaleMatrix σ ω *ᵥ e₀)).det
  have hD₀_eq : D₀ = N 0 0 * ω - σ * N 1 0 := by
    simp [D₀, e₀, rotScaleMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hh_deriv : HasDerivAt h (D₀ / ω) 0 := by
    have hz_pi := hasDerivAt_pi.mp (hz_deriv 0)
    have hd0 : HasDerivAt (fun s ↦ z s 0) (N 0 0) 0 := by
      simpa [hz0_eq, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz_pi 0
    have hd1 : HasDerivAt (fun s ↦ z s 1) (N 1 0) 0 := by
      simpa [hz0_eq, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz_pi 1
    have hz00 : z 0 0 = 1 := by simp [hz0_eq, e₀]
    have hz01 : z 0 1 = 0 := by simp [hz0_eq, e₀]
    have hd_quot : HasDerivAt (fun s ↦ z s 1 / z s 0) (N 1 0) 0 :=
      (hd1.div hd0 (by rw [hz00]; exact one_ne_zero)).congr_deriv (by rw [hz00, hz01]; ring)
    have hd_θ : HasDerivAt θ (N 1 0) 0 := by
      have h1 := (Real.hasDerivAt_arctan (z 0 1 / z 0 0)).comp 0 hd_quot
      exact h1.congr_deriv (by rw [hz00, hz01]; norm_num)
    have hd_t : HasDerivAt t (-N 1 0 / ω) 0 :=
      (((hasDerivAt_const 0 (2 * Real.pi)).sub hd_θ).div_const ω).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun s ↦ z s 0 ^ 2 + z s 1 ^ 2) (2 * N 0 0) 0 :=
      ((hd0.pow 2).add (hd1.pow 2)).congr_deriv (by rw [hz00, hz01]; ring)
    have hsq0 : z 0 0 ^ 2 + z 0 1 ^ 2 = 1 := by rw [hz00, hz01]; norm_num
    have hd_norm : HasDerivAt (fun s ↦ euclidNorm (z s)) (N 0 0) 0 :=
      (hd_sq.sqrt (by rw [hsq0]; exact one_ne_zero)).congr_deriv
        (by rw [hsq0, Real.sqrt_one]; ring)
    have hnorm0 : euclidNorm (z 0) = 1 := by simp [euclidNorm_def, hz00, hz01]
    have hd_log : HasDerivAt (fun s ↦ Real.log (euclidNorm (z s))) (N 0 0) 0 := by
      have h1 := (Real.hasDerivAt_log (by rw [hnorm0]; exact one_ne_zero)).comp 0 hd_norm
      exact h1.congr_deriv (by rw [hnorm0]; ring)
    refine ((hd_t.const_mul σ).add hd_log).congr_deriv ?_
    rw [hD₀_eq]; field_simp [hω.ne']; ring
  have hex_ne : ∃ s₁ ∈ Set.Icc 0 (ε / 2), h s₁ ≠ h 0 := by
    by_contra hall; push Not at hall
    have hd_const : HasDerivWithinAt h 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Ici 0) (h 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhdsGE (half_pos hε)) hall)
        (hall 0 ⟨le_rfl, by positivity⟩)
    have hclm := (uniqueDiffOn_Ici (0 : ℝ)).eq Set.self_mem_Ici
      hh_deriv.hasDerivWithinAt hd_const
    have heq0 : D₀ / ω = 0 := by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hclm
    exact div_ne_zero hdet hω.ne' heq0
  rcases hex_ne with ⟨s₁, hs₁, hne⟩
  have hs₁_sub : Set.Icc 0 s₁ ⊆ Set.Icc 0 (ε / 2) := Set.Icc_subset_Icc_right hs₁.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨h s₁, h 0, hlt, (Set.Ioo_subset_Icc_self.trans
      (intermediate_value_Icc' hs₁.1 (hh_cont.mono hs₁_sub))).trans
        (Set.image_subset_iff.mpr fun s hs ↦ hh_mem s (hs₁_sub hs))⟩
  · exact ⟨h 0, h s₁, hgt, (Set.Ioo_subset_Icc_self.trans
      (intermediate_value_Icc hs₁.1 (hh_cont.mono hs₁_sub))).trans
        (Set.image_subset_iff.mpr fun s hs ↦ hh_mem s (hs₁_sub hs))⟩

private lemma exists_pos_and_neg_mem_radialLogSubmonoid_of_lyapunov {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {u_rot σ ω : ℝ} (hω : 0 < ω) (hM₀ : A + u_rot • B = rotScaleMatrix σ ω)
    (h0 : 0 ∈ interior (lyapunovSpectrum A B)) :
    (∃ p : ℝ, 0 < p ∧ p ∈ radialLogSubmonoid A B) ∧
      (∃ q : ℝ, q < 0 ∧ q ∈ radialLogSubmonoid A B) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hloop : ∀ {u : ℝ → ℝ}, u ∈ admissibleControls → ∀ {x : Fin 2 → ℝ}, x ≠ 0 →
      ∃ c₁ > (0 : ℝ), ∀ {T : ℝ}, 0 ≤ T →
        ∃ t₂ : ℝ, 0 ≤ t₂ ∧ t₂ ≤ 2 * Real.pi / ω ∧
          Real.log c₁ + σ * t₂ + Real.log (euclidNorm (bilinearTrajectory A B u x T)) ∈
            radialLogSubmonoid A B := by
    intro u hu x hx
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have he₀_norm : euclidNorm e₀ = 1 := by simp [euclidNorm_def, e₀]
    obtain ⟨t₁, ht₁, c₁, hc₁, halign1⟩ := exists_exp_rotScaleMatrix_pos_ray (σ := σ) hω he₀ hx
    refine ⟨c₁, hc₁, fun {T} hT ↦ ?_⟩
    let φT : Fin 2 → ℝ := bilinearTrajectory A B u x T
    have hφT_ne : φT ≠ 0 := (bilinearTrajectory_ne_zero_iff A B u x T).mpr hx
    have hφT_pos : 0 < euclidNorm φT := euclidNorm_pos_iff.mpr hφT_ne
    obtain ⟨t₂, ht₂, ht₂_le, halign2⟩ :=
      exists_exp_rotScaleMatrix_pos_ray_spec (σ := σ) hω hφT_ne he₀
    refine ⟨t₂, ht₂, ht₂_le,
      NormedSpace.exp (t₂ • (A + u_rot • B)) *
        (bilinearPropagator A B u T * NormedSpace.exp (t₁ • (A + u_rot • B))), ?_, ?_⟩
    · exact (forwardPropagatorSubmonoid A B).mul_mem
        (exp_smul_mem_forwardPropagatorSubmonoid (A := A) (B := B) ht₂ u_rot)
        ((forwardPropagatorSubmonoid A B).mul_mem
          ((mem_forwardPropagatorSubmonoid_iff A B _).mpr ⟨u, hu, T, hT, rfl⟩)
          (exp_smul_mem_forwardPropagatorSubmonoid (A := A) (B := B) ht₁ u_rot))
    · change (NormedSpace.exp (t₂ • (A + u_rot • B)) *
            (bilinearPropagator A B u T * NormedSpace.exp (t₁ • (A + u_rot • B)))) *ᵥ e₀ =
          Real.exp (Real.log c₁ + σ * t₂ + Real.log (euclidNorm φT)) • e₀
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM₀, halign1, Matrix.mulVec_smul,
        ← bilinearTrajectory_def, Matrix.mulVec_smul, halign2, smul_smul, he₀_norm, div_one,
        Real.exp_add, Real.exp_add, Real.exp_log hc₁, Real.exp_log hφT_pos,
        show c₁ * (euclidNorm φT * Real.exp (σ * t₂)) =
          c₁ * Real.exp (σ * t₂) * euclidNorm φT by ring]
  have hmem_pos : δ / 2 ∈ lyapunovSpectrum A B := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hmem_neg : -(δ / 2) ∈ lyapunovSpectrum A B := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu, x, hx, hexp⟩ := hmem_pos
    obtain ⟨c₁, _, hstep⟩ := hloop hu hx
    let B_low : ℝ := Real.log c₁ - |σ| * (2 * Real.pi / ω)
    have hlt_lim : ((δ / 4 : ℝ) : EReal) < lyapunovExponent A B u x := by
      rw [hexp]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt_lim
    obtain ⟨T, hT_ge, hT_lt⟩ := Filter.frequently_atTop.mp hfreq
      (max 1 ((|B_low| + 1) / (δ / 4)))
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT_ge)
    have hT_bound : (|B_low| + 1) / (δ / 4) ≤ T := (le_max_right _ _).trans hT_ge
    obtain ⟨t₂, ht₂, ht₂_le, hL_mem⟩ := hstep hT_pos.le
    have hlog_div : δ / 4 < Real.log (euclidNorm (bilinearTrajectory A B u x T)) / T :=
      EReal.coe_lt_coe_iff.mp hT_lt
    have hlog_gt : (δ / 4) * T < Real.log (euclidNorm (bilinearTrajectory A B u x T)) :=
      (lt_div_iff₀ hT_pos).mp hlog_div
    have hprod_ge : |B_low| + 1 ≤ (δ / 4) * T := by
      have h1 := (div_le_iff₀ (by positivity : 0 < δ / 4)).mp hT_bound
      linarith [mul_comm (δ / 4) T]
    have hσt₂_low : -(|σ| * (2 * Real.pi / ω)) ≤ σ * t₂ := by
      have h1 : -|σ| * t₂ ≤ σ * t₂ := mul_le_mul_of_nonneg_right (neg_abs_le σ) ht₂
      have h2 : |σ| * t₂ ≤ |σ| * (2 * Real.pi / ω) :=
        mul_le_mul_of_nonneg_left ht₂_le (abs_nonneg σ)
      linarith
    refine ⟨Real.log c₁ + σ * t₂ + Real.log (euclidNorm (bilinearTrajectory A B u x T)),
      ?_, hL_mem⟩
    have : 1 ≤ Real.log c₁ + σ * t₂ + Real.log (euclidNorm (bilinearTrajectory A B u x T)) := by
      dsimp [B_low] at hprod_ge
      linarith [neg_abs_le B_low]
    linarith
  · obtain ⟨u, hu, x, hx, hexp⟩ := hmem_neg
    obtain ⟨c₁, _, hstep⟩ := hloop hu hx
    let B_high : ℝ := Real.log c₁ + |σ| * (2 * Real.pi / ω)
    have hlim_lt : lyapunovExponent A B u x < ((-(δ / 4) : ℝ) : EReal) := by
      rw [hexp]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlim_lt)
    let T : ℝ := max (max N 1) ((|B_high| + 1) / (δ / 4))
    have hT_N : N ≤ T := (le_max_left _ _).trans (le_max_left _ _)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one
      ((le_max_right _ _).trans (le_max_left _ _))
    have hT_bound : (|B_high| + 1) / (δ / 4) ≤ T := le_max_right _ _
    obtain ⟨t₂, ht₂, ht₂_le, hL_mem⟩ := hstep hT_pos.le
    have hlog_div : Real.log (euclidNorm (bilinearTrajectory A B u x T)) / T < -(δ / 4) :=
      EReal.coe_lt_coe_iff.mp (hN T hT_N)
    have hlog_lt : Real.log (euclidNorm (bilinearTrajectory A B u x T)) < -(δ / 4) * T :=
      (div_lt_iff₀ hT_pos).mp hlog_div
    have hprod_ge : |B_high| + 1 ≤ (δ / 4) * T := by
      have h1 := (div_le_iff₀ (by positivity : 0 < δ / 4)).mp hT_bound
      linarith [mul_comm (δ / 4) T]
    have hσt₂_high : σ * t₂ ≤ |σ| * (2 * Real.pi / ω) :=
      (mul_le_mul_of_nonneg_right (le_abs_self σ) ht₂).trans
        (mul_le_mul_of_nonneg_left ht₂_le (abs_nonneg σ))
    refine ⟨Real.log c₁ + σ * t₂ + Real.log (euclidNorm (bilinearTrajectory A B u x T)),
      ?_, hL_mem⟩
    have : Real.log c₁ + σ * t₂ + Real.log (euclidNorm (bilinearTrajectory A B u x T)) ≤ -1 := by
      dsimp [B_high] at hprod_ge
      linarith [le_abs_self B_high]
    linarith

/-- Planar Colonius–Kliemann controllability theorem on $\mathbb{R}^2 \setminus \{0\}$
under the Lyapunov spectrum interior condition: if the bilinear system $\dot{x} = (A + u B) x$
satisfies the Lie algebra rank condition, admits some $u \in \mathbb{R}$ with negative
characteristic discriminant, and satisfies $0 \in \mathrm{int}(\Sigma_{Ly})$, then it is globally
controllable on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior_lyapunovSpectrum
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : SatisfiesLARC A B) (hΔ : ∃ u : ℝ, charDiscriminant (A + u • B) < 0)
    (h0 : 0 ∈ interior (lyapunovSpectrum A B)) :
    IsControllableOnNonzero A B := by
  rcases hΔ with ⟨u_rot, hu_rot⟩
  obtain ⟨P, hP⟩ := exists_units_conj_rotScaleMatrix (M := A + u_rot • B) hu_rot
  let σ : ℝ := (A + u_rot • B).trace / 2
  let ω : ℝ := Real.sqrt (-((A + u_rot • B).trace ^ 2 - 4 * (A + u_rot • B).det)) / 2
  have hω : 0 < ω := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hu_rot)) zero_lt_two
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹.val * A * P.val
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹.val * B * P.val
  have hM₁ : A₁ + u_rot • B₁ = rotScaleMatrix σ ω := by rw [conj_add_smul]; exact hP
  have hLARC₁ : SatisfiesLARC A₁ B₁ := satisfiesLARC_conj_units_priv P hLARC
  have h0₁ : 0 ∈ interior (lyapunovSpectrum A₁ B₁) := by
    rwa [lyapunovSpectrum_conj_units]
  refine isControllableOnNonzero_of_conj_units_priv P ?_
  obtain ⟨u₁, hu₁⟩ := exists_add_smul_not_mem_span_of_larc (M₀ := rotScaleMatrix σ ω) hLARC₁
  obtain ⟨w, hw_unit, hw_det⟩ := exists_unit_vec_det_colPair_ne_zero hω hu₁
  let Qmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![w 0, -w 1], ![w 1, w 0]]
  have hQdet : Qmat.det = 1 := by simp [Qmat, Matrix.det_fin_two]; linear_combination hw_unit
  let Q : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ((Matrix.isUnit_iff_isUnit_det Qmat).mpr (hQdet ▸ isUnit_one)).unit
  have hQval : Q.val = Qmat := rfl
  have hQcomm : rotScaleMatrix σ ω * Qmat = Qmat * rotScaleMatrix σ ω := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotScaleMatrix_def, Qmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hQ_rot : Q⁻¹.val * rotScaleMatrix σ ω * Q.val = rotScaleMatrix σ ω := by
    rw [mul_assoc, hQval, hQcomm, ← hQval, ← mul_assoc, Units.inv_mul, one_mul]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Q⁻¹.val * A₁ * Q.val
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Q⁻¹.val * B₁ * Q.val
  have hM₂ : A₂ + u_rot • B₂ = rotScaleMatrix σ ω := by rw [conj_add_smul, hM₁, hQ_rot]
  have h0₂ : 0 ∈ interior (lyapunovSpectrum A₂ B₂) := by
    rwa [lyapunovSpectrum_conj_units]
  refine isControllableOnNonzero_of_conj_units_priv Q ?_
  have hdet₂ : (colPair ((A₂ + u₁ • B₂) *ᵥ ![1, 0]) (rotScaleMatrix σ ω *ᵥ ![1, 0])).det ≠ 0 := by
    have hQe0 : Q.val *ᵥ (![1, 0] : Fin 2 → ℝ) = w := by
      ext i; fin_cases i <;> simp [hQval, Qmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcol_mul : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, ∀ a b : Fin 2 → ℝ,
        colPair (X *ᵥ a) (X *ᵥ b) = X * colPair a b := fun X a b ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [colPair_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (A₂ + u₁ • B₂) *ᵥ (![1, 0] : Fin 2 → ℝ) = Q⁻¹.val *ᵥ ((A₁ + u₁ • B₁) *ᵥ w) := by
      rw [conj_add_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQe0]
    have h2 : rotScaleMatrix σ ω *ᵥ (![1, 0] : Fin 2 → ℝ) =
        Q⁻¹.val *ᵥ (rotScaleMatrix σ ω *ᵥ w) := by
      conv_lhs => rw [← hQ_rot]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQe0]
    have hQinv_det : Q⁻¹.val.det ≠ 0 := by
      have hm := Matrix.det_mul Q⁻¹.val Q.val
      rw [Units.inv_mul, Matrix.det_one, hQval, hQdet, mul_one] at hm
      exact hm ▸ one_ne_zero
    rw [h1, h2, hcol_mul, Matrix.det_mul]
    exact mul_ne_zero hQinv_det hw_det
  have hIoo := exists_Ioo_subset_radialLogSubmonoid hω hM₂ hdet₂
  have ⟨hpos, hneg⟩ := exists_pos_and_neg_mem_radialLogSubmonoid_of_lyapunov hω hM₂ h0₂
  have hall_H := addSubmonoid_eq_top_of_Ioo_and_pos_neg (radialLogSubmonoid A₂ B₂) hIoo hpos hneg
  rw [isControllableOnNonzero_iff_forwardPropagatorSubmonoid]
  intro x₀ y hx₀ hy
  let e₀ : Fin 2 → ℝ := ![1, 0]
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  obtain ⟨t₁, ht₁, c₁, hc₁, halign1⟩ := exists_exp_rotScaleMatrix_pos_ray (σ := σ) hω hx₀ he₀
  obtain ⟨t₂, ht₂, c₂, hc₂, halign2⟩ := exists_exp_rotScaleMatrix_pos_ray (σ := σ) hω he₀ hy
  obtain ⟨G₀, hG₀, hG₀_eq⟩ := hall_H (-Real.log (c₁ * c₂))
  refine ⟨NormedSpace.exp (t₂ • (A₂ + u_rot • B₂)) *
      (G₀ * NormedSpace.exp (t₁ • (A₂ + u_rot • B₂))),
    (forwardPropagatorSubmonoid A₂ B₂).mul_mem
      (exp_smul_mem_forwardPropagatorSubmonoid (A := A₂) (B := B₂) ht₂ u_rot)
      ((forwardPropagatorSubmonoid A₂ B₂).mul_mem hG₀
        (exp_smul_mem_forwardPropagatorSubmonoid (A := A₂) (B := B₂) ht₁ u_rot)), ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM₂, halign1, Matrix.mulVec_smul,
    show G₀ *ᵥ e₀ = Real.exp (-Real.log (c₁ * c₂)) • e₀ from hG₀_eq,
    Matrix.mulVec_smul, Matrix.mulVec_smul, halign2, smul_smul, smul_smul]
  have hcoeff : c₁ * Real.exp (-Real.log (c₁ * c₂)) * c₂ = 1 := by
    rw [Real.exp_neg, Real.exp_log (mul_pos hc₁ hc₂)]; field_simp [hc₁.ne', hc₂.ne']
  rw [hcoeff, one_smul]

/-- Planar Colonius–Kliemann controllability theorem on $\mathbb{R}^2 \setminus \{0\}$: if the
bilinear system $\dot{x} = (A + u B) x$ satisfies the Lie algebra rank condition, admits some
$u \in \mathbb{R}$ with negative characteristic discriminant, and satisfies
$0 \in \mathrm{int}(\Sigma_{Re})$, then it is globally controllable on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : SatisfiesLARC A B) (hΔ : ∃ u : ℝ, charDiscriminant (A + u • B) < 0)
    (h0 : 0 ∈ interior (realEigenvalueSpectrum A B)) :
    IsControllableOnNonzero A B :=
  isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior_lyapunovSpectrum
    hLARC hΔ (interior_mono (realEigenvalueSpectrum_subset_lyapunovSpectrum A B) h0)

end Papers.arxiv_2506_02428
