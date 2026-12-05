module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Nazerian, Sahand Tangerami,
   Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino, "Extreme vulnerability to
   intruder attacks destabilizes network dynamics", arXiv:2502.08552 (v5),
   https://arxiv.org/abs/2502.08552. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08552.Basic
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.LogarithmicNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transverse Reactivity of Stable and Unstable Consensus Dynamics

This module formalizes the linear-system and transverse consensus reactivity results of
Nazerian et al., *Extreme vulnerability to intruder attacks destabilizes network dynamics*
(`arXiv:2502.08552v5`, Methods IV.A), under standard Lean axioms:

- Equivalence of `Matrix.reactivity` with the maximum eigenvalue of `symPart`, its Rayleigh
  quotient characterization, attainment by a unit eigenvector of `symPart`, the instantaneous
  norm growth rate identity along linear ODE trajectories, and the Hurwitz stability equivalence
  `isHurwitzStable_iff_spectralAbscissa_lt_zero'`.
- Theorem 8: the spectral-abscissa-to-reactivity bound `M.spectralAbscissa ≤ M.reactivity`, the
  symmetric equality criterion, and a concrete $3 \times 3$ counterexample showing that
  coincidence of left and right eigenvectors for the unique dominant eigenvalue does not suffice
  for equality.
- Remark 3: the transverse consensus matrix `transverseMatrix V L = Vᵀ * L * V`, equilibrium of the
  consensus manifold, derivation of the transverse ODE, the centered-norm identity, and the
  characteristic polynomial and spectral relation
  $\sigma(L) = \sigma(V^\top L V) \cup \{0\}$.
- Proposition 9 and Corollary 10: the identity `algConn L = -(-transverseMatrix V L).reactivity`,
  the transverse bound `(-transverseMatrix V L).spectralAbscissa ≤ -algConn L`, and the exact
  characterization `V * transverseMatrix V L * Vᵀ = L ↔ IsBalanced L` together with a directed
  $2 \times 2$ unbalanced Laplacian counterexample.
-/

public section

namespace Papers.arxiv_2502_08552

open Matrix
open scoped BigOperators InnerProductSpace

section ReactivityAndLinearODE

variable {ι : Type*}

private lemma dotProduct_self_nonneg [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_self_pos [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg x) fun h0 ↦ hx ?_
  ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_self_nonneg (x j))).mp h0.symm i (Finset.mem_univ i))

private lemma norm_sq_toLp_two [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [star_trivial]

private lemma inner_toEuclideanLin_eq_dotProduct [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (M *ᵥ x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, star_trivial] using dotProduct_comm (M *ᵥ x) x

private lemma isHermitian_maxEigenvalue_congr [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h
  rfl

/-- For a real square matrix on a nonempty finite index type, `Matrix.reactivity` equals the
largest eigenvalue of its symmetric part. -/
theorem reactivity_eq_maxEigenvalue_symPart [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    M.reactivity = (isHermitian_symPart M).maxEigenvalue := by
  set hS := isHermitian_symPart M
  apply le_antisymm
  · obtain ⟨x, hx1, hxeq⟩ := Matrix.exists_norm_one_re_inner_eq_reactivity M
    have hdot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      have h := norm_sq_toLp_two x.ofLp
      simpa [hx1] using h.symm
    have hinner : x.ofLp ⬝ᵥ (symPart M *ᵥ x.ofLp) = M.reactivity := by
      rw [dotProduct_symPart_mulVec, ← inner_toEuclideanLin_eq_dotProduct M x.ofLp]
      simpa using hxeq
    have hle := hS.dotProduct_le_maxEigenvalue_mul x.ofLp
    rwa [hinner, hdot, mul_one] at hle
  · obtain ⟨k, hk⟩ := hS.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : EuclideanSpace ℝ ι := hS.eigenvectorBasis k
    have hv1 : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 k
    have hvdot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h := norm_sq_toLp_two v.ofLp
      simpa [hv1] using h.symm
    have heig : symPart M *ᵥ v.ofLp = hS.eigenvalues k • v.ofLp := by
      simpa [v] using hS.mulVec_eigenvectorBasis k
    have hval : RCLike.re ⟪v, M.toEuclideanLin v⟫_ℝ = hS.maxEigenvalue := by
      have hre : RCLike.re ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
        simpa using inner_toEuclideanLin_eq_dotProduct M v.ofLp
      rw [hre, ← dotProduct_symPart_mulVec, heig, dotProduct_smul, smul_eq_mul, hvdot, mul_one, hk]
    have hle := Matrix.re_inner_le_reactivity M v
    rwa [hval, hv1, one_pow, mul_one] at hle

/-- The reactivity of a real square matrix is attained by a unit eigenvector of its symmetric
part associated with the maximum eigenvalue. -/
theorem exists_eigenvector_symPart_eq_reactivity [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ symPart M *ᵥ v = M.reactivity • v ∧
      v ⬝ᵥ (symPart M *ᵥ v) = M.reactivity := by
  set hS := isHermitian_symPart M
  obtain ⟨k, hk⟩ := hS.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : ι → ℝ := (hS.eigenvectorBasis k : EuclideanSpace ℝ ι).ofLp
  have hv1 : v ⬝ᵥ v = 1 := by
    have hnorm : ‖hS.eigenvectorBasis k‖ = 1 := hS.eigenvectorBasis.orthonormal.1 k
    have h := norm_sq_toLp_two v
    simpa [v, hnorm] using h.symm
  have heig : symPart M *ᵥ v = M.reactivity • v := by
    rw [reactivity_eq_maxEigenvalue_symPart, ← hk]
    simpa [v] using hS.mulVec_eigenvectorBasis k
  refine ⟨v, hv1, heig, ?_⟩
  rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]

/-- Rayleigh quotient characterization of `Matrix.reactivity` over nonzero real vectors. -/
theorem reactivity_eq_sSup_rayleigh [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    M.reactivity =
      sSup ((fun x : ι → ℝ ↦ (x ⬝ᵥ (symPart M *ᵥ x)) / (x ⬝ᵥ x)) '' {x : ι → ℝ | x ≠ 0}) := by
  obtain ⟨v, hv1, _, hvval⟩ := exists_eigenvector_symPart_eq_reactivity M
  have hvne : v ≠ 0 := by
    intro h0
    simp [h0] at hv1
  have hne : ((fun x : ι → ℝ ↦ (x ⬝ᵥ (symPart M *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x : ι → ℝ | x ≠ 0}).Nonempty := ⟨_, v, hvne, rfl⟩
  have hle_all : ∀ r ∈ (fun x : ι → ℝ ↦ (x ⬝ᵥ (symPart M *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x : ι → ℝ | x ≠ 0}, r ≤ M.reactivity := by
    rintro _ ⟨x, hxne, rfl⟩
    have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hxne
    rw [div_le_iff₀ hpos, reactivity_eq_maxEigenvalue_symPart]
    exact (isHermitian_symPart M).dotProduct_le_maxEigenvalue_mul x
  have hbdd : BddAbove ((fun x : ι → ℝ ↦ (x ⬝ᵥ (symPart M *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x : ι → ℝ | x ≠ 0}) := ⟨M.reactivity, hle_all⟩
  apply le_antisymm
  · refine le_csSup hbdd ⟨v, hvne, ?_⟩
    dsimp only
    rw [hvval, hv1, div_one]
  · exact csSup_le hne hle_all

/-- Along a trajectory of the linear ODE $\dot{x} = M x$, the Euclidean norm
$t \mapsto \sqrt{x(t) \cdot x(t)}$ is differentiable at every nonzero point with derivative
$(x(t)^\top \mathrm{symPart}(M) x(t)) / \sqrt{x(t) \cdot x(t)}$. -/
theorem hasDerivAt_norm_of_linear_ode [Fintype ι] {M : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (M *ᵥ x t) t) (hxt : x t ≠ 0) :
    HasDerivAt (fun s ↦ Real.sqrt (x s ⬝ᵥ x s))
      ((x t ⬝ᵥ (symPart M *ᵥ x t)) / Real.sqrt (x t ⬝ᵥ x t)) t := by
  have hcoord : ∀ i : ι, HasDerivAt (fun s ↦ x s i * x s i)
      ((M *ᵥ x t) i * x t i + x t i * (M *ᵥ x t) i) t := fun i ↦
    (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hx i)
  have hsum : HasDerivAt (fun s ↦ x s ⬝ᵥ x s)
      (∑ i : ι, ((M *ᵥ x t) i * x t i + x t i * (M *ᵥ x t) i)) t := by
    simpa [dotProduct] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hderiv_eq :
      (∑ i : ι, ((M *ᵥ x t) i * x t i + x t i * (M *ᵥ x t) i)) =
        2 * (x t ⬝ᵥ (symPart M *ᵥ x t)) := by
    rw [dotProduct_symPart_mulVec, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, (M *ᵥ x t) i * x t i) = x t ⬝ᵥ (M *ᵥ x t) :=
      dotProduct_comm (M *ᵥ x t) (x t)
    have h2 : (∑ i : ι, x t i * (M *ᵥ x t) i) = x t ⬝ᵥ (M *ᵥ x t) := rfl
    rw [h1, h2]
    ring
  rw [hderiv_eq] at hsum
  have hpos : 0 < x t ⬝ᵥ x t := dotProduct_self_pos hxt
  have hsqrt := hsum.sqrt hpos.ne'
  have hfrac :
      (2 * (x t ⬝ᵥ (symPart M *ᵥ x t))) / (2 * Real.sqrt (x t ⬝ᵥ x t)) =
        (x t ⬝ᵥ (symPart M *ᵥ x t)) / Real.sqrt (x t ⬝ᵥ x t) := by
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rwa [hfrac] at hsqrt

/-- The instantaneous relative growth rate of the Euclidean norm along $\dot{x} = M x$ equals the
Rayleigh quotient of the symmetric part of `M`. -/
theorem inst_growth_rate_eq_rayleigh [Fintype ι] {M : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (M *ᵥ x t) t) (hxt : x t ≠ 0) :
    (Real.sqrt (x t ⬝ᵥ x t))⁻¹ * deriv (fun s ↦ Real.sqrt (x s ⬝ᵥ x s)) t =
      (x t ⬝ᵥ (symPart M *ᵥ x t)) / (x t ⬝ᵥ x t) := by
  have hd := (hasDerivAt_norm_of_linear_ode hx hxt).deriv
  have hnn : 0 ≤ x t ⬝ᵥ x t := dotProduct_self_nonneg (x t)
  rw [hd, div_eq_mul_inv, mul_left_comm, ← mul_inv, Real.mul_self_sqrt hnn, div_eq_mul_inv,
    mul_comm]

/-- The instantaneous relative growth rate of the Euclidean norm along $\dot{x} = M x$ is bounded
above by `M.reactivity`. -/
theorem inst_growth_rate_le_reactivity [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (M *ᵥ x t) t) (hxt : x t ≠ 0) :
    (Real.sqrt (x t ⬝ᵥ x t))⁻¹ * deriv (fun s ↦ Real.sqrt (x s ⬝ᵥ x s)) t ≤ M.reactivity := by
  rw [inst_growth_rate_eq_rayleigh hx hxt, div_le_iff₀ (dotProduct_self_pos hxt),
    reactivity_eq_maxEigenvalue_symPart]
  exact (isHermitian_symPart M).dotProduct_le_maxEigenvalue_mul (x t)

/-- Hurwitz stability of a real square matrix is equivalent to strict negativity of its spectral
abscissa. -/
theorem isHurwitzStable_iff_spectralAbscissa_lt_zero' [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    M.IsHurwitzStable ↔ M.spectralAbscissa < 0 :=
  Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero M

end ReactivityAndLinearODE

section SpectralAbscissaVsReactivity

variable {ι : Type*}

private lemma ofReal_mem_spectrum_of_mulVec_eq [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v : ι → ℝ} {r : ℝ} (hv : v ≠ 0) (heig : M *ᵥ v = r • v) :
    (r : ℂ) ∈ spectrum ℂ M.toComplex := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  let vC : ι → ℂ := fun i ↦ (v i : ℂ)
  have hzero : ((r : ℂ) • (1 : Matrix ι ι ℂ) - M.toComplex) *ᵥ vC = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    have hi : (M *ᵥ v) i = r * v i := congr_fun heig i
    have hcast : (M.toComplex *ᵥ vC) i = ((M *ᵥ v) i : ℂ) := by
      simp [vC, Matrix.mulVec, dotProduct]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hcast, hi,
      Complex.ofReal_mul, vC, sub_self]
  have hvC_zero : vC = 0 := by
    calc
      vC = (1 : Matrix ι ι ℂ) *ᵥ vC := (Matrix.one_mulVec vC).symm
      _ = (u.inv * ((r : ℂ) • (1 : Matrix ι ι ℂ) - M.toComplex)) *ᵥ vC := by
        rw [← hu, u.inv_val]
      _ = u.inv *ᵥ (((r : ℂ) • (1 : Matrix ι ι ℂ) - M.toComplex) *ᵥ vC) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  apply hv
  ext i
  exact Complex.ofReal_eq_zero.mp (congr_fun hvC_zero i)

/-- The spectral abscissa of any real square matrix on a nonempty finite index type is bounded
above by its reactivity. -/
theorem theorem_1_spectralAbscissa_le_reactivity [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    M.spectralAbscissa ≤ M.reactivity :=
  Matrix.spectralAbscissa_le_reactivity M

/-- Any matrix with strictly positive spectral abscissa has strictly positive reactivity. -/
theorem reactivity_pos_of_spectralAbscissa_pos [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : 0 < M.spectralAbscissa) :
    0 < M.reactivity :=
  lt_of_lt_of_le hM (theorem_1_spectralAbscissa_le_reactivity M)

/-- For a symmetric real matrix, the spectral abscissa and the reactivity coincide. -/
theorem spectralAbscissa_eq_reactivity_of_isSymm [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.spectralAbscissa = M.reactivity := by
  apply le_antisymm (theorem_1_spectralAbscissa_le_reactivity M)
  obtain ⟨v, hv1, heig, _⟩ := exists_eigenvector_symPart_eq_reactivity M
  rw [symPart_eq_self_of_isSymm hM] at heig
  have hvne : v ≠ 0 := by
    intro h0
    simp [h0] at hv1
  have hmem : (M.reactivity : ℂ) ∈ spectrum ℂ M.toComplex :=
    ofReal_mem_spectrum_of_mulVec_eq hvne heig
  simpa using Matrix.re_le_spectralAbscissa hmem

/-- Counterexample matrix showing that coinciding left and right eigenvectors for the unique
dominant eigenvalue do not imply equality of spectral abscissa and reactivity. -/
def erratum1Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, 0, 0], ![0, 0, 10], ![0, 0, 0]]

lemma erratum1Matrix_def :
    erratum1Matrix = ![![2, 0, 0], ![0, 0, 10], ![0, 0, 0]] := by rfl

/-- The characteristic polynomial of `erratum1Matrix` is $(X - 2) X^2$. -/
theorem erratum1Matrix_charpoly :
    erratum1Matrix.charpoly = (Polynomial.X - Polynomial.C 2) * Polynomial.X ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp
  simp [erratum1Matrix_def]
  ring

/-- The complex spectrum of `erratum1Matrix` is $\{2, 0\}$. -/
theorem erratum1Matrix_spectrum :
    spectrum ℂ erratum1Matrix.toComplex = {2, 0} := by
  ext z
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, erratum1Matrix_charpoly]
  simp [sub_eq_zero]

/-- The spectral abscissa of `erratum1Matrix` is `2`. -/
theorem erratum1Matrix_spectralAbscissa : erratum1Matrix.spectralAbscissa = 2 := by
  apply le_antisymm
  · rw [Matrix.spectralAbscissa_le_iff_forall_re_le]
    intro z hz
    rw [erratum1Matrix_spectrum] at hz
    rcases hz with rfl | rfl <;> norm_num
  · have hmem : (2 : ℂ) ∈ spectrum ℂ erratum1Matrix.toComplex := by
      rw [erratum1Matrix_spectrum]
      simp
    simpa using Matrix.re_le_spectralAbscissa hmem

/-- `2` is the unique eigenvalue of `erratum1Matrix` attaining its spectral abscissa. -/
theorem erratum1Matrix_unique_dominant_eigenvalue {z : ℂ}
    (hz : z ∈ spectrum ℂ erratum1Matrix.toComplex)
    (hre : z.re = erratum1Matrix.spectralAbscissa) :
    z = 2 := by
  rw [erratum1Matrix_spectrum] at hz
  rw [erratum1Matrix_spectralAbscissa] at hre
  rcases hz with rfl | rfl
  · rfl
  · norm_num at hre

/-- The standard basis vector `e₀ = ![1, 0, 0]` is simultaneously a unit right eigenvector and a
left eigenvector of `erratum1Matrix` for its unique dominant eigenvalue `2`. -/
theorem erratum1Matrix_dominant_left_right_eigenvector :
    let e₀ : Fin 3 → ℝ := ![1, 0, 0]
    e₀ ⬝ᵥ e₀ = 1 ∧
      erratum1Matrix *ᵥ e₀ = (2 : ℝ) • e₀ ∧
      e₀ ᵥ* erratum1Matrix = (2 : ℝ) • e₀ ∧
      erratum1Matrixᵀ *ᵥ e₀ = (2 : ℝ) • e₀ := by
  have hleft : (![1, 0, 0] : Fin 3 → ℝ) ᵥ* erratum1Matrix = (2 : ℝ) • ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [erratum1Matrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, hleft, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [erratum1Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [Matrix.mulVec_transpose]
    exact hleft

/-- The reactivity of `erratum1Matrix` is `5`, strictly exceeding its spectral abscissa `2`. -/
theorem erratum1Matrix_reactivity : erratum1Matrix.reactivity = 5 := by
  apply le_antisymm
  · obtain ⟨x, hx1, hxeq⟩ := Matrix.exists_norm_one_re_inner_eq_reactivity erratum1Matrix
    have hdot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      have h := norm_sq_toLp_two x.ofLp
      simpa [hx1] using h.symm
    have hquad : x.ofLp ⬝ᵥ (erratum1Matrix *ᵥ x.ofLp) = erratum1Matrix.reactivity := by
      rw [← inner_toEuclideanLin_eq_dotProduct erratum1Matrix x.ofLp]
      simpa using hxeq
    have hdot_exp : x.ofLp ⬝ᵥ x.ofLp = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hquad_exp :
        x.ofLp ⬝ᵥ (erratum1Matrix *ᵥ x.ofLp) = 2 * (x 0 * x 0) + 10 * (x 1 * x 2) := by
      simp [erratum1Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 2)]
  · let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    have hle := Matrix.re_inner_le_reactivity erratum1Matrix w
    have hw_norm : ‖w‖ ^ 2 = 2 := by
      rw [norm_sq_toLp_two]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    have hw_quad : RCLike.re ⟪w, erratum1Matrix.toEuclideanLin w⟫_ℝ = 10 := by
      have hre : RCLike.re ⟪w, erratum1Matrix.toEuclideanLin w⟫_ℝ =
          (![0, 1, 1] : Fin 3 → ℝ) ⬝ᵥ (erratum1Matrix *ᵥ ![0, 1, 1]) := by
        simpa [w] using inner_toEuclideanLin_eq_dotProduct erratum1Matrix ![0, 1, 1]
      rw [hre]
      simp [erratum1Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hw_norm, hw_quad] at hle
    linarith

/-- Strict separation between spectral abscissa and reactivity for `erratum1Matrix`. -/
theorem erratum1Matrix_spectralAbscissa_lt_reactivity :
    erratum1Matrix.spectralAbscissa < erratum1Matrix.reactivity := by
  rw [erratum1Matrix_spectralAbscissa, erratum1Matrix_reactivity]
  norm_num

end SpectralAbscissaVsReactivity

section TransverseDynamicsAndRemark2

variable {ι m : Type*}

/-- The reduced transverse matrix $V^\top L V$ induced by a transverse basis `V` and
a matrix `L`. -/
def transverseMatrix [Fintype ι] (V : Matrix ι m ℝ) (L : Matrix ι ι ℝ) : Matrix m m ℝ :=
  Vᵀ * L * V

lemma transverseMatrix_def [Fintype ι] (V : Matrix ι m ℝ) (L : Matrix ι ι ℝ) :
    transverseMatrix V L = Vᵀ * L * V := by rfl

/-- Right multiplication of a zero-row-sum matrix by the centering projection leaves it
unchanged. -/
theorem IsZeroRowSum.mul_centeringProj [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsZeroRowSum L) :
    L * Matrix.centeringProj ι = L := by
  rw [isZeroRowSum_def] at hL
  ext i k
  simp only [Matrix.mul_apply, Matrix.centeringProj_apply, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul, hL i, zero_mul, sub_zero]

/-- Any constant state vector on the consensus manifold is an equilibrium of the consensus
dynamics $\dot{x} = -L x$. -/
theorem consensus_manifold_equilibrium [Fintype ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L)
    {x : ι → ℝ} (hx : ∀ i j : ι, x i = x j) :
    (-L) *ᵥ x = 0 := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · ext i
    exact isEmptyElim i
  · have hconst : x = fun _ ↦ x i₀ := funext fun i ↦ hx i i₀
    rw [hconst, Matrix.neg_mulVec, hL.mulVec_const (x i₀), neg_zero]

/-- Projection of the consensus dynamics $\dot{x} = -L x$ onto a transverse orthonormal basis `V`
yields the closed reduced system $\dot{z} = -(V^\top L V) z$ for $z = V^\top x$. -/
theorem transverse_consensus_ode [Fintype ι] [Fintype m] [DecidableEq m]
    {L : Matrix ι ι ℝ} {V : Matrix ι m ℝ} (hL : IsZeroRowSum L) (hV : IsTransverseBasis V)
    {x : ℝ → ι → ℝ} {t : ℝ} (hx : HasDerivAt x (-L *ᵥ x t) t) :
    HasDerivAt (fun s ↦ Vᵀ *ᵥ x s) (-(transverseMatrix V L) *ᵥ (Vᵀ *ᵥ x t)) t := by
  classical
  have hlin : HasDerivAt (fun s ↦ Vᵀ *ᵥ x s) (Vᵀ *ᵥ ((-L) *ᵥ x t)) t := by
    rw [hasDerivAt_pi]
    intro j
    have hsum : HasDerivAt (fun s ↦ ∑ i : ι, V i j * x s i)
        (∑ i : ι, V i j * ((-L) *ᵥ x t) i) t :=
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hasDerivAt_pi.mp hx i).const_mul (V i j)
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hsum
  have hrhs : Vᵀ *ᵥ ((-L) *ᵥ x t) = -(transverseMatrix V L) *ᵥ (Vᵀ *ᵥ x t) := by
    rw [transverseMatrix_def, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Vᵀ * L),
      hV.mul_transpose_eq_centeringProj, Matrix.mul_assoc Vᵀ L, hL.mul_centeringProj]
  rwa [hrhs] at hlin

/-- For any transverse orthonormal basis `V`, the squared norm $\|V^\top x\|_2^2$ equals the sum
of squared deviations of `x` from its spatial mean. -/
theorem transverse_norm_sq_eq_sum_sq_sub_mean [Fintype ι] [Fintype m] [DecidableEq m]
    {V : Matrix ι m ℝ} (hV : IsTransverseBasis V) (x : ι → ℝ) :
    (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) =
      ∑ i : ι, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j) ^ 2 := by
  classical
  calc
    (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = (V *ᵥ (Vᵀ *ᵥ x)) ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ x)) :=
      (hV.dotProduct_mulVec (Vᵀ *ᵥ x) (Vᵀ *ᵥ x)).symm
    _ = ((V * Vᵀ) *ᵥ x) ⬝ᵥ ((V * Vᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = (Matrix.centeringProj ι *ᵥ x) ⬝ᵥ (Matrix.centeringProj ι *ᵥ x) := by
      rw [hV.mul_transpose_eq_centeringProj]
    _ = ∑ i : ι, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j) ^ 2 := by
      simp only [dotProduct, Matrix.centeringProj_mulVec_apply, sq]

/-- The characteristic polynomial of any zero-row-sum matrix `L` factors as
$X \cdot \mathrm{charpoly}(V^\top L V)$ for any transverse orthonormal basis `V`. -/
theorem remark_2_charpoly_eq_X_mul_transverse [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {L : Matrix ι ι ℝ} {V : Matrix ι m ℝ}
    (hL : IsZeroRowSum L) (hV : IsTransverseBasis V) :
    L.charpoly = Polynomial.X * (transverseMatrix V L).charpoly := by
  obtain ⟨hVtV, hVsum, hVcard⟩ := (isTransverseBasis_def V).mp hV
  have hLrow : ∀ i : ι, ∑ j : ι, L i j = 0 := (isZeroRowSum_def L).mp hL
  have hcard_pos : 0 < Fintype.card ι := by omega
  let N : ℝ := Fintype.card ι
  have hN_pos : 0 < N := Nat.cast_pos.mpr hcard_pos
  let c : ℝ := (Real.sqrt N)⁻¹
  let Q : Matrix ι (m ⊕ Unit) ℝ := Matrix.of fun i k ↦ Sum.elim (V i) (fun _ ↦ c) k
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    cases a with
    | inl j =>
      cases b with
      | inl k =>
        have hjk : (Vᵀ * V) j k = (1 : Matrix m m ℝ) j k :=
          congr_fun (congr_fun hVtV j) k
        simpa [Q, Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, Function.swap] using
          hjk
      | inr _ =>
        simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
          ← Finset.sum_mul, hVsum j, zero_mul]
    | inr _ =>
      cases b with
      | inl k =>
        simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
          ← Finset.mul_sum, hVsum k, mul_zero]
      | inr _ =>
        simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Sum.elim_inr, Matrix.one_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        have hsq : c * c = N⁻¹ := by
          simp only [c, ← mul_inv, Real.mul_self_sqrt hN_pos.le]
        rw [hsq]
        exact mul_inv_cancel₀ hN_pos.ne'
  let e : ι ≃ m ⊕ Unit := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_unit, hVcard])
  let P : Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ := Q.submatrix e.symm id
  have hPtP : Pᵀ * P = 1 := by
    ext a b
    have hcomp := e.symm.sum_comp (fun i : ι ↦ Q i a * Q i b)
    have hq := congr_fun (congr_fun hQtQ a) b
    simpa [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply] using
      hcomp.trans hq
  have hPPt : P * Pᵀ = 1 := mul_eq_one_comm.mp hPtP
  let L' : Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ := Matrix.reindex e e L
  let C : Matrix Unit m ℝ := Matrix.of fun _ k ↦ (Qᵀ * L * Q) (Sum.inr ()) (Sum.inl k)
  have hblock : Pᵀ * L' * P = Matrix.fromBlocks (transverseMatrix V L) 0 C 0 := by
    have hmul : ∀ a b : m ⊕ Unit, (Pᵀ * L' * P) a b = (Qᵀ * L * Q) a b := by
      intro a b
      simp only [P, L', Matrix.reindex_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq]
      rw [e.symm.sum_comp fun r : ι ↦ (∑ x : m ⊕ Unit, Q (e.symm x) a * L (e.symm x) r) * Q r b]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      exact e.symm.sum_comp fun i : ι ↦ Q i a * L i r
    ext a b
    rw [hmul a b]
    cases a with
    | inl j =>
      cases b with
      | inl k =>
        simp [Q, transverseMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Function.swap]
      | inr _ =>
        simp only [Q, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
        calc
          ∑ r : ι, (∑ i : ι, V i j * L i r) * c = ∑ r : ι, ∑ i : ι, V i j * L i r * c :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_mul _ _ _
          _ = ∑ i : ι, ∑ r : ι, V i j * L i r * c := Finset.sum_comm
          _ = ∑ i : ι, V i j * (∑ r : ι, L i r) * c := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = 0 := by simp [hLrow]
    | inr _ =>
      cases b with
      | inl k =>
        simp [C]
      | inr _ =>
        simp only [Q, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr]
        calc
          ∑ r : ι, (∑ i : ι, c * L i r) * c = ∑ r : ι, ∑ i : ι, c * L i r * c :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_mul _ _ _
          _ = ∑ i : ι, ∑ r : ι, c * L i r * c := Finset.sum_comm
          _ = ∑ i : ι, c * (∑ r : ι, L i r) * c := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = 0 := by simp [hLrow]
  have hchar_sim : (Pᵀ * L' * P).charpoly = L'.charpoly := by
    calc
      (Pᵀ * L' * P).charpoly = (Pᵀ * (L' * P)).charpoly := by rw [Matrix.mul_assoc]
      _ = ((L' * P) * Pᵀ).charpoly := Matrix.charpoly_mul_comm Pᵀ (L' * P)
      _ = (L' * (P * Pᵀ)).charpoly := by rw [Matrix.mul_assoc]
      _ = L'.charpoly := by rw [hPPt, Matrix.mul_one]
  have hchar_zero : (0 : Matrix Unit Unit ℝ).charpoly = Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix]
  calc
    L.charpoly = L'.charpoly := (Matrix.charpoly_reindex e L).symm
    _ = (Pᵀ * L' * P).charpoly := hchar_sim.symm
    _ = (Matrix.fromBlocks (transverseMatrix V L) 0 C 0).charpoly := by rw [hblock]
    _ = (transverseMatrix V L).charpoly * (0 : Matrix Unit Unit ℝ).charpoly :=
      Matrix.charpoly_fromBlocks_zero₁₂ (transverseMatrix V L) C 0
    _ = Polynomial.X * (transverseMatrix V L).charpoly := by rw [hchar_zero, mul_comm]

/-- The complex spectrum of any zero-row-sum matrix `L` equals the union of the complex spectrum
of `transverseMatrix V L` with `{0}`. -/
theorem remark_2_spectrum_eq_union_zero [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {L : Matrix ι ι ℝ} {V : Matrix ι m ℝ}
    (hL : IsZeroRowSum L) (hV : IsTransverseBasis V) :
    spectrum ℂ L.toComplex = spectrum ℂ (transverseMatrix V L).toComplex ∪ {0} := by
  ext z
  rw [Set.mem_union, Set.mem_singleton_iff,
    Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
    Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
    remark_2_charpoly_eq_X_mul_transverse hL hV,
    map_mul, Polynomial.aeval_X, mul_eq_zero, or_comm]

end TransverseDynamicsAndRemark2

section AlgebraicConnectivityAndTransverseReactivity

variable {ι m : Type*}

/-- The directed algebraic connectivity of `L` equals the negative of the transverse reactivity
of `-transverseMatrix V L`. -/
theorem prop_5_algConn_eq_neg_reactivity_neg [Fintype ι] [Fintype m] [DecidableEq m] [Nonempty m]
    (L : Matrix ι ι ℝ) {V : Matrix ι m ℝ} (hV : IsTransverseBasis V) :
    algConn L = -(-transverseMatrix V L).reactivity := by
  rw [algConn_eq_minEigenvalue L hV, reactivity_eq_maxEigenvalue_symPart (-transverseMatrix V L)]
  have hsym : symPart (-transverseMatrix V L) = -(Vᵀ * symPart L * V) := by
    rw [symPart_neg, transverseMatrix_def, symPart_conj]
  have hmax := isHermitian_maxEigenvalue_congr hsym (isHermitian_symPart (-transverseMatrix V L))
    (isHermitian_conj_symPart V L).neg
  rw [hmax, Matrix.IsHermitian.maxEigenvalue_neg, neg_neg]

/-- Equivalent form of the transverse reactivity identity: `(-transverseMatrix V L).reactivity`
equals `-algConn L`. -/
theorem reactivity_neg_transverseMatrix_eq_neg_algConn [Fintype ι] [Fintype m] [DecidableEq m]
    [Nonempty m] (L : Matrix ι ι ℝ) {V : Matrix ι m ℝ} (hV : IsTransverseBasis V) :
    (-transverseMatrix V L).reactivity = -algConn L := by
  rw [prop_5_algConn_eq_neg_reactivity_neg L hV, neg_neg]

/-- For the transverse consensus dynamics, the asymptotic rate
`(-transverseMatrix V L).spectralAbscissa` is bounded above by the transverse reactivity
`(-transverseMatrix V L).reactivity = -algConn L`. -/
theorem cor_1_transverse_spectralAbscissa_le_reactivity [Fintype ι] [Fintype m] [DecidableEq m]
    [Nonempty m] (L : Matrix ι ι ℝ) {V : Matrix ι m ℝ} (hV : IsTransverseBasis V) :
    (-transverseMatrix V L).spectralAbscissa ≤ (-transverseMatrix V L).reactivity ∧
      (-transverseMatrix V L).spectralAbscissa ≤ -algConn L := by
  have h1 := theorem_1_spectralAbscissa_le_reactivity (-transverseMatrix V L)
  refine ⟨h1, ?_⟩
  rwa [reactivity_neg_transverseMatrix_eq_neg_algConn L hV] at h1

/-- For a zero-row-sum matrix `L` and a transverse orthonormal basis `V`, the reconstruction
identity $V (V^\top L V) V^\top = L$ holds if and only if `L` is balanced. -/
theorem mul_transverseMatrix_mul_transpose_eq_self_iff [Fintype ι]
    [Fintype m] [DecidableEq m] {L : Matrix ι ι ℝ} {V : Matrix ι m ℝ}
    (hL : IsZeroRowSum L) (hV : IsTransverseBasis V) :
    V * transverseMatrix V L * Vᵀ = L ↔ IsBalanced L := by
  classical
  obtain ⟨_, _, hVcard⟩ := (isTransverseBasis_def V).mp hV
  have hcard_pos : 0 < Fintype.card ι := by omega
  have hN_ne : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne')
  have hred : V * transverseMatrix V L * Vᵀ = Matrix.centeringProj ι * L := by
    calc
      V * transverseMatrix V L * Vᵀ = (V * Vᵀ) * L * (V * Vᵀ) := by
        simp [transverseMatrix_def, Matrix.mul_assoc]
      _ = Matrix.centeringProj ι * L * Matrix.centeringProj ι := by
        rw [hV.mul_transpose_eq_centeringProj]
      _ = Matrix.centeringProj ι * (L * Matrix.centeringProj ι) := Matrix.mul_assoc _ _ _
      _ = Matrix.centeringProj ι * L := by rw [hL.mul_centeringProj]
  have hentry : ∀ i j : ι,
      (Matrix.centeringProj ι * L) i j = L i j - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, L k j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.centeringProj_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
  rw [hred, isBalanced_def]
  constructor
  · intro heq
    refine ⟨hL, fun j ↦ ?_⟩
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos
    have hij := congr_fun (congr_fun heq i₀) j
    rw [hentry i₀ j] at hij
    have hmul : (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, L k j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hN_ne
  · rintro ⟨_, hcol⟩
    ext i j
    rw [hentry i j, hcol j, mul_zero, sub_zero]

/-- A proper directed two-node unbalanced Laplacian matrix serving as a counterexample to the
unqualified reconstruction identity $V (V^\top L V) V^\top = L$. -/
def erratum2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, -1], ![0, 0]]

lemma erratum2Matrix_def : erratum2Matrix = ![![1, -1], ![0, 0]] := by rfl

/-- `erratum2Matrix` has zero row sums. -/
theorem erratum2Matrix_isZeroRowSum : IsZeroRowSum erratum2Matrix := by
  rw [isZeroRowSum_def]
  intro i
  fin_cases i <;> simp [erratum2Matrix_def, Fin.sum_univ_two]

/-- The characteristic polynomial of `erratum2Matrix` is $X (X - 1)$. -/
theorem erratum2Matrix_charpoly :
    erratum2Matrix.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp
  simp [erratum2Matrix_def]
  ring

/-- The complex spectrum of `erratum2Matrix` is $\{0, 1\}$. -/
theorem erratum2Matrix_spectrum :
    spectrum ℂ erratum2Matrix.toComplex = {0, 1} := by
  ext z
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, erratum2Matrix_charpoly]
  simp [sub_eq_zero]

/-- `erratum2Matrix` is not balanced. -/
theorem erratum2Matrix_not_isBalanced : ¬ IsBalanced erratum2Matrix := by
  intro hBal
  have hcol := ((isBalanced_def erratum2Matrix).mp hBal).2 0
  simp [erratum2Matrix_def, Fin.sum_univ_two] at hcol

/-- For every transverse orthonormal basis `V` of $\mathbf{1}^\perp \subset \mathbb{R}^2$,
$V (V^\top L V) V^\top \neq L$ for `L = erratum2Matrix`. -/
theorem erratum2Matrix_mul_transverseMatrix_mul_transpose_ne
    (V : Matrix (Fin 2) (Fin 1) ℝ) (hV : IsTransverseBasis V) :
    V * transverseMatrix V erratum2Matrix * Vᵀ ≠ erratum2Matrix := by
  intro heq
  exact erratum2Matrix_not_isBalanced
    ((mul_transverseMatrix_mul_transpose_eq_self_iff erratum2Matrix_isZeroRowSum hV).mp heq)

end AlgebraicConnectivityAndTransverseReactivity

end Papers.arxiv_2502_08552
