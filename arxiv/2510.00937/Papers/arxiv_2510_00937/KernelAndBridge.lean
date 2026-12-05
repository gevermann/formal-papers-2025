module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manfred Opper and Sebastian Reich,
"Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins",
arXiv:2510.00937 (v3), https://arxiv.org/abs/2510.00937v3.
Original paper copyright (c) 2026 by the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.SymmetricScaling
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Gaussian Nadaraya--Watson Co-State Regression and Schr\"odinger-Bridge Rate Matrices

Algorithmic particle approximation operators for McKean--Pontryagin digital twins
(`arXiv:2510.00937v3`) on Euclidean state and co-state spaces `EuclideanSpace ℝ (Fin dx)` and
ensemble interaction matrices `Matrix (Fin M) (Fin M) ℝ`:

1. **Vector-valued Gaussian Nadaraya--Watson co-state regression and directional finite-difference
   Jacobian**: Gaussian kernel terms `nwGaussianTerm`, strictly positive ensemble denominators
   `nwCostateDenom`, normalized convex weights `nwCostateWeight`, vector-valued co-state regression
   `nwCostateReg`, exact coordinatewise bridge identities to
   `ProbabilityTheory.nadarayaWatsonDenom`, `ProbabilityTheory.nadarayaWatsonWeight`, and
   `ProbabilityTheory.nadarayaWatsonEstimator`, partition-of-unity and convex-hull bounds,
   zero-bandwidth particle interpolation as `δ → 0⁺`, `C^∞` smoothness, explicit directional
   Fréchet derivative formula, and convergence plus compact-ball `O(|Δt|)` remainder bounds for the
   directional finite-difference operator `nwDirectionalDiff`.
2. **Schr\"odinger-bridge / Marshall--Coifman bistochastic rate matrix**: Mahalanobis squared norm
   `mahalanobisSq`, symmetric strictly positive Gaussian kernel matrix `schrodingerKernelMat`,
   existence and uniqueness of strictly positive symmetric Sinkhorn scaling factors via
   `Matrix.exists_sinkhorn_scaling` and `Matrix.IsDiagonalScaling.eq_of_hasMarginals`, canonical
   scaling vector `schrodingerScalingVec`, bistochastic coupling `schrodingerBistochasticMat`, and
   symmetric zero-row/column-sum rate matrix `schrodingerRateMat` together with constant
   annihilation, ensemble-sum conservation, and graph-Laplacian Dirichlet-form negative
   semidefiniteness.

## Main declarations

* Gaussian Nadaraya--Watson co-state regression:
  `nwGaussianTerm`, `nwCostateDenom`,
  `nwCostateWeight`, `nwCostateReg`,
  `nwCostateDenom_pos`, `nwCostateDenom_eq_nadarayaWatsonDenom`,
  `nwCostateWeight_eq_nadarayaWatsonWeight`,
  `nwCostateReg_apply_eq_nadarayaWatsonEstimator`,
  `nwCostateWeight_pos`, `sum_nwCostateWeight_eq_one`,
  `nwCostateReg_const`, `norm_nwCostateReg_le`,
  `tendsto_nwCostateReg_nhdsWithin_zero`.
* Smoothness and directional finite-difference Jacobian:
  `nwDirectionalDiff`, `contDiff_nwCostateReg`,
  `fderiv_nwCostateReg_apply`,
  `tendsto_nwDirectionalDiff_nhdsWithin_zero`,
  `exists_norm_nwDirectionalDiff_sub_fderiv_le_on_closedBall`.
* Schr\"odinger-bridge symmetric Sinkhorn scaling and rate matrix:
  `mahalanobisSq`, `mahalanobisSq_nonneg`,
  `mahalanobisSq_eq_zero_iff`, `schrodingerKernelMat`,
  `isSymm_schrodingerKernelMat`, `schrodingerKernelMat_pos`,
  `schrodingerKernelMat_diag`,
  `existsUnique_pos_diagonal_mul_self_isDoublyStochastic`,
  `existsUnique_pos_mul_sum_eq_one`,
  `existsUnique_nonneg_mul_sum_eq_one`,
  `schrodingerScalingVec`, `schrodingerBistochasticMat`,
  `schrodingerRateMat`, `schrodingerRateMat_eq`,
  `isSymm_schrodingerRateMat`,
  `sum_schrodingerRateMat_eq_zero`,
  `sum_schrodingerRateMat_smul_const`,
  `sum_sum_schrodingerRateMat_smul`,
  `sum_mul_schrodingerRateMat_mul_eq_neg_dirichlet`,
  `sum_mul_schrodingerRateMat_mul_nonpos`,
  `sum_mul_schrodingerRateMat_mul_eq_zero_iff`.

## Source correspondence

From `main_JCP_DT.tex` (`arXiv:2510.00937v3`):
* `\label{sec:implementation}`: Section 4 algorithmic particle approximations.
* `\label{eq:NWKR}`: `nwGaussianTerm`, `nwCostateDenom`, `nwCostateWeight`, `nwCostateReg`,
  `nwDirectionalDiff`, `fderiv_nwCostateReg_apply`,
  `tendsto_nwDirectionalDiff_nhdsWithin_zero`,
  `exists_norm_nwDirectionalDiff_sub_fderiv_le_on_closedBall`.
* `\label{eq:interacting particle formulation}`: `mahalanobisSq`, `schrodingerKernelMat`,
  `schrodingerScalingVec`, `schrodingerBistochasticMat`, `schrodingerRateMat`,
  `schrodingerRateMat_eq`, `sum_schrodingerRateMat_eq_zero`,
  `sum_mul_schrodingerRateMat_mul_eq_neg_dirichlet`.
-/

public section

namespace Papers.arxiv_2510_00937

open Filter ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Gaussian Nadaraya--Watson Co-State Regression -/

section NadarayaWatsonCostate

variable {M dx dm : ℕ}

/-- Unnormalized isotropic Gaussian kernel factor $\exp(-\|x - \xi\|^2 / (2\delta))$ on
$\mathbb{R}^{d_x}$. -/
noncomputable def nwGaussianTerm (δ : ℝ) (xi x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  Real.exp (-‖x - xi‖ ^ 2 / (2 * δ))
/-- Definitional unfolding of `nwGaussianTerm`. -/
lemma nwGaussianTerm_def (δ : ℝ) (xi : EuclideanSpace ℝ (Fin dx)) :
    nwGaussianTerm δ xi = fun x ↦ Real.exp (-‖x - xi‖ ^ 2 / (2 * δ)) := by
  ext x; rw [nwGaussianTerm]
@[simp, grind =] lemma nwGaussianTerm_apply (δ : ℝ) (xi x : EuclideanSpace ℝ (Fin dx)) :
    nwGaussianTerm δ xi x = Real.exp (-‖x - xi‖ ^ 2 / (2 * δ)) := by
  rw [nwGaussianTerm]

/-- Every unnormalized Gaussian kernel factor is strictly positive. -/
theorem nwGaussianTerm_pos (δ : ℝ) (xi x : EuclideanSpace ℝ (Fin dx)) :
    0 < nwGaussianTerm δ xi x := Real.exp_pos _

/-- At coincident arguments, the unnormalized Gaussian kernel factor equals $1$. -/
theorem nwGaussianTerm_self (δ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    nwGaussianTerm δ x x = 1 := by simp

/-- Symmetry of the unnormalized Gaussian kernel factor in its two spatial arguments. -/
theorem nwGaussianTerm_symm (δ : ℝ) (xi x : EuclideanSpace ℝ (Fin dx)) :
    nwGaussianTerm δ xi x = nwGaussianTerm δ x xi := by
  simp only [nwGaussianTerm_apply, norm_sub_rev]

private lemma nwGaussianTerm_eq_exp_dist {δ : ℝ} (hδ : 0 < δ)
    (xi x : EuclideanSpace ℝ (Fin dx)) :
    nwGaussianTerm δ xi x = Real.exp (-(dist x xi / Real.sqrt δ) ^ 2 / 2) := by
  rw [nwGaussianTerm_apply, dist_eq_norm, div_pow, Real.sq_sqrt hδ.le]; congr 1; ring

/-- Ensemble Gaussian kernel denominator $\sum_{i=1}^M \exp(-\|x - X^{(i)}\|^2 / (2\delta))$. -/
noncomputable def nwCostateDenom (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  ∑ i : Fin M, nwGaussianTerm δ (X i) x
/-- Definitional unfolding of `nwCostateDenom`. -/
lemma nwCostateDenom_def (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    nwCostateDenom δ X = fun x ↦ ∑ i : Fin M, nwGaussianTerm δ (X i) x := by
  ext x; rw [nwCostateDenom]
@[simp, grind =] lemma nwCostateDenom_apply (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) :
    nwCostateDenom δ X x = ∑ i : Fin M, nwGaussianTerm δ (X i) x := by
  rw [nwCostateDenom]

/-- Normalized Gaussian Nadaraya--Watson weight associated with particle $i \in \{1,\dots,M\}$. -/
noncomputable def nwCostateWeight (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) (i : Fin M) : ℝ :=
  nwGaussianTerm δ (X i) x / nwCostateDenom δ X x
/-- Definitional unfolding of `nwCostateWeight`. -/
lemma nwCostateWeight_def (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) :
    nwCostateWeight δ X x = fun i ↦ nwGaussianTerm δ (X i) x / nwCostateDenom δ X x := by
  ext i; rw [nwCostateWeight]
@[simp, grind =] lemma nwCostateWeight_apply (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    nwCostateWeight δ X x i = nwGaussianTerm δ (X i) x / nwCostateDenom δ X x := by
  rw [nwCostateWeight]

/-- Vector-valued Gaussian Nadaraya--Watson co-state regression estimator
$\psi(x) = \sum_{i=1}^M w_i(x) P^{(i)}$. -/
noncomputable def nwCostateReg (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dm) :=
  ∑ i : Fin M, nwCostateWeight δ X x i • P i
/-- Definitional unfolding of `nwCostateReg`. -/
lemma nwCostateReg_def (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) :
    nwCostateReg δ X P = fun x ↦ ∑ i : Fin M, nwCostateWeight δ X x i • P i := by
  ext x; rw [nwCostateReg]
@[simp, grind =] lemma nwCostateReg_apply (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) (x : EuclideanSpace ℝ (Fin dx)) :
    nwCostateReg δ X P x = ∑ i : Fin M, nwCostateWeight δ X x i • P i := by
  rw [nwCostateReg]

/-- For a nonempty ensemble (`NeZero M`), the Gaussian Nadaraya--Watson denominator is strictly
positive everywhere. -/
theorem nwCostateDenom_pos [NeZero M] (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) : 0 < nwCostateDenom δ X x :=
  Finset.sum_pos (fun i _ ↦ nwGaussianTerm_pos δ (X i) x) Finset.univ_nonempty

/-- For `0 < δ`, `nwCostateDenom` agrees with the general metric-space Nadaraya--Watson denominator
with standard Gaussian profile $K(u) = e^{-u^2/2}$ and bandwidth $\sqrt{\delta}$. -/
theorem nwCostateDenom_eq_nadarayaWatsonDenom {δ : ℝ} (hδ : 0 < δ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx)) :
    nwCostateDenom δ X x =
      nadarayaWatsonDenom (fun u ↦ Real.exp (-u ^ 2 / 2)) (Real.sqrt δ) X x := by
  rw [nwCostateDenom_apply, nadarayaWatsonDenom_apply]
  exact Finset.sum_congr rfl fun i _ ↦ nwGaussianTerm_eq_exp_dist hδ (X i) x

/-- For a nonempty ensemble (`NeZero M`) and `0 < δ`, `nwCostateWeight` agrees with
`ProbabilityTheory.nadarayaWatsonWeight` for profile $K(u) = e^{-u^2/2}$ and bandwidth
$\sqrt{\delta}$. -/
theorem nwCostateWeight_eq_nadarayaWatsonWeight [NeZero M] {δ : ℝ} (hδ : 0 < δ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    nwCostateWeight δ X x i =
      nadarayaWatsonWeight (fun u ↦ Real.exp (-u ^ 2 / 2)) (Real.sqrt δ) X x i := by
  have hden := nwCostateDenom_eq_nadarayaWatsonDenom hδ X x
  have hne : nadarayaWatsonDenom (fun u ↦ Real.exp (-u ^ 2 / 2)) (Real.sqrt δ) X x ≠ 0 :=
    hden ▸ (nwCostateDenom_pos δ X x).ne'
  rw [nadarayaWatsonWeight_of_ne_zero hne, ← hden, nwCostateWeight_apply,
    nwGaussianTerm_eq_exp_dist hδ (X i) x]

/-- Coordinatewise bridge identity: for `[NeZero M]` and `0 < δ`, the $k$-th coordinate of
`nwCostateReg` equals `ProbabilityTheory.nadarayaWatsonEstimator` with profile $K(u) = e^{-u^2/2}$
and bandwidth $\sqrt{\delta}$ applied to the scalar responses $i \mapsto P^{(i)}_k$. -/
theorem nwCostateReg_apply_eq_nadarayaWatsonEstimator [NeZero M] {δ : ℝ} (hδ : 0 < δ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (P : Fin M → EuclideanSpace ℝ (Fin dm))
    (x : EuclideanSpace ℝ (Fin dx)) (k : Fin dm) :
    (nwCostateReg δ X P x) k = nadarayaWatsonEstimator (fun u ↦ Real.exp (-u ^ 2 / 2))
      (Real.sqrt δ) X (fun i ↦ (P i) k) x := by
  rw [nadarayaWatsonEstimator_apply, linearSmoother_apply, nwCostateReg_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, nwCostateWeight_eq_nadarayaWatsonWeight hδ]

/-- For `[NeZero M]`, every Gaussian Nadaraya--Watson weight is strictly positive. -/
theorem nwCostateWeight_pos [NeZero M] (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) (i : Fin M) : 0 < nwCostateWeight δ X x i :=
  div_pos (nwGaussianTerm_pos δ (X i) x) (nwCostateDenom_pos δ X x)

/-- For `[NeZero M]`, every Gaussian Nadaraya--Watson weight is bounded above by $1$. -/
theorem nwCostateWeight_le_one [NeZero M] (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) (i : Fin M) : nwCostateWeight δ X x i ≤ 1 := by
  rw [nwCostateWeight_apply, div_le_one (nwCostateDenom_pos δ X x), nwCostateDenom_apply]
  exact Finset.single_le_sum (fun j _ ↦ (nwGaussianTerm_pos δ (X j) x).le) (Finset.mem_univ i)

/-- Partition-of-unity identity: for `[NeZero M]`, the Gaussian Nadaraya--Watson weights sum to
$1$. -/
theorem sum_nwCostateWeight_eq_one [NeZero M] (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) : ∑ i : Fin M, nwCostateWeight δ X x i = 1 := by
  simp only [nwCostateWeight_apply, ← Finset.sum_div, ← nwCostateDenom_apply]
  exact div_self (nwCostateDenom_pos δ X x).ne'

/-- Constant co-state reproduction: if all particle co-states equal $p_0$, then `nwCostateReg`
evaluates identically to $p_0$. -/
theorem nwCostateReg_const [NeZero M] (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (p₀ : EuclideanSpace ℝ (Fin dm)) (x : EuclideanSpace ℝ (Fin dx)) :
    nwCostateReg δ X (fun _ ↦ p₀) x = p₀ := by
  rw [nwCostateReg_apply, ← Finset.sum_smul, sum_nwCostateWeight_eq_one δ X x, one_smul]

/-- Uniform Euclidean norm bound: if every particle co-state satisfies $\|P^{(i)}\| \le B$, then
$\|\psi(x)\| \le B$ for all $x$. -/
theorem norm_nwCostateReg_le [NeZero M] (δ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) (x : EuclideanSpace ℝ (Fin dx)) {B : ℝ}
    (hP : ∀ i, ‖P i‖ ≤ B) : ‖nwCostateReg δ X P x‖ ≤ B := by
  have hw : ∀ i, 0 ≤ nwCostateWeight δ X x i := fun i ↦ (nwCostateWeight_pos δ X x i).le
  rw [nwCostateReg_apply]
  calc ‖∑ i : Fin M, nwCostateWeight δ X x i • P i‖
      ≤ ∑ i : Fin M, ‖nwCostateWeight δ X x i • P i‖ := norm_sum_le _ _
    _ = ∑ i : Fin M, nwCostateWeight δ X x i * ‖P i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw i)]
    _ ≤ ∑ i : Fin M, nwCostateWeight δ X x i * B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hP i) (hw i)
    _ = (∑ i : Fin M, nwCostateWeight δ X x i) * B := (Finset.sum_mul _ _ B).symm
    _ = B := by rw [sum_nwCostateWeight_eq_one δ X x, one_mul]

private lemma tendsto_sum_finset {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset β} {f : β → α → E} {a : β → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_nwGaussianTerm_nhdsWithin_zero {xi x : EuclideanSpace ℝ (Fin dx)}
    (hne : x ≠ xi) :
    Tendsto (fun δ ↦ nwGaussianTerm δ xi x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hpos : 0 < ‖x - xi‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hmul : Tendsto (fun δ : ℝ ↦ (-(‖x - xi‖ ^ 2 / 2)) * δ⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hpos)) tendsto_inv_nhdsGT_zero
  have heq : (fun δ : ℝ ↦ nwGaussianTerm δ xi x) =
      fun δ : ℝ ↦ Real.exp ((-(‖x - xi‖ ^ 2 / 2)) * δ⁻¹) := by
    ext δ; rw [nwGaussianTerm_apply]; congr 1; ring
  rw [heq]
  exact Real.tendsto_exp_atBot.comp hmul

/-- Zero-bandwidth particle interpolation limit: when the particle states $X^{(1)},\dots,X^{(M)}$
are pairwise distinct, `nwCostateReg δ X P (X i)` converges to $P^{(i)}$ as $\delta \to 0^+$. -/
theorem tendsto_nwCostateReg_nhdsWithin_zero
    {X : Fin M → EuclideanSpace ℝ (Fin dx)} (hX : Function.Injective X)
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) (i : Fin M) :
    Tendsto (fun δ ↦ nwCostateReg δ X P (X i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (P i)) := by
  have hterm : ∀ j : Fin M, Tendsto (fun δ ↦ nwGaussianTerm δ (X j) (X i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if j = i then (1 : ℝ) else 0)) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, nwGaussianTerm_self]; exact tendsto_const_nhds
    · simp only [hji, ↓reduceIte]
      exact tendsto_nwGaussianTerm_nhdsWithin_zero fun hEq ↦ hji (hX hEq.symm)
  have hdenom : Tendsto (fun δ ↦ nwCostateDenom δ X (X i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hsum := tendsto_sum_finset (s := Finset.univ) fun j _ ↦ hterm j
    simpa only [nwCostateDenom_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hsum
  have hweight : ∀ j : Fin M, Tendsto (fun δ ↦ nwCostateWeight δ X (X i) j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if j = i then (1 : ℝ) else 0)) := by
    intro j
    have hdiv := (hterm j).div hdenom one_ne_zero
    simpa only [Pi.div_def, nwCostateWeight_apply, div_one] using hdiv
  have hreg := tendsto_sum_finset (s := Finset.univ)
    fun j _ ↦ (hweight j).smul_const (P j)
  simpa only [nwCostateReg_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using hreg

end NadarayaWatsonCostate

/-! ### 2. Smoothness and Directional Finite-Difference Jacobian -/

section NadarayaWatsonCalculus

variable {M dx dm : ℕ}

/-- Forward directional finite-difference approximation
$(\Delta t)^{-1}(\psi(x + \Delta t\, d) - \psi(x))$ of $D_x \psi(x)\,d$, guarded to $0$ at
$\Delta t = 0$. -/
noncomputable def nwDirectionalDiff (δ Δt : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) (x d : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dm) :=
  if Δt = 0 then 0 else Δt⁻¹ • (nwCostateReg δ X P (x + Δt • d) - nwCostateReg δ X P x)
/-- Definitional unfolding of `nwDirectionalDiff`. -/
lemma nwDirectionalDiff_def (δ Δt : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) (x : EuclideanSpace ℝ (Fin dx)) :
    nwDirectionalDiff δ Δt X P x = fun d ↦
      if Δt = 0 then 0 else Δt⁻¹ • (nwCostateReg δ X P (x + Δt • d) - nwCostateReg δ X P x) := by
  ext d; rw [nwDirectionalDiff]
@[simp, grind =] lemma nwDirectionalDiff_apply (δ Δt : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (P : Fin M → EuclideanSpace ℝ (Fin dm)) (x d : EuclideanSpace ℝ (Fin dx)) :
    nwDirectionalDiff δ Δt X P x d =
      if Δt = 0 then 0 else Δt⁻¹ • (nwCostateReg δ X P (x + Δt • d) - nwCostateReg δ X P x) := by
  rw [nwDirectionalDiff]

/-- Evaluation of `nwDirectionalDiff` for nonzero step size $\Delta t \ne 0$. -/
theorem nwDirectionalDiff_of_ne_zero (δ : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (P : Fin M → EuclideanSpace ℝ (Fin dm))
    (x d : EuclideanSpace ℝ (Fin dx)) :
    nwDirectionalDiff δ Δt X P x d =
      Δt⁻¹ • (nwCostateReg δ X P (x + Δt • d) - nwCostateReg δ X P x) := by
  simp [nwDirectionalDiff_apply, hΔt]

private lemma contDiff_nwGaussianTerm {n : WithTop ℕ∞} (δ : ℝ)
    (xi : EuclideanSpace ℝ (Fin dx)) : ContDiff ℝ n (nwGaussianTerm δ xi) := by
  rw [nwGaussianTerm_def]
  exact Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const (2 * δ))

private lemma contDiff_nwCostateDenom {n : WithTop ℕ∞} (δ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : ContDiff ℝ n (nwCostateDenom δ X) := by
  rw [nwCostateDenom_def]
  exact ContDiff.sum fun i _ ↦ contDiff_nwGaussianTerm δ (X i)

private lemma contDiff_nwCostateWeight [NeZero M] {n : WithTop ℕ∞} (δ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    ContDiff ℝ n (fun x ↦ nwCostateWeight δ X x i) :=
  (contDiff_nwGaussianTerm δ (X i)).div (contDiff_nwCostateDenom δ X)
    fun x ↦ (nwCostateDenom_pos δ X x).ne'

/-- For a nonempty ensemble (`NeZero M`), the Gaussian Nadaraya--Watson co-state regression map
$x \mapsto \psi(x)$ is $C^n$-smooth for every $n : \mathrm{WithTop}\,\mathbb{N}_\infty$
(including $C^\infty$ and real analyticity $n = \top$). -/
theorem contDiff_nwCostateReg [NeZero M] {n : WithTop ℕ∞} (δ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (P : Fin M → EuclideanSpace ℝ (Fin dm)) :
    ContDiff ℝ n (nwCostateReg δ X P) := by
  rw [nwCostateReg_def]
  exact ContDiff.sum fun i _ ↦ (contDiff_nwCostateWeight δ X i).smul contDiff_const

private lemma hasFDerivAt_nwGaussianTerm {δ : ℝ} (hδ : 0 < δ)
    (xi x : EuclideanSpace ℝ (Fin dx)) :
    HasFDerivAt (nwGaussianTerm δ xi)
      ((-δ⁻¹ * nwGaussianTerm δ xi x) • innerSL ℝ (x - xi)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin dx) ↦ y - xi)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const xi
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin dx) ↦ ‖y - xi‖ ^ 2)
      (2 • innerSL ℝ (x - xi)) x := by simpa using hsub.norm_sq
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin dx) ↦ (-(2 * δ)⁻¹) * ‖y - xi‖ ^ 2)
      ((-δ⁻¹) • innerSL ℝ (x - xi)) x := by
    refine (hsq.const_mul (-(2 * δ)⁻¹)).congr_fderiv ?_
    ext d
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ.ne'
    calc -(2 * δ)⁻¹ * (2 * ⟪x - xi, d⟫_ℝ)
        = (-(2 * ⟪x - xi, d⟫_ℝ)) / (2 * δ) := by ring
      _ = -δ⁻¹ * ⟪x - xi, d⟫_ℝ := by
          rw [div_eq_iff h2δ]
          calc -(2 * ⟪x - xi, d⟫_ℝ)
              = -(2 * (δ * δ⁻¹) * ⟪x - xi, d⟫_ℝ) := by rw [mul_inv_cancel₀ hδ.ne', mul_one]
            _ = -δ⁻¹ * ⟪x - xi, d⟫_ℝ * (2 * δ) := by ring
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin dx) ↦ -‖y - xi‖ ^ 2 / (2 * δ))
      ((-δ⁻¹) • innerSL ℝ (x - xi)) x := by convert hmul using 1; ext y; ring
  rw [nwGaussianTerm_def]
  refine harg.exp.congr_fderiv ?_
  ext d
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_nwCostateDenom {δ : ℝ} (hδ : 0 < δ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx)) :
    HasFDerivAt (nwCostateDenom δ X)
      (∑ i : Fin M, (-δ⁻¹ * nwGaussianTerm δ (X i) x) • innerSL ℝ (x - X i)) x := by
  rw [nwCostateDenom_def]
  exact HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_nwGaussianTerm hδ (X i) x

private lemma hasFDerivAt_nwCostateWeight [NeZero M] {δ : ℝ} (hδ : 0 < δ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    HasFDerivAt (fun y ↦ nwCostateWeight δ X y i)
      ((-δ⁻¹ * nwCostateWeight δ X x i) •
        (innerSL ℝ (x - X i) -
          ∑ j : Fin M, nwCostateWeight δ X x j • innerSL ℝ (x - X j))) x := by
  have hS_ne : nwCostateDenom δ X x ≠ 0 := (nwCostateDenom_pos δ X x).ne'
  have hinv := (hasDerivAt_inv hS_ne).comp_hasFDerivAt x (hasFDerivAt_nwCostateDenom hδ X x)
  have hprod := (hasFDerivAt_nwGaussianTerm hδ (X i) x).fun_mul hinv
  have hfn : (fun y ↦ nwCostateWeight δ X y i) =
      fun y ↦ nwGaussianTerm δ (X i) y * (nwCostateDenom δ X y)⁻¹ := by
    ext y; simp only [nwCostateWeight_apply, div_eq_mul_inv]
  rw [hfn]
  refine hprod.congr_fderiv ?_
  ext d
  simp only [add_apply, sub_apply, sum_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
  set S := nwCostateDenom δ X x
  have hw : ∀ k : Fin M, nwCostateWeight δ X x k = nwGaussianTerm δ (X k) x * S⁻¹ :=
    fun k ↦ div_eq_mul_inv _ S
  have hsq_inv : (S ^ 2)⁻¹ = S⁻¹ * S⁻¹ := by rw [sq, mul_inv]
  simp only [hw, hsq_inv]
  calc nwGaussianTerm δ (X i) x * (-(S⁻¹ * S⁻¹) *
          ∑ j : Fin M, -δ⁻¹ * nwGaussianTerm δ (X j) x * ⟪x - X j, d⟫_ℝ) +
        S⁻¹ * (-δ⁻¹ * nwGaussianTerm δ (X i) x * ⟪x - X i, d⟫_ℝ)
      = (-δ⁻¹ * (nwGaussianTerm δ (X i) x * S⁻¹)) * ⟪x - X i, d⟫_ℝ -
          ∑ j : Fin M, (nwGaussianTerm δ (X i) x * S⁻¹) *
            ((-δ⁻¹ * (nwGaussianTerm δ (X j) x * S⁻¹)) * ⟪x - X j, d⟫_ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, add_comm]
          have hsub_sum : -δ⁻¹ * (nwGaussianTerm δ (X i) x * S⁻¹) * ⟪x - X i, d⟫_ℝ -
              ∑ j : Fin M, nwGaussianTerm δ (X i) x * S⁻¹ *
                (-δ⁻¹ * (nwGaussianTerm δ (X j) x * S⁻¹) * ⟪x - X j, d⟫_ℝ) =
              -δ⁻¹ * (nwGaussianTerm δ (X i) x * S⁻¹) * ⟪x - X i, d⟫_ℝ +
                -∑ j : Fin M, nwGaussianTerm δ (X i) x * S⁻¹ *
                  (-δ⁻¹ * (nwGaussianTerm δ (X j) x * S⁻¹) * ⟪x - X j, d⟫_ℝ) := sub_eq_add_neg _ _
          rw [hsub_sum, ← Finset.sum_neg_distrib]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = -δ⁻¹ * (nwGaussianTerm δ (X i) x * S⁻¹) *
          (⟪x - X i, d⟫_ℝ -
            ∑ j : Fin M, nwGaussianTerm δ (X j) x * S⁻¹ * ⟪x - X j, d⟫_ℝ) := by
          rw [mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit covariance-weighted Fréchet derivative of the Gaussian Nadaraya--Watson co-state
regression map: for `[NeZero M]` and `0 < δ`,
$$D_x \psi(x)\,d = -\frac{1}{\delta}\sum_{i=1}^M w_i(x)\langle x - X^{(i)}, d\rangle
  \bigl(P^{(i)} - \psi(x)\bigr).$$ -/
theorem fderiv_nwCostateReg_apply [NeZero M] {δ : ℝ} (hδ : 0 < δ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (P : Fin M → EuclideanSpace ℝ (Fin dm))
    (x d : EuclideanSpace ℝ (Fin dx)) :
    fderiv ℝ (nwCostateReg δ X P) x d =
      -δ⁻¹ • ∑ i : Fin M,
        (nwCostateWeight δ X x i * ⟪x - X i, d⟫_ℝ) • (P i - nwCostateReg δ X P x) := by
  have hfderiv : HasFDerivAt (nwCostateReg δ X P)
      (∑ i : Fin M, ((-δ⁻¹ * nwCostateWeight δ X x i) •
        (innerSL ℝ (x - X i) -
          ∑ j : Fin M, nwCostateWeight δ X x j • innerSL ℝ (x - X j))).smulRight (P i)) x := by
    rw [nwCostateReg_def]
    exact HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_nwCostateWeight hδ X x i).smul_const (P i)
  rw [hfderiv.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, sub_apply,
    Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  set c : ℝ := ∑ j : Fin M, nwCostateWeight δ X x j * ⟪x - X j, d⟫_ℝ
  have hstep1 : ∑ i : Fin M,
        ((-δ⁻¹ * nwCostateWeight δ X x i) * (⟪x - X i, d⟫_ℝ - c)) • P i =
      -δ⁻¹ • (∑ i : Fin M, (nwCostateWeight δ X x i * ⟪x - X i, d⟫_ℝ) • P i -
        ∑ i : Fin M, (nwCostateWeight δ X x i * c) • P i) := by
    rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  have hstep2 : ∑ i : Fin M, (nwCostateWeight δ X x i * c) • P i =
      ∑ i : Fin M, (nwCostateWeight δ X x i * ⟪x - X i, d⟫_ℝ) • nwCostateReg δ X P x := by
    calc ∑ i : Fin M, (nwCostateWeight δ X x i * c) • P i
        = c • ∑ i : Fin M, nwCostateWeight δ X x i • P i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
      _ = (∑ i : Fin M, nwCostateWeight δ X x i * ⟪x - X i, d⟫_ℝ) • nwCostateReg δ X P x := rfl
      _ = ∑ i : Fin M, (nwCostateWeight δ X x i * ⟪x - X i, d⟫_ℝ) • nwCostateReg δ X P x :=
          Finset.sum_smul
  rw [hstep1, hstep2, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm

/-- Convergence of the directional finite-difference approximation `nwDirectionalDiff` to the
exact directional Fréchet derivative $D_x \psi(x)\,d$ as $\Delta t \to 0$ ($\Delta t \ne 0$). -/
theorem tendsto_nwDirectionalDiff_nhdsWithin_zero [NeZero M] (δ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (P : Fin M → EuclideanSpace ℝ (Fin dm))
    (x d : EuclideanSpace ℝ (Fin dx)) :
    Tendsto (fun Δt ↦ nwDirectionalDiff δ Δt X P x d) (nhdsWithin 0 {0}ᶜ)
      (nhds (fderiv ℝ (nwCostateReg δ X P) x d)) := by
  have hdiff : DifferentiableAt ℝ (nwCostateReg δ X P) x :=
    (contDiff_nwCostateReg (n := 1) δ X P).differentiable one_ne_zero x
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hf_at : HasFDerivAt (nwCostateReg δ X P) (fderiv ℝ (nwCostateReg δ X P) x)
      (x + (0 : ℝ) • d) := by simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hcomp := hf_at.comp_hasDerivAt 0 hline
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hΔt
  rw [nwDirectionalDiff_of_ne_zero δ hΔt]
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero]

/-- Quantitative $O(|\Delta t|)$ Taylor remainder bound on compact closed balls: for `[NeZero M]`
and any closed ball $\overline{B}(c, R) \subset \mathbb{R}^{d_x}$, there exists $C \ge 0$ such that
whenever $x \in \overline{B}(c, R)$, $x + \Delta t\, d \in \overline{B}(c, R)$, and
$\Delta t \ne 0$,
$$\|\mathrm{nwDirectionalDiff}(\delta, \Delta t, X, P, x, d) - D_x \psi(x)\,d\|
  \le C |\Delta t| \|d\|^2.$$ -/
theorem exists_norm_nwDirectionalDiff_sub_fderiv_le_on_closedBall [NeZero M] (δ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (P : Fin M → EuclideanSpace ℝ (Fin dm))
    (c : EuclideanSpace ℝ (Fin dx)) (R : ℝ) :
    ∃ C ≥ 0, ∀ x ∈ Metric.closedBall c R, ∀ d : EuclideanSpace ℝ (Fin dx), ∀ Δt : ℝ,
      Δt ≠ 0 → x + Δt • d ∈ Metric.closedBall c R →
        ‖nwDirectionalDiff δ Δt X P x d - fderiv ℝ (nwCostateReg δ X P) x d‖ ≤
          C * |Δt| * ‖d‖ ^ 2 := by
  by_cases hR : 0 ≤ R
  · set f := nwCostateReg δ X P
    have hf_smooth : ContDiff ℝ (2 : ℕ) f := contDiff_nwCostateReg δ X P
    have hf_diff : Differentiable ℝ f :=
      (contDiff_nwCostateReg (n := 1) δ X P).differentiable one_ne_zero
    have hf'_smooth : ContDiff ℝ (1 : ℕ) (fderiv ℝ f) :=
      hf_smooth.fderiv_right (m := (1 : ℕ)) (by norm_num)
    have hf'_diff : Differentiable ℝ (fderiv ℝ f) := hf'_smooth.differentiable one_ne_zero
    have hf''_cont : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ f) y‖) :=
      (hf'_smooth.fderiv_right (m := (0 : ℕ)) (by norm_num)).continuous.norm
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall c R).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr hR) hf''_cont.continuousOn
    set C := ‖fderiv ℝ (fderiv ℝ f) x₀‖
    have hC_nn : 0 ≤ C := norm_nonneg (fderiv ℝ (fderiv ℝ f) x₀)
    have hC_bound : ∀ y ∈ Metric.closedBall c R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C :=
      fun y hy ↦ isMaxOn_iff.mp hx₀ y hy
    refine ⟨C, hC_nn, fun x hx d Δt hΔt hx_step ↦ ?_⟩
    let h : ℝ → EuclideanSpace ℝ (Fin dm) :=
      fun s ↦ f (x + (s * Δt) • d) - (s * Δt) • fderiv ℝ f x d
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + (s * Δt) • d ∈ Metric.closedBall c R := by
      intro s hs
      have hconv := convex_closedBall c R hx hx_step (sub_nonneg.mpr hs.2) hs.1
        (sub_add_cancel 1 s)
      rwa [show (1 - s) • x + s • (x + Δt • d) = x + (s * Δt) • d by module] at hconv
    have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt h (Δt • (fderiv ℝ f (x + (s * Δt) • d) d - fderiv ℝ f x d)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ ↦ t * Δt) Δt s := by
        simpa using (hasDerivAt_id s).mul_const Δt
      have h1 : HasDerivAt (fun t : ℝ ↦ f (x + (t * Δt) • d))
          (fderiv ℝ f (x + (s * Δt) • d) (Δt • d)) s := by
        simpa [Function.comp_def] using (hf_diff (x + (s * Δt) • d)).hasFDerivAt.comp_hasDerivAt
          s ((hlin.smul_const d).const_add x)
      have hsub := h1.sub (hlin.smul_const (fderiv ℝ f x d))
      rwa [map_smul, ← smul_sub] at hsub
    have hh_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv h s‖ ≤ C * |Δt| ^ 2 * ‖d‖ ^ 2 := by
      intro s hs
      rw [(hh_deriv s hs).deriv, norm_smul, Real.norm_eq_abs]
      have hlip : ‖fderiv ℝ f (x + (s * Δt) • d) - fderiv ℝ f x‖ ≤
          C * ‖(x + (s * Δt) • d) - x‖ :=
        (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ hf'_diff y) hC_bound hx (hseg s hs)
      have hdiff_norm : ‖(x + (s * Δt) • d) - x‖ ≤ |Δt| * ‖d‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hs.1, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg Δt) (norm_nonneg d)) hs.2
      have happly : ‖fderiv ℝ f (x + (s * Δt) • d) d - fderiv ℝ f x d‖ ≤
          C * (|Δt| * ‖d‖) * ‖d‖ :=
        calc ‖fderiv ℝ f (x + (s * Δt) • d) d - fderiv ℝ f x d‖
            = ‖(fderiv ℝ f (x + (s * Δt) • d) - fderiv ℝ f x) d‖ := by rw [sub_apply]
          _ ≤ ‖fderiv ℝ f (x + (s * Δt) • d) - fderiv ℝ f x‖ * ‖d‖ :=
              ContinuousLinearMap.le_opNorm _ d
          _ ≤ (C * ‖(x + (s * Δt) • d) - x‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
          _ ≤ C * (|Δt| * ‖d‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_norm hC_nn)
                (norm_nonneg d)
      calc |Δt| * ‖fderiv ℝ f (x + (s * Δt) • d) d - fderiv ℝ f x d‖
          ≤ |Δt| * (C * (|Δt| * ‖d‖) * ‖d‖) := mul_le_mul_of_nonneg_left happly (abs_nonneg Δt)
        _ = C * |Δt| ^ 2 * ‖d‖ ^ 2 := by ring
    have hmvt : ‖h 1 - h 0‖ ≤ (C * |Δt| ^ 2 * ‖d‖ ^ 2) * ‖(1 : ℝ) - 0‖ :=
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun s hs ↦ (hh_deriv s hs).differentiableAt) hh_norm
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hh_eval : h 1 - h 0 = Δt • (nwDirectionalDiff δ Δt X P x d - fderiv ℝ f x d) := by
      simp only [h, one_mul, zero_mul, zero_smul, add_zero, sub_zero,
        nwDirectionalDiff_of_ne_zero δ hΔt, smul_sub, smul_smul, mul_inv_cancel₀ hΔt, one_smul]
      abel
    rw [hh_eval, norm_smul, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
    refine le_of_mul_le_mul_left ?_ (abs_pos.mpr hΔt)
    calc |Δt| * ‖nwDirectionalDiff δ Δt X P x d - fderiv ℝ f x d‖
        ≤ C * |Δt| ^ 2 * ‖d‖ ^ 2 := hmvt
      _ = |Δt| * (C * |Δt| * ‖d‖ ^ 2) := by ring
  · refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
    rw [Metric.closedBall_eq_empty.mpr (not_le.mp hR)] at hx
    exact False.elim hx

end NadarayaWatsonCalculus

/-! ### 3. Schr\"odinger-Bridge Symmetric Sinkhorn Scaling and Rate Matrix -/

section SchrodingerBridge

variable {M dx : ℕ}

/-- Squared Mahalanobis norm $\|x\|_S^2 = x^{\mathrm{T}} S^{-1} x$ on $\mathbb{R}^{d_x}$. -/
noncomputable def mahalanobisSq (S : Matrix (Fin dx) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  ProbabilityTheory.mahalanobisForm S x
/-- Definitional unfolding of `mahalanobisSq`. -/
lemma mahalanobisSq_def (S : Matrix (Fin dx) (Fin dx) ℝ) :
    mahalanobisSq S = fun x ↦ ProbabilityTheory.mahalanobisForm S x := by
  ext x; rw [mahalanobisSq]
@[simp, grind =] lemma mahalanobisSq_apply (S : Matrix (Fin dx) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    mahalanobisSq S x = ProbabilityTheory.mahalanobisForm S x := by
  rw [mahalanobisSq]

/-- Bridge identity relating `mahalanobisSq S x` to `ProbabilityTheory.mahalanobisSq 0 S x`. -/
theorem mahalanobisSq_eq_probabilityTheory_mahalanobisSq (S : Matrix (Fin dx) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    mahalanobisSq S x = ProbabilityTheory.mahalanobisSq 0 S x := by
  rw [mahalanobisSq_apply, ProbabilityTheory.mahalanobisSq_eq_mahalanobisForm, sub_zero]

/-- Coordinatewise quadratic-form formula `x.ofLp ⬝ᵥ (S⁻¹ *ᵥ x.ofLp)` for `mahalanobisSq S x`. -/
theorem mahalanobisSq_eq_dotProduct (S : Matrix (Fin dx) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    mahalanobisSq S x = dotProduct x.ofLp (S⁻¹ *ᵥ x.ofLp) := by
  rw [mahalanobisSq_apply, ProbabilityTheory.mahalanobisForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

/-- At the origin, `mahalanobisSq` vanishes. -/
theorem mahalanobisSq_zero (S : Matrix (Fin dx) (Fin dx) ℝ) : mahalanobisSq S 0 = 0 := by
  rw [mahalanobisSq_apply, ProbabilityTheory.mahalanobisForm_zero]

/-- Evenness of `mahalanobisSq` under negation. -/
theorem mahalanobisSq_neg (S : Matrix (Fin dx) (Fin dx) ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    mahalanobisSq S (-x) = mahalanobisSq S x := by
  rw [mahalanobisSq_apply, ProbabilityTheory.mahalanobisForm_neg, ← mahalanobisSq_apply]

/-- Symmetry of `mahalanobisSq` on differences $x - y$. -/
theorem mahalanobisSq_sub_comm (S : Matrix (Fin dx) (Fin dx) ℝ)
    (x y : EuclideanSpace ℝ (Fin dx)) :
    mahalanobisSq S (x - y) = mahalanobisSq S (y - x) := by rw [← mahalanobisSq_neg, neg_sub]

/-- When $S$ is positive definite, `mahalanobisSq S x` is nonnegative for every $x$. -/
theorem mahalanobisSq_nonneg {S : Matrix (Fin dx) (Fin dx) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin dx)) : 0 ≤ mahalanobisSq S x := by
  rw [mahalanobisSq_apply]
  exact ProbabilityTheory.mahalanobisForm_nonneg hS x

/-- When $S$ is positive definite, `mahalanobisSq S x = 0` holds if and only if $x = 0$. -/
theorem mahalanobisSq_eq_zero_iff {S : Matrix (Fin dx) (Fin dx) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin dx)) : mahalanobisSq S x = 0 ↔ x = 0 := by
  rw [mahalanobisSq_apply]
  exact ProbabilityTheory.mahalanobisForm_eq_zero_iff hS x

/-- Symmetric Gaussian Schr\"odinger-bridge kernel matrix
$d^{(ij)} = \exp(-\|X^{(i)} - X^{(j)}\|_S^2 / (2\alpha))$. -/
noncomputable def schrodingerKernelMat (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-mahalanobisSq S (X i - X j) / (2 * α))
/-- Definitional unfolding of `schrodingerKernelMat`. -/
lemma schrodingerKernelMat_def (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    schrodingerKernelMat α S X =
      Matrix.of fun i j ↦ Real.exp (-mahalanobisSq S (X i - X j) / (2 * α)) := by
  rw [schrodingerKernelMat]
@[simp, grind =] lemma schrodingerKernelMat_apply (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i j : Fin M) :
    schrodingerKernelMat α S X i j = Real.exp (-mahalanobisSq S (X i - X j) / (2 * α)) := by
  rw [schrodingerKernelMat, Matrix.of_apply]

/-- Symmetry of the Gaussian Schr\"odinger-bridge kernel matrix. -/
theorem isSymm_schrodingerKernelMat (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : (schrodingerKernelMat α S X).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, schrodingerKernelMat_apply, mahalanobisSq_sub_comm]

/-- Every entry of `schrodingerKernelMat` is strictly positive. -/
theorem schrodingerKernelMat_pos (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i j : Fin M) :
    0 < schrodingerKernelMat α S X i j := Real.exp_pos _

/-- Every diagonal entry of `schrodingerKernelMat` equals $1$. -/
theorem schrodingerKernelMat_diag (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    schrodingerKernelMat α S X i i = 1 := by simp

/-- When $S$ is positive definite and $\alpha > 0$, every entry of `schrodingerKernelMat` is at
most $1$. -/
theorem schrodingerKernelMat_le_one {α : ℝ} (hα : 0 < α)
    {S : Matrix (Fin dx) (Fin dx) ℝ} (hS : S.PosDef)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i j : Fin M) :
    schrodingerKernelMat α S X i j ≤ 1 := by
  rw [schrodingerKernelMat_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mahalanobisSq_nonneg hS (X i - X j))) (by positivity)

private lemma diagonal_mul_mul_diagonal_apply (v : Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℝ)
    (i j : Fin M) : (Matrix.diagonal v * D * Matrix.diagonal v) i j = v i * D i j * v j := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- For a symmetric nonnegative matrix $D$ and a strictly positive vector $v$, the symmetric
scaling $\mathrm{diag}(v)\,D\,\mathrm{diag}(v)$ is doubly stochastic if and only if
$v_i \sum_j D_{ij} v_j = 1$ for every $i$. -/
theorem isDoublyStochastic_diagonal_mul_self_iff_mul_sum_eq_one
    {D : Matrix (Fin M) (Fin M) ℝ} (hSymm : D.IsSymm) (hNonneg : ∀ i j, 0 ≤ D i j)
    {v : Fin M → ℝ} (hv : ∀ i, 0 < v i) :
    (Matrix.diagonal v * D * Matrix.diagonal v).IsDoublyStochastic ↔
      ∀ i, v i * ∑ j, D i j * v j = 1 := by
  rw [Matrix.IsDoublyStochastic.diagonal_mul_self_iff hSymm v]
  refine ⟨fun ⟨_, hrow⟩ i ↦ ?_, fun hrow ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa only [mul_assoc, ← Finset.mul_sum] using hrow i
  · exact mul_nonneg (mul_nonneg (hv i).le (hNonneg i j)) (hv j).le
  · simpa only [mul_assoc, ← Finset.mul_sum] using hrow i

/-- **Existence and uniqueness of positive symmetric Sinkhorn scaling.** Every symmetric strictly
positive matrix $D \in \mathbb{R}^{M \times M}$ admits a unique strictly positive vector
$v \in (0, \infty)^M$ such that $\mathrm{diag}(v)\,D\,\mathrm{diag}(v)$ is doubly stochastic. -/
theorem existsUnique_pos_diagonal_mul_self_isDoublyStochastic
    {D : Matrix (Fin M) (Fin M) ℝ} (hSymm : D.IsSymm) (hPos : ∀ i j, 0 < D i j) :
    ∃! v : Fin M → ℝ,
      (∀ i, 0 < v i) ∧ (Matrix.diagonal v * D * Matrix.diagonal v).IsDoublyStochastic := by
  obtain ⟨u, w, hu, hw, hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling hPos (a := fun _ ↦ 1) (b := fun _ ↦ 1)
      (fun _ ↦ one_pos) (fun _ ↦ one_pos) rfl
  let P : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ u i * D i j * w j
  have hP_row : ∀ i, ∑ j, P i j = 1 := fun i ↦ by simpa [P] using hrow i
  have hP_col : ∀ j, ∑ i, P i j = 1 := fun j ↦ by simpa [P] using hcol j
  have hP_scale : Matrix.IsDiagonalScaling P D u w :=
    (Matrix.isDiagonalScaling_def P D u w).mpr fun i j ↦ Matrix.of_apply _ i j
  have hP_marg : Matrix.HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1) :=
    (Matrix.hasMarginals_def P _ _).mpr ⟨hP_row, hP_col⟩
  have hPt_scale : Matrix.IsDiagonalScaling Pᵀ D w u := by
    have htr := hP_scale.transpose; rwa [hSymm.eq] at htr
  have hPt_marg : Matrix.HasMarginals Pᵀ (fun _ ↦ 1) (fun _ ↦ 1) :=
    (Matrix.hasMarginals_def Pᵀ _ _).mpr ⟨hP_col, hP_row⟩
  have hP_symm : P = Pᵀ :=
    Matrix.IsDiagonalScaling.eq_of_hasMarginals hP_scale hPt_scale hPos hu hw hw hu
      hP_marg hPt_marg
  let v : Fin M → ℝ := fun i ↦ Real.sqrt (u i * w i)
  have hv_pos : ∀ i, 0 < v i := fun i ↦ Real.sqrt_pos.mpr (mul_pos (hu i) (hw i))
  have hv_eq_P : ∀ i j, v i * D i j * v j = P i j := by
    intro i j
    have hPji : P i j = w i * D i j * u j := by
      calc P i j = Pᵀ i j := congrFun (congrFun hP_symm i) j
        _ = u j * D j i * w i := by simp [P]
        _ = w i * D i j * u j := by
          rw [show D j i = D i j from congrFun (congrFun hSymm.eq i) j]; ring
    have hsq : (v i * D i j * v j) ^ 2 = P i j ^ 2 := by
      calc (v i * D i j * v j) ^ 2 = v i ^ 2 * D i j ^ 2 * v j ^ 2 := by ring
        _ = (u i * w i) * D i j ^ 2 * (u j * w j) := by
            simp only [v, Real.sq_sqrt (mul_pos (hu _) (hw _)).le]
        _ = (u i * D i j * w j) * (w i * D i j * u j) := by ring
        _ = P i j * P i j := by rw [← hPji]; simp [P]
        _ = P i j ^ 2 := (sq (P i j)).symm
    exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg (hv_pos i).le (hPos i j).le) (hv_pos j).le)
      (hP_scale.pos hPos hu hw i j).le).mp hsq
  have hv_ds : (Matrix.diagonal v * D * Matrix.diagonal v).IsDoublyStochastic := by
    rw [Matrix.isDoublyStochastic_iff]
    simp_rw [diagonal_mul_mul_diagonal_apply, hv_eq_P]
    exact ⟨fun i j ↦ (hP_scale.pos hPos hu hw i j).le, hP_row, hP_col⟩
  refine ⟨v, ⟨hv_pos, hv_ds⟩, ?_⟩
  rintro v' ⟨hv'_pos, hv'_ds⟩
  have hScale : Matrix.IsDiagonalScaling (Matrix.diagonal v * D * Matrix.diagonal v) D v v :=
    (Matrix.isDiagonalScaling_def _ _ _ _).mpr (diagonal_mul_mul_diagonal_apply v D)
  have hScale' : Matrix.IsDiagonalScaling (Matrix.diagonal v' * D * Matrix.diagonal v') D v' v' :=
    (Matrix.isDiagonalScaling_def _ _ _ _).mpr (diagonal_mul_mul_diagonal_apply v' D)
  have hMarg : Matrix.HasMarginals (Matrix.diagonal v * D * Matrix.diagonal v)
      (fun _ ↦ 1) (fun _ ↦ 1) :=
    (Matrix.hasMarginals_def _ _ _).mpr ⟨hv_ds.rowSum_eq_one, hv_ds.colSum_eq_one⟩
  have hMarg' : Matrix.HasMarginals (Matrix.diagonal v' * D * Matrix.diagonal v')
      (fun _ ↦ 1) (fun _ ↦ 1) :=
    (Matrix.hasMarginals_def _ _ _).mpr ⟨hv'_ds.rowSum_eq_one, hv'_ds.colSum_eq_one⟩
  have hMatEq := Matrix.IsDiagonalScaling.eq_of_hasMarginals hScale' hScale hPos
    hv'_pos hv'_pos hv_pos hv_pos hMarg' hMarg
  ext i
  have hdiag := congrFun (congrFun hMatEq i) i
  simp only [diagonal_mul_mul_diagonal_apply] at hdiag
  exact (sq_eq_sq₀ (hv'_pos i).le (hv_pos i).le).mp
    (mul_right_cancel₀ (hPos i i).ne' (by linear_combination hdiag))

/-- Equivalent fixed-point formulation of unique positive symmetric Sinkhorn scaling: for any
symmetric strictly positive matrix $D \in \mathbb{R}^{M \times M}$, there exists a unique
$v \in (0, \infty)^M$ satisfying $v_i \sum_j D_{ij} v_j = 1$ for all $i$. -/
theorem existsUnique_pos_mul_sum_eq_one
    {D : Matrix (Fin M) (Fin M) ℝ} (hSymm : D.IsSymm) (hPos : ∀ i j, 0 < D i j) :
    ∃! v : Fin M → ℝ, (∀ i, 0 < v i) ∧ ∀ i, v i * ∑ j, D i j * v j = 1 := by
  obtain ⟨v, ⟨hv_pos, hv_ds⟩, hv_uniq⟩ :=
    existsUnique_pos_diagonal_mul_self_isDoublyStochastic hSymm hPos
  have hNonneg : ∀ i j, 0 ≤ D i j := fun i j ↦ (hPos i j).le
  refine ⟨v, ⟨hv_pos, (isDoublyStochastic_diagonal_mul_self_iff_mul_sum_eq_one hSymm hNonneg
    hv_pos).mp hv_ds⟩, fun v' ⟨hv'_pos, hv'_eq⟩ ↦ hv_uniq v' ⟨hv'_pos,
      (isDoublyStochastic_diagonal_mul_self_iff_mul_sum_eq_one hSymm hNonneg hv'_pos).mpr hv'_eq⟩⟩

/-- Every nonnegative vector $v \ge 0$ solving $v_i \sum_j D_{ij} v_j = 1$ is automatically
strictly positive, so symmetric Sinkhorn scaling is also unique over $[0, \infty)^M$. -/
theorem existsUnique_nonneg_mul_sum_eq_one
    {D : Matrix (Fin M) (Fin M) ℝ} (hSymm : D.IsSymm) (hPos : ∀ i j, 0 < D i j) :
    ∃! v : Fin M → ℝ, (∀ i, 0 ≤ v i) ∧ ∀ i, v i * ∑ j, D i j * v j = 1 := by
  obtain ⟨v, ⟨hv_pos, hv_eq⟩, hv_uniq⟩ := existsUnique_pos_mul_sum_eq_one hSymm hPos
  refine ⟨v, ⟨fun i ↦ (hv_pos i).le, hv_eq⟩, fun v' ⟨hv'_nn, hv'_eq⟩ ↦ hv_uniq v' ⟨fun i ↦ ?_,
    hv'_eq⟩⟩
  refine lt_of_le_of_ne (hv'_nn i) fun hzero ↦ ?_
  have hi := hv'_eq i; rw [← hzero, zero_mul] at hi; linarith

/-- Canonical strictly positive symmetric Sinkhorn scaling vector $v \in (0, \infty)^M$ of
`schrodingerKernelMat α S X`. -/
noncomputable def schrodingerScalingVec (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : Fin M → ℝ :=
  (existsUnique_pos_diagonal_mul_self_isDoublyStochastic
    (isSymm_schrodingerKernelMat α S X) (schrodingerKernelMat_pos α S X)).choose
/-- Definitional unfolding of `schrodingerScalingVec`. -/
lemma schrodingerScalingVec_def (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    schrodingerScalingVec α S X =
      (existsUnique_pos_diagonal_mul_self_isDoublyStochastic
        (isSymm_schrodingerKernelMat α S X) (schrodingerKernelMat_pos α S X)).choose := by
  rw [schrodingerScalingVec]

/-- Symmetric bistochastic Schr\"odinger-bridge coupling matrix
$\mathrm{diag}(v)\,d\,\mathrm{diag}(v)$ with entries $v^{(i)} d^{(ij)} v^{(j)}$. -/
noncomputable def schrodingerBistochasticMat (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (schrodingerScalingVec α S X) * schrodingerKernelMat α S X *
    Matrix.diagonal (schrodingerScalingVec α S X)
/-- Definitional unfolding of `schrodingerBistochasticMat`. -/
lemma schrodingerBistochasticMat_def (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    schrodingerBistochasticMat α S X =
      Matrix.diagonal (schrodingerScalingVec α S X) * schrodingerKernelMat α S X *
        Matrix.diagonal (schrodingerScalingVec α S X) := by
  rw [schrodingerBistochasticMat]
@[simp, grind =] lemma schrodingerBistochasticMat_apply (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i j : Fin M) :
    schrodingerBistochasticMat α S X i j =
      schrodingerScalingVec α S X i * schrodingerKernelMat α S X i j *
        schrodingerScalingVec α S X j :=
  diagonal_mul_mul_diagonal_apply _ _ i j

/-- Defining specification of `schrodingerScalingVec`: every entry is strictly positive and
`schrodingerBistochasticMat α S X` is doubly stochastic. -/
theorem schrodingerScalingVec_spec (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (∀ i, 0 < schrodingerScalingVec α S X i) ∧
      (schrodingerBistochasticMat α S X).IsDoublyStochastic :=
  (existsUnique_pos_diagonal_mul_self_isDoublyStochastic
    (isSymm_schrodingerKernelMat α S X) (schrodingerKernelMat_pos α S X)).choose_spec.1

/-- Strict positivity $v^{(i)} > 0$ of every component of `schrodingerScalingVec`. -/
theorem schrodingerScalingVec_pos (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    0 < schrodingerScalingVec α S X i := (schrodingerScalingVec_spec α S X).1 i

/-- `schrodingerBistochasticMat α S X` is doubly stochastic. -/
theorem isDoublyStochastic_schrodingerBistochasticMat (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (schrodingerBistochasticMat α S X).IsDoublyStochastic :=
  (schrodingerScalingVec_spec α S X).2

/-- Uniqueness characterization of `schrodingerScalingVec`: any strictly positive vector making
$\mathrm{diag}(v)\,d\,\mathrm{diag}(v)$ doubly stochastic equals `schrodingerScalingVec α S X`. -/
theorem eq_schrodingerScalingVec_of_isDoublyStochastic (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) {v : Fin M → ℝ} (hv : ∀ i, 0 < v i)
    (hds : (Matrix.diagonal v * schrodingerKernelMat α S X *
      Matrix.diagonal v).IsDoublyStochastic) :
    v = schrodingerScalingVec α S X :=
  (existsUnique_pos_diagonal_mul_self_isDoublyStochastic
    (isSymm_schrodingerKernelMat α S X) (schrodingerKernelMat_pos α S X)).choose_spec.2 v ⟨hv, hds⟩

/-- Fixed-point identity $v^{(i)} \sum_j d^{(ij)} v^{(j)} = 1$ for `schrodingerScalingVec`. -/
theorem schrodingerScalingVec_mul_sum_eq_one (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    schrodingerScalingVec α S X i *
      ∑ j, schrodingerKernelMat α S X i j * schrodingerScalingVec α S X j = 1 :=
  (isDoublyStochastic_diagonal_mul_self_iff_mul_sum_eq_one (isSymm_schrodingerKernelMat α S X)
    (fun a b ↦ (schrodingerKernelMat_pos α S X a b).le) (schrodingerScalingVec_pos α S X)).mp
    (isDoublyStochastic_schrodingerBistochasticMat α S X) i

/-- Closed-form evaluation of `schrodingerScalingVec` when all particles coincide at $x_0$: every
scaling factor equals $M^{-1/2}$. -/
@[simp]
theorem schrodingerScalingVec_const (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    schrodingerScalingVec α S (fun _ ↦ x₀) i = (Real.sqrt M)⁻¹ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Fin.elim0 i
  · have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hv_eq : (fun _ : Fin M ↦ (Real.sqrt M)⁻¹) =
        schrodingerScalingVec α S (fun _ ↦ x₀) := by
      refine eq_schrodingerScalingVec_of_isDoublyStochastic α S (fun _ ↦ x₀)
        (fun _ ↦ inv_pos.mpr hsqrt_pos) ?_
      rw [isDoublyStochastic_diagonal_mul_self_iff_mul_sum_eq_one
        (isSymm_schrodingerKernelMat α S _) (fun a b ↦ (schrodingerKernelMat_pos α S _ a b).le)
        (fun _ ↦ inv_pos.mpr hsqrt_pos)]
      intro k
      simp only [schrodingerKernelMat_apply, sub_self, mahalanobisSq_zero, neg_zero, zero_div,
        Real.exp_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (Real.sqrt M)⁻¹ * ((M : ℝ) * (Real.sqrt M)⁻¹)
          = (M : ℝ) / (Real.sqrt M * Real.sqrt M) := by ring
        _ = 1 := by rw [Real.mul_self_sqrt hM_pos.le, div_self hM_pos.ne']
    exact (congrFun hv_eq i).symm

/-- Every entry of `schrodingerBistochasticMat` is strictly positive. -/
theorem schrodingerBistochasticMat_pos (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i j : Fin M) :
    0 < schrodingerBistochasticMat α S X i j := by
  rw [schrodingerBistochasticMat_apply]
  exact mul_pos (mul_pos (schrodingerScalingVec_pos α S X i) (schrodingerKernelMat_pos α S X i j))
    (schrodingerScalingVec_pos α S X j)

/-- Symmetry of `schrodingerBistochasticMat`. -/
theorem isSymm_schrodingerBistochasticMat (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (schrodingerBistochasticMat α S X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, schrodingerBistochasticMat_apply]
  rw [show schrodingerKernelMat α S X j i = schrodingerKernelMat α S X i j from
    congrFun (congrFun (isSymm_schrodingerKernelMat α S X).eq i) j]; ring

/-- Schr\"odinger-bridge / Marshall--Coifman ensemble interaction rate matrix
$\mu = \alpha^{-1}(\mathrm{diag}(v)\,d\,\mathrm{diag}(v) - I)$. -/
noncomputable def schrodingerRateMat (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : Matrix (Fin M) (Fin M) ℝ :=
  α⁻¹ • (schrodingerBistochasticMat α S X - (1 : Matrix (Fin M) (Fin M) ℝ))
/-- Definitional unfolding of `schrodingerRateMat`. -/
lemma schrodingerRateMat_def (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    schrodingerRateMat α S X =
      α⁻¹ • (schrodingerBistochasticMat α S X - (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  rw [schrodingerRateMat]
@[simp, grind =] lemma schrodingerRateMat_apply (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i j : Fin M) :
    schrodingerRateMat α S X i j =
      α⁻¹ * (schrodingerBistochasticMat α S X i j - if i = j then 1 else 0) := by
  simp [schrodingerRateMat_def, Matrix.one_apply]

/-- Explicit entrywise formula
$\mu^{(ij)} = \alpha^{-1}(v^{(i)} d^{(ij)} v^{(j)} - \delta_{ij})$ for `schrodingerRateMat`. -/
theorem schrodingerRateMat_eq (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i j : Fin M) :
    schrodingerRateMat α S X i j =
      α⁻¹ * (schrodingerScalingVec α S X i * schrodingerKernelMat α S X i j *
        schrodingerScalingVec α S X j - if i = j then 1 else 0) := by
  rw [schrodingerRateMat_apply, schrodingerBistochasticMat_apply]

/-- Symmetry $\mu^{\mathrm{T}} = \mu$ of `schrodingerRateMat`. -/
theorem isSymm_schrodingerRateMat (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : (schrodingerRateMat α S X).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, schrodingerRateMat_apply, schrodingerRateMat_apply,
    show schrodingerBistochasticMat α S X j i = schrodingerBistochasticMat α S X i j from
      congrFun (congrFun (isSymm_schrodingerBistochasticMat α S X).eq i) j]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Zero column-sum and row-sum conservation laws
$(\forall j,\, \sum_i \mu^{(ij)} = 0) \wedge (\forall i,\, \sum_j \mu^{(ij)} = 0)$ for
`schrodingerRateMat`. -/
theorem sum_schrodingerRateMat_eq_zero (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (∀ j, ∑ i, schrodingerRateMat α S X i j = 0) ∧
      (∀ i, ∑ j, schrodingerRateMat α S X i j = 0) := by
  have hds := isDoublyStochastic_schrodingerBistochasticMat α S X
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [schrodingerRateMat_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hds.colSum_eq_one j, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]
  · simp only [schrodingerRateMat_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hds.rowSum_eq_one i, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]

/-- Constant annihilation: `schrodingerRateMat` maps constant vectors in any real module to $0$. -/
theorem sum_schrodingerRateMat_smul_const {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (c : E) (i : Fin M) : ∑ j : Fin M, schrodingerRateMat α S X i j • c = 0 := by
  rw [← Finset.sum_smul, (sum_schrodingerRateMat_eq_zero α S X).2 i, zero_smul]

/-- Ensemble-sum conservation: the net Schr\"odinger-bridge interaction force summed across all
particles $i = 1, \dots, M$ vanishes identically for any ensemble $Z : \mathrm{Fin}\,M \to E$. -/
theorem sum_sum_schrodingerRateMat_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (Z : Fin M → E) : ∑ i : Fin M, ∑ j : Fin M, schrodingerRateMat α S X i j • Z j = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← Finset.sum_smul, (sum_schrodingerRateMat_eq_zero α S X).1 j, zero_smul]

/-- Exact graph-Laplacian Dirichlet-form identity for `schrodingerRateMat`: for every
$z \in \mathbb{R}^M$,
$$\sum_{i,j=1}^M z_i \mu^{(ij)} z_j
  = -\frac{1}{2\alpha}\sum_{i,j=1}^M B^{(ij)} (z_i - z_j)^2,$$
where $B = \mathrm{schrodingerBistochasticMat}(\alpha, S, X)$. -/
theorem sum_mul_schrodingerRateMat_mul_eq_neg_dirichlet (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (z : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, z i * schrodingerRateMat α S X i j * z j =
      -(2 * α)⁻¹ * ∑ i : Fin M, ∑ j : Fin M,
        schrodingerBistochasticMat α S X i j * (z i - z j) ^ 2 := by
  set B := schrodingerBistochasticMat α S X
  have hds := isDoublyStochastic_schrodingerBistochasticMat α S X
  have hrow_sq : ∑ i : Fin M, ∑ j : Fin M, B i j * z i ^ 2 = ∑ i : Fin M, z i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hds.rowSum_eq_one i, one_mul]
  have hcol_sq : ∑ i : Fin M, ∑ j : Fin M, B i j * z j ^ 2 = ∑ i : Fin M, z i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hds.colSum_eq_one j, one_mul]
  have hdir : ∑ i : Fin M, ∑ j : Fin M, B i j * (z i - z j) ^ 2 =
      2 * (∑ i : Fin M, z i ^ 2 - ∑ i : Fin M, ∑ j : Fin M, z i * B i j * z j) := by
    have hexp : ∀ i j : Fin M, B i j * (z i - z j) ^ 2 =
        (B i j * z i ^ 2 + B i j * z j ^ 2) - 2 * (z i * B i j * z j) := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hrow_sq, hcol_sq]; ring
  have hlhs : ∑ i : Fin M, ∑ j : Fin M, z i * schrodingerRateMat α S X i j * z j =
      α⁻¹ * (∑ i : Fin M, ∑ j : Fin M, z i * B i j * z j - ∑ i : Fin M, z i ^ 2) := by
    have hterm : ∀ i j : Fin M, z i * schrodingerRateMat α S X i j * z j =
        α⁻¹ * (z i * B i j * z j - if i = j then z i ^ 2 else 0) := by
      intro i j; rw [schrodingerRateMat_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, B]; ring
      · simp only [hij, ↓reduceIte, sub_zero, B]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [hlhs, hdir, mul_inv]; ring

/-- Negative semidefiniteness of `schrodingerRateMat` for $\alpha > 0$:
$\sum_{i,j} z_i \mu^{(ij)} z_j \le 0$ for every $z \in \mathbb{R}^M$. -/
theorem sum_mul_schrodingerRateMat_mul_nonpos {α : ℝ} (hα : 0 < α)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) (z : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, z i * schrodingerRateMat α S X i j * z j ≤ 0 := by
  rw [sum_mul_schrodingerRateMat_mul_eq_neg_dirichlet]
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (schrodingerBistochasticMat_pos α S X i j).le (sq_nonneg _)

/-- Strict spectral-gap kernel characterization for $\alpha > 0$: the quadratic form
$\sum_{i,j} z_i \mu^{(ij)} z_j$ vanishes if and only if $z$ is constant on $\mathrm{Fin}\,M$. -/
theorem sum_mul_schrodingerRateMat_mul_eq_zero_iff {α : ℝ} (hα : 0 < α)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) (z : Fin M → ℝ) :
    (∑ i : Fin M, ∑ j : Fin M, z i * schrodingerRateMat α S X i j * z j = 0) ↔
      ∃ c : ℝ, ∀ i : Fin M, z i = c := by
  rw [sum_mul_schrodingerRateMat_mul_eq_neg_dirichlet]
  have hcoef : -(2 * α)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  rw [mul_eq_zero, or_iff_right hcoef]
  have hnonneg : ∀ i j : Fin M,
      0 ≤ schrodingerBistochasticMat α S X i j * (z i - z j) ^ 2 := fun i j ↦
    mul_nonneg (schrodingerBistochasticMat_pos α S X i j).le (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j]
  simp_rw [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg _ j, Finset.mem_univ, forall_true_left,
    mul_eq_zero]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · refine ⟨z ⟨0, hM⟩, fun i ↦ ?_⟩
      rcases h i ⟨0, hM⟩ with hB | hsq
      · exact absurd hB (schrodingerBistochasticMat_pos α S X i ⟨0, hM⟩).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨c, hc⟩ i j
    right; rw [hc i, hc j, sub_self, sq, zero_mul]

end SchrodingerBridge

end Papers.arxiv_2510_00937
