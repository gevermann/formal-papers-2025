module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599v3,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12599.MarkovPreliminaries
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order

/-!
# $\chi^2$ Divergence, Flat-Metric Geodesic Strong Convexity, and Block Spectral Acceleration

This module formalizes under standard Lean axioms the $\chi^2$-divergence method for accelerated
continuous-time Markov chain Monte Carlo on a finite state space $V$, its affine-linear block
Hamiltonian ODE representation, its flat-metric geodesic $\lambda$-strong convexity with respect to
the Moore–Penrose pseudoinverse of the constant Onsager response matrix $K = -\omega$, and the
exact spectral comparison between the $2|V| \times 2|V|$ damped Hamiltonian matrix $L$ and the
reversible Markov generator $Q$.

## Main declarations

* **$\chi^2$ divergence, Euclidean gradient, and constant Onsager matrix**: `chiSqDiv`,
  `gradChiSqDiv`, `chiSqDiv_nonneg`, `chiSqDiv_eq_zero_iff`, `hasDerivAt_chiSqDiv_coord`,
  `chiSqOnsager`, `posSemidef_chiSqOnsager`, `isSymm_chiSqOnsager`, `chiSqOnsager_row_sum`,
  `chiSqDiv_bregman_identity`.
* **Maximum symmetric eigenvalue and flat-metric geodesic $\lambda$-strong convexity**:
  `maxSymmEigenvalue`, `dotProduct_mulVec_le_maxSymmEigenvalue`,
  `maxSymmEigenvalue_covariancePseudoInverse_chiSqOnsager_pos`,
  `chiSqDiv_geodesic_strong_convexity`, `exists_chiSqDiv_geodesic_strong_convexity`.
* **Block matrix $L$ and affine-linear ODE equivalence**: `chiSqBlockMatrix`,
  `IsChiSqComponentODESol`, `IsChiSqBlockODESol`, `chiSqComponentODE_iff_blockMatrix`,
  `chiSqComponentODE_iff_blockMatrix_deriv`, `isChiSqComponentODESol_iff_blockODESol`.
* **Block determinant identity and eigenvalue correspondence**: `det_chiSqBlockMatrix_sub_smul`,
  `det_chiSqBlockMatrix_map_complex_sub_smul`, `eigenvalue_real_of_chiSqBlockMatrix`,
  `mem_spectrum_real_Q_of_chiSqBlockMatrix`, `chiSqQuadRootPlus`, `chiSqQuadRootMinus`,
  `chiSqComplexQuadRootPlus`, `chiSqComplexQuadRootMinus`,
  `mem_spectrum_complex_chiSqBlockMatrix_quadRoots`, `exists_eigenvalue_complex_chiSqBlockMatrix`,
  `mem_spectrum_real_chiSqBlockMatrix_quadRoots_of_discrim_nonneg`,
  `zero_mem_spectrum_Q_and_chiSqBlockMatrix`.
* **Spectral gap acceleration and optimal damping**: `negEigenvalues`, `largestNegEigenvalue`,
  `negEigenvalues_finite_and_nonempty`, `largestNegEigenvalue_mem`, `le_largestNegEigenvalue`,
  `negEigenvalues_chiSqBlockMatrix_finite_and_nonempty`,
  `largestNegEigenvalue_chiSqBlockMatrix_mem`, `largestNegEigenvalue_chiSqBlockMatrix_eq`,
  `re_le_largestNegEigenvalue_chiSqBlockMatrix_of_mem_spectrum_complex`,
  `two_mul_sqrt_abs_lt_abs_add_one`, `largestNegEigenvalue_chiSqBlockMatrix_lt_of_mem_Ico`,
  `exists_damping_largestNegEigenvalue_chiSqBlockMatrix_lt`,
  `largestNegEigenvalue_chiSqBlockMatrix_optimal`,
  `strictMonoOn_largestNegEigenvalue_chiSqBlockMatrix`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Section 3.1 (lines 444–468): $\chi^2$ divergence potential, componentwise damped Hamiltonian ODE
  (Eq. (26), line 447), and $2n \times 2n$ affine-linear block matrix system with $L$ (Eq. (27),
  line 457).
* Section 4.4.1 (lines 625–635): exact quadratic Bregman identity for the $\chi^2$ divergence and
  flat-metric geodesic $\lambda$-strong convexity bound
  $0 < \lambda \le (\min_i \pi_i^{-1}) / \lambda_{\max}((-\omega)^\dagger)$.
* Section 4.4.1 (Lemma 7, Eq. (35), lines 642–664): block determinant factorization
  $\det(L - \mu I_{2n}) = \det(\mu(d + \mu) I_n - Q)$, real and complex eigenvalue correspondence
  between $L$ and $Q$, and shared $0$ eigenvalue.
* Section 4.4.1 (Theorem 8 and Remark 9, lines 666–688): largest negative eigenvalue comparison
  $\mu_* < \alpha_*$ for $|\alpha_*| < 1$ and $d \in [2\sqrt{|\alpha_*|}, |\alpha_*| + 1)$,
  strict monotonicity in $d$, and optimal rate $\mu_* = -\sqrt{|\alpha_*|}$ at
  $d = 2\sqrt{|\alpha_*|}$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder Polynomial

namespace Papers.arxiv_2505_12599

/-! ### 1. $\chi^2$ divergence, Euclidean gradient, and constant Onsager matrix -/

section ChiSqDivergenceAndOnsager
variable {V : Type*}

/-- Euclidean gradient $\nabla_p \mathcal{U}(p)_i = \frac{p_i}{\pi_i} - 1$ of the $\chi^2$
divergence at $p$. -/
@[nolint defsWithUnderscore]
noncomputable def gradChiSqDiv (π p : V → ℝ) : V → ℝ :=
  fun i ↦ p i / π i - 1

/-- Definitional expansion of `gradChiSqDiv`. -/
lemma gradChiSqDiv_def (π p : V → ℝ) :
    gradChiSqDiv π p = fun i ↦ p i / π i - 1 := by rfl

/-- Coordinatewise evaluation of `gradChiSqDiv`. -/
@[simp, grind =] lemma gradChiSqDiv_apply (π p : V → ℝ) (i : V) :
    gradChiSqDiv π p i = p i / π i - 1 := by rfl

/-- Constant Onsager response matrix $K = -\omega = -\mathrm{diag}(\pi)\,Q$ associated to the
$\chi^2$ divergence and uniform activation $\theta_{ij} = 1$. -/
@[nolint defsWithUnderscore]
def chiSqOnsager (π : V → ℝ) (Q : Matrix V V ℝ) : Matrix V V ℝ := -edgeWeight π Q

/-- Definitional expansion of `chiSqOnsager`. -/
lemma chiSqOnsager_def (π : V → ℝ) (Q : Matrix V V ℝ) :
    chiSqOnsager π Q = -edgeWeight π Q := by rfl

/-- Entrywise evaluation of `chiSqOnsager`. -/
@[simp, grind =] lemma chiSqOnsager_apply (π : V → ℝ) (Q : Matrix V V ℝ) (i j : V) :
    chiSqOnsager π Q i j = -(π i * Q i j) := by rfl

/-- Under detailed balance, `chiSqOnsager π Q` is symmetric. -/
theorem isSymm_chiSqOnsager {π : V → ℝ} {Q : Matrix V V ℝ}
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    (chiSqOnsager π Q).IsSymm :=
  (isSymm_edgeWeight hRev).neg

section FintypeChiSq
variable [Fintype V]

/-- The $\chi^2$ divergence $\mathcal{U}(p) = \frac{1}{2}\sum_{i \in V} \frac{(p_i - \pi_i)^2}
{\pi_i}$ of a state vector $p : V \to \mathbb{R}$ with respect to $\pi : V \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chiSqDiv (π p : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (p i - π i) ^ 2 / π i

/-- Definitional expansion of `chiSqDiv`. -/
lemma chiSqDiv_def (π p : V → ℝ) :
    chiSqDiv π p = (1 / 2 : ℝ) * ∑ i, (p i - π i) ^ 2 / π i := by rfl

/-- The $\chi^2$ divergence vanishes at $p = \pi$. -/
@[simp, grind =] lemma chiSqDiv_self (π : V → ℝ) : chiSqDiv π π = 0 := by
  simp [chiSqDiv_def]

/-- For strictly positive target weights $\pi > 0$, `chiSqDiv π p` is nonnegative for every
$p : V \to \mathbb{R}$. -/
theorem chiSqDiv_nonneg {π : V → ℝ} (hπ : ∀ i, 0 < π i) (p : V → ℝ) :
    0 ≤ chiSqDiv π p := by
  rw [chiSqDiv_def]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hπ i).le)

/-- For strictly positive target weights $\pi > 0$, `chiSqDiv π p = 0` if and only if $p = \pi$. -/
theorem chiSqDiv_eq_zero_iff {π : V → ℝ} (hπ : ∀ i, 0 < π i) {p : V → ℝ} :
    chiSqDiv π p = 0 ↔ p = π := by
  rw [chiSqDiv_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (hπ i).le)]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by subst h; simp⟩
  have hi := h i (Finset.mem_univ i)
  rw [div_eq_zero_iff, or_iff_left (hπ i).ne', sq_eq_zero_iff, sub_eq_zero] at hi
  exact hi

/-- Coordinatewise partial derivative of `chiSqDiv π` along the $i$-th coordinate direction equals
`gradChiSqDiv π p i`. -/
theorem hasDerivAt_chiSqDiv_coord [DecidableEq V] {π : V → ℝ} (hπ : ∀ j, π j ≠ 0)
    (p : V → ℝ) (i : V) :
    HasDerivAt (fun x : ℝ ↦ chiSqDiv π (Function.update p i x)) (gradChiSqDiv π p i) (p i) := by
  have hcoord : ∀ j : V, HasDerivAt
      (fun x : ℝ ↦ (Function.update p i x j - π j) ^ 2 / π j)
      (if j = i then 2 * (p i - π i) / π i else 0) (p i) := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun x : ℝ ↦ x - π j) 1 (p j) := (hasDerivAt_id (p j)).sub_const (π j)
      have h2 : HasDerivAt (fun x : ℝ ↦ (x - π j) * (x - π j)) (2 * (p j - π j)) (p j) := by
        convert h1.mul h1 using 1; ring
      have h3 : HasDerivAt (fun x : ℝ ↦ (x - π j) ^ 2) (2 * (p j - π j)) (p j) := by
        simpa only [sq] using h2
      simpa [div_eq_mul_inv] using h3.mul_const (π j)⁻¹
    · simp only [Function.update_of_ne hji, hji, ↓reduceIte]
      exact hasDerivAt_const (p i) _
  have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset V))
    fun j _ ↦ hcoord j).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ∑ j : V, (if j = i then 2 * (p i - π i) / π i else 0) =
      gradChiSqDiv π p i := by
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte, gradChiSqDiv_apply]
    have hne : π i ≠ 0 := hπ i
    field_simp [hne]
  simpa only [chiSqDiv_def, hval] using hsum

/-- Whenever $\pi \ge 0$ and $Q$ is a reversible Markov generator, `chiSqOnsager π Q` is positive
semidefinite. -/
theorem posSemidef_chiSqOnsager {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    (chiSqOnsager π Q).PosSemidef :=
  posSemidef_neg_edgeWeight hπ hQ hRev

/-- Every row of `chiSqOnsager π Q` sums to $0$ when $Q$ is a Markov generator. -/
theorem chiSqOnsager_row_sum (π : V → ℝ) {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator) (i : V) :
    ∑ j, chiSqOnsager π Q i j = 0 := by
  simp [chiSqOnsager_apply, Finset.sum_neg_distrib, ← Finset.mul_sum, hQ.row_sum i]

/-- Exact second-order Bregman identity for `chiSqDiv`: for strictly positive $\pi > 0$ and any
vectors $p, \hat{p} : V \to \mathbb{R}$,
$\mathcal{U}(\hat{p}) - \mathcal{U}(p) - (\hat{p} - p) \cdot \nabla_p\mathcal{U}(p) =
\frac{1}{2}\sum_{i \in V} \frac{(\hat{p}_i - p_i)^2}{\pi_i}$. -/
theorem chiSqDiv_bregman_identity {π : V → ℝ} (hπ : ∀ i, 0 < π i) (p pHat : V → ℝ) :
    chiSqDiv π pHat - chiSqDiv π p - (pHat - p) ⬝ᵥ gradChiSqDiv π p =
      (1 / 2 : ℝ) * ∑ i, (pHat i - p i) ^ 2 / π i := by
  simp only [chiSqDiv_def, dotProduct, Pi.sub_apply, gradChiSqDiv_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : π i ≠ 0 := (hπ i).ne'
  field_simp [hne]
  ring

end FintypeChiSq
end ChiSqDivergenceAndOnsager

/-! ### 2. Maximum symmetric eigenvalue and flat-metric geodesic $\lambda$-strong convexity -/

section GeodesicStrongConvexity
variable {V : Type*} [Fintype V]

/-- Largest eigenvalue $\lambda_{\max}(A) = \max_{i \in V} \lambda_i(A)$ of a real symmetric matrix
$A \in \mathbb{R}^{V \times V}$ on a nonempty finite state space $V$. -/
@[nolint defsWithUnderscore]
noncomputable def maxSymmEigenvalue [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm) : ℝ :=
  have := Classical.decEq V
  Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues

/-- Definitional expansion of `maxSymmEigenvalue` when `[DecidableEq V]` is in scope. -/
lemma maxSymmEigenvalue_eq_sup' [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    maxSymmEigenvalue hA =
      Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues := by
  unfold maxSymmEigenvalue
  congr!

/-- Every eigenvalue of a real symmetric matrix $A$ is bounded above by `maxSymmEigenvalue hA`. -/
lemma eigenvalues_le_maxSymmEigenvalue [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (i : V) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ maxSymmEigenvalue hA := by
  rw [maxSymmEigenvalue_eq_sup']
  exact Finset.le_sup' (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues (Finset.mem_univ i)

/-- Rayleigh upper bound for real symmetric matrices: for every $v : V \to \mathbb{R}$,
$v \cdot (A v) \le \lambda_{\max}(A)\,(v \cdot v)$. -/
theorem dotProduct_mulVec_le_maxSymmEigenvalue [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (v : V → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ maxSymmEigenvalue hA * (v ⬝ᵥ v) := by
  classical
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hle : A ≤ maxSymmEigenvalue hA • (1 : Matrix V V ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one,
      le_algebraMap_iff_spectrum_le hH.isSelfAdjoint, hH.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact eigenvalues_le_maxSymmEigenvalue hA i
  have hpsd : (maxSymmEigenvalue hA • (1 : Matrix V V ℝ) - A).PosSemidef :=
    Matrix.le_iff.mp hle
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
  linarith

/-- On a nontrivial finite state space $V$ with strictly positive target distribution $\pi$ and
irreducible reversible generator $Q$, the Moore–Penrose pseudoinverse
$K^\dagger = (-\omega)^\dagger$ has strictly positive largest eigenvalue. -/
theorem maxSymmEigenvalue_covariancePseudoInverse_chiSqOnsager_pos [Nontrivial V] [DecidableEq V]
    {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    0 < maxSymmEigenvalue
      (Matrix.posSemidef_covariancePseudoInverse (chiSqOnsager π Q)).isHermitian.isSymm := by
  set K := chiSqOnsager π Q
  have hKpsd : K.PosSemidef :=
    posSemidef_chiSqOnsager hπ.nonneg hIrr.isMarkovGenerator hRev
  have hKpinvSymm : K.covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse K).isHermitian.isSymm
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  set v : V → ℝ := Function.update (Function.update 0 i 1) j (-1)
  have hv_mem : v ∈ simplexTangent V := by
    rw [mem_simplexTangent_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [v, Function.update_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
    simp only [Function.update_of_ne hij, Function.update_self]
    have hrest : ∑ x ∈ (Finset.univ.erase j).erase i,
        Function.update (Function.update (0 : V → ℝ) i 1) j (-1) x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxi, hxj]
    rw [hrest]
    ring
  have hv_ne : v ≠ 0 := by
    intro h0
    have hi := congrFun h0 i
    simp [v, hij] at hi
  have hKv_pos : 0 < v ⬝ᵥ (K *ᵥ v) := by
    simpa [K, chiSqOnsager_def, Matrix.neg_mulVec, dotProduct_neg] using
      dotProduct_mulVec_edgeWeight_neg_of_mem_simplexTangent hπ.pos hIrr hRev hv_mem hv_ne
  have hKv_ne : K *ᵥ v ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hKv_pos
    exact lt_irrefl 0 hKv_pos
  have hKpinv_ne : K.covariancePseudoInverse ≠ 0 := by
    intro h0
    have hpen := Matrix.mul_covariancePseudoInverse_mul hKpsd
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hpen
    exact hKv_ne (by rw [← hpen, Matrix.zero_mulVec])
  let hH := Matrix.isHermitian_iff_isSymm.mpr hKpinvSymm
  have heig_ne : hH.eigenvalues ≠ 0 := hH.eigenvalues_eq_zero_iff.not.mpr hKpinv_ne
  obtain ⟨k, hk⟩ := Function.ne_iff.mp heig_ne
  have hk_nonneg : 0 ≤ hH.eigenvalues k :=
    (Matrix.posSemidef_covariancePseudoInverse K).eigenvalues_nonneg k
  have hk_pos : 0 < hH.eigenvalues k := lt_of_le_of_ne hk_nonneg (Ne.symm hk)
  exact lt_of_lt_of_le hk_pos (eigenvalues_le_maxSymmEigenvalue hKpinvSymm k)

/-- Flat-metric geodesic $\lambda$-strong convexity of the $\chi^2$ divergence: on a nontrivial
finite state space $V$ with strictly positive target distribution $\pi$ and irreducible reversible
Markov generator $Q$, every $\lambda \in (0, (\min_i \pi_i^{-1}) / \lambda_{\max}(K^\dagger)]$
satisfies
$\mathcal{U}(p) + (\hat{p} - p) \cdot \nabla_p\mathcal{U}(p) +
\frac{\lambda}{2} (\hat{p} - p) \cdot (K^\dagger (\hat{p} - p)) \le \mathcal{U}(\hat{p})$
for all $p, \hat{p} : V \to \mathbb{R}$. -/
theorem chiSqDiv_geodesic_strong_convexity [Nontrivial V] [DecidableEq V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (π i)⁻¹)) /
      maxSymmEigenvalue
        (Matrix.posSemidef_covariancePseudoInverse (chiSqOnsager π Q)).isHermitian.isSymm)
    (p pHat : V → ℝ) :
    chiSqDiv π p + (pHat - p) ⬝ᵥ gradChiSqDiv π p +
      (lam / 2) * ((pHat - p) ⬝ᵥ ((chiSqOnsager π Q).covariancePseudoInverse *ᵥ (pHat - p))) ≤
      chiSqDiv π pHat := by
  set hKpinvSymm :=
    (Matrix.posSemidef_covariancePseudoInverse (chiSqOnsager π Q)).isHermitian.isSymm
  have hmax_pos : 0 < maxSymmEigenvalue hKpinvSymm :=
    maxSymmEigenvalue_covariancePseudoInverse_chiSqOnsager_pos hπ hIrr hRev
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i : V ↦ (π i)⁻¹)
  have hlam_mul : lam * maxSymmEigenvalue hKpinvSymm ≤ m :=
    (le_div_iff₀ hmax_pos).mp hlam_le
  have hrayleigh := dotProduct_mulVec_le_maxSymmEigenvalue hKpinvSymm (pHat - p)
  have hδ_nn : 0 ≤ (pHat - p) ⬝ᵥ (pHat - p) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hquad_le :
      lam * ((pHat - p) ⬝ᵥ ((chiSqOnsager π Q).covariancePseudoInverse *ᵥ (pHat - p))) ≤
        m * ((pHat - p) ⬝ᵥ (pHat - p)) := by
    calc lam * ((pHat - p) ⬝ᵥ ((chiSqOnsager π Q).covariancePseudoInverse *ᵥ (pHat - p)))
        ≤ lam * (maxSymmEigenvalue hKpinvSymm * ((pHat - p) ⬝ᵥ (pHat - p))) :=
          mul_le_mul_of_nonneg_left hrayleigh hlam_pos.le
      _ = (lam * maxSymmEigenvalue hKpinvSymm) * ((pHat - p) ⬝ᵥ (pHat - p)) := (mul_assoc ..).symm
      _ ≤ m * ((pHat - p) ⬝ᵥ (pHat - p)) := mul_le_mul_of_nonneg_right hlam_mul hδ_nn
  have hm_sum : m * ((pHat - p) ⬝ᵥ (pHat - p)) ≤ ∑ i : V, (pHat i - p i) ^ 2 / π i := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmi : m ≤ (π i)⁻¹ := Finset.inf'_le (fun j : V ↦ (π j)⁻¹) (Finset.mem_univ i)
    calc m * ((pHat i - p i) * (pHat i - p i)) = m * (pHat i - p i) ^ 2 := by ring
      _ ≤ (π i)⁻¹ * (pHat i - p i) ^ 2 := mul_le_mul_of_nonneg_right hmi (sq_nonneg _)
      _ = (pHat i - p i) ^ 2 / π i := by rw [div_eq_mul_inv, mul_comm]
  have hbreg := chiSqDiv_bregman_identity hπ.pos p pHat
  linarith

/-- Existence of a strictly positive geodesic strong-convexity constant $\lambda > 0$ for the
$\chi^2$ divergence under the flat graphical Wasserstein metric induced by $K = -\omega$. -/
theorem exists_chiSqDiv_geodesic_strong_convexity [Nontrivial V] [DecidableEq V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    ∃ lam > 0, ∀ p pHat : V → ℝ,
      chiSqDiv π p + (pHat - p) ⬝ᵥ gradChiSqDiv π p +
        (lam / 2) * ((pHat - p) ⬝ᵥ ((chiSqOnsager π Q).covariancePseudoInverse *ᵥ (pHat - p))) ≤
        chiSqDiv π pHat := by
  set lam := (Finset.univ.inf' Finset.univ_nonempty (fun i : V ↦ (π i)⁻¹)) /
    maxSymmEigenvalue
      (Matrix.posSemidef_covariancePseudoInverse (chiSqOnsager π Q)).isHermitian.isSymm
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : V ↦ (π i)⁻¹) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ inv_pos.mpr (hπ.pos i)
  have hmax_pos := maxSymmEigenvalue_covariancePseudoInverse_chiSqOnsager_pos hπ hIrr hRev
  have hlam_pos : 0 < lam := div_pos hmin_pos hmax_pos
  exact ⟨lam, hlam_pos, fun p pHat ↦
    chiSqDiv_geodesic_strong_convexity hπ hIrr hRev hlam_pos le_rfl p pHat⟩

end GeodesicStrongConvexity

/-! ### 3. Block matrix $L$ and affine-linear ODE equivalence -/

section BlockMatrixAndODE
variable {V : Type*}

/-- The $2|V| \times 2|V|$ block matrix
$L = \begin{bmatrix} 0 & -\mathrm{diag}(1/\pi) \\ K & -d I \end{bmatrix}$
governing the damped Hamiltonian system for the $\chi^2$ divergence. -/
@[nolint defsWithUnderscore]
noncomputable def chiSqBlockMatrix [DecidableEq V] (π : V → ℝ) (Q : Matrix V V ℝ) (d : ℝ) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks 0 (-Matrix.diagonal (fun i ↦ (π i)⁻¹)) (chiSqOnsager π Q) (-d • 1)

/-- Definitional expansion of `chiSqBlockMatrix`. -/
lemma chiSqBlockMatrix_def [DecidableEq V] (π : V → ℝ) (Q : Matrix V V ℝ) (d : ℝ) :
    chiSqBlockMatrix π Q d =
      Matrix.fromBlocks 0 (-Matrix.diagonal (fun i ↦ (π i)⁻¹)) (chiSqOnsager π Q) (-d • 1) := by rfl

section BlockODEEquivalence
variable [Fintype V] [DecidableEq V]

/-- Row-vector multiplication of `Sum.elim p ψ` by `chiSqBlockMatrix π Q d`. -/
@[simp, grind =] lemma vecMul_chiSqBlockMatrix (π : V → ℝ) (Q : Matrix V V ℝ) (d : ℝ)
    (p ψ : V → ℝ) :
    Sum.elim p ψ ᵥ* chiSqBlockMatrix π Q d =
      Sum.elim (ψ ᵥ* chiSqOnsager π Q) (-(fun i ↦ p i / π i) - d • ψ) := by
  rw [chiSqBlockMatrix_def, Matrix.vecMul_fromBlocks]
  have hinl : Sum.elim p ψ ∘ Sum.inl = p := by rfl
  have hinr : Sum.elim p ψ ∘ Sum.inr = ψ := rfl
  rw [hinl, hinr, Matrix.vecMul_zero, zero_add, Matrix.vecMul_neg, Matrix.vecMul_smul,
    Matrix.vecMul_one]
  congr 1
  ext i
  simp [Matrix.vecMul_diagonal, div_eq_mul_inv, sub_eq_add_neg]

/-- Flux expansion of `(ψ ᵥ* chiSqOnsager π Q) i` for a Markov generator $Q$:
$(\psi K)_i = \psi_i \sum_{j \ne i} \omega_{ij} - \sum_{j \ne i} \psi_j \omega_{ji}$. -/
theorem vecMul_chiSqOnsager_apply_eq_flux (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (ψ : V → ℝ) (i : V) :
    (ψ ᵥ* chiSqOnsager π Q) i =
      ψ i * ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j -
        ∑ j ∈ Finset.univ.erase i, ψ j * edgeWeight π Q j i := by
  have hdiag : edgeWeight π Q i i = -∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j := by
    have hrow := edgeWeight_row_sum π hQ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
    linarith
  calc (ψ ᵥ* chiSqOnsager π Q) i
      = -(ψ ᵥ* edgeWeight π Q) i := by rw [chiSqOnsager_def, Matrix.vecMul_neg, Pi.neg_apply]
    _ = -(ψ i * edgeWeight π Q i i + ∑ j ∈ Finset.univ.erase i, ψ j * edgeWeight π Q j i) := by
        simp only [Matrix.vecMul, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    _ = ψ i * ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j -
          ∑ j ∈ Finset.univ.erase i, ψ j * edgeWeight π Q j i := by
        rw [hdiag]
        ring

/-- Exact equivalence at time $t$ between the componentwise `\texttt{Chi-squared}` damped
Hamiltonian ODE system and the affine-linear row-vector block matrix equation
`Sum.elim (fun i ↦ deriv (fun τ ↦ p τ i) t) (fun i ↦ deriv (fun τ ↦ ψ τ i) t) =
Sum.elim (p t) (ψ t) ᵥ* chiSqBlockMatrix π Q (γ t) + Sum.elim 0 1`. -/
theorem chiSqComponentODE_iff_blockMatrix (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (γ : ℝ → ℝ) (p ψ : ℝ → V → ℝ) (t : ℝ) :
    ((∀ i, deriv (fun τ ↦ p τ i) t =
        ψ t i * ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j -
          ∑ j ∈ Finset.univ.erase i, ψ t j * edgeWeight π Q j i) ∧
      (∀ i, deriv (fun τ ↦ ψ τ i) t + γ t * ψ t i + p t i / π i - 1 = 0)) ↔
      Sum.elim (fun i ↦ deriv (fun τ ↦ p τ i) t) (fun i ↦ deriv (fun τ ↦ ψ τ i) t) =
        Sum.elim (p t) (ψ t) ᵥ* chiSqBlockMatrix π Q (γ t) +
          Sum.elim (0 : V → ℝ) (1 : V → ℝ) := by
  rw [vecMul_chiSqBlockMatrix]
  refine ⟨fun ⟨hp, hψ⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · ext (i | i)
    · simp only [Pi.add_apply, Sum.elim_inl, Pi.zero_apply, add_zero]
      rw [hp i, vecMul_chiSqOnsager_apply_eq_flux π hQ (ψ t) i]
    · simp only [Pi.add_apply, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul]
      linarith [hψ i]
  · have hi := congrFun h (Sum.inl i)
    simp only [Pi.add_apply, Sum.elim_inl, Pi.zero_apply, add_zero] at hi
    rw [hi, vecMul_chiSqOnsager_apply_eq_flux π hQ (ψ t) i]
  · have hi := congrFun h (Sum.inr i)
    simp only [Pi.add_apply, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul] at hi
    linarith

/-- Same equivalence written directly in terms of vector derivatives `deriv p t` and `deriv ψ t`
when `p` and `ψ` are differentiable at $t$. -/
theorem chiSqComponentODE_iff_blockMatrix_deriv (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (γ : ℝ → ℝ) {p ψ : ℝ → V → ℝ} {t : ℝ}
    (hp : DifferentiableAt ℝ p t) (hψ : DifferentiableAt ℝ ψ t) :
    ((∀ i, deriv (fun τ ↦ p τ i) t =
        ψ t i * ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j -
          ∑ j ∈ Finset.univ.erase i, ψ t j * edgeWeight π Q j i) ∧
      (∀ i, deriv (fun τ ↦ ψ τ i) t + γ t * ψ t i + p t i / π i - 1 = 0)) ↔
      Sum.elim (deriv p t) (deriv ψ t) =
        Sum.elim (p t) (ψ t) ᵥ* chiSqBlockMatrix π Q (γ t) +
          Sum.elim (0 : V → ℝ) (1 : V → ℝ) := by
  have hp_coord : (fun i ↦ deriv (fun τ ↦ p τ i) t) = deriv p t :=
    (deriv_pi fun i ↦ (hasDerivAt_pi.mp hp.hasDerivAt i).differentiableAt).symm
  have hψ_coord : (fun i ↦ deriv (fun τ ↦ ψ τ i) t) = deriv ψ t :=
    (deriv_pi fun i ↦ (hasDerivAt_pi.mp hψ.hasDerivAt i).differentiableAt).symm
  rw [← hp_coord, ← hψ_coord]
  exact chiSqComponentODE_iff_blockMatrix π hQ γ p ψ t

/-- Componentwise solution predicate on $s \subseteq \mathbb{R}$ for the `\texttt{Chi-squared}`
damped Hamiltonian ODE system. -/
@[expose, nolint defsWithUnderscore]
def IsChiSqComponentODESol (π : V → ℝ) (Q : Matrix V V ℝ) (γ : ℝ → ℝ) (p ψ : ℝ → V → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    (∀ i, HasDerivAt (fun τ ↦ p τ i)
      (ψ t i * ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j -
        ∑ j ∈ Finset.univ.erase i, ψ t j * edgeWeight π Q j i) t) ∧
    (∀ i, HasDerivAt (fun τ ↦ ψ τ i) (1 - γ t * ψ t i - p t i / π i) t)

/-- Block-matrix solution predicate on $s \subseteq \mathbb{R}$ for
$\frac{\mathrm{d}}{\mathrm{d}t}[p, \psi] = [p, \psi] L + [0, \mathbbm{1}]$. -/
@[nolint defsWithUnderscore]
def IsChiSqBlockODESol (π : V → ℝ) (Q : Matrix V V ℝ) (γ : ℝ → ℝ) (p ψ : ℝ → V → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt (fun τ ↦ Sum.elim (p τ) (ψ τ))
    (Sum.elim (p t) (ψ t) ᵥ* chiSqBlockMatrix π Q (γ t) +
      Sum.elim (0 : V → ℝ) (1 : V → ℝ)) t

/-- Equivalence between `IsChiSqComponentODESol` and `IsChiSqBlockODESol` on any time domain
$s \subseteq \mathbb{R}$. -/
theorem isChiSqComponentODESol_iff_blockODESol (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (γ : ℝ → ℝ) (p ψ : ℝ → V → ℝ) (s : Set ℝ) :
    IsChiSqComponentODESol π Q γ p ψ s ↔ IsChiSqBlockODESol π Q γ p ψ s := by
  have hinr_val (t : ℝ) (i : V) :
      (Sum.elim (p t) (ψ t) ᵥ* chiSqBlockMatrix π Q (γ t) +
        Sum.elim (0 : V → ℝ) (1 : V → ℝ)) (Sum.inr i) =
        1 - γ t * ψ t i - p t i / π i := by
    rw [vecMul_chiSqBlockMatrix]
    simp only [Pi.add_apply, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul]
    ring
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [hasDerivAt_pi]
    rintro (i | i)
    · simpa [vecMul_chiSqBlockMatrix, vecMul_chiSqOnsager_apply_eq_flux π hQ (ψ t) i] using
        (h t ht).1 i
    · simpa only [Sum.elim_inr, hinr_val] using (h t ht).2 i
  · have hcoord := hasDerivAt_pi.mp (h t ht) (Sum.inl i)
    simpa [vecMul_chiSqBlockMatrix, vecMul_chiSqOnsager_apply_eq_flux π hQ (ψ t) i] using hcoord
  · have hcoord := hasDerivAt_pi.mp (h t ht) (Sum.inr i)
    simpa only [Sum.elim_inr, hinr_val] using hcoord

end BlockODEEquivalence
end BlockMatrixAndODE

/-! ### 4. Block determinant identity and eigenvalue correspondence -/

section BlockSpectrumCorrespondence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over a field $K$, a square matrix $M$ fails to have injective `mulVec` if and only if
$M.\det = 0$. -/
private lemma not_injective_mulVec_iff_det_eq_zero {W K : Type*} [Fintype W] [DecidableEq W]
    [Field K] {M : Matrix W W K} :
    ¬ Function.Injective M.mulVec ↔ M.det = 0 := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]

/-- Over a field $K$, $\lambda \in \sigma_K(M)$ if and only if $(M - \lambda I).\det = 0$, and
equivalently $(M - \lambda I).\mathrm{mulVec}$ is not injective. -/
theorem mem_spectrum_iff_not_injective_mulVec {W K : Type*} [Fintype W] [DecidableEq W] [Field K]
    (M : Matrix W W K) (μ : K) :
    μ ∈ spectrum K M ↔ ¬ Function.Injective (M - μ • 1).mulVec := by
  rw [not_injective_mulVec_iff_det_eq_zero, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one, ← neg_sub, Matrix.det_neg,
    mul_eq_zero]
  have hpow : ((-1 : K) ^ Fintype.card W) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact or_iff_right hpow

private lemma inv_diagonal_mul_chiSqOnsager {π : V → ℝ} (hπ : ∀ i, π i ≠ 0) (Q : Matrix V V ℝ) :
    (-Matrix.diagonal (fun i ↦ (π i)⁻¹)) * chiSqOnsager π Q = Q := by
  rw [chiSqOnsager_def, neg_mul_neg, edgeWeight_eq_diagonal_mul, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun k ↦ (π k)⁻¹ * π k) = (1 : Matrix V V ℝ) := by
    ext k l
    by_cases hkl : k = l
    · subst hkl; simp [inv_mul_cancel₀ (hπ k)]
    · simp [hkl]
  rw [hdiag, Matrix.one_mul]

/-- Determinant relation $\det(L - \mu I_{2|V|}) = \det(\mu(d + \mu) I_{|V|} - Q)$ over
$\mathbb{R}$ for any target vector $\pi$ with nonzero coordinates. -/
theorem det_chiSqBlockMatrix_sub_smul {π : V → ℝ} (hπ : ∀ i, π i ≠ 0) (Q : Matrix V V ℝ)
    (d μ : ℝ) :
    (chiSqBlockMatrix π Q d - μ • 1).det =
      ((μ * (d + μ)) • (1 : Matrix V V ℝ) - Q).det := by
  have h1 : (1 : Matrix (V ⊕ V) (V ⊕ V) ℝ) = Matrix.fromBlocks 1 0 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hsub : chiSqBlockMatrix π Q d - μ • 1 =
      Matrix.fromBlocks (-μ • (1 : Matrix V V ℝ)) (-Matrix.diagonal (fun i ↦ (π i)⁻¹))
        (chiSqOnsager π Q) (-(d + μ) • (1 : Matrix V V ℝ)) := by
    rw [chiSqBlockMatrix_def, h1, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
    congr 1 <;> simp [add_smul, neg_add_rev, add_comm]
  have hcomm : Commute (chiSqOnsager π Q) (-(d + μ) • (1 : Matrix V V ℝ)) :=
    (Commute.one_right (chiSqOnsager π Q)).smul_right (-(d + μ))
  rw [hsub, Matrix.det_fromBlocks_of_commute_bottom hcomm]
  congr 1
  have hAD : (-μ • (1 : Matrix V V ℝ)) * (-(d + μ) • (1 : Matrix V V ℝ)) =
      (μ * (d + μ)) • (1 : Matrix V V ℝ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    ring
  rw [hAD, inv_diagonal_mul_chiSqOnsager hπ Q]

/-- Determinant relation $\det(L_{\mathbb{C}} - \mu I_{2|V|}) =
\det(\mu(d + \mu) I_{|V|} - Q_{\mathbb{C}})$ over $\mathbb{C}$ for any target vector $\pi$ with
nonzero coordinates. -/
theorem det_chiSqBlockMatrix_map_complex_sub_smul {π : V → ℝ} (hπ : ∀ i, π i ≠ 0)
    (Q : Matrix V V ℝ) (d : ℝ) (μ : ℂ) :
    ((chiSqBlockMatrix π Q d).map Complex.ofReal - μ • 1).det =
      ((μ * ((d : ℂ) + μ)) • (1 : Matrix V V ℂ) - Q.map Complex.ofReal).det := by
  have h1 : (1 : Matrix (V ⊕ V) (V ⊕ V) ℂ) = Matrix.fromBlocks 1 0 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  set Bℂ : Matrix V V ℂ := (-Matrix.diagonal (fun i ↦ (π i)⁻¹)).map Complex.ofReal
  set Cℂ : Matrix V V ℂ := (chiSqOnsager π Q).map Complex.ofReal
  have hsub : (chiSqBlockMatrix π Q d).map Complex.ofReal - μ • 1 =
      Matrix.fromBlocks (-μ • (1 : Matrix V V ℂ)) Bℂ Cℂ
        (-((d : ℂ) + μ) • (1 : Matrix V V ℂ)) := by
    rw [chiSqBlockMatrix_def, Matrix.fromBlocks_map, h1, Matrix.fromBlocks_smul,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; by_cases hij : i = j <;> simp [hij]
    · simp [Bℂ]
    · simp [Cℂ]
    · ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
  have hcomm : Commute Cℂ (-((d : ℂ) + μ) • (1 : Matrix V V ℂ)) :=
    (Commute.one_right Cℂ).smul_right (-((d : ℂ) + μ))
  rw [hsub, Matrix.det_fromBlocks_of_commute_bottom hcomm]
  congr 1
  have hAD : (-μ • (1 : Matrix V V ℂ)) * (-((d : ℂ) + μ) • (1 : Matrix V V ℂ)) =
      (μ * ((d : ℂ) + μ)) • (1 : Matrix V V ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    ring
  have hBC : Bℂ * Cℂ = Q.map Complex.ofReal := by
    have hmap : ((-Matrix.diagonal (fun i ↦ (π i)⁻¹)).map (⇑Complex.ofRealHom)) *
        ((chiSqOnsager π Q).map (⇑Complex.ofRealHom)) =
        ((-Matrix.diagonal (fun i ↦ (π i)⁻¹)) * chiSqOnsager π Q).map (⇑Complex.ofRealHom) :=
      (Matrix.map_mul (f := Complex.ofRealHom)).symm
    rw [inv_diagonal_mul_chiSqOnsager hπ Q] at hmap
    exact hmap
  rw [hAD, hBC]

/-- Exact iff characterization of real eigenvalues of `chiSqBlockMatrix π Q d`: $\mu$ is a real
eigenvalue of $L$ if and only if $\mu(d + \mu)$ is a real eigenvalue of $Q$. -/
theorem not_injective_chiSqBlockMatrix_iff {π : V → ℝ} (hπ : ∀ i, π i ≠ 0) (Q : Matrix V V ℝ)
    (d μ : ℝ) :
    ¬ Function.Injective (chiSqBlockMatrix π Q d - μ • 1).mulVec ↔
      ¬ Function.Injective (Q - (μ * (d + μ)) • 1).mulVec := by
  rw [not_injective_mulVec_iff_det_eq_zero, not_injective_mulVec_iff_det_eq_zero,
    det_chiSqBlockMatrix_sub_smul hπ Q d μ, ← neg_sub Q, Matrix.det_neg, mul_eq_zero]
  have hpow : ((-1 : ℝ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact or_iff_right hpow

/-- Exact iff characterization in `spectrum ℝ`: $\mu \in \sigma_{\mathbb{R}}(L)$ if and only if
$\mu(d + \mu) \in \sigma_{\mathbb{R}}(Q)$. -/
theorem mem_spectrum_real_chiSqBlockMatrix_iff {π : V → ℝ} (hπ : ∀ i, π i ≠ 0) (Q : Matrix V V ℝ)
    (d μ : ℝ) :
    μ ∈ spectrum ℝ (chiSqBlockMatrix π Q d) ↔ μ * (d + μ) ∈ spectrum ℝ Q := by
  rw [mem_spectrum_iff_not_injective_mulVec, mem_spectrum_iff_not_injective_mulVec]
  exact not_injective_chiSqBlockMatrix_iff hπ Q d μ

/-- First bullet of the eigenvalue correspondence lemma: if $\mu \in \mathbb{R}$ is a real
eigenvalue of $L$, then $\alpha = \mu(d + \mu)$ is a real eigenvalue of $Q$. -/
theorem eigenvalue_real_of_chiSqBlockMatrix {π : V → ℝ} (hπ : ∀ i, π i ≠ 0) {Q : Matrix V V ℝ}
    {d μ : ℝ} (hμ : ¬ Function.Injective (chiSqBlockMatrix π Q d - μ • 1).mulVec) :
    ¬ Function.Injective (Q - (μ * (d + μ)) • 1).mulVec :=
  (not_injective_chiSqBlockMatrix_iff hπ Q d μ).mp hμ

/-- Spectrum-form of the first bullet: if $\mu \in \sigma_{\mathbb{R}}(L)$, then
$\mu(d + \mu) \in \sigma_{\mathbb{R}}(Q)$. -/
theorem mem_spectrum_real_Q_of_chiSqBlockMatrix {π : V → ℝ} (hπ : ∀ i, π i ≠ 0) {Q : Matrix V V ℝ}
    {d μ : ℝ} (hμ : μ ∈ spectrum ℝ (chiSqBlockMatrix π Q d)) :
    μ * (d + μ) ∈ spectrum ℝ Q :=
  (mem_spectrum_real_chiSqBlockMatrix_iff hπ Q d μ).mp hμ

/-- Exact iff characterization in `spectrum ℂ`: $\mu \in \sigma_{\mathbb{C}}(L_{\mathbb{C}})$ if
and only if $\mu(d + \mu) \in \sigma_{\mathbb{C}}(Q_{\mathbb{C}})$. -/
theorem mem_spectrum_complex_chiSqBlockMatrix_iff {π : V → ℝ} (hπ : ∀ i, π i ≠ 0)
    (Q : Matrix V V ℝ) (d : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((chiSqBlockMatrix π Q d).map Complex.ofReal) ↔
      μ * ((d : ℂ) + μ) ∈ spectrum ℂ (Q.map Complex.ofReal) := by
  rw [mem_spectrum_iff_not_injective_mulVec, mem_spectrum_iff_not_injective_mulVec,
    not_injective_mulVec_iff_det_eq_zero, not_injective_mulVec_iff_det_eq_zero,
    det_chiSqBlockMatrix_map_complex_sub_smul hπ Q d μ, ← neg_sub (Q.map Complex.ofReal),
    Matrix.det_neg, mul_eq_zero]
  have hpow : ((-1 : ℂ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact or_iff_right hpow

/-- Upper real quadratic root $\mu_1(\alpha) = \frac{-d + \sqrt{d^2 + 4\alpha}}{2}$. -/
@[nolint defsWithUnderscore]
noncomputable def chiSqQuadRootPlus (d α : ℝ) : ℝ :=
  (-d + Real.sqrt (d ^ 2 + 4 * α)) / 2

/-- Lower real quadratic root $\mu_2(\alpha) = \frac{-d - \sqrt{d^2 + 4\alpha}}{2}$. -/
@[nolint defsWithUnderscore]
noncomputable def chiSqQuadRootMinus (d α : ℝ) : ℝ :=
  (-d - Real.sqrt (d ^ 2 + 4 * α)) / 2

/-- Definitional expansion of `chiSqQuadRootPlus`. -/
lemma chiSqQuadRootPlus_def (d α : ℝ) :
    chiSqQuadRootPlus d α = (-d + Real.sqrt (d ^ 2 + 4 * α)) / 2 := by rfl

/-- Definitional expansion of `chiSqQuadRootMinus`. -/
lemma chiSqQuadRootMinus_def (d α : ℝ) :
    chiSqQuadRootMinus d α = (-d - Real.sqrt (d ^ 2 + 4 * α)) / 2 := by rfl

/-- Complex square root $\sqrt{\Delta} \in \mathbb{C}$ of a real discriminant $\Delta \in
\mathbb{R}$, equal to $\sqrt{\Delta}$ if $\Delta \ge 0$ and $i\sqrt{-\Delta}$ if $\Delta < 0$. -/
@[nolint defsWithUnderscore]
noncomputable def realDiscrimSqrt (Δ : ℝ) : ℂ :=
  if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ)

/-- `realDiscrimSqrt Δ` squares to `(Δ : ℂ)` for every $\Delta \in \mathbb{R}$. -/
@[simp, grind =] lemma sq_realDiscrimSqrt (Δ : ℝ) :
    (realDiscrimSqrt Δ) ^ 2 = (Δ : ℂ) := by
  dsimp [realDiscrimSqrt]
  split_ifs with hΔ
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ]
  · push Not at hΔ
    calc (Complex.I * (Real.sqrt (-Δ) : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt (-Δ)) ^ 2 : ℝ) := by push_cast; ring
      _ = (Δ : ℂ) := by
          rw [Complex.I_sq, Real.sq_sqrt (by linarith)]
          push_cast
          ring

/-- Upper complex quadratic root $\mu_1(\alpha) = \frac{-d + \sqrt{d^2 + 4\alpha}}{2} \in
\mathbb{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def chiSqComplexQuadRootPlus (d α : ℝ) : ℂ :=
  (-(d : ℂ) + realDiscrimSqrt (d ^ 2 + 4 * α)) / 2

/-- Lower complex quadratic root $\mu_2(\alpha) = \frac{-d - \sqrt{d^2 + 4\alpha}}{2} \in
\mathbb{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def chiSqComplexQuadRootMinus (d α : ℝ) : ℂ :=
  (-(d : ℂ) - realDiscrimSqrt (d ^ 2 + 4 * α)) / 2

/-- Both complex roots $\mu_1(\alpha)$ and $\mu_2(\alpha)$ satisfy $\mu(d + \mu) = \alpha$. -/
theorem chiSqComplexQuadRoot_mul_add_eq (d α : ℝ) :
    chiSqComplexQuadRootPlus d α * ((d : ℂ) + chiSqComplexQuadRootPlus d α) = (α : ℂ) ∧
      chiSqComplexQuadRootMinus d α * ((d : ℂ) + chiSqComplexQuadRootMinus d α) = (α : ℂ) := by
  have hsq := sq_realDiscrimSqrt (d ^ 2 + 4 * α)
  constructor
  · dsimp [chiSqComplexQuadRootPlus]
    calc (-(d : ℂ) + realDiscrimSqrt (d ^ 2 + 4 * α)) / 2 *
          ((d : ℂ) + (-(d : ℂ) + realDiscrimSqrt (d ^ 2 + 4 * α)) / 2)
        = ((realDiscrimSqrt (d ^ 2 + 4 * α)) ^ 2 - (d : ℂ) ^ 2) / 4 := by ring
      _ = (α : ℂ) := by rw [hsq]; push_cast; ring
  · dsimp [chiSqComplexQuadRootMinus]
    calc (-(d : ℂ) - realDiscrimSqrt (d ^ 2 + 4 * α)) / 2 *
          ((d : ℂ) + (-(d : ℂ) - realDiscrimSqrt (d ^ 2 + 4 * α)) / 2)
        = ((realDiscrimSqrt (d ^ 2 + 4 * α)) ^ 2 - (d : ℂ) ^ 2) / 4 := by ring
      _ = (α : ℂ) := by rw [hsq]; push_cast; ring

private lemma mem_spectrum_complex_map_iff_mem_spectrum_real {M : Matrix V V ℝ} {α : ℝ} :
    (α : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) ↔ α ∈ spectrum ℝ M := by
  rw [mem_spectrum_iff_not_injective_mulVec, mem_spectrum_iff_not_injective_mulVec,
    not_injective_mulVec_iff_det_eq_zero, not_injective_mulVec_iff_det_eq_zero]
  have hmap : M.map Complex.ofReal - (α : ℂ) • (1 : Matrix V V ℂ) =
      (M - α • (1 : Matrix V V ℝ)).map (⇑Complex.ofRealHom) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact Complex.ofReal_eq_zero

/-- Explicit complex quadratic root formula: for any real eigenvalue $\alpha$ of $Q$, both
`chiSqComplexQuadRootPlus d α` and `chiSqComplexQuadRootMinus d α` lie in
$\sigma_{\mathbb{C}}(L_{\mathbb{C}})$. -/
theorem mem_spectrum_complex_chiSqBlockMatrix_quadRoots {π : V → ℝ} (hπ : ∀ i, π i ≠ 0)
    {Q : Matrix V V ℝ} (d : ℝ) {α : ℝ} (hα : ¬ Function.Injective (Q - α • 1).mulVec) :
    chiSqComplexQuadRootPlus d α ∈ spectrum ℂ ((chiSqBlockMatrix π Q d).map Complex.ofReal) ∧
      chiSqComplexQuadRootMinus d α ∈
        spectrum ℂ ((chiSqBlockMatrix π Q d).map Complex.ofReal) := by
  have hα_real : α ∈ spectrum ℝ Q := (mem_spectrum_iff_not_injective_mulVec Q α).mpr hα
  have hα_cplx : (α : ℂ) ∈ spectrum ℂ (Q.map Complex.ofReal) :=
    mem_spectrum_complex_map_iff_mem_spectrum_real.mpr hα_real
  obtain ⟨hplus, hminus⟩ := chiSqComplexQuadRoot_mul_add_eq d α
  exact ⟨(mem_spectrum_complex_chiSqBlockMatrix_iff hπ Q d _).mpr (hplus.symm ▸ hα_cplx),
    (mem_spectrum_complex_chiSqBlockMatrix_iff hπ Q d _).mpr (hminus.symm ▸ hα_cplx)⟩

/-- Second bullet of the eigenvalue correspondence lemma: if $\alpha \in \mathbb{R}$ is a real
eigenvalue of $Q$, then there exists a (possibly complex) eigenvalue $\mu$ of $L$ satisfying
$\mu(d + \mu) = \alpha$. -/
theorem exists_eigenvalue_complex_chiSqBlockMatrix {π : V → ℝ} (hπ : ∀ i, π i ≠ 0)
    {Q : Matrix V V ℝ} (d : ℝ) {α : ℝ} (hα : ¬ Function.Injective (Q - α • 1).mulVec) :
    ∃ μ : ℂ,
      μ ∈ spectrum ℂ ((chiSqBlockMatrix π Q d).map Complex.ofReal) ∧
      ¬ Function.Injective (((chiSqBlockMatrix π Q d).map Complex.ofReal - μ • 1).mulVec) ∧
      μ * ((d : ℂ) + μ) = (α : ℂ) := by
  have hmem := (mem_spectrum_complex_chiSqBlockMatrix_quadRoots hπ d hα).1
  exact ⟨chiSqComplexQuadRootPlus d α, hmem,
    (mem_spectrum_iff_not_injective_mulVec _ _).mp hmem,
    (chiSqComplexQuadRoot_mul_add_eq d α).1⟩

/-- Both real quadratic roots $\mu_1(\alpha)$ and $\mu_2(\alpha)$ satisfy $\mu(d + \mu) = \alpha$
whenever $0 \le d^2 + 4\alpha$. -/
theorem chiSqQuadRoot_mul_add_eq {d α : ℝ} (hdisc : 0 ≤ d ^ 2 + 4 * α) :
    chiSqQuadRootPlus d α * (d + chiSqQuadRootPlus d α) = α ∧
      chiSqQuadRootMinus d α * (d + chiSqQuadRootMinus d α) = α := by
  have hsq : Real.sqrt (d ^ 2 + 4 * α) ^ 2 = d ^ 2 + 4 * α := Real.sq_sqrt hdisc
  constructor
  · dsimp [chiSqQuadRootPlus]
    calc (-d + Real.sqrt (d ^ 2 + 4 * α)) / 2 * (d + (-d + Real.sqrt (d ^ 2 + 4 * α)) / 2)
        = (Real.sqrt (d ^ 2 + 4 * α) ^ 2 - d ^ 2) / 4 := by ring
      _ = α := by rw [hsq]; ring
  · dsimp [chiSqQuadRootMinus]
    calc (-d - Real.sqrt (d ^ 2 + 4 * α)) / 2 * (d + (-d - Real.sqrt (d ^ 2 + 4 * α)) / 2)
        = (Real.sqrt (d ^ 2 + 4 * α) ^ 2 - d ^ 2) / 4 := by ring
      _ = α := by rw [hsq]; ring

/-- When the discriminant $d^2 + 4\alpha \ge 0$, both real quadratic roots
$\frac{-d \pm \sqrt{d^2 + 4\alpha}}{2}$ satisfy $\mu(d + \mu) = \alpha$ and are real eigenvalues
of `chiSqBlockMatrix π Q d`. -/
theorem mem_spectrum_real_chiSqBlockMatrix_quadRoots_of_discrim_nonneg {π : V → ℝ}
    (hπ : ∀ i, π i ≠ 0) {Q : Matrix V V ℝ} {d α : ℝ}
    (hα : ¬ Function.Injective (Q - α • 1).mulVec) (hdisc : 0 ≤ d ^ 2 + 4 * α) :
    chiSqQuadRootPlus d α ∈ spectrum ℝ (chiSqBlockMatrix π Q d) ∧
      chiSqQuadRootMinus d α ∈ spectrum ℝ (chiSqBlockMatrix π Q d) ∧
      ¬ Function.Injective (chiSqBlockMatrix π Q d - chiSqQuadRootPlus d α • 1).mulVec ∧
      ¬ Function.Injective (chiSqBlockMatrix π Q d - chiSqQuadRootMinus d α • 1).mulVec := by
  have hα_spec : α ∈ spectrum ℝ Q := (mem_spectrum_iff_not_injective_mulVec Q α).mpr hα
  obtain ⟨hp_eq, hm_eq⟩ := chiSqQuadRoot_mul_add_eq hdisc
  have hp_spec : chiSqQuadRootPlus d α ∈ spectrum ℝ (chiSqBlockMatrix π Q d) :=
    (mem_spectrum_real_chiSqBlockMatrix_iff hπ Q d _).mpr (hp_eq.symm ▸ hα_spec)
  have hm_spec : chiSqQuadRootMinus d α ∈ spectrum ℝ (chiSqBlockMatrix π Q d) :=
    (mem_spectrum_real_chiSqBlockMatrix_iff hπ Q d _).mpr (hm_eq.symm ▸ hα_spec)
  exact ⟨hp_spec, hm_spec, (mem_spectrum_iff_not_injective_mulVec _ _).mp hp_spec,
    (mem_spectrum_iff_not_injective_mulVec _ _).mp hm_spec⟩

/-- On a nonempty finite state space $V$ with Markov generator $Q$ and $\pi_i \ne 0$ for all $i$,
$0$ is a real eigenvalue of both $Q$ and `chiSqBlockMatrix π Q d` (and $-d$ is also a real
eigenvalue of `chiSqBlockMatrix π Q d`). -/
theorem zero_mem_spectrum_Q_and_chiSqBlockMatrix [Nonempty V] {π : V → ℝ} (hπ : ∀ i, π i ≠ 0)
    {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator) (d : ℝ) :
    0 ∈ spectrum ℝ Q ∧ 0 ∈ spectrum ℝ (chiSqBlockMatrix π Q d) ∧
      (-d) ∈ spectrum ℝ (chiSqBlockMatrix π Q d) ∧
      ¬ Function.Injective (Q - (0 : ℝ) • 1).mulVec ∧
      ¬ Function.Injective (chiSqBlockMatrix π Q d - (0 : ℝ) • 1).mulVec := by
  have hQ1 : (Q - (0 : ℝ) • 1) *ᵥ (1 : V → ℝ) = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, hQ.row_sum i]
  have h1_ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact fun h ↦ one_ne_zero (congrFun h i₀)
  have hQ_ni : ¬ Function.Injective (Q - (0 : ℝ) • 1).mulVec := fun hinj ↦
    h1_ne (hinj (by rw [hQ1, Matrix.mulVec_zero]))
  have h0Q : 0 ∈ spectrum ℝ Q := (mem_spectrum_iff_not_injective_mulVec Q 0).mpr hQ_ni
  have h0L : 0 ∈ spectrum ℝ (chiSqBlockMatrix π Q d) := by
    rw [mem_spectrum_real_chiSqBlockMatrix_iff hπ Q d 0, zero_mul]
    exact h0Q
  have hdL : (-d) ∈ spectrum ℝ (chiSqBlockMatrix π Q d) := by
    rw [mem_spectrum_real_chiSqBlockMatrix_iff hπ Q d (-d), add_neg_cancel, mul_zero]
    exact h0Q
  exact ⟨h0Q, h0L, hdL, hQ_ni, (mem_spectrum_iff_not_injective_mulVec _ 0).mp h0L⟩

end BlockSpectrumCorrespondence

/-! ### 5. Spectral gap comparison and optimal damping -/

section SpectralGapAcceleration

/-- Set $\{\alpha < 0 \mid M - \alpha I \text{ is not injective}\}$ of strictly negative real
eigenvalues of a square matrix $M \in \mathbb{R}^{W \times W}$. -/
@[nolint defsWithUnderscore]
def negEigenvalues {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) : Set ℝ :=
  {α : ℝ | α < 0 ∧ ¬ Function.Injective (M - α • 1).mulVec}

/-- Definitional expansion of `negEigenvalues`. -/
lemma negEigenvalues_def {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) :
    negEigenvalues M = {α : ℝ | α < 0 ∧ ¬ Function.Injective (M - α • 1).mulVec} := by rfl

/-- Membership characterization for `negEigenvalues`. -/
@[simp, grind =] lemma mem_negEigenvalues_iff {W : Type*} [Fintype W] [DecidableEq W]
    {M : Matrix W W ℝ} {α : ℝ} :
    α ∈ negEigenvalues M ↔ α < 0 ∧ ¬ Function.Injective (M - α • 1).mulVec := by rfl

/-- Characterization of `negEigenvalues M` via `spectrum ℝ M`. -/
lemma mem_negEigenvalues_iff_mem_spectrum {W : Type*} [Fintype W] [DecidableEq W]
    {M : Matrix W W ℝ} {α : ℝ} :
    α ∈ negEigenvalues M ↔ α < 0 ∧ α ∈ spectrum ℝ M := by
  rw [mem_negEigenvalues_iff, mem_spectrum_iff_not_injective_mulVec]

/-- Every matrix $M \in \mathbb{R}^{W \times W}$ has finitely many negative eigenvalues. -/
theorem finite_negEigenvalues {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) :
    (negEigenvalues M).Finite :=
  M.finite_real_spectrum.subset fun _ h ↦ (mem_negEigenvalues_iff_mem_spectrum.mp h).2

/-- Largest negative eigenvalue $\alpha_* = \sup\{\alpha < 0 \mid M - \alpha I \text{ is not
injective}\}$ of a square matrix $M \in \mathbb{R}^{W \times W}$. -/
@[nolint defsWithUnderscore]
noncomputable def largestNegEigenvalue {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W ℝ) : ℝ :=
  sSup (negEigenvalues M)

/-- Definitional expansion of `largestNegEigenvalue`. -/
lemma largestNegEigenvalue_def {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) :
    largestNegEigenvalue M = sSup (negEigenvalues M) := by rfl

section ReversibleSpectralGap
variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- On a nontrivial finite state space $V$ with strictly positive target distribution $\pi$ and
irreducible reversible generator $Q$, `negEigenvalues Q` is finite and nonempty. -/
theorem negEigenvalues_finite_and_nonempty {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    (negEigenvalues Q).Finite ∧ (negEigenvalues Q).Nonempty :=
  finite_and_nonempty_neg_eigenvalues hπ.pos hIrr hRev

/-- Under the above assumptions, `largestNegEigenvalue Q` belongs to `negEigenvalues Q` (so it is a
strictly negative real eigenvalue of $Q$). -/
theorem largestNegEigenvalue_mem {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    largestNegEigenvalue Q ∈ negEigenvalues Q := by
  obtain ⟨hfin, hne⟩ := negEigenvalues_finite_and_nonempty hπ hIrr hRev
  exact hfin.isCompact.sSup_mem hne

/-- `largestNegEigenvalue Q` is strictly negative. -/
theorem largestNegEigenvalue_neg {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    largestNegEigenvalue Q < 0 :=
  (largestNegEigenvalue_mem hπ hIrr hRev).1

/-- Every strictly negative real eigenvalue $\alpha \in \mathrm{negEigenvalues}\,Q$ satisfies
$\alpha \le \mathrm{largestNegEigenvalue}\,Q$. -/
theorem le_largestNegEigenvalue {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    {α : ℝ} (hα : α ∈ negEigenvalues Q) :
    α ≤ largestNegEigenvalue Q :=
  le_csSup (negEigenvalues_finite_and_nonempty hπ hIrr hRev).1.bddAbove hα

/-- Every nonzero real eigenvalue $\alpha \in \sigma_{\mathbb{R}}(Q)$ satisfies
$\alpha \le \mathrm{largestNegEigenvalue}\,Q$. -/
theorem le_largestNegEigenvalue_of_mem_spectrum_ne_zero {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    {α : ℝ} (hα : α ∈ spectrum ℝ Q) (hα0 : α ≠ 0) :
    α ≤ largestNegEigenvalue Q := by
  have hle0 := nonpos_of_mem_spectrum_real hπ.pos hIrr.isMarkovGenerator hRev hα
  have hlt0 : α < 0 := lt_of_le_of_ne hle0 hα0
  exact le_largestNegEigenvalue hπ hIrr hRev (mem_negEigenvalues_iff_mem_spectrum.mpr ⟨hlt0, hα⟩)

private lemma two_mul_sqrt_abs_pos {α : ℝ} (hα : α < 0) : 0 < 2 * Real.sqrt |α| :=
  mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr hα.ne))

private lemma discrim_nonneg_of_ge_two_mul_sqrt_abs {α d : ℝ} (hα : α < 0)
    (hd : 2 * Real.sqrt |α| ≤ d) : 0 ≤ d ^ 2 + 4 * α := by
  have habs : |α| = -α := abs_of_neg hα
  have hnn : 0 ≤ 2 * Real.sqrt |α| := (two_mul_sqrt_abs_pos hα).le
  have hsq : (2 * Real.sqrt |α|) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hnn hd 2
  have h4 : (2 * Real.sqrt |α|) ^ 2 = -4 * α := by
    calc (2 * Real.sqrt |α|) ^ 2 = 4 * (Real.sqrt |α| ^ 2) := by ring
      _ = 4 * |α| := by rw [Real.sq_sqrt (abs_nonneg α)]
      _ = -4 * α := by rw [habs]; ring
  linarith

private lemma quadRootPlus_bounds_of_ge_two_mul_sqrt_abs {α d : ℝ} (hα : α < 0)
    (hd : 2 * Real.sqrt |α| ≤ d) :
    chiSqQuadRootMinus d α ≤ -d / 2 ∧ -d / 2 ≤ chiSqQuadRootPlus d α ∧
      chiSqQuadRootPlus d α < 0 := by
  have hdisc := discrim_nonneg_of_ge_two_mul_sqrt_abs hα hd
  have hsqrt_nn : 0 ≤ Real.sqrt (d ^ 2 + 4 * α) := Real.sqrt_nonneg _
  have hd_pos : 0 < d := lt_of_lt_of_le (two_mul_sqrt_abs_pos hα) hd
  have hsqrt_lt : Real.sqrt (d ^ 2 + 4 * α) < d := by
    calc Real.sqrt (d ^ 2 + 4 * α) < Real.sqrt (d ^ 2) := Real.sqrt_lt_sqrt hdisc (by linarith)
      _ = d := Real.sqrt_sq hd_pos.le
  dsimp [chiSqQuadRootMinus, chiSqQuadRootPlus]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For any damping $d \ge 2\sqrt{|\alpha_*|}$, `negEigenvalues (chiSqBlockMatrix π Q d)` is
finite and nonempty. -/
theorem negEigenvalues_chiSqBlockMatrix_finite_and_nonempty {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    {d : ℝ} (hd : 2 * Real.sqrt |largestNegEigenvalue Q| ≤ d) :
    (negEigenvalues (chiSqBlockMatrix π Q d)).Finite ∧
      (negEigenvalues (chiSqBlockMatrix π Q d)).Nonempty := by
  have hα_mem := largestNegEigenvalue_mem hπ hIrr hRev
  have hdisc := discrim_nonneg_of_ge_two_mul_sqrt_abs hα_mem.1 hd
  have hπ_ne : ∀ i, π i ≠ 0 := fun i ↦ (hπ.pos i).ne'
  have hroots := mem_spectrum_real_chiSqBlockMatrix_quadRoots_of_discrim_nonneg hπ_ne hα_mem.2 hdisc
  have hneg := (quadRootPlus_bounds_of_ge_two_mul_sqrt_abs hα_mem.1 hd).2.2
  exact ⟨finite_negEigenvalues _,
    ⟨chiSqQuadRootPlus d (largestNegEigenvalue Q), hneg, hroots.2.2.1⟩⟩

/-- For any damping $d \ge 2\sqrt{|\alpha_*|}$, `largestNegEigenvalue (chiSqBlockMatrix π Q d)`
belongs to `negEigenvalues (chiSqBlockMatrix π Q d)`. -/
theorem largestNegEigenvalue_chiSqBlockMatrix_mem {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    {d : ℝ} (hd : 2 * Real.sqrt |largestNegEigenvalue Q| ≤ d) :
    largestNegEigenvalue (chiSqBlockMatrix π Q d) ∈ negEigenvalues (chiSqBlockMatrix π Q d) := by
  obtain ⟨hfin, hne⟩ := negEigenvalues_chiSqBlockMatrix_finite_and_nonempty hπ hIrr hRev hd
  exact hfin.isCompact.sSup_mem hne

/-- Exact formula for the largest negative eigenvalue of $L$ when $d \ge 2\sqrt{|\alpha_*|}$:
$\mu_* = \frac{-d + \sqrt{d^2 + 4\alpha_*}}{2}$. -/
theorem largestNegEigenvalue_chiSqBlockMatrix_eq {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    {d : ℝ} (hd : 2 * Real.sqrt |largestNegEigenvalue Q| ≤ d) :
    largestNegEigenvalue (chiSqBlockMatrix π Q d) =
      (-d + Real.sqrt (d ^ 2 + 4 * largestNegEigenvalue Q)) / 2 := by
  set αs := largestNegEigenvalue Q
  have hαs_mem : αs ∈ negEigenvalues Q := largestNegEigenvalue_mem hπ hIrr hRev
  have hdisc := discrim_nonneg_of_ge_two_mul_sqrt_abs hαs_mem.1 hd
  have hπ_ne : ∀ i, π i ≠ 0 := fun i ↦ (hπ.pos i).ne'
  have hroots := mem_spectrum_real_chiSqBlockMatrix_quadRoots_of_discrim_nonneg hπ_ne hαs_mem.2
    hdisc
  obtain ⟨_, hge_half, hlt0⟩ := quadRootPlus_bounds_of_ge_two_mul_sqrt_abs hαs_mem.1 hd
  have hge_half' : -d / 2 ≤ (-d + Real.sqrt (d ^ 2 + 4 * αs)) / 2 := hge_half
  have hmem_plus : chiSqQuadRootPlus d αs ∈ negEigenvalues (chiSqBlockMatrix π Q d) :=
    ⟨hlt0, hroots.2.2.1⟩
  obtain ⟨hfin, hne⟩ := negEigenvalues_chiSqBlockMatrix_finite_and_nonempty hπ hIrr hRev hd
  refine le_antisymm ((csSup_le_iff hfin.bddAbove hne).mpr fun μ hμ ↦ ?_)
    (le_csSup hfin.bddAbove hmem_plus)
  obtain ⟨hμ_neg, hμ_spec⟩ := mem_negEigenvalues_iff_mem_spectrum.mp hμ
  have hprod_spec : μ * (d + μ) ∈ spectrum ℝ Q :=
    mem_spectrum_real_Q_of_chiSqBlockMatrix hπ_ne hμ_spec
  by_cases hprod0 : μ * (d + μ) = 0
  · rcases mul_eq_zero.mp hprod0 with rfl | hdμ
    · exact absurd rfl hμ_neg.ne
    · have hμ_eq : μ = -d := by linarith
      have hd_pos : 0 < d := lt_of_lt_of_le (two_mul_sqrt_abs_pos hαs_mem.1) hd
      linarith
  · have hprod_le : μ * (d + μ) ≤ αs :=
      le_largestNegEigenvalue_of_mem_spectrum_ne_zero hπ hIrr hRev hprod_spec hprod0
    have hsq_le : (2 * μ + d) ^ 2 ≤ d ^ 2 + 4 * αs := by nlinarith
    have h2μ_le : 2 * μ + d ≤ Real.sqrt (d ^ 2 + 4 * αs) := by
      simpa using Real.le_sqrt_of_sq_le hsq_le
    linarith

/-- Complex-spectrum bound matching the complex-discriminant branch of the proof: for any
$d \ge 2\sqrt{|\alpha_*|}$, every nonzero complex eigenvalue
$\mu \in \sigma_{\mathbb{C}}(L_{\mathbb{C}})$ satisfies $\mathrm{Re}(\mu) \le \mu_*$. -/
theorem re_le_largestNegEigenvalue_chiSqBlockMatrix_of_mem_spectrum_complex {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {d : ℝ}
    (hd : 2 * Real.sqrt |largestNegEigenvalue Q| ≤ d) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((chiSqBlockMatrix π Q d).map Complex.ofReal)) (hμ0 : μ ≠ 0) :
    μ.re ≤ largestNegEigenvalue (chiSqBlockMatrix π Q d) := by
  set αs := largestNegEigenvalue Q
  have hαs_mem : αs ∈ negEigenvalues Q := largestNegEigenvalue_mem hπ hIrr hRev
  have hπ_ne : ∀ i, π i ≠ 0 := fun i ↦ (hπ.pos i).ne'
  have hprod_cplx : μ * ((d : ℂ) + μ) ∈ spectrum ℂ (Q.map Complex.ofReal) :=
    (mem_spectrum_complex_chiSqBlockMatrix_iff hπ_ne Q d μ).mp hμ
  obtain ⟨him0, _⟩ :=
    im_eq_zero_and_re_nonpos_of_mem_spectrum_complex hπ.pos hIrr.isMarkovGenerator hRev hprod_cplx
  set α : ℝ := (μ * ((d : ℂ) + μ)).re
  have hprod_eq : μ * ((d : ℂ) + μ) = (α : ℂ) := by
    apply Complex.ext
    · simp [α]
    · simp [him0]
  have hα_spec_cplx : (α : ℂ) ∈ spectrum ℂ (Q.map Complex.ofReal) := hprod_eq ▸ hprod_cplx
  have hα_spec_real : α ∈ spectrum ℝ Q :=
    mem_spectrum_complex_map_iff_mem_spectrum_real.mp hα_spec_cplx
  rw [largestNegEigenvalue_chiSqBlockMatrix_eq hπ hIrr hRev hd]
  have hge_half : -d / 2 ≤ (-d + Real.sqrt (d ^ 2 + 4 * αs)) / 2 :=
    (quadRootPlus_bounds_of_ge_two_mul_sqrt_abs hαs_mem.1 hd).2.1
  by_cases hα0 : α = 0
  · rw [hα0, Complex.ofReal_zero, mul_eq_zero, or_iff_right hμ0] at hprod_eq
    have hμ_eq : μ = -(d : ℂ) := eq_neg_of_add_eq_zero_right hprod_eq
    have hre : μ.re = -d := by simp [hμ_eq]
    have hd_pos : 0 < d := lt_of_lt_of_le (two_mul_sqrt_abs_pos hαs_mem.1) hd
    linarith
  · have hα_le : α ≤ αs :=
      le_largestNegEigenvalue_of_mem_spectrum_ne_zero hπ hIrr hRev hα_spec_real hα0
    set z : ℂ := 2 * μ + (d : ℂ)
    have hz_sq : z ^ 2 = ((d ^ 2 + 4 * α : ℝ) : ℂ) := by
      have hcalc : z ^ 2 = (d : ℂ) ^ 2 + 4 * (μ * ((d : ℂ) + μ)) := by
        dsimp [z]; ring
      rw [hcalc, hprod_eq]
      push_cast
      ring
    have hz_im0 : (z ^ 2).im = 0 := by rw [hz_sq, Complex.ofReal_im]
    have hz_re_im : 2 * z.re * z.im = 0 := by
      have him_exp : (z ^ 2).im = z.re * z.im + z.im * z.re := by simp [sq, Complex.mul_im]
      linarith
    have hz_re : z.re = 2 * μ.re + d := by simp [z]
    rcases mul_eq_zero.mp hz_re_im with h2re0 | him_z0
    · have hre0 : z.re = 0 := (mul_eq_zero.mp h2re0).resolve_left two_ne_zero
      have hμ_re : μ.re = -d / 2 := by linarith
      linarith
    · have hz_sq_re : (z ^ 2).re = z.re ^ 2 := by
        simp [sq, Complex.mul_re, him_z0]
      have hd4 : z.re ^ 2 = d ^ 2 + 4 * α := by
        rw [← hz_sq_re, hz_sq, Complex.ofReal_re]
      have hsq_le : (2 * μ.re + d) ^ 2 ≤ d ^ 2 + 4 * αs := by
        rw [← hz_re, hd4]
        linarith
      have h2_le : 2 * μ.re + d ≤ Real.sqrt (d ^ 2 + 4 * αs) := by
        simpa using Real.le_sqrt_of_sq_le hsq_le
      linarith

/-- Nonempty-interval check: whenever $|\alpha_*| < 1$, we have
$2\sqrt{|\alpha_*|} < |\alpha_*| + 1$. -/
theorem two_mul_sqrt_abs_lt_abs_add_one {αs : ℝ} (habs : |αs| < 1) :
    2 * Real.sqrt |αs| < |αs| + 1 := by
  have hsqrt_ne : Real.sqrt |αs| ≠ 1 := by
    intro heq
    have hsq : Real.sqrt |αs| ^ 2 = 1 := by rw [heq, one_pow]
    rw [Real.sq_sqrt (abs_nonneg αs)] at hsq
    linarith
  have hpos : 0 < (Real.sqrt |αs| - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsqrt_ne)
  have hexp : (Real.sqrt |αs| - 1) ^ 2 = |αs| - 2 * Real.sqrt |αs| + 1 := by
    calc (Real.sqrt |αs| - 1) ^ 2 = Real.sqrt |αs| ^ 2 - 2 * Real.sqrt |αs| + 1 := by ring
      _ = |αs| - 2 * Real.sqrt |αs| + 1 := by rw [Real.sq_sqrt (abs_nonneg αs)]
  linarith

/-- Strict monotonicity of the largest negative eigenvalue $\mu_*(d)$ on $[2\sqrt{|\alpha_*|},
\infty)$. -/
theorem strictMonoOn_largestNegEigenvalue_chiSqBlockMatrix {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    StrictMonoOn (fun d ↦ largestNegEigenvalue (chiSqBlockMatrix π Q d))
      (Set.Ici (2 * Real.sqrt |largestNegEigenvalue Q|)) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  change largestNegEigenvalue (chiSqBlockMatrix π Q d₁) <
    largestNegEigenvalue (chiSqBlockMatrix π Q d₂)
  rw [largestNegEigenvalue_chiSqBlockMatrix_eq hπ hIrr hRev hd₁,
    largestNegEigenvalue_chiSqBlockMatrix_eq hπ hIrr hRev hd₂]
  set αs := largestNegEigenvalue Q
  have hαs_neg : αs < 0 := largestNegEigenvalue_neg hπ hIrr hRev
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (two_mul_sqrt_abs_pos hαs_neg) hd₁
  have hd₂_pos : 0 < d₂ := hd₁_pos.trans hlt
  have hdisc₁ : 0 ≤ d₁ ^ 2 + 4 * αs := discrim_nonneg_of_ge_two_mul_sqrt_abs hαs_neg hd₁
  have hsq_lt : d₁ ^ 2 < d₂ ^ 2 := pow_lt_pow_left₀ hlt hd₁_pos.le two_ne_zero
  have hdisc₂ : 0 < d₂ ^ 2 + 4 * αs := by linarith
  set s₁ := Real.sqrt (d₁ ^ 2 + 4 * αs)
  set s₂ := Real.sqrt (d₂ ^ 2 + 4 * αs)
  have hinv_lt : (d₂ + s₂)⁻¹ < (d₁ + s₁)⁻¹ := by
    refine inv_strictAnti₀ (add_pos_of_pos_of_nonneg hd₁_pos (Real.sqrt_nonneg _)) ?_
    have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt hdisc₁ (by linarith)
    linarith
  have hrat₁ : (-d₁ + s₁) / 2 = 2 * αs * (d₁ + s₁)⁻¹ := by
    have hne : d₁ + s₁ ≠ 0 := (add_pos_of_pos_of_nonneg hd₁_pos (Real.sqrt_nonneg _)).ne'
    have hsq : s₁ ^ 2 = d₁ ^ 2 + 4 * αs := Real.sq_sqrt hdisc₁
    field_simp [hne]
    linarith
  have hrat₂ : (-d₂ + s₂) / 2 = 2 * αs * (d₂ + s₂)⁻¹ := by
    have hne : d₂ + s₂ ≠ 0 := (add_pos_of_pos_of_nonneg hd₂_pos (Real.sqrt_nonneg _)).ne'
    have hsq : s₂ ^ 2 = d₂ ^ 2 + 4 * αs := Real.sq_sqrt hdisc₂.le
    field_simp [hne]
    linarith
  rw [hrat₁, hrat₂]
  exact mul_lt_mul_of_neg_left hinv_lt (by linarith)

/-- Spectral gap acceleration for every damping parameter
$d \in [2\sqrt{|\alpha_*|}, |\alpha_*| + 1)$ when $|\alpha_*| < 1$: the largest negative eigenvalue
$\mu_*$ of `chiSqBlockMatrix π Q d` satisfies $\mu_* < \alpha_*$. -/
theorem largestNegEigenvalue_chiSqBlockMatrix_lt_of_mem_Ico {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (habs : |largestNegEigenvalue Q| < 1) {d : ℝ}
    (hd : d ∈ Set.Ico (2 * Real.sqrt |largestNegEigenvalue Q|) (|largestNegEigenvalue Q| + 1)) :
    largestNegEigenvalue (chiSqBlockMatrix π Q d) < largestNegEigenvalue Q := by
  set αs := largestNegEigenvalue Q
  have hαs_neg : αs < 0 := largestNegEigenvalue_neg hπ hIrr hRev
  have habs_eq : |αs| = -αs := abs_of_neg hαs_neg
  rw [largestNegEigenvalue_chiSqBlockMatrix_eq hπ hIrr hRev hd.1]
  have hd_lt : d < 1 - αs := by linarith [hd.2]
  have hrhs_pos : 0 < 2 * αs + d := by
    have h1 : 2 * Real.sqrt (-αs) ≤ d := by simpa [habs_eq] using hd.1
    have h2 : (-αs) < 1 := by simpa [habs_eq] using habs
    have hsqrt_gt : -αs < Real.sqrt (-αs) := by
      have hpos : 0 < -αs := by linarith
      have hsqrt_pos : 0 < Real.sqrt (-αs) := Real.sqrt_pos.mpr hpos
      have hsqrt_lt_one : Real.sqrt (-αs) < 1 := by
        simpa using Real.sqrt_lt_sqrt hpos.le h2
      calc -αs = Real.sqrt (-αs) * Real.sqrt (-αs) := (Real.mul_self_sqrt hpos.le).symm
        _ < Real.sqrt (-αs) * 1 := mul_lt_mul_of_pos_left hsqrt_lt_one hsqrt_pos
        _ = Real.sqrt (-αs) := mul_one _
    linarith
  have hdisc_lt : d ^ 2 + 4 * αs < (2 * αs + d) ^ 2 := by
    have hdiff : (2 * αs + d) ^ 2 - (d ^ 2 + 4 * αs) = 4 * (-αs) * (1 - αs - d) := by ring
    have hpos : 0 < 4 * (-αs) * (1 - αs - d) := mul_pos (by linarith) (by linarith)
    linarith
  have hdisc_nn : 0 ≤ d ^ 2 + 4 * αs := discrim_nonneg_of_ge_two_mul_sqrt_abs hαs_neg hd.1
  have hsqrt_lt : Real.sqrt (d ^ 2 + 4 * αs) < 2 * αs + d := by
    calc Real.sqrt (d ^ 2 + 4 * αs) < Real.sqrt ((2 * αs + d) ^ 2) :=
          Real.sqrt_lt_sqrt hdisc_nn hdisc_lt
      _ = 2 * αs + d := Real.sqrt_sq hrhs_pos.le
  linarith

/-- **Spectral acceleration theorem for the $\chi^2$ method**: on a nontrivial finite state space
$V$ with strictly positive target distribution $\pi$ and irreducible reversible Markov generator
$Q$, if the largest negative eigenvalue $\alpha_* = \mathrm{largestNegEigenvalue}\,Q$ satisfies
$|\alpha_*| < 1$, then there exists a constant damping parameter
$d \in [2\sqrt{|\alpha_*|}, |\alpha_*| + 1)$ such that the largest negative eigenvalue $\mu_*$ of
$L = \mathrm{chiSqBlockMatrix}\,\pi\,Q\,d$ satisfies $\mu_* < \alpha_*$. -/
theorem exists_damping_largestNegEigenvalue_chiSqBlockMatrix_lt {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (habs : |largestNegEigenvalue Q| < 1) :
    ∃ d ∈ Set.Ico (2 * Real.sqrt |largestNegEigenvalue Q|) (|largestNegEigenvalue Q| + 1),
      largestNegEigenvalue (chiSqBlockMatrix π Q d) < largestNegEigenvalue Q := by
  refine ⟨2 * Real.sqrt |largestNegEigenvalue Q|,
    ⟨le_rfl, two_mul_sqrt_abs_lt_abs_add_one habs⟩, ?_⟩
  exact largestNegEigenvalue_chiSqBlockMatrix_lt_of_mem_Ico hπ hIrr hRev habs
    ⟨le_rfl, two_mul_sqrt_abs_lt_abs_add_one habs⟩

/-- Optimal-damping spectral rate: at $d = 2\sqrt{|\alpha_*|}$, the largest negative eigenvalue of
`chiSqBlockMatrix π Q d` equals $-\sqrt{|\alpha_*|}$ (and satisfies $-\sqrt{|\alpha_*|} < \alpha_*$
whenever $|\alpha_*| < 1$). -/
theorem largestNegEigenvalue_chiSqBlockMatrix_optimal {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    largestNegEigenvalue
        (chiSqBlockMatrix π Q (2 * Real.sqrt |largestNegEigenvalue Q|)) =
      -Real.sqrt |largestNegEigenvalue Q| ∧
      (|largestNegEigenvalue Q| < 1 →
        -Real.sqrt |largestNegEigenvalue Q| < largestNegEigenvalue Q) := by
  set αs := largestNegEigenvalue Q
  have hαs_neg : αs < 0 := largestNegEigenvalue_neg hπ hIrr hRev
  have habs_eq : |αs| = -αs := abs_of_neg hαs_neg
  have hdisc0 : (2 * Real.sqrt |αs|) ^ 2 + 4 * αs = 0 := by
    calc (2 * Real.sqrt |αs|) ^ 2 + 4 * αs = 4 * (Real.sqrt |αs| ^ 2) + 4 * αs := by ring
      _ = 4 * |αs| + 4 * αs := by rw [Real.sq_sqrt (abs_nonneg αs)]
      _ = 0 := by rw [habs_eq]; ring
  have heq : largestNegEigenvalue (chiSqBlockMatrix π Q (2 * Real.sqrt |αs|)) =
      -Real.sqrt |αs| := by
    rw [largestNegEigenvalue_chiSqBlockMatrix_eq hπ hIrr hRev le_rfl, hdisc0, Real.sqrt_zero]
    ring
  refine ⟨heq, fun habs ↦ ?_⟩
  rw [← heq]
  exact largestNegEigenvalue_chiSqBlockMatrix_lt_of_mem_Ico hπ hIrr hRev habs
    ⟨le_rfl, two_mul_sqrt_abs_lt_abs_add_one habs⟩

end ReversibleSpectralGap
end SpectralGapAcceleration

/-! ### 6. Non-degenerate intended-domain witness on $\mathrm{Fin}\,2$ -/

section BenchmarkWitness

/-- Scaled Metropolis–Hastings generator $\frac{1}{4} Q^{\mathrm{MH}}$ on $\mathrm{Fin}\,2$ with
target $\pi = (\frac{1}{3}, \frac{2}{3})$, satisfying $|\alpha_*| < 1$ so all hypotheses of the
spectral acceleration theorem hold simultaneously on a concrete non-uniform reversible chain. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkScaledMHFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo

/-- Joint non-vacuity witness on $\mathrm{Fin}\,2$: `benchmarkScaledMHFinTwo` is an irreducible
reversible Markov generator with respect to `benchmarkTargetFinTwo` whose largest negative
eigenvalue equals $-\frac{3}{8} \in (-1, 0)$, and at optimal damping $d = 2\sqrt{3/8}$ the block
matrix `chiSqBlockMatrix` achieves $-\sqrt{3/8} < -\frac{3}{8}$. -/
theorem chiSq_acceleration_benchmark_witness :
    IsPosProbDist benchmarkTargetFinTwo ∧
      benchmarkScaledMHFinTwo.IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure benchmarkScaledMHFinTwo benchmarkTargetFinTwo ∧
      largestNegEigenvalue benchmarkScaledMHFinTwo = -3 / 8 ∧
      |largestNegEigenvalue benchmarkScaledMHFinTwo| < 1 ∧
      largestNegEigenvalue
        (chiSqBlockMatrix benchmarkTargetFinTwo benchmarkScaledMHFinTwo
          (2 * Real.sqrt (3 / 8))) <
        largestNegEigenvalue benchmarkScaledMHFinTwo := by
  have hπ := isPosProbDist_benchmarkTargetFinTwo
  obtain ⟨hIrr0, hRev0, -⟩ := mhRateMatrix_benchmarkTargetFinTwo_ergodic
  have hQ : benchmarkScaledMHFinTwo.IsMarkovGenerator := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · dsimp [benchmarkScaledMHFinTwo]
      exact mul_nonneg (by norm_num) (hIrr0.isMarkovGenerator.offDiag hij)
    · dsimp [benchmarkScaledMHFinTwo]
      simp [← Finset.mul_sum, hIrr0.isMarkovGenerator.row_sum i]
  have hIrr : benchmarkScaledMHFinTwo.IsIrreducibleGenerator := by
    refine ⟨hQ, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨hij, ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · norm_num [benchmarkScaledMHFinTwo, mhRateMatrix_of_ne, mhAcceptMatrix_apply,
          benchmarkTargetFinTwo_def, ProbabilityTheory.swapMatrixFinTwo_apply]
      · norm_num [benchmarkScaledMHFinTwo, mhRateMatrix_of_ne, mhAcceptMatrix_apply,
          benchmarkTargetFinTwo_def, ProbabilityTheory.swapMatrixFinTwo_apply]
      · exact absurd rfl hij
  have hRev : ProbabilityTheory.IsReversibleMeasure benchmarkScaledMHFinTwo
      benchmarkTargetFinTwo := fun i j ↦ by
    dsimp [benchmarkScaledMHFinTwo]
    calc benchmarkTargetFinTwo i * ((1 / 4 : ℝ) *
          mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo i j)
        = (1 / 4 : ℝ) * (benchmarkTargetFinTwo i *
            mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo i j) := by ring
      _ = (1 / 4 : ℝ) * (benchmarkTargetFinTwo j *
            mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo j i) := by
          rw [hRev0 i j]
      _ = benchmarkTargetFinTwo j * ((1 / 4 : ℝ) *
            mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo j i) := by ring
  have hentries :
      benchmarkScaledMHFinTwo 0 0 = -1 / 4 ∧ benchmarkScaledMHFinTwo 0 1 = 1 / 4 ∧
        benchmarkScaledMHFinTwo 1 0 = 1 / 8 ∧ benchmarkScaledMHFinTwo 1 1 = -1 / 8 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [benchmarkScaledMHFinTwo, mhRateMatrix_diag, mhRateMatrix_of_ne,
        mhAcceptMatrix_apply, benchmarkTargetFinTwo_def, ProbabilityTheory.swapMatrixFinTwo_apply,
        Fin.univ_succ]
  have hdet_iff : ∀ α : ℝ,
      (benchmarkScaledMHFinTwo - α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
        α = 0 ∨ α = -3 / 8 := fun α ↦ by
    rw [Matrix.det_fin_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      h01, h10, ↓reduceIte, mul_one, mul_zero, sub_zero,
      hentries.1, hentries.2.1, hentries.2.2.1, hentries.2.2.2]
    have hpoly : (-1 / 4 - α) * (-1 / 8 - α) - 1 / 4 * (1 / 8) = α * (α + 3 / 8) := by ring
    rw [hpoly, mul_eq_zero]
    exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hneg_set : negEigenvalues benchmarkScaledMHFinTwo = {-3 / 8} := by
    ext α
    rw [mem_negEigenvalues_iff, not_injective_mulVec_iff_det_eq_zero, hdet_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hneg, hor⟩ ↦ hor.resolve_left hneg.ne, fun h ↦ ?_⟩
    subst h
    exact ⟨by norm_num, Or.inr rfl⟩
  have hαs_eq : largestNegEigenvalue benchmarkScaledMHFinTwo = -3 / 8 := by
    rw [largestNegEigenvalue_def, hneg_set, csSup_singleton]
  have habs_lt : |largestNegEigenvalue benchmarkScaledMHFinTwo| < 1 := by
    rw [hαs_eq]; norm_num
  have habs_val : |largestNegEigenvalue benchmarkScaledMHFinTwo| = 3 / 8 := by
    rw [hαs_eq]; norm_num
  have hlt := largestNegEigenvalue_chiSqBlockMatrix_lt_of_mem_Ico hπ hIrr hRev habs_lt
    (d := 2 * Real.sqrt |largestNegEigenvalue benchmarkScaledMHFinTwo|)
    ⟨le_rfl, two_mul_sqrt_abs_lt_abs_add_one habs_lt⟩
  rw [habs_val] at hlt
  exact ⟨hπ, hIrr, hRev, hαs_eq, habs_lt, hlt⟩

end BenchmarkWitness

end Papers.arxiv_2505_12599
