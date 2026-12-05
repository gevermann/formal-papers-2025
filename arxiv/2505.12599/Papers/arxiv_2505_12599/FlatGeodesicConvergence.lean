module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12599.AcceleratedDynamics
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Flat-Metric Geodesic Strong Convexity and Exponential Lyapunov Convergence

This module formalizes under standard Lean axioms the flat-metric geodesic $\lambda$-strong
convexity theory, exponential Lyapunov convergence rate, constant-mobility graph geodesic
equations, and second-order Euclidean Hessian characterizations on finite state spaces.

## Main declarations

* **Flat-metric geodesic strong convexity and exponential Lyapunov convergence**:
  `IsFlatGeodesicallyStronglyConvex`, `onsagerMatrix_edgeWeight_const_one`,
  `isFlatGeodesicallyStronglyConvex_chiSqDiv`, `exists_isFlatGeodesicallyStronglyConvex_chiSqDiv`,
  `flatLyapunov`, `exp_mul_sub_le_flatLyapunov`, `hasDerivAt_flatLyapunov`,
  `deriv_flatLyapunov_nonpos`, `antitoneOn_flatLyapunov`, `sub_le_exp_neg_sqrt_mul_flatLyapunov`,
  `chiSqDiv_le_exp_neg_sqrt_mul_flatLyapunov`.
* **Constant-mobility graph geodesics and Euclidean Hessian bridge**:
  `IsGraphGeodesicSol`, `isGraphGeodesicSol_const_iff`, `isGraphGeodesicSol_affine`,
  `IsGraphGeodesicSol.eq_affine_on_convex`, `IsGraphGeodesicSol.hasDerivAt_second_along_const`,
  `tangent_hessian_ge_iff_cotangent_and_posSemidef`,
  `isFlatGeodesicallyStronglyConvex_of_hessian`,
  `isFlatGeodesicallyStronglyConvex_inter_sum_eq_one_iff`.

## Source correspondence

`main.tex`:
* Section 4.3 (`\label{sub:convergence}`, `\eqref{eq:lambda-convex-flat}`,
  `\eqref{eq:lyapunov_const_K}`,
  `\eqref{eq:decay_lyapunov_const_K}`, lines 538–576).
* Appendix C (`\label{append:Hessian}`, graph geodesic and Hessian equivalence, lines 1043–1069).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2505_12599

/-! ### 1. Flat-metric geodesic strong convexity and exponential Lyapunov convergence -/

section FlatGeodesicConvexityAndLyapunov
variable {V : Type*} [Fintype V]

/-- Flat-metric geodesic $\lambda$-strong convexity on $S \subseteq (V \to \mathbb{R})$ with
respect to $K^\dagger$: $\mathcal{U}(p) + (\hat{p} - p) \cdot \nabla_p\mathcal{U}(p) +
\frac{\lambda}{2}\,(\hat{p} - p) \cdot (K^\dagger (\hat{p} - p)) \le \mathcal{U}(\hat{p})$. -/
def IsFlatGeodesicallyStronglyConvex [DecidableEq V] (K : Matrix V V ℝ) (U : (V → ℝ) → ℝ)
    (gradU : (V → ℝ) → V → ℝ) (S : Set (V → ℝ)) (lam : ℝ) : Prop :=
  ∀ p ∈ S, ∀ pHat ∈ S,
    U p + (pHat - p) ⬝ᵥ gradU p +
      (lam / 2) * ((pHat - p) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (pHat - p))) ≤ U pHat

/-- Definitional expansion of `IsFlatGeodesicallyStronglyConvex`. -/
lemma isFlatGeodesicallyStronglyConvex_def [DecidableEq V] (K : Matrix V V ℝ) (U : (V → ℝ) → ℝ)
    (gradU : (V → ℝ) → V → ℝ) (S : Set (V → ℝ)) (lam : ℝ) :
    IsFlatGeodesicallyStronglyConvex K U gradU S lam =
      ∀ p ∈ S, ∀ pHat ∈ S,
        U p + (pHat - p) ⬝ᵥ gradU p +
          (lam / 2) * ((pHat - p) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (pHat - p))) ≤ U pHat := by rfl

/-- Unfolding equivalence for `IsFlatGeodesicallyStronglyConvex`. -/
@[simp, grind =] lemma isFlatGeodesicallyStronglyConvex_iff [DecidableEq V] {K : Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {S : Set (V → ℝ)} {lam : ℝ} :
    IsFlatGeodesicallyStronglyConvex K U gradU S lam ↔
      ∀ p ∈ S, ∀ pHat ∈ S,
        U p + (pHat - p) ⬝ᵥ gradU p +
          (lam / 2) * ((pHat - p) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (pHat - p))) ≤ U pHat := by rfl

/-- Subset monotonicity of `IsFlatGeodesicallyStronglyConvex`. -/
lemma IsFlatGeodesicallyStronglyConvex.mono_set [DecidableEq V] {K : Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {S S' : Set (V → ℝ)} {lam : ℝ}
    (h : IsFlatGeodesicallyStronglyConvex K U gradU S lam) (hsub : S' ⊆ S) :
    IsFlatGeodesicallyStronglyConvex K U gradU S' lam :=
  fun p hp pHat hpHat ↦ h p (hsub hp) pHat (hsub hpHat)

/-- For any Markov generator $Q$, the Onsager matrix with uniform unit mobility $\Theta_{ij} = 1$
equals `chiSqOnsager π Q`. -/
theorem onsagerMatrix_edgeWeight_const_one {π : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) :
    onsagerMatrix (edgeWeight π Q) (Matrix.of fun _ _ ↦ 1) = chiSqOnsager π Q := by
  classical
  ext i j; by_cases hij : i = j
  · subst hij; rw [onsagerMatrix_diag, chiSqOnsager_apply]
    have hrow := hQ.row_sum i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
    have hsum : ∑ x ∈ Finset.univ.erase i,
        edgeWeight π Q i x * (Matrix.of fun _ _ ↦ (1 : ℝ)) i x =
        π i * ∑ x ∈ Finset.univ.erase i, Q i x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp [edgeWeight_apply]
    have hmul : π i * Q i i + π i * ∑ x ∈ Finset.univ.erase i, Q i x = 0 := by
      rw [← mul_add, hrow, mul_zero]
    rw [hsum]; linarith
  · rw [onsagerMatrix_of_ne _ _ hij, chiSqOnsager_apply, edgeWeight_apply]; simp

/-- On a nontrivial state space, `chiSqDiv π` satisfies `IsFlatGeodesicallyStronglyConvex` on
$\{p \mid \mathrm{IsProbDist}\,p\}$ under `chiSqOnsager π Q`. -/
theorem isFlatGeodesicallyStronglyConvex_chiSqDiv [Nontrivial V] [DecidableEq V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (π i)⁻¹)) /
      maxSymmEigenvalue
        (Matrix.posSemidef_covariancePseudoInverse (chiSqOnsager π Q)).isHermitian.isSymm) :
    IsFlatGeodesicallyStronglyConvex (chiSqOnsager π Q) (chiSqDiv π) (gradChiSqDiv π)
      {p | ProbabilityTheory.IsProbDist p} lam :=
  fun p _ pHat _ ↦ chiSqDiv_geodesic_strong_convexity hπ hIrr hRev hlam_pos hlam_le p pHat

/-- Existence of $\lambda > 0$ such that `chiSqDiv π` satisfies `IsFlatGeodesicallyStronglyConvex`
on $\{p \mid \mathrm{IsProbDist}\,p\}$. -/
theorem exists_isFlatGeodesicallyStronglyConvex_chiSqDiv [Nontrivial V] [DecidableEq V]
    {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    ∃ lam > 0, IsFlatGeodesicallyStronglyConvex (chiSqOnsager π Q) (chiSqDiv π) (gradChiSqDiv π)
      {p | ProbabilityTheory.IsProbDist p} lam := by
  obtain ⟨lam, hlam, hconv⟩ := exists_chiSqDiv_geodesic_strong_convexity hπ hIrr hRev
  exact ⟨lam, hlam, fun p _ pHat _ ↦ hconv p pHat⟩

/-- Constant-mobility Lyapunov functional $\mathcal{L}(t) = \frac{1}{2} e^{\sqrt{\lambda} t}
\|\sqrt{\lambda}(p - \pi) + \psi K\|_{K^\dagger}^2 +
e^{\sqrt{\lambda} t}(\mathcal{U}(p) - \mathcal{U}(\pi))$. -/
noncomputable def flatLyapunov [DecidableEq V] (K : Matrix V V ℝ) (U : (V → ℝ) → ℝ) (π : V → ℝ)
    (lam t : ℝ) (p ψ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (Real.sqrt lam * t) *
      ((Real.sqrt lam • (p - π) + (ψ ᵥ* K)) ⬝ᵥ
        (K.covariancePseudoInverse *ᵥ (Real.sqrt lam • (p - π) + (ψ ᵥ* K)))) +
    Real.exp (Real.sqrt lam * t) * (U p - U π)

/-- Definitional expansion of `flatLyapunov`. -/
lemma flatLyapunov_def [DecidableEq V] (K : Matrix V V ℝ) (U : (V → ℝ) → ℝ) (π : V → ℝ)
    (lam t : ℝ) (p ψ : V → ℝ) :
    flatLyapunov K U π lam t p ψ =
      (1 / 2 : ℝ) * Real.exp (Real.sqrt lam * t) *
          ((Real.sqrt lam • (p - π) + (ψ ᵥ* K)) ⬝ᵥ
            (K.covariancePseudoInverse *ᵥ (Real.sqrt lam • (p - π) + (ψ ᵥ* K)))) +
        Real.exp (Real.sqrt lam * t) * (U p - U π) := by rfl

/-- Because $K^\dagger$ is positive semidefinite, `flatLyapunov` dominates
$e^{\sqrt{\lambda} t}(\mathcal{U}(p) - \mathcal{U}(\pi))$. -/
theorem exp_mul_sub_le_flatLyapunov [DecidableEq V] (K : Matrix V V ℝ) (U : (V → ℝ) → ℝ)
    (π : V → ℝ) (lam t : ℝ) (p ψ : V → ℝ) :
    Real.exp (Real.sqrt lam * t) * (U p - U π) ≤ flatLyapunov K U π lam t p ψ := by
  rw [flatLyapunov_def]
  have hnn : 0 ≤ (Real.sqrt lam • (p - π) + (ψ ᵥ* K)) ⬝ᵥ
      (K.covariancePseudoInverse *ᵥ (Real.sqrt lam • (p - π) + (ψ ᵥ* K))) := by
    simpa only [star_trivial] using
      (Matrix.posSemidef_covariancePseudoInverse K).dotProduct_mulVec_nonneg
        (Real.sqrt lam • (p - π) + (ψ ᵥ* K))
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Real.exp_pos (Real.sqrt lam * t)).le) hnn]

private lemma hasDerivAt_quadForm_symm {M : Matrix V V ℝ} (hM : M.IsSymm)
    {w : ℝ → V → ℝ} {w' : V → ℝ} {t : ℝ} (hw : ∀ i, HasDerivAt (fun τ ↦ w τ i) (w' i) t) :
    HasDerivAt (fun τ ↦ w τ ⬝ᵥ (M *ᵥ w τ)) (2 * (w' ⬝ᵥ (M *ᵥ w t))) t := by
  have hfun : (fun τ ↦ w τ ⬝ᵥ (M *ᵥ w τ)) = fun τ ↦ ∑ i, ∑ j, w τ i * M i j * w τ j := by
    ext τ; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hfun]
  have hstep : ∀ i j : V, HasDerivAt (fun τ ↦ w τ i * M i j * w τ j)
      (w' i * M i j * w t j + w t i * M i j * w' j) t := fun i j ↦
    (((hw i).mul_const (M i j)).mul (hw j)).congr_deriv (by ring)
  refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hstep i j).congr_deriv ?_
  have hswap : ∑ i, ∑ j, w t i * M i j * w' j = ∑ i, ∑ j, w' i * M i j * w t j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply j i]; ring
  simp only [Finset.sum_add_distrib, hswap, dotProduct, Matrix.mulVec, Finset.mul_sum, ← two_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact time-derivative identity `\eqref{eq:decay_lyapunov_const_K}` for `flatLyapunov` along any
constant-mobility `IsAMCMCSol` trajectory with $\gamma(t) = 2\sqrt{\lambda}$ ($\lambda > 0$). -/
theorem hasDerivAt_flatLyapunov [DecidableEq V] {π : V → ℝ} {Q Θ₀ : Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {lam : ℝ} {p ψ : ℝ → V → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ₀.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ₀ i j) (hlam : 0 < lam)
    (hsol : IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0) gradU
      (fun _ ↦ 2 * Real.sqrt lam) p ψ s) (ht : t ∈ s) (hp_tan : p t - π ∈ simplexTangent V)
    (hdU : HasDerivAt (fun τ ↦ U (p τ))
      (gradU (p t) ⬝ᵥ (ψ t ᵥ* onsagerMatrix (edgeWeight π Q) Θ₀)) t) :
    let K := onsagerMatrix (edgeWeight π Q) Θ₀
    HasDerivAt (fun τ ↦ flatLyapunov K U π lam τ (p τ) (ψ τ))
      (Real.exp (Real.sqrt lam * t) *
        (-(1 / 2 : ℝ) * Real.sqrt lam * (ψ t ⬝ᵥ (K *ᵥ ψ t)) +
          Real.sqrt lam * (U (p t) - U π + (π - p t) ⬝ᵥ gradU (p t) +
            (lam / 2) * ((π - p t) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (π - p t)))))) t := by
  set K := onsagerMatrix (edgeWeight π Q) Θ₀
  set a := Real.sqrt lam
  have ha_sq : a ^ 2 = lam := Real.sq_sqrt hlam.le
  have hKsymm : K.IsSymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hKdagsymm : K.covariancePseudoInverse.IsSymm := isSymm_covariancePseudoInverse K
  have hKpsd : K.PosSemidef := posSemidef_onsagerMatrix (fun i ↦ (hπ i).le)
    hIrr.isMarkovGenerator hRev hΘsymm (fun i j hij ↦ (hΘpos i j hij).le)
  set w : ℝ → V → ℝ := fun τ ↦ a • (p τ - π) + (ψ τ ᵥ* K)
  set w' : V → ℝ := -((a • ψ t + gradU (p t)) ᵥ* K)
  have hw_deriv : ∀ i, HasDerivAt (fun τ ↦ w τ i) (w' i) t := fun i ↦ by
    have hp_i := ((isAMCMCSol_iff.mp hsol) t ht i).1
    have hψ_j : ∀ j, HasDerivAt (fun τ ↦ ψ τ j) (-2 * a * ψ t j - gradU (p t) j) t := fun j ↦
      (((isAMCMCSol_iff.mp hsol) t ht j).2).congr_deriv (by simp [a])
    have hvec_i : HasDerivAt (fun τ ↦ (ψ τ ᵥ* K) i)
        (∑ j, (-2 * a * ψ t j - gradU (p t) j) * K j i) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hψ_j j).mul_const (K j i)
    exact (((hp_i.sub_const (π i)).const_mul a).add hvec_i).congr_deriv (by
      simp only [w', Matrix.vecMul, dotProduct, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
  have hexp : HasDerivAt (fun τ ↦ Real.exp (a * τ)) (a * Real.exp (a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
  have hterm1 : HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * Real.exp (a * τ) * (w τ ⬝ᵥ (K.covariancePseudoInverse *ᵥ w τ)))
      ((1 / 2 : ℝ) * (a * Real.exp (a * t)) * (w t ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t)) +
        (1 / 2 : ℝ) * Real.exp (a * t) * (2 * (w' ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t)))) t :=
    (hexp.const_mul (1 / 2 : ℝ)).mul (hasDerivAt_quadForm_symm hKdagsymm hw_deriv)
  have hterm2 : HasDerivAt (fun τ ↦ Real.exp (a * τ) * (U (p τ) - U π))
      (a * Real.exp (a * t) * (U (p t) - U π) +
        Real.exp (a * t) * (gradU (p t) ⬝ᵥ (ψ t ᵥ* K))) t :=
    hexp.mul (hdU.sub_const (U π))
  have htot : HasDerivAt (fun τ ↦ flatLyapunov K U π lam τ (p τ) (ψ τ))
      (((1 / 2 : ℝ) * (a * Real.exp (a * t)) * (w t ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t)) +
        (1 / 2 : ℝ) * Real.exp (a * t) * (2 * (w' ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t)))) +
        (a * Real.exp (a * t) * (U (p t) - U π) +
          Real.exp (a * t) * (gradU (p t) ⬝ᵥ (ψ t ᵥ* K)))) t := by
    rw [show (fun τ ↦ flatLyapunov K U π lam τ (p τ) (ψ τ)) =
        fun τ ↦ (1 / 2 : ℝ) * Real.exp (a * τ) * (w τ ⬝ᵥ (K.covariancePseudoInverse *ᵥ w τ)) +
          Real.exp (a * τ) * (U (p τ) - U π) by ext τ; exact flatLyapunov_def ..]
    exact hterm1.add hterm2
  refine htot.congr_deriv ?_
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have hp_eq : p t = π := funext fun i ↦ isEmptyElim i
    subst hp_eq; simp [dotProduct]
  | inr _ =>
    set δ : V → ℝ := p t - π
    have hKKdag_δ : K *ᵥ (K.covariancePseudoInverse *ᵥ δ) = δ := by
      rw [Matrix.mulVec_mulVec, onsagerMatrix_mul_covariancePseudoInverse hπ hIrr hRev hΘsymm hΘpos,
        ← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq, vecMul_tangentProjMatrix]
      exact tangentProj_eq_self_iff.mpr hp_tan
    have hvec_symm : ∀ u : V → ℝ, u ᵥ* K = K *ᵥ u := fun u ↦ by
      rw [← Matrix.mulVec_transpose, hKsymm.eq]
    have hK_Kdag_K_ψ : K *ᵥ (K.covariancePseudoInverse *ᵥ (ψ t ᵥ* K)) = K *ᵥ ψ t := by
      rw [hvec_symm (ψ t), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_covariancePseudoInverse_mul hKpsd]
    have hdot_u : ∀ u : V → ℝ,
        (u ᵥ* K) ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t) = a * (u ⬝ᵥ δ) + u ⬝ᵥ (K *ᵥ ψ t) :=
      fun u ↦ by
        rw [← Matrix.dotProduct_mulVec, show w t = a • δ + (ψ t ᵥ* K) from rfl,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          hKKdag_δ, hK_Kdag_K_ψ, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hw'_dot : w' ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t) =
        -(lam * (ψ t ⬝ᵥ δ) + a * (gradU (p t) ⬝ᵥ δ) +
          a * (ψ t ⬝ᵥ (K *ᵥ ψ t)) + gradU (p t) ⬝ᵥ (ψ t ᵥ* K)) := by
      dsimp only [w']; rw [neg_dotProduct, hdot_u, add_dotProduct, smul_dotProduct, add_dotProduct,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hvec_symm (ψ t)]
      congr 1; linear_combination ha_sq * (ψ t ⬝ᵥ δ)
    have hw_quad : w t ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t) =
        lam * (δ ⬝ᵥ (K.covariancePseudoInverse *ᵥ δ)) + 2 * a * (ψ t ⬝ᵥ δ) +
          ψ t ⬝ᵥ (K *ᵥ ψ t) := by
      have hd1 : w t ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t) =
          (a • δ) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (a • δ)) +
            (a • δ) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (ψ t ᵥ* K)) +
            (ψ t ᵥ* K) ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t) := by
        change (a • δ + (ψ t ᵥ* K)) ⬝ᵥ (K.covariancePseudoInverse *ᵥ w t) = _
        rw [add_dotProduct]; congr 1; dsimp only [w]; rw [Matrix.mulVec_add, dotProduct_add]
      have hcross : (a • δ) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (ψ t ᵥ* K)) = a * (ψ t ⬝ᵥ δ) := by
        rw [smul_dotProduct, smul_eq_mul]; congr 1
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKdagsymm.eq, dotProduct_comm,
          ← Matrix.dotProduct_mulVec, hKKdag_δ]
      rw [hd1, hdot_u (ψ t), hcross, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      linear_combination ha_sq * (δ ⬝ᵥ (K.covariancePseudoInverse *ᵥ δ))
    have hδ_neg : (π - p t) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (π - p t)) =
        δ ⬝ᵥ (K.covariancePseudoInverse *ᵥ δ) := by
      have hneg : π - p t = -δ := by ext i; simp [δ]
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    have hgrad_neg : gradU (p t) ⬝ᵥ δ = -((π - p t) ⬝ᵥ gradU (p t)) := by
      rw [dotProduct_comm, show δ = -(π - p t) by ext i; simp [δ], neg_dotProduct]
    rw [hw_quad, hw'_dot, hδ_neg, hgrad_neg, ← ha_sq]; ring

/-- Nonpositive time derivative $\frac{\mathrm{d}\mathcal{L}}{\mathrm{d}t} \le 0$ of
`flatLyapunov` under `IsFlatGeodesicallyStronglyConvex`. -/
theorem deriv_flatLyapunov_nonpos [DecidableEq V] {K : Matrix V V ℝ} {U : (V → ℝ) → ℝ}
    {gradU : (V → ℝ) → V → ℝ} {S : Set (V → ℝ)} {π : V → ℝ} {lam : ℝ}
    {p ψ : ℝ → V → ℝ} {t : ℝ}
    (hd : HasDerivAt (fun τ ↦ flatLyapunov K U π lam τ (p τ) (ψ τ))
      (Real.exp (Real.sqrt lam * t) *
        (-(1 / 2 : ℝ) * Real.sqrt lam * (ψ t ⬝ᵥ (K *ᵥ ψ t)) +
          Real.sqrt lam * (U (p t) - U π + (π - p t) ⬝ᵥ gradU (p t) +
            (lam / 2) * ((π - p t) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (π - p t)))))) t)
    (hKpsd : K.PosSemidef) (hconv : IsFlatGeodesicallyStronglyConvex K U gradU S lam)
    (hpt : p t ∈ S) (hπS : π ∈ S) :
    deriv (fun τ ↦ flatLyapunov K U π lam τ (p τ) (ψ τ)) t ≤ 0 := by
  rw [hd.deriv]
  have h1 : -(1 / 2 : ℝ) * Real.sqrt lam * (ψ t ⬝ᵥ (K *ᵥ ψ t)) ≤ 0 := by
    have hnn : 0 ≤ ψ t ⬝ᵥ (K *ᵥ ψ t) := by simpa using hKpsd.dotProduct_mulVec_nonneg (ψ t)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg lam)) hnn
  have h2 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg lam)
    (by linarith [hconv (p t) hpt π hπS] : U (p t) - U π + (π - p t) ⬝ᵥ gradU (p t) +
      (lam / 2) * ((π - p t) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (π - p t))) ≤ 0)
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (add_nonpos h1 h2)

/-- Monotonicity (`AntitoneOn`) of `flatLyapunov` on any convex time interval $s$. -/
theorem antitoneOn_flatLyapunov [DecidableEq V] {π : V → ℝ} {Q Θ₀ : Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {S : Set (V → ℝ)} {lam : ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ₀.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ₀ i j) (hlam : 0 < lam)
    (hsol : IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0) gradU
      (fun _ ↦ 2 * Real.sqrt lam) p ψ s)
    (hpS : ∀ t ∈ s, p t ∈ S) (hπS : π ∈ S) (hp_tan : ∀ t ∈ s, p t - π ∈ simplexTangent V)
    (hdU : ∀ t ∈ s, HasDerivAt (fun τ ↦ U (p τ))
      (gradU (p t) ⬝ᵥ (ψ t ᵥ* onsagerMatrix (edgeWeight π Q) Θ₀)) t)
    (hconv : IsFlatGeodesicallyStronglyConvex (onsagerMatrix (edgeWeight π Q) Θ₀) U gradU S lam) :
    AntitoneOn (fun τ ↦ flatLyapunov (onsagerMatrix (edgeWeight π Q) Θ₀) U π lam τ (p τ) (ψ τ))
      s := by
  have hKpsd := posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev hΘsymm
    (fun i j hij ↦ (hΘpos i j hij).le)
  have hd : ∀ t ∈ s, _ := fun t ht ↦
    hasDerivAt_flatLyapunov hπ hIrr hRev hΘsymm hΘpos hlam hsol ht (hp_tan t ht) (hdU t ht)
  refine antitoneOn_of_deriv_nonpos hs (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  have hts : t ∈ s := interior_subset ht
  exact deriv_flatLyapunov_nonpos (hd t hts) hKpsd hconv (hpS t hts) hπS

/-- Theorem `thm:convergence_rate`: exponential potential decay
$\mathcal{U}(p(t)) - \mathcal{U}(\pi) \le e^{-\sqrt{\lambda} t}\mathcal{L}(t) \le
e^{-\sqrt{\lambda} t}\mathcal{L}(0)$ under $\gamma(t) = 2\sqrt{\lambda}$. -/
theorem sub_le_exp_neg_sqrt_mul_flatLyapunov [DecidableEq V] {π : V → ℝ} {Q Θ₀ : Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {S : Set (V → ℝ)} {lam : ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ} {t : ℝ}
    (hs : Convex ℝ s) (h0 : 0 ∈ s) (ht : t ∈ s) (ht_nn : 0 ≤ t)
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ₀.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ₀ i j) (hlam : 0 < lam)
    (hsol : IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0) gradU
      (fun _ ↦ 2 * Real.sqrt lam) p ψ s) (hp0_sum : ∑ i, p 0 i = 1)
    (hpS : ∀ τ ∈ s, p τ ∈ S) (hπS : π ∈ S)
    (hdU : ∀ τ ∈ s, HasDerivAt (fun r ↦ U (p r))
      (gradU (p τ) ⬝ᵥ (ψ τ ᵥ* onsagerMatrix (edgeWeight π Q) Θ₀)) τ)
    (hconv : IsFlatGeodesicallyStronglyConvex (onsagerMatrix (edgeWeight π Q) Θ₀) U gradU S lam) :
    let K := onsagerMatrix (edgeWeight π Q) Θ₀
    U (p t) - U π ≤ Real.exp (-Real.sqrt lam * t) * flatLyapunov K U π lam t (p t) (ψ t) ∧
      flatLyapunov K U π lam t (p t) (ψ t) ≤ flatLyapunov K U π lam 0 (p 0) (ψ 0) ∧
      U (p t) - U π ≤ Real.exp (-Real.sqrt lam * t) * flatLyapunov K U π lam 0 (p 0) (ψ 0) := by
  set K := onsagerMatrix (edgeWeight π Q) Θ₀
  have hp_tan : ∀ τ ∈ s, p τ - π ∈ simplexTangent V := fun τ hτ ↦ by
    rw [mem_simplexTangent_iff]
    have hmass := hsol.sum_eq_on_convex hs (isSymm_edgeWeight hRev) (fun _ _ ↦ hΘsymm) hτ h0
    simp [Finset.sum_sub_distrib, hmass, hp0_sum, hπ.sum_eq_one]
  have hL_le := antitoneOn_flatLyapunov hs hπ.pos hIrr hRev hΘsymm hΘpos hlam hsol hpS hπS hp_tan
    hdU hconv h0 ht ht_nn
  have hexp_inv : Real.exp (-Real.sqrt lam * t) * Real.exp (Real.sqrt lam * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h1 : U (p t) - U π ≤
      Real.exp (-Real.sqrt lam * t) * flatLyapunov K U π lam t (p t) (ψ t) := by
    calc U (p t) - U π
        = Real.exp (-Real.sqrt lam * t) * (Real.exp (Real.sqrt lam * t) * (U (p t) - U π)) := by
          rw [← mul_assoc, hexp_inv, one_mul]
      _ ≤ Real.exp (-Real.sqrt lam * t) * flatLyapunov K U π lam t (p t) (ψ t) :=
          mul_le_mul_of_nonneg_left (exp_mul_sub_le_flatLyapunov K U π lam t (p t) (ψ t))
            (Real.exp_pos _).le
  exact ⟨h1, hL_le, h1.trans (mul_le_mul_of_nonneg_left hL_le (Real.exp_pos _).le)⟩

/-- Unconditional exponential $\chi^2$-divergence decay along any constant-mobility `Chi-squared`
damped Hamiltonian trajectory with $\gamma(t) = 2\sqrt{\lambda}$. -/
theorem chiSqDiv_le_exp_neg_sqrt_mul_flatLyapunov [Nontrivial V] [DecidableEq V]
    {π : V → ℝ} {Q : Matrix V V ℝ} {lam : ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ} {t : ℝ}
    (hs : Convex ℝ s) (h0 : 0 ∈ s) (ht : t ∈ s) (ht_nn : 0 ≤ t)
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (π i)⁻¹)) /
      maxSymmEigenvalue
        (Matrix.posSemidef_covariancePseudoInverse (chiSqOnsager π Q)).isHermitian.isSymm)
    (hsol : IsAMCMCSol (edgeWeight π Q) (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ _ _ ↦ 0)
      (gradChiSqDiv π) (fun _ ↦ 2 * Real.sqrt lam) p ψ s) (hp0_sum : ∑ i, p 0 i = 1) :
    chiSqDiv π (p t) ≤
      Real.exp (-Real.sqrt lam * t) *
        flatLyapunov (chiSqOnsager π Q) (chiSqDiv π) π lam 0 (p 0) (ψ 0) := by
  have hKeq := onsagerMatrix_edgeWeight_const_one (π := π) hIrr.isMarkovGenerator
  have hdU : ∀ τ ∈ s, HasDerivAt (fun r ↦ chiSqDiv π (p r))
      (gradChiSqDiv π (p τ) ⬝ᵥ
        (ψ τ ᵥ* onsagerMatrix (edgeWeight π Q) (Matrix.of fun _ _ ↦ 1))) τ := fun τ hτ ↦ by
    have hsum : HasDerivAt (fun r ↦ ∑ i, (p r i - π i) ^ 2 / π i)
        (∑ i, 2 * (p τ i - π i) *
          (ψ τ ᵥ* onsagerMatrix (edgeWeight π Q) (Matrix.of fun _ _ ↦ 1)) i / π i) τ :=
      HasDerivAt.fun_sum fun i _ ↦ by
        have hp_i := ((isAMCMCSol_iff.mp hsol) τ hτ i).1
        have hsq : HasDerivAt (fun r ↦ (p r i - π i) ^ 2)
            (2 * (p τ i - π i) *
              (ψ τ ᵥ* onsagerMatrix (edgeWeight π Q) (Matrix.of fun _ _ ↦ 1)) i) τ := by
          convert ((hp_i.sub_const (π i)).pow 2) using 1; ring
        simpa [div_eq_mul_inv, mul_assoc] using hsq.div_const (π i)
    rw [show (fun r ↦ chiSqDiv π (p r)) = fun r ↦ (1 / 2 : ℝ) * ∑ i, (p r i - π i) ^ 2 / π i by
      ext r; exact chiSqDiv_def π (p r)]
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [Finset.mul_sum]; simp only [dotProduct, gradChiSqDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hπne : π i ≠ 0 := (hπ.pos i).ne'; field_simp [hπne]
  have hconv : IsFlatGeodesicallyStronglyConvex
      (onsagerMatrix (edgeWeight π Q) (Matrix.of fun _ _ ↦ 1))
      (chiSqDiv π) (gradChiSqDiv π) Set.univ lam := by
    rw [hKeq]
    exact fun q _ qHat _ ↦ chiSqDiv_geodesic_strong_convexity hπ hIrr hRev hlam_pos hlam_le q qHat
  have hres := (sub_le_exp_neg_sqrt_mul_flatLyapunov hs h0 ht ht_nn hπ hIrr hRev
    (by ext i j; simp) (fun _ _ _ ↦ by simp) hlam_pos hsol hp0_sum (fun _ _ ↦ Set.mem_univ _)
    (Set.mem_univ _) hdU hconv).2.2
  rwa [chiSqDiv_self, sub_zero, hKeq] at hres

end FlatGeodesicConvexityAndLyapunov

/-! ### 2. Constant-mobility graph geodesics and Euclidean Hessian bridge -/

section GraphGeodesicsAndHessianBridge
variable {V : Type*} [Fintype V]

/-- Graph Wasserstein geodesic ODE (`IsAMCMCSol` with $\gamma = 0$ and $\nabla_p\mathcal{U} = 0$).
-/
def IsGraphGeodesicSol [DecidableEq V] (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (dΘ : (V → ℝ) → V → V → ℝ) (p ψ : ℝ → V → ℝ) (s : Set ℝ) : Prop :=
  IsAMCMCSol ω Θ dΘ (fun _ _ ↦ 0) (fun _ ↦ 0) p ψ s

/-- Definitional expansion of `IsGraphGeodesicSol`. -/
lemma isGraphGeodesicSol_def [DecidableEq V] (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (dΘ : (V → ℝ) → V → V → ℝ) (p ψ : ℝ → V → ℝ) (s : Set ℝ) :
    IsGraphGeodesicSol ω Θ dΘ p ψ s = IsAMCMCSol ω Θ dΘ (fun _ _ ↦ 0) (fun _ ↦ 0) p ψ s := by rfl

/-- Explicit coordinatewise geodesic equations for `IsGraphGeodesicSol`. -/
@[simp, grind =] lemma isGraphGeodesicSol_iff [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ} :
    IsGraphGeodesicSol ω Θ dΘ p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i) t ∧
          HasDerivAt (fun τ ↦ ψ τ i)
            (-(1 / 2 : ℝ) *
              ∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) t := by
  rw [isGraphGeodesicSol_def, isAMCMCSol_iff]
  refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ and_congr_right' ?_
  simp only [neg_zero, zero_mul, zero_sub, sub_zero, neg_mul]

/-- Under constant mobility $\Theta(p) = \Theta_0$ ($\mathrm{d\Theta} = 0$), the graph geodesic
system simplifies to $\dot{p}(t) = \psi(t) \mathbin{{}_v*} K$ and $\dot{\psi}(t) = 0$. -/
theorem isGraphGeodesicSol_const_iff [DecidableEq V] {ω Θ₀ : Matrix V V ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ} :
    IsGraphGeodesicSol ω (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0) p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω Θ₀) i) t ∧
          HasDerivAt (fun τ ↦ ψ τ i) 0 t := by
  rw [isGraphGeodesicSol_iff]; simp

/-- Any constant-momentum affine curve $p(t) = p_0 + t\,(\psi_0 \mathbin{{}_v*} K)$,
$\psi(t) = \psi_0$ solves `IsGraphGeodesicSol` on $\mathbb{R}$. -/
theorem isGraphGeodesicSol_affine [DecidableEq V] (ω Θ₀ : Matrix V V ℝ) (p₀ ψ₀ : V → ℝ) :
    IsGraphGeodesicSol ω (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0)
      (fun t ↦ p₀ + t • (ψ₀ ᵥ* onsagerMatrix ω Θ₀)) (fun _ ↦ ψ₀) Set.univ := by
  rw [isGraphGeodesicSol_const_iff]; intro t _ i; refine ⟨?_, hasDerivAt_const t (ψ₀ i)⟩
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
    ((hasDerivAt_id t).mul_const ((ψ₀ ᵥ* onsagerMatrix ω Θ₀) i)).const_add (p₀ i)

/-- Every constant-mobility graph geodesic on a convex interval $s$ has constant momentum
$\psi(t) = \psi(t_0)$ and affine state evolution $p(t) = p(t_0) + (t - t_0)\,(\psi(t_0) K)$. -/
theorem IsGraphGeodesicSol.eq_affine_on_convex [DecidableEq V] {ω Θ₀ : Matrix V V ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hgeo : IsGraphGeodesicSol ω (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0) p ψ s)
    (hs : Convex ℝ s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ψ t = ψ t₀ ∧ p t = p t₀ + (t - t₀) • (ψ t₀ ᵥ* onsagerMatrix ω Θ₀) := by
  have hgeo' := isGraphGeodesicSol_const_iff.mp hgeo
  have hψ_eq : ∀ τ ∈ s, ψ τ = ψ t₀ := fun τ hτ ↦ funext fun i ↦ by
    have hnorm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hgeo' r hr i).2.hasDerivWithinAt) (C := 0) (fun _ _ ↦ by simp) ht₀ hτ
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  refine ⟨hψ_eq t ht, funext fun i ↦ ?_⟩
  set v_i := (ψ t₀ ᵥ* onsagerMatrix ω Θ₀) i
  set g : ℝ → ℝ := fun τ ↦ p τ i - (p t₀ i + (τ - t₀) * v_i)
  have hg_deriv : ∀ r ∈ s, HasDerivWithinAt g 0 s r := fun r hr ↦ by
    have hp_r : HasDerivAt (fun u ↦ p u i) v_i r := by
      simpa [v_i, hψ_eq r hr] using (hgeo' r hr i).1
    have hlin_r : HasDerivAt (fun u ↦ p t₀ i + (u - t₀) * v_i) v_i r := by
      simpa [one_mul] using (((hasDerivAt_id r).sub_const t₀).mul_const v_i).const_add (p t₀ i)
    dsimp only [g]
    exact (hp_r.sub hlin_r).hasDerivWithinAt.congr_deriv (sub_self v_i)
  have hnorm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv (C := 0)
    (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, show g t₀ = 0 by simp [g]] at hnorm
  simpa [g, sub_eq_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v_i] using hnorm

/-- Second time derivative of $\mathcal{U}(p(t))$ along a constant-mobility graph geodesic equals
$(\psi(t) K) \cdot (\mathrm{D}^2\mathcal{U}(p(t))\,(K \psi(t)))$. -/
theorem IsGraphGeodesicSol.hasDerivAt_second_along_const [DecidableEq V] {ω Θ₀ : Matrix V V ℝ}
    {gradU : (V → ℝ) → V → ℝ} {H : (V → ℝ) → Matrix V V ℝ} {p ψ : ℝ → V → ℝ}
    {s : Set ℝ} {t : ℝ} (hgeo : IsGraphGeodesicSol ω (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0) p ψ s)
    (hs : Convex ℝ s) (ht : t ∈ s) (hω : ω.IsSymm) (hΘ : Θ₀.IsSymm)
    (hd2 : HasDerivAt (fun τ ↦ (ψ t ᵥ* onsagerMatrix ω Θ₀) ⬝ᵥ gradU (p τ))
      ((ψ t ᵥ* onsagerMatrix ω Θ₀) ⬝ᵥ (H (p t) *ᵥ (ψ t ᵥ* onsagerMatrix ω Θ₀))) t) :
    HasDerivWithinAt (fun τ ↦ (ψ τ ᵥ* onsagerMatrix ω Θ₀) ⬝ᵥ gradU (p τ))
      ((ψ t ᵥ* onsagerMatrix ω Θ₀) ⬝ᵥ (H (p t) *ᵥ (onsagerMatrix ω Θ₀ *ᵥ ψ t))) s t := by
  have hvec : ψ t ᵥ* onsagerMatrix ω Θ₀ = onsagerMatrix ω Θ₀ *ᵥ ψ t := by
    rw [← Matrix.mulVec_transpose, (isSymm_onsagerMatrix hω hΘ).eq]
  rw [← hvec]
  exact hd2.hasDerivWithinAt.congr
    (fun τ hτ ↦ by rw [(hgeo.eq_affine_on_convex hs ht hτ).1]) rfl

/-- Equivalence between $\mathrm{D}^2\mathcal{U}(p) \ge \lambda K^\dagger$ on `simplexTangent V`,
$(\psi K) H (K \psi) \ge \lambda (\psi K \psi^\top)$ on $V \to \mathbb{R}$, and
$(K H K - \lambda K).\mathrm{PosSemidef}$. -/
theorem tangent_hessian_ge_iff_cotangent_and_posSemidef [DecidableEq V] {π : V → ℝ}
    {Q Θ H : Matrix V V ℝ} {lam : ℝ} (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) (hHsymm : H.IsSymm) :
    let K := onsagerMatrix (edgeWeight π Q) Θ
    ((∀ v ∈ simplexTangent V, lam * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤ v ⬝ᵥ (H *ᵥ v)) ↔
      ∀ ψ : V → ℝ, lam * (ψ ⬝ᵥ (K *ᵥ ψ)) ≤ (ψ ᵥ* K) ⬝ᵥ (H *ᵥ (K *ᵥ ψ))) ∧
    ((∀ ψ : V → ℝ, lam * (ψ ⬝ᵥ (K *ᵥ ψ)) ≤ (ψ ᵥ* K) ⬝ᵥ (H *ᵥ (K *ᵥ ψ))) ↔
      (K * H * K - lam • K).PosSemidef) := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKsymm : K.IsSymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hvec : ∀ u : V → ℝ, u ᵥ* K = K *ᵥ u := fun u ↦ by rw [← Matrix.mulVec_transpose, hKsymm.eq]
  constructor
  · refine ⟨fun htan ψ ↦ ?_, fun hcot v hv ↦ ?_⟩
    · have hv_mem : ψ ᵥ* K ∈ simplexTangent V := by
        rw [mem_simplexTangent_iff]; simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, onsagerMatrix_row_sum, mul_zero]
      have hbd := htan (ψ ᵥ* K) hv_mem
      rw [dotProduct_vecMul_onsagerMatrix_covariancePseudoInverse (fun i ↦ (hπ i).le)
        hIrr.isMarkovGenerator hRev hΘsymm (fun i j hij ↦ (hΘpos i j hij).le) ψ] at hbd
      rw [hvec ψ] at hbd ⊢; exact hbd
    · cases isEmpty_or_nonempty V with
      | inl _ => have hv0 : v = 0 := funext fun i ↦ isEmptyElim i; rw [hv0]; simp
      | inr _ =>
        set ψ := K.covariancePseudoInverse *ᵥ v
        have hKψ : K *ᵥ ψ = v := by
          dsimp only [ψ]
          rw [Matrix.mulVec_mulVec, onsagerMatrix_mul_covariancePseudoInverse hπ hIrr hRev hΘsymm
            hΘpos, ← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq, vecMul_tangentProjMatrix]
          exact tangentProj_eq_self_iff.mpr hv
        have hbd := hcot ψ
        rwa [show ψ ⬝ᵥ (K *ᵥ ψ) = v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v) by
          rw [hKψ, dotProduct_comm], hvec ψ, hKψ] at hbd
  · have hMsymm : (K * H * K - lam • K).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_smul, hKsymm.eq, hHsymm.eq, Matrix.mul_assoc]
    have hquad_eq : ∀ ψ : V → ℝ, ψ ⬝ᵥ ((K * H * K - lam • K) *ᵥ ψ) =
        (ψ ᵥ* K) ⬝ᵥ (H *ᵥ (K *ᵥ ψ)) - lam * (ψ ⬝ᵥ (K *ᵥ ψ)) := fun ψ ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      congr 1; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec ψ]
    refine ⟨fun hcot ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hMsymm) fun ψ ↦ ?_, fun hpsd ψ ↦ ?_⟩
    · simp only [star_trivial, hquad_eq ψ]; linarith [hcot ψ]
    · have hnn := hpsd.dotProduct_mulVec_nonneg ψ
      simp only [star_trivial, hquad_eq ψ] at hnn; linarith

private lemma second_deriv_lower_bound_taylor {g g' g'' : ℝ → ℝ} {c : ℝ}
    (hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ g'' t) :
    g 0 + g' 0 + c / 2 ≤ g 1 := by
  set φ' : ℝ → ℝ := fun t ↦ g' t - g' 0 - c * t
  set φ : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - (c / 2) * t ^ 2
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd_φ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (g'' t - c) t := fun t ht ↦
    ((hd2 t ht).sub_const (g' 0)).sub (by simpa using (hasDerivAt_id t).const_mul c)
  have hmono_φ' : MonotoneOn φ' (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hd_φ' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_φ' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hd_φ' t (interior_subset ht)).deriv]; linarith [hge t (interior_subset ht)]
  have hd_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hquad : HasDerivAt (fun τ : ℝ ↦ (c / 2) * τ ^ 2) (c * t) t := by
      have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
      exact (hpow.const_mul (c / 2)).congr_deriv (by ring)
    exact (((hd1 t ht).sub_const (g 0)).sub
      (by simpa using (hasDerivAt_id t).const_mul (g' 0))).sub hquad
  have hmono_φ : MonotoneOn φ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hd_φ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_φ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hts := interior_subset ht; rw [(hd_φ t hts).deriv]
        simpa [φ'] using hmono_φ' h0_mem hts hts.1
  have h01 := hmono_φ h0_mem h1_mem zero_le_one; simp only [φ] at h01; linarith

/-- Second-derivative Taylor sufficiency for `IsFlatGeodesicallyStronglyConvex` on
$S \cap \{p \mid \sum_i p_i = 1\}$ for any convex set $S \subseteq (V \to \mathbb{R})$. -/
theorem isFlatGeodesicallyStronglyConvex_of_hessian [DecidableEq V] {K : Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {H : (V → ℝ) → Matrix V V ℝ}
    {S : Set (V → ℝ)} {lam : ℝ} (hS : Convex ℝ S)
    (hd1 : ∀ q ∈ S, ∀ v ∈ simplexTangent V,
      HasDerivAt (fun τ : ℝ ↦ U (q + τ • v)) (v ⬝ᵥ gradU q) (0 : ℝ))
    (hd2 : ∀ q ∈ S, ∀ v ∈ simplexTangent V,
      HasDerivAt (fun τ : ℝ ↦ v ⬝ᵥ gradU (q + τ • v)) (v ⬝ᵥ (H q *ᵥ v)) (0 : ℝ))
    (hH_ge : ∀ q ∈ S ∩ {p | ∑ i, p i = 1}, ∀ v ∈ simplexTangent V,
      lam * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤ v ⬝ᵥ (H q *ᵥ v)) :
    IsFlatGeodesicallyStronglyConvex K U gradU (S ∩ {p | ∑ i, p i = 1}) lam := by
  rintro p ⟨hpS, hp1⟩ pHat ⟨hpHatS, hpHat1⟩
  set v := pHat - p
  have hp_sum : ∑ i, p i = 1 := hp1
  have hpHat_sum : ∑ i, pHat i = 1 := hpHat1
  have hv_tan : v ∈ simplexTangent V := by
    rw [mem_simplexTangent_iff]; simp [v, Finset.sum_sub_distrib, hpHat_sum, hp_sum]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • v ∈ S ∩ {q | ∑ i, q i = 1} := fun t ht ↦ by
    have hcomb : p + t • v = (1 - t) • p + t • pHat := by ext i; simp [v]; ring
    refine ⟨hcomb ▸ hS hpS hpHatS (by linarith [ht.2]) ht.1 (by ring), ?_⟩
    change ∑ i, (p i + t * v i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mem_simplexTangent_iff.mp hv_tan, hp1]; ring
  have hg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ U (p + τ • v)) (v ⬝ᵥ gradU (p + t • v)) t := fun t ht ↦ by
    have hcomp : HasDerivAt ((fun h ↦ U ((p + t • v) + h • v)) ∘ fun τ ↦ τ - t)
        (v ⬝ᵥ gradU (p + t • v) * 1) t :=
      HasDerivAt.comp t ((sub_self t).symm ▸ hd1 (p + t • v) (hseg t ht).1 v hv_tan)
        ((hasDerivAt_id t).sub_const t)
    refine (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Function.comp_apply]; congr 1; ext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  have hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ v ⬝ᵥ gradU (p + τ • v)) (v ⬝ᵥ (H (p + t • v) *ᵥ v)) t := fun t ht ↦ by
    have hcomp : HasDerivAt ((fun h ↦ v ⬝ᵥ gradU ((p + t • v) + h • v)) ∘ fun τ ↦ τ - t)
        (v ⬝ᵥ (H (p + t • v) *ᵥ v) * 1) t :=
      HasDerivAt.comp t ((sub_self t).symm ▸ hd2 (p + t • v) (hseg t ht).1 v hv_tan)
        ((hasDerivAt_id t).sub_const t)
    refine (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Function.comp_apply]; congr 2; ext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  have htaylor := second_deriv_lower_bound_taylor hg1 hg2
    (fun t ht ↦ hH_ge (p + t • v) (hseg t ht) v hv_tan)
  rw [show p + (0 : ℝ) • v = p by simp, show p + (1 : ℝ) • v = pHat by simp [v]] at htaylor
  linarith

/-- Exact second-order Hessian characterization of `IsFlatGeodesicallyStronglyConvex` on
$S \cap \{p \mid \sum_i p_i = 1\}$ for any open convex set $S \subseteq (V \to \mathbb{R})$. -/
theorem isFlatGeodesicallyStronglyConvex_inter_sum_eq_one_iff [DecidableEq V] {K : Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {H : (V → ℝ) → Matrix V V ℝ}
    {S : Set (V → ℝ)} {lam : ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hd1 : ∀ q ∈ S, ∀ v ∈ simplexTangent V,
      HasDerivAt (fun τ : ℝ ↦ U (q + τ • v)) (v ⬝ᵥ gradU q) (0 : ℝ))
    (hd2 : ∀ q ∈ S, ∀ v ∈ simplexTangent V,
      HasDerivAt (fun τ : ℝ ↦ v ⬝ᵥ gradU (q + τ • v)) (v ⬝ᵥ (H q *ᵥ v)) (0 : ℝ)) :
    IsFlatGeodesicallyStronglyConvex K U gradU (S ∩ {p | ∑ i, p i = 1}) lam ↔
      ∀ q ∈ S ∩ {p | ∑ i, p i = 1}, ∀ v ∈ simplexTangent V,
        lam * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤ v ⬝ᵥ (H q *ᵥ v) := by
  refine ⟨fun hconv q hq v hv ↦ ?_, isFlatGeodesicallyStronglyConvex_of_hessian hS_conv hd1 hd2⟩
  have hcont : Continuous (fun τ : ℝ ↦ q + τ • v) := by fun_prop
  have hnhds : ∀ᶠ τ : ℝ in nhds 0, q + τ • v ∈ S :=
    hcont.continuousAt.preimage_mem_nhds (hS_open.mem_nhds (by simpa using hq.1))
  have hev : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      lam * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤
        (v ⬝ᵥ gradU (q + τ • v) - v ⬝ᵥ gradU q) / τ := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with τ hτS hτpos
    have hτ_mem : q + τ • v ∈ S ∩ {p | ∑ i, p i = 1} := ⟨hτS, by
      change ∑ i, (q i + τ * v i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mem_simplexTangent_iff.mp hv, hq.2]; ring⟩
    have h1 := hconv q hq (q + τ • v) hτ_mem
    have h2 := hconv (q + τ • v) hτ_mem q hq
    rw [show (q + τ • v) - q = τ • v by ext i; simp, Matrix.mulVec_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
    rw [show q - (q + τ • v) = -(τ • v) by ext i; simp] at h2
    simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, neg_dotProduct, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at h2
    have hsum : τ * (lam * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) * τ) ≤
        τ * (v ⬝ᵥ gradU (q + τ • v) - v ⬝ᵥ gradU q) := by linarith
    exact (le_div_iff₀ hτpos).mpr ((mul_le_mul_iff_of_pos_left hτpos).mp hsum)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hd2 q hq.1 v hv).tendsto_slope_zero_right.congr fun τ ↦ by
      simp [zero_smul, add_zero, inv_mul_eq_div]) hev

end GraphGeodesicsAndHessianBridge

end Papers.arxiv_2505_12599
