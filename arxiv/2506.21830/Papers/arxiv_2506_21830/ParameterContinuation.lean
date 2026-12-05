module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830,
   https://arxiv.org/abs/2506.21830, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ComplexEuclideanDensity
public import PaperLib.AlgebraicGeometry.Variety.Constructible
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.AlgebraicGeometry.Variety.GenericSequence
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Parameter Continuation for Geometrically Isolated Polynomial Solutions

This file formalizes the complex parameter-continuation lemma (`\label{lem:isolated}` of
`main0303.tex`, citing Sommese--Wampler Theorem 7.1.1) and the real Zariski density remark
(`main0303.tex:544`, citing Dong 2020) for *Optimizing Mixed Quantum Channels via Projected
Gradient Dynamics* (`arXiv:2506.21830`).

## Main declarations

* `Papers.arxiv_2506_21830.regularSolSet` and `Papers.arxiv_2506_21830.regularSolCount`:
  the set and count `𝒩(q)` of nonsingular isolated solutions `z ∈ ℂ^n` of a square polynomial
  system `P(z; q) = 0` with `det (∂P/∂z)(z; q) ≠ 0`.
* `Papers.arxiv_2506_21830.finite_regularSolSet`: `regularSolSet P q` is finite for every
  parameter `q ∈ ℂ^m` (via Noetherian irreducible decomposition, inverse function theorem
  isolation, and Mumford's Euclidean density theorem).
* `Papers.arxiv_2506_21830.isOpen_affineZariski_regularSolCount_ge`: for every `k : ℕ`,
  `{q : Fin m → ℂ | k ≤ regularSolCount P q}` is Zariski-open (Euclidean-open by the implicit
  function theorem on product domains, and Zariski-constructible by Chevalley's theorem).
* `Papers.arxiv_2506_21830.parameterContinuation_isolated`: repaired Sommese--Wampler
  parameter continuation lemma establishing the generic finite root count `N`, the nonempty
  Zariski-open (hence Zariski-dense and Euclidean-dense) generic locus `U`, the global bound
  `regularSolCount P q ≤ N`, and the Zariski-closed exceptional locus `Uᶜ` of Krull dimension
  at most `m - 1` when `1 ≤ m`.
* `Papers.arxiv_2506_21830.exists_counterexample_literal_lem_isolated_dim`: disproof of the
  literal dimension bound `n - 1` printed at `main0303.tex:539` (`n = 1, m = 2`,
  `P(z; q₀, q₁) = q₀ * z - 1`).
* `Papers.arxiv_2506_21830.dense_affineZariski_real_in_complex`,
  `Papers.arxiv_2506_21830.exists_real_open_dense_generic_regularSolCount`, and
  `Papers.arxiv_2506_21830.exists_nonconstant_real_solCount`: Zariski density of `ℝ^m` in
  `ℂ^m`, open-dense generic complex-count locus in `ℝ^m`, and a concrete witness (`z^2 - q`)
  showing the real regular root count need not be constant on generic real parameters.

## Source correspondence

* `\label{lem:isolated}` (`main0303.tex:528-542`): `regularSolSet`, `regularSolCount`,
  `finite_regularSolSet`, `isOpen_affineZariski_regularSolCount_ge`,
  `parameterContinuation_isolated`, `exists_counterexample_literal_lem_isolated_dim`.
* Real Zariski density remark (`main0303.tex:544`): `zariskiClosure_real_in_complex`,
  `dense_affineZariski_real_in_complex`, `exists_real_open_dense_generic_regularSolCount`,
  `exists_nonconstant_real_solCount`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open AlgebraicGeometry Filter Set TopologicalSpace Topology

/-! ### Regular solutions and their Jacobian -/

section RegularSolutions

/-- The set of nonsingular solutions `z ∈ ℂ^n` of a parameterized square polynomial system
`P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ` at parameter `q ∈ ℂ^m`: those `z` with
`P_i(z; q) = 0` for all `i` and nonvanishing `n × n` Jacobian determinant
`det (∂P/∂z)(z; q) ≠ 0`. -/
def regularSolSet {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) :
    Set (Fin n → ℂ) :=
  {z : Fin n → ℂ |
    (∀ i : Fin n, MvPolynomial.eval (Sum.elim z q) (P i) = 0) ∧
    (Matrix.of fun i j : Fin n ↦
      MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det ≠ 0}

/-- Definitional characterization of `regularSolSet`. -/
theorem regularSolSet_def {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) :
    regularSolSet P q = {z : Fin n → ℂ |
      (∀ i : Fin n, MvPolynomial.eval (Sum.elim z q) (P i) = 0) ∧
      (Matrix.of fun i j : Fin n ↦
        MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det ≠ 0} := by
  rfl

/-- Membership characterization for `regularSolSet`. -/
@[simp]
theorem mem_regularSolSet_iff {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) (z : Fin n → ℂ) :
    z ∈ regularSolSet P q ↔
      (∀ i : Fin n, MvPolynomial.eval (Sum.elim z q) (P i) = 0) ∧
      (Matrix.of fun i j : Fin n ↦
        MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det ≠ 0 := by
  exact Iff.rfl

/-- The number `𝒩(q)` of regular solutions of `P(·; q) = 0` in `ℂ^n`. -/
def regularSolCount {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) : ℕ :=
  (regularSolSet P q).ncard

/-- Definitional formula for `regularSolCount`. -/
theorem regularSolCount_def {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) :
    regularSolCount P q = (regularSolSet P q).ncard := by
  rfl

end RegularSolutions

/-! ### Complex Fréchet differentiability of polynomial evaluations -/

section CalculusHelpers

private def evalFDeriv {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    (σ → ℂ) →L[ℂ] ℂ :=
  ∑ k : σ, MvPolynomial.eval x (MvPolynomial.pderiv k p) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) k

private lemma hasStrictFDerivAt_mvPolynomial_eval {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    HasStrictFDerivAt (fun y : σ → ℂ ↦ MvPolynomial.eval y p) (evalFDeriv p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : (fun y : σ → ℂ ↦ MvPolynomial.eval y (MvPolynomial.C a)) = fun _ ↦ a :=
      funext fun y ↦ MvPolynomial.eval_C a
    have hdf : evalFDeriv (MvPolynomial.C a) x = 0 := by
      simp [evalFDeriv]
    rw [hfun, hdf]
    exact hasStrictFDerivAt_const a x
  | add p₁ p₂ hp₁ hp₂ =>
    have hfun : (fun y : σ → ℂ ↦ MvPolynomial.eval y (p₁ + p₂)) =
        (fun y ↦ MvPolynomial.eval y p₁) + (fun y ↦ MvPolynomial.eval y p₂) :=
      funext fun y ↦ map_add (MvPolynomial.eval y) p₁ p₂
    have hdf : evalFDeriv (p₁ + p₂) x = evalFDeriv p₁ x + evalFDeriv p₂ x := by
      simp only [evalFDeriv, map_add, add_smul, Finset.sum_add_distrib]
    rw [hfun, hdf]
    exact hp₁.add hp₂
  | mul_X p k hp =>
    have hfun : (fun y : σ → ℂ ↦ MvPolynomial.eval y (p * MvPolynomial.X k)) =
        (fun y ↦ MvPolynomial.eval y p) * (fun y ↦ y k) :=
      funext fun y ↦ by rw [Pi.mul_apply, map_mul, MvPolynomial.eval_X]
    have hXk : HasStrictFDerivAt (fun y : σ → ℂ ↦ y k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) k) x :=
      hasStrictFDerivAt_apply k x
    have hdf : MvPolynomial.eval x p •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) k +
        x k • evalFDeriv p x = evalFDeriv (p * MvPolynomial.X k) x := by
      ext v
      simp only [evalFDeriv, MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X,
        add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.sum_add_distrib, add_mul]
      have hterm : (∑ j : σ, MvPolynomial.eval x p *
            MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X k)) * v j) =
          MvPolynomial.eval x p * v k := by
        refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun hk ↦ ?_)).trans ?_
        · rw [MvPolynomial.pderiv_X_of_ne hj.symm, map_zero, mul_zero, zero_mul]
        · exact absurd (Finset.mem_univ k) hk
        · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
      have hmul : (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) * x k * v j) =
          x k * ∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hterm, hmul]
      simp [Finset.mul_sum]
      ring
    rw [hfun, ← hdf]
    exact hp.mul hXk

private def sumElimCLM (n m : ℕ) : (Fin m → ℂ) × (Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin m → ℂ) :=
  ContinuousLinearMap.pi fun s ↦ match s with
    | Sum.inl j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _)
    | Sum.inr l => (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ _ _)

@[simp]
private lemma sumElimCLM_apply (n m : ℕ) (q : Fin m → ℂ) (z : Fin n → ℂ) :
    sumElimCLM n m (q, z) = Sum.elim z q := by
  ext s
  cases s with
  | inl j => simp [sumElimCLM]
  | inr l => simp [sumElimCLM]

private def prodPolyMap {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (u : (Fin m → ℂ) × (Fin n → ℂ)) : Fin n → ℂ :=
  fun i ↦ MvPolynomial.eval (Sum.elim u.2 u.1) (P i)

private def prodPolyFDeriv {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (u : (Fin m → ℂ) × (Fin n → ℂ)) : (Fin m → ℂ) × (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    (evalFDeriv (P i) (Sum.elim u.2 u.1)).comp (sumElimCLM n m)

private lemma hasStrictFDerivAt_prodPolyMap {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (u : (Fin m → ℂ) × (Fin n → ℂ)) :
    HasStrictFDerivAt (prodPolyMap P) (prodPolyFDeriv P u) u := by
  rw [prodPolyFDeriv, hasStrictFDerivAt_pi]
  intro i
  have hcomp : (fun v : (Fin m → ℂ) × (Fin n → ℂ) ↦ prodPolyMap P v i) =
      (fun y : Fin n ⊕ Fin m → ℂ ↦ MvPolynomial.eval y (P i)) ∘ sumElimCLM n m := by
    ext v
    simp only [prodPolyMap, Function.comp_apply]
    rw [← sumElimCLM_apply n m v.1 v.2, Prod.mk.eta]
  rw [hcomp]
  have hev := hasStrictFDerivAt_mvPolynomial_eval (P i) (sumElimCLM n m u)
  have hc := hev.comp u (sumElimCLM n m).hasStrictFDerivAt
  rwa [sumElimCLM_apply] at hc

private lemma prodPolyFDeriv_comp_inr {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) (z : Fin n → ℂ) :
    (prodPolyFDeriv P (q, z)).comp (ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin n → ℂ)) =
      LinearMap.toContinuousLinearMap
        (Matrix.toLin' (Matrix.of fun i j : Fin n ↦
          MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (P i)))) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, prodPolyFDeriv,
    ContinuousLinearMap.pi_apply, sumElimCLM_apply, evalFDeriv, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  rw [Fintype.sum_sum_type]
  have hright : (∑ l : Fin m,
      MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inr l) (P i)) *
        Sum.elim v (0 : Fin m → ℂ) (Sum.inr l)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma isInvertible_toContinuousLinearMap_toLin' {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℂ) (hdet : J.det ≠ 0) :
    (LinearMap.toContinuousLinearMap (Matrix.toLin' J)).IsInvertible := by
  let T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap (Matrix.toLin' J)
  have hTdet : T.det ≠ 0 := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
      ← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']
    exact hdet
  exact ⟨T.toContinuousLinearEquivOfDetNeZero hTdet,
    T.coe_toContinuousLinearEquivOfDetNeZero hTdet⟩

private lemma isInvertible_prodPolyFDeriv_inr {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {q : Fin m → ℂ} {z : Fin n → ℂ}
    (hdet : (Matrix.of fun i j : Fin n ↦
      MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det ≠ 0) :
    ((prodPolyFDeriv P (q, z)).comp
      (ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin n → ℂ))).IsInvertible := by
  rw [prodPolyFDeriv_comp_inr]
  exact isInvertible_toContinuousLinearMap_toLin' _ hdet

private lemma hasStrictFDerivAt_eval_slice {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) (z₀ : Fin n → ℂ) :
    HasStrictFDerivAt (fun z : Fin n → ℂ ↦ fun i : Fin n ↦ MvPolynomial.eval (Sum.elim z q) (P i))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (Matrix.of fun i j : Fin n ↦
          MvPolynomial.eval (Sum.elim z₀ q) (MvPolynomial.pderiv (Sum.inl j) (P i))))) z₀ := by
  have hfun : (fun z : Fin n → ℂ ↦ fun i : Fin n ↦ MvPolynomial.eval (Sum.elim z q) (P i)) =
      (prodPolyMap P) ∘ (fun z ↦ (q, z)) := by
    ext z i
    simp [prodPolyMap]
  have hlin : HasStrictFDerivAt (fun z : Fin n → ℂ ↦ (q, z))
      (ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin n → ℂ)) z₀ :=
    (hasStrictFDerivAt_const q z₀).prodMk (hasStrictFDerivAt_id z₀)
  rw [hfun, ← prodPolyFDeriv_comp_inr]
  exact (hasStrictFDerivAt_prodPolyMap P (q, z₀)).comp z₀ hlin

private lemma continuous_mvPolynomial_eval_euc {σ : Type*} (p : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℂ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p₁ p₂ hp₁ hp₂ =>
    have h : (fun x : σ → ℂ ↦ MvPolynomial.eval x (p₁ + p₂)) =
        fun x ↦ MvPolynomial.eval x p₁ + MvPolynomial.eval x p₂ :=
      funext fun x ↦ map_add (MvPolynomial.eval x) p₁ p₂
    rw [h]
    exact hp₁.add hp₂
  | mul_X p₁ i hp₁ =>
    have h : (fun x : σ → ℂ ↦ MvPolynomial.eval x (p₁ * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p₁ * x i :=
      funext fun x ↦ by rw [map_mul, MvPolynomial.eval_X]
    rw [h]
    exact hp₁.mul (continuous_apply i)

private lemma tendsto_matrix_det_of_entries {X : Type*} {n : ℕ}
    {a : Filter X} {M : X → Fin n → Fin n → ℂ} {M₀ : Fin n → Fin n → ℂ}
    (hM : ∀ i j, Tendsto (fun x ↦ M x i j) a (𝓝 (M₀ i j))) :
    Tendsto (fun x ↦ (Matrix.of (M x)).det) a (𝓝 (Matrix.of M₀).det) := by
  have hcont : Continuous (fun A : Fin n → Fin n → ℂ ↦ (Matrix.of A).det) :=
    Continuous.matrix_det
      (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))
  exact (hcont.tendsto M₀).comp (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 (hM i))

end CalculusHelpers

/-! ### Step A: Finiteness of regular solutions for every parameter -/

section Finiteness

private lemma local_inj_of_hasStrictFDerivAt_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → E} {f' : E →L[ℂ] E} {z₀ : E}
    (hf : HasStrictFDerivAt f f' z₀) (hinv : f'.IsInvertible) :
    ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧ ∀ z ∈ U, f z = f z₀ → z = z₀ := by
  obtain ⟨e, rfl⟩ := hinv
  obtain ⟨U, hU_sub, hU_open, hz₀U⟩ := eventually_nhds_iff.1 hf.eventually_left_inverse
  refine ⟨U, hU_open, hz₀U, fun z hzU hfz ↦ ?_⟩
  have hinv_z : hf.localInverse f e z₀ (f z) = z := hU_sub z hzU
  rw [hfz, hf.localInverse_apply_image] at hinv_z
  exact hinv_z.symm

private lemma exists_nhds_eq_singleton_regularSol {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {q : Fin m → ℂ} {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ regularSolSet P q) :
    ∃ U : Set (Fin n → ℂ), IsOpen U ∧ z₀ ∈ U ∧
      ∀ z ∈ U, (∀ i : Fin n, MvPolynomial.eval (Sum.elim z q) (P i) = 0) → z = z₀ := by
  obtain ⟨U, hU_open, hz₀U, hU_inj⟩ := local_inj_of_hasStrictFDerivAt_isInvertible
    (hasStrictFDerivAt_eval_slice P q z₀)
    (isInvertible_toContinuousLinearMap_toLin' _ hz₀.2)
  exact ⟨U, hU_open, hz₀U, fun z hzU hz_zero ↦
    hU_inj z hzU (funext fun i ↦ (hz_zero i).trans (hz₀.1 i).symm)⟩

private lemma isClosed_affineZariski_zeroSet_slice {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) :
    @IsClosed (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n))
      {z : Fin n → ℂ | ∀ i : Fin n, MvPolynomial.eval (Sum.elim z q) (P i) = 0} := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  let Pq : Fin n → MvPolynomial (Fin n) ℂ := fun i ↦
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (q j))) (P i)
  have hEq : {z : Fin n → ℂ | ∀ i : Fin n, MvPolynomial.eval (Sum.elim z q) (P i) = 0} =
      MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range Pq)) := by
    ext z
    rw [MvPolynomial.zeroLocus_span]
    simp only [Set.mem_ofPred_eq]
    have hPq_eval (i : Fin n) :
        MvPolynomial.aeval z (Pq i) = MvPolynomial.eval (Sum.elim z q) (P i) := by
      change MvPolynomial.aeval z
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun j ↦ MvPolynomial.C (q j)) (P i)) = _
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      have hsub : (fun x : Fin n ⊕ Fin m ↦
          MvPolynomial.aeval z
            (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (q j)) x)) = Sum.elim z q := by
        ext x
        cases x <;> simp
      rw [hsub, MvPolynomial.aeval_eq_eval]
    constructor
    · intro hz p hp
      obtain ⟨i, rfl⟩ := hp
      rw [hPq_eval i]
      exact hz i
    · intro hz i
      have hmem := hz (Pq i) ⟨i, rfl⟩
      rwa [hPq_eval i] at hmem
  rw [hEq]
  exact isClosed_affineZariski_zeroLocus _

/-- For every parameter `q ∈ ℂ^m`, the set `regularSolSet P q` of nonsingular solutions of
`P(·; q) = 0` is finite. -/
theorem finite_regularSolSet {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) : (regularSolSet P q).Finite := by
  let Z : Set (Fin n → ℂ) :=
    {z : Fin n → ℂ | ∀ i : Fin n, MvPolynomial.eval (Sum.elim z q) (P i) = 0}
  have hZc : @IsClosed (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) Z :=
    isClosed_affineZariski_zeroSet_slice P q
  obtain ⟨S, hSfin, hSclosed, hSirr, hZ_eq⟩ :=
    @NoetherianSpace.exists_finite_set_isClosed_irreducible (Fin n → ℂ)
      (affineZariskiTopology ℂ (Fin n)) instNoetherianSpaceAffineZariski Z hZc
  have hsingleton_mem : ∀ z₀ ∈ regularSolSet P q, ({z₀} : Set (Fin n → ℂ)) ∈ S := by
    intro z₀ hz₀
    have hz₀Z : z₀ ∈ Z := hz₀.1
    rw [hZ_eq, Set.mem_sUnion] at hz₀Z
    obtain ⟨V, hVS, hz₀V⟩ := hz₀Z
    have hV_sub_Z : V ⊆ Z := by
      rw [hZ_eq]
      exact Set.subset_sUnion_of_mem hVS
    have hV_eq : V = {z₀} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hz₀V, fun z₁ hz₁V ↦ ?_⟩
      by_contra hne
      have hUo : @IsOpen (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) ({z₀}ᶜ) :=
        (@t1Space_affineZariski ℂ (Fin n) _).t1 z₀ |>.isOpen_compl
      have hcl : V ⊆ closure (V ∩ {z₀}ᶜ) :=
        subset_closure_inter_of_isIrreducible_affineZariski
          (hSclosed V hVS) (hSirr V hVS) hUo ⟨z₁, hz₁V, hne⟩
      obtain ⟨U, hUopen, hz₀U, hUiso⟩ := exists_nhds_eq_singleton_regularSol P hz₀
      obtain ⟨w, hwU, hwV, hwne⟩ := mem_closure_iff.1 (hcl hz₀V) U hUopen hz₀U
      exact hwne (hUiso w hwU (hV_sub_Z hwV))
    rwa [← hV_eq]
  have hpre : regularSolSet P q ⊆ Set.singleton ⁻¹' S := fun z hz ↦ hsingleton_mem z hz
  exact (hSfin.preimage Set.singleton_injective.injOn).subset hpre

end Finiteness

/-! ### Step B: Zariski openness of `{q | k ≤ regularSolCount P q}` -/

section LowerSemicontinuity

private lemma exists_inj_vec_of_le_ncard {α : Type*} {s : Set α} (hs : s.Finite) {k : ℕ}
    (hk : k ≤ s.ncard) :
    ∃ z : Fin k → α, (∀ ℓ : Fin k, z ℓ ∈ s) ∧ Function.Injective z := by
  rw [Set.ncard_eq_toFinset_card _ hs] at hk
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hk
  have hcard : Fintype.card t = k := by simp [ht_card]
  let e : Fin k ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun ℓ ↦ (e ℓ : α), fun ℓ ↦ ?_, Subtype.val_injective.comp e.injective⟩
  exact hs.mem_toFinset.1 (ht_sub (e ℓ).2)

private lemma implicit_branch_of_hasStrictFDerivAt
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E₁ × E₂ → F} {f' : E₁ × E₂ →L[ℂ] F} {q₀ : E₁} {z₀ : E₂}
    (df : HasStrictFDerivAt f f' (q₀, z₀))
    (inv : (f'.comp (ContinuousLinearMap.inr ℂ E₁ E₂)).IsInvertible) :
    ∃ ψ : E₁ → E₂, Tendsto ψ (𝓝 q₀) (𝓝 z₀) ∧ ∀ᶠ q in 𝓝 q₀, f (q, ψ q) = f (q₀, z₀) :=
  ⟨df.implicitFunctionOfProdDomain inv,
    df.tendsto_implicitFunctionOfProdDomain inv,
    df.eventually_apply_implicitFunctionOfProdDomain inv⟩

private lemma regularJacobianDet_tendsto {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {q₀ : Fin m → ℂ} {z₀ : Fin n → ℂ}
    {ψ : (Fin m → ℂ) → (Fin n → ℂ)} (htend : Tendsto ψ (𝓝 q₀) (𝓝 z₀)) :
    Tendsto (fun q : Fin m → ℂ ↦ (Matrix.of fun i j : Fin n ↦
      MvPolynomial.eval (Sum.elim (ψ q) q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det)
      (𝓝 q₀)
      (𝓝 (Matrix.of fun i j : Fin n ↦
        MvPolynomial.eval (Sum.elim z₀ q₀) (MvPolynomial.pderiv (Sum.inl j) (P i))).det) := by
  refine tendsto_matrix_det_of_entries fun i j ↦ ?_
  have harg : Tendsto (fun q : Fin m → ℂ ↦ Sum.elim (ψ q) q) (𝓝 q₀) (𝓝 (Sum.elim z₀ q₀)) := by
    rw [tendsto_pi_nhds]
    intro s
    cases s with
    | inl r => exact tendsto_pi_nhds.1 htend r
    | inr l => exact tendsto_pi_nhds.1 tendsto_id l
  exact ((continuous_mvPolynomial_eval_euc _).tendsto (Sum.elim z₀ q₀)).comp harg

private lemma exists_implicit_branch {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {q₀ : Fin m → ℂ} {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ regularSolSet P q₀) :
    ∃ ψ : (Fin m → ℂ) → (Fin n → ℂ),
      Tendsto ψ (𝓝 q₀) (𝓝 z₀) ∧
      (∀ᶠ q in 𝓝 q₀, ∀ i : Fin n, MvPolynomial.eval (Sum.elim (ψ q) q) (P i) = 0) ∧
      (∀ᶠ q in 𝓝 q₀, (Matrix.of fun i j : Fin n ↦
        MvPolynomial.eval (Sum.elim (ψ q) q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det ≠ 0) := by
  obtain ⟨ψ, htend, hev⟩ := implicit_branch_of_hasStrictFDerivAt
    (hasStrictFDerivAt_prodPolyMap P (q₀, z₀))
    (isInvertible_prodPolyFDeriv_inr P hz₀.2)
  have hroot : ∀ᶠ q in 𝓝 q₀, ∀ i : Fin n, MvPolynomial.eval (Sum.elim (ψ q) q) (P i) = 0 := by
    filter_upwards [hev] with q hq i
    have h0 : prodPolyMap P (q₀, z₀) i = 0 := hz₀.1 i
    exact (congrFun hq i).trans h0
  have hdet_ev : ∀ᶠ q in 𝓝 q₀, (Matrix.of fun i j : Fin n ↦
      MvPolynomial.eval (Sum.elim (ψ q) q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det ≠ 0 :=
    (regularJacobianDet_tendsto P htend).eventually_ne hz₀.2
  exact ⟨ψ, htend, hroot, hdet_ev⟩

private lemma isOpen_euclidean_regularSolCount_ge {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (k : ℕ) :
    IsOpen {q : Fin m → ℂ | k ≤ regularSolCount P q} := by
  rw [isOpen_iff_mem_nhds]
  intro q₀ hq₀
  obtain ⟨z₀, hz₀_mem, hz₀_inj⟩ :=
    exists_inj_vec_of_le_ncard (finite_regularSolSet P q₀) hq₀
  choose ψ hψ_tend hψ_root hψ_det using fun ℓ : Fin k ↦ exists_implicit_branch P (hz₀_mem ℓ)
  have hpair_sep : ∀ ℓ₁ ℓ₂ : Fin k, ℓ₁ ≠ ℓ₂ → ∀ᶠ q in 𝓝 q₀, ψ ℓ₁ q ≠ ψ ℓ₂ q := by
    intro ℓ₁ ℓ₂ hne
    obtain ⟨U₁, U₂, hU₁, hU₂, hz₁U₁, hz₂U₂, hdisj⟩ :=
      t2_separation (hz₀_inj.ne hne)
    filter_upwards [(hψ_tend ℓ₁) (hU₁.mem_nhds hz₁U₁),
      (hψ_tend ℓ₂) (hU₂.mem_nhds hz₂U₂)] with q hq₁ hq₂ heq
    exact Set.disjoint_left.1 hdisj hq₁ (heq ▸ hq₂)
  have hall_mem : ∀ᶠ q in 𝓝 q₀, ∀ ℓ : Fin k, ψ ℓ q ∈ regularSolSet P q := by
    rw [eventually_all]
    intro ℓ
    filter_upwards [hψ_root ℓ, hψ_det ℓ] with q h1 h2
    exact ⟨h1, h2⟩
  have hall_inj : ∀ᶠ q in 𝓝 q₀, Function.Injective (fun ℓ : Fin k ↦ ψ ℓ q) := by
    have haux : ∀ᶠ q in 𝓝 q₀, ∀ p : Fin k × Fin k, p.1 ≠ p.2 → ψ p.1 q ≠ ψ p.2 q := by
      rw [eventually_all]
      rintro ⟨ℓ₁, ℓ₂⟩
      by_cases hne : ℓ₁ = ℓ₂
      · exact Eventually.of_forall fun _ h ↦ (h hne).elim
      · exact (hpair_sep ℓ₁ ℓ₂ hne).mono fun q hq _ ↦ hq
    filter_upwards [haux] with q hq ℓ₁ ℓ₂ heq
    by_contra hne
    exact hq (ℓ₁, ℓ₂) hne heq
  filter_upwards [hall_mem, hall_inj] with q hmem hinj
  rw [regularSolCount_def]
  have hle := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := regularSolSet P q)
    (fun ℓ ↦ ψ ℓ q) (fun ℓ _ ↦ hmem ℓ) (fun ℓ₁ _ ↦ fun ℓ₂ _ heq ↦ hinj heq)
    (finite_regularSolSet P q)
  simpa using hle

private lemma isConstructible_affineZariski_regularSolCount_ge {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (k : ℕ) :
    @Topology.IsConstructible (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m))
      {q : Fin m → ℂ | k ≤ regularSolCount P q} := by
  let σ := (Fin k × Fin n) ⊕ Fin m
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  let sliceMap (ℓ : Fin k) : (Fin n ⊕ Fin m) → σ
    | Sum.inl r => Sum.inl (ℓ, r)
    | Sum.inr s => Sum.inr s
  let zOf (x : σ → ℂ) (ℓ : Fin k) (r : Fin n) : ℂ := x (Sum.inl (ℓ, r))
  let qOf (x : σ → ℂ) (s : Fin m) : ℂ := x (Sum.inr s)
  have hslice_eval (ℓ : Fin k) (x : σ → ℂ) (p : MvPolynomial (Fin n ⊕ Fin m) ℂ) :
      MvPolynomial.eval x (MvPolynomial.rename (sliceMap ℓ) p) =
        MvPolynomial.eval (Sum.elim (zOf x ℓ) (qOf x)) p := by
    have harg : x ∘ sliceMap ℓ = Sum.elim (zOf x ℓ) (qOf x) := funext fun s ↦ by
      cases s <;> rfl
    rw [MvPolynomial.eval_rename, harg]
  let Zroots : Set (σ → ℂ) :=
    ⋂ p : Fin k × Fin n, {x : σ → ℂ |
      MvPolynomial.eval x (MvPolynomial.rename (sliceMap p.1) (P p.2)) = 0}
  have hZroots_closed : IsClosed Zroots := by
    refine isClosed_iInter fun p ↦ ?_
    have hEq : {x : σ → ℂ | MvPolynomial.eval x (MvPolynomial.rename (sliceMap p.1) (P p.2)) = 0} =
        MvPolynomial.zeroLocus ℂ
          (Ideal.span {MvPolynomial.rename (sliceMap p.1) (P p.2)}) := by
      ext x
      simp [MvPolynomial.zeroLocus_span]
    rw [hEq]
    exact isClosed_affineZariski_zeroLocus _
  let detPoly (ℓ : Fin k) : MvPolynomial σ ℂ :=
    (Matrix.of fun i j : Fin n ↦
      MvPolynomial.rename (sliceMap ℓ) (MvPolynomial.pderiv (Sum.inl j) (P i))).det
  have hdetPoly_eval (ℓ : Fin k) (x : σ → ℂ) :
      MvPolynomial.aeval x (detPoly ℓ) =
        (Matrix.of fun i j : Fin n ↦
          MvPolynomial.eval (Sum.elim (zOf x ℓ) (qOf x))
            (MvPolynomial.pderiv (Sum.inl j) (P i))).det := by
    dsimp only [detPoly]
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      MvPolynomial.aeval_eq_eval]
    exact hslice_eval ℓ x _
  let Odet : Set (σ → ℂ) := ⋂ ℓ : Fin k, {x : σ → ℂ | MvPolynomial.aeval x (detPoly ℓ) ≠ 0}
  have hOdet_open : IsOpen Odet :=
    isOpen_iInter_of_finite fun ℓ ↦ isOpen_affineZariski_basicOpen (detPoly ℓ)
  let Oneq : Set (σ → ℂ) := ⋂ p : {p : Fin k × Fin k // p.1 ≠ p.2}, ⋃ r : Fin n,
    {x : σ → ℂ | MvPolynomial.aeval x
      (MvPolynomial.X (R := ℂ) (Sum.inl (p.1.1, r)) -
        MvPolynomial.X (R := ℂ) (Sum.inl (p.1.2, r))) ≠ 0}
  have hOneq_open : IsOpen Oneq :=
    isOpen_iInter_of_finite fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_affineZariski_basicOpen _
  let W : Set (σ → ℂ) := Zroots ∩ (Odet ∩ Oneq)
  have hW_cons : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) W :=
    (isConstructible_affineZariski_of_isClosed hZroots_closed).inter
      (isConstructible_affineZariski_of_isOpen (hOdet_open.inter hOneq_open))
  have himg_eq : (fun x : σ → ℂ ↦ x ∘ Sum.inr) '' W =
      {q : Fin m → ℂ | k ≤ regularSolCount P q} := by
    ext q
    constructor
    · rintro ⟨x, ⟨hxZ, hxdet, hxneq⟩, rfl⟩
      have hmem : ∀ ℓ : Fin k, zOf x ℓ ∈ regularSolSet P (x ∘ Sum.inr) := by
        intro ℓ
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hx0 := Set.mem_iInter.1 hxZ (ℓ, i)
          rw [Set.mem_ofPred_eq] at hx0
          rwa [hslice_eval ℓ x (P i)] at hx0
        · have hxd := Set.mem_iInter.1 hxdet ℓ
          rw [Set.mem_ofPred_eq] at hxd
          rwa [hdetPoly_eval ℓ x] at hxd
      have hinj : Function.Injective (zOf x) := by
        intro ℓ₁ ℓ₂ heq
        by_contra hne
        obtain ⟨r, hr⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hxneq ⟨(ℓ₁, ℓ₂), hne⟩)
        rw [Set.mem_ofPred_eq] at hr
        apply hr
        simp only [map_sub, MvPolynomial.aeval_X]
        exact sub_eq_zero.2 (congrFun heq r)
      change k ≤ regularSolCount P (x ∘ Sum.inr)
      rw [regularSolCount_def]
      have hle := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := regularSolSet P (x ∘ Sum.inr))
        (zOf x) (fun ℓ _ ↦ hmem ℓ) (fun ℓ₁ _ ↦ fun ℓ₂ _ heq ↦ hinj heq)
        (finite_regularSolSet P (x ∘ Sum.inr))
      simpa using hle
    · intro hq
      obtain ⟨z, hz_mem, hz_inj⟩ := exists_inj_vec_of_le_ncard (finite_regularSolSet P q) hq
      let x : σ → ℂ := Sum.elim (fun p : Fin k × Fin n ↦ z p.1 p.2) q
      refine ⟨x, ⟨?_, ?_, ?_⟩, rfl⟩
      · refine Set.mem_iInter.2 fun ⟨ℓ, i⟩ ↦ ?_
        rw [Set.mem_ofPred_eq, hslice_eval]
        exact (hz_mem ℓ).1 i
      · refine Set.mem_iInter.2 fun ℓ ↦ ?_
        rw [Set.mem_ofPred_eq, hdetPoly_eval]
        exact (hz_mem ℓ).2
      · refine Set.mem_iInter.2 fun ⟨⟨ℓ₁, ℓ₂⟩, hne⟩ ↦ ?_
        obtain ⟨r, hr⟩ := Function.ne_iff.1 (hz_inj.ne hne)
        refine Set.mem_iUnion.2 ⟨r, ?_⟩
        simp only [Set.mem_ofPred_eq, map_sub, MvPolynomial.aeval_X, ne_eq, sub_eq_zero]
        exact hr
  rw [← himg_eq]
  exact isConstructible_affineZariski_image_precomp (Sum.inr : Fin m → σ) hW_cons

/-- For every `k : ℕ`, the set `{q : Fin m → ℂ | k ≤ regularSolCount P q}` is Zariski-open in
`Fin m → ℂ`. -/
theorem isOpen_affineZariski_regularSolCount_ge {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (k : ℕ) :
    @IsOpen (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m))
      {q : Fin m → ℂ | k ≤ regularSolCount P q} :=
  isOpen_affineZariski_of_isConstructible_of_isOpen_complex
    (isConstructible_affineZariski_regularSolCount_ge P k)
    (isOpen_euclidean_regularSolCount_ge P k)

end LowerSemicontinuity

/-! ### Step C: Repaired Sommese--Wampler parameter continuation lemma -/

section ParameterContinuation

private lemma withBot_lt_natCast_le_sub_one {x : WithBot ℕ∞} {m : ℕ} (hm : 1 ≤ m)
    (hlt : x < (m : WithBot ℕ∞)) : x ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  cases x with
  | bot => exact bot_le
  | coe a =>
    cases a with
    | top => simp at hlt
    | coe k =>
      have hk : k < m := by exact_mod_cast hlt
      rw [← WithBot.coe_natCast]
      exact WithBot.coe_le_coe.2 (Nat.cast_le.2 (by omega))

/-- **Sommese--Wampler Parameter Continuation Lemma (repaired `\label{lem:isolated}`)**:
for any parameterized square polynomial system `P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ`,
there exist a generic count `N : ℕ` and a nonempty Zariski-open (hence Zariski-dense and
Euclidean-dense) set `U ⊆ Fin m → ℂ` such that:
1. `regularSolCount P q = N` for all `q ∈ U`;
2. `regularSolCount P q ≤ N` for all `q : Fin m → ℂ`;
3. `Uᶜ = {q | regularSolCount P q < N}` is an affine algebraic set `MvPolynomial.zeroLocus ℂ I`
   of topological Krull dimension strictly less than `m`, hence at most `m - 1` when `1 ≤ m`. -/
theorem parameterContinuation_isolated {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) :
    ∃ N : ℕ, ∃ U : Set (Fin m → ℂ),
      U.Nonempty ∧
      @IsOpen (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) U ∧
      @Dense (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) U ∧
      Dense U ∧
      (∀ q ∈ U, regularSolCount P q = N) ∧
      (∀ q : Fin m → ℂ, regularSolCount P q ≤ N) ∧
      (∃ I : Ideal (MvPolynomial (Fin m) ℂ), Uᶜ = MvPolynomial.zeroLocus ℂ I) ∧
      Uᶜ = {q : Fin m → ℂ | regularSolCount P q < N} ∧
      @topologicalKrullDim {q // q ∈ Uᶜ}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) <
        (m : WithBot ℕ∞) ∧
      (1 ≤ m → @topologicalKrullDim {q // q ∈ Uᶜ}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) ≤
        ((m - 1 : ℕ) : WithBot ℕ∞)) := by
  let S : ℕ → Set (Fin m → ℂ) := fun k ↦ {q : Fin m → ℂ | k ≤ regularSolCount P q}
  have hS_anti : Antitone S := fun _ _ hk q hq ↦ hk.trans hq
  have hS_empty : ∃ k : ℕ, ¬ (S k).Nonempty := by
    by_contra! hne
    have hcons : ∀ k, @Topology.IsConstructible (Fin m → ℂ)
        (affineZariskiTopology ℂ (Fin m)) (S k) := fun k ↦
      isConstructible_affineZariski_of_isOpen (isOpen_affineZariski_regularSolCount_ge P k)
    obtain ⟨q, hq⟩ := nonempty_iInter_of_antitone_isConstructible_complex hS_anti hne hcons
    have hle : regularSolCount P q + 1 ≤ regularSolCount P q :=
      Set.mem_iInter.1 hq (regularSolCount P q + 1)
    omega
  classical
  let k₀ : ℕ := Nat.find hS_empty
  have hk₀_spec : ¬ (S k₀).Nonempty := Nat.find_spec hS_empty
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk₀_zero : k₀ = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.1 h0)
    have hne0 : (S 0).Nonempty := ⟨0, Nat.zero_le _⟩
    exact hk₀_spec (hk₀_zero ▸ hne0)
  let N : ℕ := k₀ - 1
  have hN_lt : N < k₀ := Nat.sub_lt hk₀_pos zero_lt_one
  have hN_succ : N + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
  have hSN_ne : (S N).Nonempty := by
    by_contra hne
    exact Nat.find_min hS_empty hN_lt hne
  have hS_succ_empty : S (N + 1) = ∅ := by
    rw [hN_succ]
    exact Set.not_nonempty_iff_eq_empty.1 hk₀_spec
  let U : Set (Fin m → ℂ) := S N
  have hU_open : @IsOpen (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) U :=
    isOpen_affineZariski_regularSolCount_ge P N
  have hU_zdense : @Dense (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) U := by
    let _ : TopologicalSpace (Fin m → ℂ) := affineZariskiTopology ℂ (Fin m)
    have hirr : IsIrreducible (Set.univ : Set (Fin m → ℂ)) :=
      isIrreducible_affineZariski_submodule (⊤ : Submodule ℂ (Fin m → ℂ))
    have hpre : PreirreducibleSpace (Fin m → ℂ) := ⟨hirr.isPreirreducible⟩
    exact hU_open.dense hSN_ne
  have hU_edense : Dense U := dense_euclidean_of_isOpen_affineZariski_complex hU_open hSN_ne
  have hle_all : ∀ q : Fin m → ℂ, regularSolCount P q ≤ N := by
    intro q
    by_contra! hgt
    have hq_succ : q ∈ S (N + 1) := hgt
    rw [hS_succ_empty] at hq_succ
    exact hq_succ
  have heq_on : ∀ q ∈ U, regularSolCount P q = N :=
    fun q hq ↦ Nat.le_antisymm (hle_all q) hq
  have hUc_eq : Uᶜ = {q : Fin m → ℂ | regularSolCount P q < N} := by
    ext q
    simp [U, S, not_le]
  have hUc_closed : @IsClosed (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) Uᶜ := by
    let _ : TopologicalSpace (Fin m → ℂ) := affineZariskiTopology ℂ (Fin m)
    exact hU_open.isClosed_compl
  have hUc_zeroLocus : ∃ I : Ideal (MvPolynomial (Fin m) ℂ), Uᶜ = MvPolynomial.zeroLocus ℂ I := by
    obtain ⟨I, hI⟩ := isClosed_affineZariski_iff.1 hUc_closed
    exact ⟨I, hI.symm⟩
  have hdim_lt : @topologicalKrullDim {q // q ∈ Uᶜ}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) <
      (m : WithBot ℕ∞) := by
    let _ : TopologicalSpace (Fin m → ℂ) := affineZariskiTopology ℂ (Fin m)
    have hirr : IrreducibleSpace (Fin m → ℂ) :=
      { toPreirreducibleSpace :=
          ⟨(isIrreducible_affineZariski_submodule (⊤ : Submodule ℂ (Fin m → ℂ))).isPreirreducible⟩
        toNonempty := inferInstance }
    have hne_univ : Uᶜ ≠ Set.univ := by
      intro heq
      obtain ⟨q, hq⟩ := hSN_ne
      have : q ∈ Uᶜ := heq ▸ Set.mem_univ q
      exact this hq
    have hdim_eq : topologicalKrullDim (Fin m → ℂ) = (m : WithBot ℕ∞) := by
      rw [topologicalKrullDim_affineZariski_eq, Nat.card_fin]
    have hne_top : (m : WithBot ℕ∞) ≠ ⊤ := by
      rw [← WithBot.coe_top, ← WithBot.coe_natCast, ne_eq, WithBot.coe_eq_coe]
      exact ENat.natCast_ne_top m
    have hlt := hUc_closed.topologicalKrullDim_lt hne_univ (by rw [hdim_eq]; exact hne_top)
    rwa [hdim_eq] at hlt
  refine ⟨N, U, hSN_ne, hU_open, hU_zdense, hU_edense, heq_on, hle_all,
    hUc_zeroLocus, hUc_eq, hdim_lt, fun hm ↦ withBot_lt_natCast_le_sub_one hm hdim_lt⟩

end ParameterContinuation

/-! ### Disproof of the literal `n - 1` dimension bound in `main0303.tex:539` -/

section LiteralDimCounterexample

/-- Concrete counterexample (`n = 1, m = 2`, `P(z; q₀, q₁) = q₀ * z - 1`) refuting the literal
`n - 1` exceptional-set dimension bound at `main0303.tex:539`: the exceptional set
`{q : Fin 2 → ℂ | regularSolCount P q < 1} = {q | q 0 = 0}` has topological Krull dimension
`1 = m - 1 > 0 = n - 1`, and cannot be contained in any subset of dimension at most `n - 1`. -/
theorem exists_counterexample_literal_lem_isolated_dim :
    ∃ (P : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 2) ℂ) (N : ℕ),
      N = 1 ∧
      @IsOpen (Fin 2 → ℂ) (affineZariskiTopology ℂ (Fin 2))
        {q : Fin 2 → ℂ | regularSolCount P q = N} ∧
      {q : Fin 2 → ℂ | regularSolCount P q = N}.Nonempty ∧
      (∀ q : Fin 2 → ℂ, regularSolCount P q ≤ N) ∧
      {q : Fin 2 → ℂ | regularSolCount P q < N} = {q : Fin 2 → ℂ | q 0 = 0} ∧
      @topologicalKrullDim {q // q ∈ {q : Fin 2 → ℂ | regularSolCount P q < N}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) =
        (1 : WithBot ℕ∞) ∧
      ((1 : WithBot ℕ∞) > ((1 - 1 : ℕ) : WithBot ℕ∞)) ∧
      ¬ ∃ Z : Set (Fin 2 → ℂ), {q : Fin 2 → ℂ | regularSolCount P q < N} ⊆ Z ∧
        @topologicalKrullDim {q // q ∈ Z}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) ≤
          ((1 - 1 : ℕ) : WithBot ℕ∞) := by
  let P : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 2) ℂ := fun _ ↦
    MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) - 1
  have hsol_ne : ∀ {q : Fin 2 → ℂ}, q 0 ≠ 0 →
      regularSolSet P q = {fun _ : Fin 1 ↦ (q 0)⁻¹} := by
    intro q hq0
    ext z
    simp only [mem_regularSolSet_iff, Set.mem_singleton_iff]
    have hpd : MvPolynomial.pderiv (Sum.inl (0 : Fin 1)) (P 0) =
        MvPolynomial.X (Sum.inr 0) := by
      simp [P]
    have hdet : (Matrix.of fun i j : Fin 1 ↦
        MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det = q 0 := by
      rw [Matrix.det_unique]
      simp [Matrix.of_apply, Fin.default_eq_zero, hpd]
    rw [hdet]
    constructor
    · rintro ⟨hz, -⟩
      have hz0 : q 0 * z 0 - 1 = 0 := by simpa [P] using hz 0
      ext i
      rw [Fin.eq_zero i]
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.1 hz0)
    · rintro rfl
      refine ⟨fun i ↦ ?_, hq0⟩
      rw [Fin.eq_zero i]
      simp [P, mul_inv_cancel₀ hq0]
  have hsol_zero : ∀ {q : Fin 2 → ℂ}, q 0 = 0 → regularSolSet P q = ∅ := by
    intro q hq0
    ext z
    simp only [mem_regularSolSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz
    have hz0 : q 0 * z 0 - 1 = 0 := by simpa [P] using hz 0
    rw [hq0, zero_mul, zero_sub] at hz0
    exact absurd hz0 (neg_ne_zero.2 one_ne_zero)
  have hcount : ∀ q : Fin 2 → ℂ, regularSolCount P q = if q 0 = 0 then 0 else 1 := by
    intro q
    rw [regularSolCount_def]
    by_cases hq0 : q 0 = 0
    · simp [hq0, hsol_zero hq0, Set.ncard_empty]
    · simp [hq0, hsol_ne hq0, Set.ncard_singleton]
  have heq_set : {q : Fin 2 → ℂ | regularSolCount P q = 1} = {q : Fin 2 → ℂ | q 0 ≠ 0} := by
    ext q
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcount q]
    by_cases hq0 : q 0 = 0 <;> simp [hq0]
  have hexc_set : {q : Fin 2 → ℂ | regularSolCount P q < 1} = {q : Fin 2 → ℂ | q 0 = 0} := by
    ext q
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcount q]
    by_cases hq0 : q 0 = 0 <;> simp [hq0]
  have hdim_exc : @topologicalKrullDim {q // q ∈ {q : Fin 2 → ℂ | q 0 = 0}}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) = (1 : WithBot ℕ∞) := by
    let E := {q : Fin 2 → ℂ | q 0 = 0}
    let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
    let _ : TopologicalSpace (Fin 1 → ℂ) := affineZariskiTopology ℂ (Fin 1)
    let toLine : E → (Fin 1 → ℂ) := fun q _ ↦ q.1 1
    let ofLine : (Fin 1 → ℂ) → E := fun t ↦ ⟨![0, t 0], rfl⟩
    have hcont_to : Continuous toLine :=
      (@continuous_precomp_affineZariski ℂ (Fin 2) (Fin 1) _ (fun _ ↦ 1)).comp
        continuous_subtype_val
    have hcont_of : Continuous ofLine := by
      refine Continuous.subtype_mk ?_ _
      have hpoly : (fun t : Fin 1 → ℂ ↦ (![0, t 0] : Fin 2 → ℂ)) =
          fun t j ↦ MvPolynomial.aeval t
            ((![0, MvPolynomial.X 0] : Fin 2 → MvPolynomial (Fin 1) ℂ) j) := by
        ext t j
        fin_cases j <;> simp
      rw [hpoly]
      exact continuous_polynomialMap_affineZariski _
    let hhomeo : E ≃ₜ (Fin 1 → ℂ) :=
      { toFun := toLine
        invFun := ofLine
        left_inv := fun ⟨q, hq⟩ ↦ by
          ext j
          fin_cases j
          · exact hq.symm
          · rfl
        right_inv := fun t ↦ by
          ext j
          rw [Fin.eq_zero j]
          rfl
        continuous_toFun := hcont_to
        continuous_invFun := hcont_of }
    have hdim1 : topologicalKrullDim (Fin 1 → ℂ) = (1 : WithBot ℕ∞) := by
      rw [topologicalKrullDim_affineZariski_eq, Nat.card_fin]
      rfl
    exact hhomeo.isHomeomorph.topologicalKrullDim_eq.trans hdim1
  have hgt : ((1 : WithBot ℕ∞) > ((1 - 1 : ℕ) : WithBot ℕ∞)) := by
    norm_num
  refine ⟨P, 1, rfl, ?_, ?_, ?_, hexc_set, ?_, hgt, ?_⟩
  · rw [heq_set]
    simpa using isOpen_affineZariski_basicOpen (MvPolynomial.X (R := ℂ) (0 : Fin 2))
  · rw [heq_set]
    exact ⟨![1, 0], by simp⟩
  · intro q
    rw [hcount q]
    split_ifs <;> omega
  · rw [hexc_set]
    exact hdim_exc
  · rintro ⟨Z, hEZ, hZdim⟩
    have hmono : @topologicalKrullDim {q // q ∈ {q : Fin 2 → ℂ | regularSolCount P q < 1}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) ≤
        @topologicalKrullDim {q // q ∈ Z}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) :=
      @topologicalKrullDim_subspace_mono (Fin 2 → ℂ) (affineZariskiTopology ℂ (Fin 2)) _ _ hEZ
    rw [hexc_set, hdim_exc] at hmono
    exact absurd (hmono.trans hZdim) (not_le.2 hgt)

end LiteralDimCounterexample

/-! ### Real Zariski density (`ℝ^m ⊆ ℂ^m`, Dong 2020) and real parameter continuation -/

section RealZariskiDensity

/-- The Zariski closure in `Fin m → ℂ` of `ℝ^m` (embedded via `Complex.ofReal`) is `Set.univ`. -/
theorem zariskiClosure_real_in_complex {m : ℕ} :
    MvPolynomial.zariskiClosure ℂ (Set.range fun (r : Fin m → ℝ) i ↦ (r i : ℂ)) = Set.univ := by
  have himg : (Set.range fun (r : Fin m → ℝ) i ↦ (r i : ℂ)) =
      (fun (r : Fin m → ℝ) i ↦ algebraMap ℝ ℂ (r i)) '' Set.univ := by
    ext q
    simp [Set.mem_range]
  have hvan : MvPolynomial.vanishingIdeal ℂ
      (Set.range fun (r : Fin m → ℝ) i ↦ (r i : ℂ)) = ⊥ := by
    rw [himg, MvPolynomial.vanishingIdeal_image_algebraMap_eq_map_vanishingIdeal,
      MvPolynomial.vanishingIdeal_univ, Ideal.map_bot]
  rw [MvPolynomial.zariskiClosure_apply, hvan, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

/-- The real subspace `ℝ^m` (embedded via `Complex.ofReal`) is Zariski-dense in `Fin m → ℂ`. -/
theorem dense_affineZariski_real_in_complex {m : ℕ} :
    @Dense (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m))
      (Set.range fun (r : Fin m → ℝ) i ↦ (r i : ℂ)) :=
  dense_affineZariski_iff_zariskiClosure_eq_univ.2 zariskiClosure_real_in_complex

private def rePoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).re

private def imPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).im

private lemma eval_ofReal_eq_rePoly_imPoly {σ : Type*} (p : MvPolynomial σ ℂ) (r : σ → ℝ) :
    MvPolynomial.eval (fun i ↦ (r i : ℂ)) p =
      (MvPolynomial.eval r (rePoly p) : ℂ) + (MvPolynomial.eval r (imPoly p) : ℂ) * Complex.I := by
  classical
  have hmon : ∀ (d : σ →₀ ℕ) (c : ℂ),
      MvPolynomial.eval (fun i ↦ (r i : ℂ)) (MvPolynomial.monomial d c) =
        ((MvPolynomial.eval r (MvPolynomial.monomial d c.re) : ℝ) : ℂ) +
        ((MvPolynomial.eval r (MvPolynomial.monomial d c.im) : ℝ) : ℂ) * Complex.I := by
    intro d c
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hprod : (∏ i ∈ d.support, (r i : ℂ) ^ d i) =
        ((∏ i ∈ d.support, r i ^ d i : ℝ) : ℂ) := by
      push_cast
      rfl
    dsimp only [Finsupp.prod]
    rw [hprod]
    apply Complex.ext
    · simp; ring
    · simp
  conv_lhs => rw [p.as_sum]
  rw [map_sum, rePoly, imPoly, map_sum, map_sum]
  simp only [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ hmon d (p.coeff d)

private lemma continuous_ofReal_affineZariski {m : ℕ} :
    @Continuous (Fin m → ℝ) (Fin m → ℂ)
      (affineZariskiTopology ℝ (Fin m)) (affineZariskiTopology ℂ (Fin m))
      (fun r i ↦ (r i : ℂ)) := by
  let _ : TopologicalSpace (Fin m → ℝ) := affineZariskiTopology ℝ (Fin m)
  let _ : TopologicalSpace (Fin m → ℂ) := affineZariskiTopology ℂ (Fin m)
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hZ
  let J : Ideal (MvPolynomial (Fin m) ℝ) :=
    Ideal.span (⋃ p ∈ (I : Set (MvPolynomial (Fin m) ℂ)), {rePoly p, imPoly p})
  have hpre : ((fun (r : Fin m → ℝ) i ↦ (r i : ℂ)) ⁻¹' MvPolynomial.zeroLocus ℂ I) =
      MvPolynomial.zeroLocus ℝ J := by
    ext r
    dsimp only [J]
    rw [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.zeroLocus_span]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hr q hq
      obtain ⟨p, hpI, hqp⟩ := Set.mem_iUnion₂.1 hq
      have hrp : MvPolynomial.eval (fun i ↦ (r i : ℂ)) p = 0 := by
        simpa [MvPolynomial.aeval_def] using hr p hpI
      rw [eval_ofReal_eq_rePoly_imPoly, Complex.ext_iff] at hrp
      rcases hqp with rfl | rfl
      · simpa [MvPolynomial.aeval_def] using hrp.1
      · simpa [MvPolynomial.aeval_def] using hrp.2
    · intro hr p hpI
      have hre : MvPolynomial.eval r (rePoly p) = 0 := by
        simpa [MvPolynomial.aeval_def] using
          hr (rePoly p) (Set.mem_iUnion₂.2 ⟨p, hpI, Or.inl rfl⟩)
      have him : MvPolynomial.eval r (imPoly p) = 0 := by
        simpa [MvPolynomial.aeval_def] using
          hr (imPoly p) (Set.mem_iUnion₂.2 ⟨p, hpI, Or.inr rfl⟩)
      change MvPolynomial.eval (fun i ↦ (r i : ℂ)) p = 0
      rw [eval_ofReal_eq_rePoly_imPoly, hre, him]
      simp
  rw [hpre]
  exact isClosed_affineZariski_zeroLocus J

private lemma dense_euclidean_of_isOpen_affineZariski_real {m : ℕ} {U : Set (Fin m → ℝ)}
    (hUo : @IsOpen (Fin m → ℝ) (affineZariskiTopology ℝ (Fin m)) U) (hUne : U.Nonempty) :
    Dense U := by
  obtain ⟨J, hJ⟩ := isOpen_affineZariski_iff.1 hUo
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    rw [hbot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ] at hJ
    obtain ⟨r, hr⟩ := hUne
    have : r ∈ Uᶜ := hJ ▸ Set.mem_univ r
    exact this hr
  rw [Submodule.ne_bot_iff] at hJ_ne_bot
  obtain ⟨f, hfJ, hf0⟩ := hJ_ne_bot
  rw [dense_iff_inter_open]
  intro V hVopen hVne
  by_contra! hdisj
  have hVU : V ⊆ Uᶜ := fun r hrV hrU ↦ by
    have : r ∈ V ∩ U := ⟨hrV, hrU⟩
    rw [hdisj] at this
    exact this
  have hV_zero : ∀ r ∈ V, MvPolynomial.eval r f = 0 := by
    intro r hrV
    have hr_locus : r ∈ MvPolynomial.zeroLocus ℝ J := hJ.symm ▸ hVU hrV
    simpa [MvPolynomial.aeval_def] using (MvPolynomial.mem_zeroLocus_iff.1 hr_locus) f hfJ
  have hV_int : (interior V).Nonempty := by
    rw [hVopen.interior_eq]
    exact hVne
  exact hf0 (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hV_int hV_zero)

/-- For any parameterized square polynomial system `P` over `ℂ`, there exist a generic complex
root count `N` and a subset `U_real ⊆ Fin m → ℝ` that is nonempty, Euclidean-open,
real-Zariski-open, Euclidean-dense, and real-Zariski-dense, on which `regularSolCount P` takes the
constant value `N` and bounds `regularSolCount P (Complex.ofReal ∘ r) ≤ N` everywhere on `ℝ^m`. -/
theorem exists_real_open_dense_generic_regularSolCount {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) :
    ∃ N : ℕ, ∃ U_real : Set (Fin m → ℝ),
      U_real.Nonempty ∧
      IsOpen U_real ∧
      @IsOpen (Fin m → ℝ) (affineZariskiTopology ℝ (Fin m)) U_real ∧
      Dense U_real ∧
      @Dense (Fin m → ℝ) (affineZariskiTopology ℝ (Fin m)) U_real ∧
      (∀ r ∈ U_real, regularSolCount P (Complex.ofReal ∘ r) = N) ∧
      (∀ r : Fin m → ℝ, regularSolCount P (Complex.ofReal ∘ r) ≤ N) := by
  obtain ⟨N, U, hU_ne, hU_zopen, _, _, heq_on, hle_all, _, _, _, _⟩ :=
    parameterContinuation_isolated P
  let ι : (Fin m → ℝ) → (Fin m → ℂ) := fun r i ↦ (r i : ℂ)
  let U_real : Set (Fin m → ℝ) := ι ⁻¹' U
  have hU_zreal : @IsOpen (Fin m → ℝ) (affineZariskiTopology ℝ (Fin m)) U_real :=
    @IsOpen.preimage _ _ (affineZariskiTopology ℝ (Fin m)) (affineZariskiTopology ℂ (Fin m))
      ι continuous_ofReal_affineZariski U hU_zopen
  have hU_real_ne : U_real.Nonempty := by
    have hdense := dense_affineZariski_real_in_complex (m := m)
    obtain ⟨q, hqU, r, hr⟩ :=
      @Dense.inter_open_nonempty _ (affineZariskiTopology ℂ (Fin m)) _ hdense U hU_zopen hU_ne
    refine ⟨r, ?_⟩
    change ι r ∈ U
    dsimp only [ι]
    dsimp only at hr
    rwa [hr]
  have hU_euc_open : IsOpen U_real := by
    have hU_euc_compl : IsClosed Uᶜ := by
      obtain ⟨I, hI⟩ := isOpen_affineZariski_iff.1 hU_zopen
      rw [← hI]
      exact isClosed_euclidean_zeroLocus_complex I
    have hU_euc : IsOpen U := by simpa only [compl_compl] using hU_euc_compl.isOpen_compl
    have hι_cont : Continuous ι :=
      continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
    exact hU_euc.preimage hι_cont
  have hU_euc_dense : Dense U_real :=
    dense_euclidean_of_isOpen_affineZariski_real hU_zreal hU_real_ne
  have hU_zreal_dense : @Dense (Fin m → ℝ) (affineZariskiTopology ℝ (Fin m)) U_real :=
    MvPolynomial.dense_affineZariski_of_nonempty_interior
      (by rw [hU_euc_open.interior_eq]; exact hU_real_ne)
  exact ⟨N, U_real, hU_real_ne, hU_euc_open, hU_zreal, hU_euc_dense, hU_zreal_dense,
    fun r hr ↦ heq_on (Complex.ofReal ∘ r) hr, fun r ↦ hle_all (Complex.ofReal ∘ r)⟩

/-- Concrete witness (`n = 1, m = 1`, `P(z; q) = z^2 - q`) matching `main0303.tex:544`:
over `ℂ` the generic regular root count is `2` on `{q | q 0 ≠ 0}`, yet over `ℝ` the real
regular root count varies (`2` for `q 0 > 0` and `0` for `q 0 < 0`) even on generic real
parameters. -/
theorem exists_nonconstant_real_solCount :
    ∃ (P : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℂ),
      (∀ q : Fin 1 → ℂ, q 0 ≠ 0 → regularSolCount P q = 2) ∧
      (∀ r : Fin 1 → ℝ, 0 < r 0 →
        {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r)}.ncard = 2) ∧
      (∀ r : Fin 1 → ℝ, r 0 < 0 →
        {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r)}.ncard = 0) ∧
      ∃ r₁ r₂ : Fin 1 → ℝ,
        regularSolCount P (Complex.ofReal ∘ r₁) = 2 ∧
        regularSolCount P (Complex.ofReal ∘ r₂) = 2 ∧
        {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r₁)}.ncard ≠
          {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r₂)}.ncard := by
  let P : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℂ := fun _ ↦
    MvPolynomial.X (Sum.inl 0) ^ 2 - MvPolynomial.X (Sum.inr 0)
  have hpd : MvPolynomial.pderiv (Sum.inl (0 : Fin 1)) (P 0) =
      2 * MvPolynomial.X (Sum.inl 0) := by
    simp only [P, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 0 : Fin 1 ⊕ Fin 1) ≠ Sum.inl 0),
      sub_zero, Nat.add_one_sub_one, pow_one, mul_one, Nat.cast_ofNat]
  have hdet : ∀ (z q : Fin 1 → ℂ), (Matrix.of fun i j : Fin 1 ↦
      MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (P i))).det =
      2 * z 0 := by
    intro z q
    rw [Matrix.det_unique]
    simp [Matrix.of_apply, Fin.default_eq_zero, hpd]
  have hmem_iff : ∀ (q z : Fin 1 → ℂ),
      z ∈ regularSolSet P q ↔ z 0 ^ 2 = q 0 ∧ (2 : ℂ) * z 0 ≠ 0 := by
    intro q z
    rw [mem_regularSolSet_iff, hdet z q]
    refine and_congr ⟨fun h ↦ sub_eq_zero.1 (by simpa [P] using h 0), fun h i ↦ ?_⟩ Iff.rfl
    rw [Fin.eq_zero i]
    simpa [P, sub_eq_zero] using h
  have hcomplex : ∀ q : Fin 1 → ℂ, q 0 ≠ 0 → regularSolCount P q = 2 := by
    intro q hq0
    let f : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (q 0)
    have hfdeg : f.degree ≠ 0 := by
      have hdeg : f.degree = (2 : WithBot ℕ) :=
        Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) (q 0)
      rw [hdeg]
      decide
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root f hfdeg
    have hζ_sq : ζ ^ 2 = q 0 := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hζ
      exact sub_eq_zero.1 hζ
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ hq0 (by rw [← hζ_sq, h0]; ring)
    have hζ_neg : (fun _ : Fin 1 ↦ ζ) ≠ (fun _ : Fin 1 ↦ -ζ) := by
      intro heq
      have h0 : ζ = -ζ := congrFun heq 0
      exact hζ_ne (by
        have : 2 * ζ = 0 := by linear_combination h0
        exact (mul_eq_zero.1 this).resolve_left (by norm_num))
    have hset : regularSolSet P q = {fun _ : Fin 1 ↦ ζ, fun _ : Fin 1 ↦ -ζ} := by
      ext z
      rw [hmem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, -⟩
        rw [← hζ_sq, sq_eq_sq_iff_eq_or_eq_neg] at hz
        rcases hz with h1 | h2
        · left; ext i; rw [Fin.eq_zero i, h1]
        · right; ext i; rw [Fin.eq_zero i, h2]
      · rintro (rfl | rfl)
        · exact ⟨hζ_sq, mul_ne_zero (by norm_num) hζ_ne⟩
        · exact ⟨by rw [neg_sq, hζ_sq], mul_ne_zero (by norm_num) (neg_ne_zero.2 hζ_ne)⟩
    rw [regularSolCount_def, hset, Set.ncard_pair hζ_neg]
  have hreal_pos : ∀ r : Fin 1 → ℝ, 0 < r 0 →
      {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r)}.ncard = 2 := by
    intro r hr0
    let ζ : ℝ := Real.sqrt (r 0)
    have hζ_pos : 0 < ζ := Real.sqrt_pos.2 hr0
    have hζ_sq : ζ ^ 2 = r 0 := Real.sq_sqrt hr0.le
    have hζ_neg : (fun _ : Fin 1 ↦ ζ) ≠ (fun _ : Fin 1 ↦ -ζ) := by
      intro heq
      have h0 : ζ = -ζ := congrFun heq 0
      linarith
    have hset : {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r)} =
        {fun _ : Fin 1 ↦ ζ, fun _ : Fin 1 ↦ -ζ} := by
      ext z
      rw [Set.mem_ofPred_eq, hmem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, -⟩
        have hzR : z 0 ^ 2 = ζ ^ 2 := by
          apply Complex.ofReal_injective
          simpa [hζ_sq] using hz
        rw [sq_eq_sq_iff_eq_or_eq_neg] at hzR
        rcases hzR with h1 | h2
        · left; ext i; rw [Fin.eq_zero i, h1]
        · right; ext i; rw [Fin.eq_zero i, h2]
      · rintro (rfl | rfl)
        · refine ⟨by simp [← Complex.ofReal_pow, hζ_sq], ?_⟩
          exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hζ_pos.ne')
        · refine ⟨by simp [← Complex.ofReal_pow, hζ_sq], ?_⟩
          exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hζ_pos.ne'))
    rw [hset, Set.ncard_pair hζ_neg]
  have hreal_neg : ∀ r : Fin 1 → ℝ, r 0 < 0 →
      {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r)}.ncard = 0 := by
    intro r hr0
    have hset :
        {z : Fin 1 → ℝ | Complex.ofReal ∘ z ∈ regularSolSet P (Complex.ofReal ∘ r)} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, hmem_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz
      have hzR : z 0 ^ 2 = r 0 := by
        apply Complex.ofReal_injective
        simpa using hz
      linarith [sq_nonneg (z 0)]
    rw [hset, Set.ncard_empty]
  refine ⟨P, hcomplex, hreal_pos, hreal_neg, fun _ ↦ 1, fun _ ↦ -1, ?_, ?_, ?_⟩
  · exact hcomplex _ (by simp)
  · exact hcomplex _ (by simp)
  · rw [hreal_pos _ (by simp), hreal_neg _ (by simp)]
    norm_num

end RealZariskiDensity

end Papers.arxiv_2506_21830
