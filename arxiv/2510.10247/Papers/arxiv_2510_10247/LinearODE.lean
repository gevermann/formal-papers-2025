module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_10247.Defs
import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Linear ODE Fundamental Matrices and Variation of Constants

This module formalizes the global linear ordinary differential equation existence, uniqueness, and
$C^{k+1}$ regularity theory of Constant Pinteaux and Gijs M. Tuynman, *The rolling tangent space,
a forgotten vision on parallel transport and geodesics* (`arXiv:2510.10247v2`), stated on canonical
`Matrix (Fin n) (Fin n) ℝ`, `Matrix.GeneralLinearGroup (Fin n) ℝ`, and `Fin n → ℝ` carriers under
standard Lean axioms.

Given an order-connected interval $J \subset \mathbb{R}$ and $C^k$ maps
$B : J \to \mathrm{M}(n \times n, \mathbb{R})$ and $b : J \to \mathbb{R}^n$ ($k \ge 0$), we
construct a $C^{k+1}$ fundamental matrix path $X : \mathbb{R} \to \mathrm{GL}(n, \mathbb{R})$
solving $X'(t) = B(t) X(t)$ on $J$ via local clamped Dyson propagators (`TauCeti.linearPropagator`
and `TauCeti.extendIcc`), prove Duhamel variation-of-constants factorization, and establish global
existence, uniqueness, and $C^{k+1}$ regularity for the inhomogeneous Cauchy problem
$\lambda'(t) = B(t)\lambda(t) + b(t)$, $\lambda(s) = \lambda_0$.

## Main declarations

- `Papers.arxiv_2510_10247.odeTransitionMatrix`: the two-parameter transition matrix
  $A(t, s) = X(t) X(s)^{-1} \in \mathrm{GL}(n, \mathbb{R})$, with `odeTransitionMatrix_def`,
  `coe_odeTransitionMatrix`, `coe_odeTransitionMatrix_eq_mul_inv`, `odeTransitionMatrix_self`,
  `odeTransitionMatrix_mul`, and `odeTransitionMatrix_inv`.
- `Papers.arxiv_2510_10247.odeParticularTerm`: the Duhamel variation-of-constants integral
  $a(t, s) = \int_s^t A(t, \tau) b(\tau)\,d\tau \in \mathbb{R}^n$, with `odeParticularTerm_def`,
  `odeParticularTerm_self`, and `odeParticularTerm_eq_mulVec_integral`.
- `Papers.arxiv_2510_10247.odeInhomSolution`: the affine variation-of-constants trajectory
  $\Lambda_{s, \lambda_0}(t) = A(t, s)\lambda_0 + a(t, s)$, with `odeInhomSolution_def`,
  `odeInhomSolution_apply`, and `odeInhomSolution_self`.
- `Papers.arxiv_2510_10247.exists_fundamentalMatrix_and_unique_inhomogeneous`: existence of a
  $C^{k+1}$ fundamental matrix $X : \mathbb{R} \to \mathrm{GL}(n, \mathbb{R})$ and unique
  $C^{k+1}$ inhomogeneous solutions on any nondegenerate interval $J \subset \mathbb{R}$.
- `Papers.arxiv_2510_10247.exists_fundamentalMatrix_and_unique_inhomogeneous_isOpen`: open
  interval formulation with ordinary derivatives `deriv` and no nondegeneracy binder.
- `Papers.arxiv_2510_10247.contDiffOn_succ_odeParticularTerm_right`,
  `Papers.arxiv_2510_10247.contDiffOn_two_odeParticularTerm_right`: $C^{m+1}$ and $C^2$
  regularity of $t \mapsto a(s, t)$ in its initial-time argument for fixed $s \in J$.

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 2437–2469: `odeTransitionMatrix`,
  `odeParticularTerm`, `odeInhomSolution`,
  `exists_fundamentalMatrix_and_unique_inhomogeneous`,
  `exists_fundamentalMatrix_and_unique_inhomogeneous_isOpen`,
  `contDiffOn_two_odeParticularTerm_right`.
-/

public section

open Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2510_10247

/-! ### Transition matrices, Duhamel particular integrals, and variation of constants -/

section PropagatorDefs

variable {n : ℕ}

/-- The two-parameter transition matrix $A(t, s) = X(t) X(s)^{-1} \in \mathrm{GL}(n, \mathbb{R})$
associated to a fundamental matrix path $X : \mathbb{R} \to \mathrm{GL}(n, \mathbb{R})$. -/
noncomputable def odeTransitionMatrix (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (t s : ℝ) : Matrix.GeneralLinearGroup (Fin n) ℝ :=
  X t * (X s)⁻¹

/-- Unfolded product formula for `odeTransitionMatrix`. -/
theorem odeTransitionMatrix_def (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) (t s : ℝ) :
    odeTransitionMatrix X t s = X t * (X s)⁻¹ := by
  rfl

/-- Matrix coercion of `odeTransitionMatrix X t s` in terms of `X t` and `(X s)⁻¹`. -/
@[simp]
theorem coe_odeTransitionMatrix (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) (t s : ℝ) :
    ((odeTransitionMatrix X t s : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) =
      (X t : Matrix (Fin n) (Fin n) ℝ) *
        (((X s)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Matrix coercion of `odeTransitionMatrix X t s` written using matrix nonsingular inversion. -/
theorem coe_odeTransitionMatrix_eq_mul_inv
    (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) (t s : ℝ) :
    ((odeTransitionMatrix X t s : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) =
      (X t : Matrix (Fin n) (Fin n) ℝ) * (X s : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
  rw [coe_odeTransitionMatrix, Matrix.coe_units_inv]

/-- At coinciding times $t = s$, the transition matrix $A(t, t)$ equals the identity element. -/
@[simp]
theorem odeTransitionMatrix_self (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) (t : ℝ) :
    odeTransitionMatrix X t t = 1 :=
  mul_inv_cancel (X t)

/-- Chapman–Kolmogorov groupoid law $A(t, u) A(u, s) = A(t, s)$ for `odeTransitionMatrix`. -/
theorem odeTransitionMatrix_mul (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) (t u s : ℝ) :
    odeTransitionMatrix X t u * odeTransitionMatrix X u s = odeTransitionMatrix X t s := by
  simp only [odeTransitionMatrix_def, mul_assoc, inv_mul_cancel_left]

/-- Inverting `odeTransitionMatrix X t s` swaps its two time parameters. -/
@[simp]
theorem odeTransitionMatrix_inv (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) (t s : ℝ) :
    (odeTransitionMatrix X t s)⁻¹ = odeTransitionMatrix X s t := by
  simp only [odeTransitionMatrix_def, mul_inv_rev, inv_inv]

/-- The Duhamel particular integral $a(t, s) = \int_s^t A(t, \tau) b(\tau)\,d\tau \in
\mathbb{R}^n$ associated to a fundamental matrix path $X$ and inhomogeneous forcing $b$. -/
noncomputable def odeParticularTerm (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (t s : ℝ) : Fin n → ℝ :=
  ∫ τ in s..t, (odeTransitionMatrix X t τ : Matrix (Fin n) (Fin n) ℝ) *ᵥ b τ

/-- Unfolded interval-integral formula for `odeParticularTerm`. -/
theorem odeParticularTerm_def (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (t s : ℝ) :
    odeParticularTerm X b t s =
      ∫ τ in s..t, (odeTransitionMatrix X t τ : Matrix (Fin n) (Fin n) ℝ) *ᵥ b τ := by
  rfl

/-- At coinciding times $t = s$, the Duhamel particular integral $a(s, s)$ vanishes. -/
@[simp]
theorem odeParticularTerm_self (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (s : ℝ) :
    odeParticularTerm X b s s = 0 := by
  simp [odeParticularTerm_def]

/-- The variation-of-constants trajectory $\Lambda_{s, \lambda_0}(t) = A(t, s)\lambda_0 + a(t, s)$
associated to $X$, forcing $b$, initial time $s$, and initial vector $\lambda_0 \in
\mathbb{R}^n$. -/
noncomputable def odeInhomSolution (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (s : ℝ) (lam₀ : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  (odeTransitionMatrix X t s : Matrix (Fin n) (Fin n) ℝ) *ᵥ lam₀ + odeParticularTerm X b t s

/-- Function-level unfolding of `odeInhomSolution`. -/
theorem odeInhomSolution_def (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (s : ℝ) (lam₀ : Fin n → ℝ) :
    odeInhomSolution X b s lam₀ =
      fun t ↦ (odeTransitionMatrix X t s : Matrix (Fin n) (Fin n) ℝ) *ᵥ lam₀ +
        odeParticularTerm X b t s := by
  rfl

/-- Pointwise evaluation of `odeInhomSolution`. -/
@[simp]
theorem odeInhomSolution_apply (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (s : ℝ) (lam₀ : Fin n → ℝ) (t : ℝ) :
    odeInhomSolution X b s lam₀ t =
      (odeTransitionMatrix X t s : Matrix (Fin n) (Fin n) ℝ) *ᵥ lam₀ +
        odeParticularTerm X b t s := by
  rfl

/-- At the initial time $t = s$, `odeInhomSolution X b s lam₀ s` evaluates to $\lambda_0$. -/
theorem odeInhomSolution_self (X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (s : ℝ) (lam₀ : Fin n → ℝ) :
    odeInhomSolution X b s lam₀ s = lam₀ := by
  simp

end PropagatorDefs

/-! ### Private calculus and interval-neighborhood helpers -/

section PrivateHelpers

private theorem contDiffOn_coe_inv_generalLinearGroup {n : ℕ} {J : Set ℝ} {m : WithTop ℕ∞}
    {X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hX : ContDiffOn ℝ m (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J) :
    ContDiffOn ℝ m
      (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
      J := by
  have hmaps : Set.MapsTo (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J
      {A : Matrix (Fin n) (Fin n) ℝ | IsUnit A} :=
    fun t _ ↦ (X t).isUnit
  have hinv : ContDiffOn ℝ m (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)⁻¹) J :=
    Matrix.contDiffOn_inv_isUnit.comp hX hmaps
  exact hinv.congr fun t _ ↦ Matrix.coe_units_inv (X t)

private theorem continuousOn_coe_inv_generalLinearGroup {n : ℕ} {J : Set ℝ}
    {X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hX : ContinuousOn (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J) :
    ContinuousOn
      (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
      J :=
  contDiffOn_zero.mp (contDiffOn_coe_inv_generalLinearGroup (contDiffOn_zero.mpr hX))

private theorem contDiffOn_mulVec {m p : ℕ} {J : Set ℝ} {k : WithTop ℕ∞}
    {A : ℝ → Matrix (Fin m) (Fin p) ℝ} {v : ℝ → Fin p → ℝ}
    (hA : ContDiffOn ℝ k A J) (hv : ContDiffOn ℝ k v J) :
    ContDiffOn ℝ k (fun t ↦ A t *ᵥ v t) J := by
  rw [contDiffOn_pi]
  intro i
  have hsum : ContDiffOn ℝ k (fun t ↦ ∑ j : Fin p, A t i j * v t j) J :=
    ContDiffOn.sum fun j _ ↦
      (contDiffOn_matrix_iff.mp hA i j).mul (contDiffOn_pi.mp hv j)
  exact hsum.congr fun t _ ↦ by simp [Matrix.mulVec, dotProduct]

private theorem continuousOn_mulVec {m p : ℕ} {J : Set ℝ}
    {A : ℝ → Matrix (Fin m) (Fin p) ℝ} {v : ℝ → Fin p → ℝ}
    (hA : ContinuousOn A J) (hv : ContinuousOn v J) :
    ContinuousOn (fun t ↦ A t *ᵥ v t) J :=
  contDiffOn_zero.mp (contDiffOn_mulVec (contDiffOn_zero.mpr hA) (contDiffOn_zero.mpr hv))

private theorem hasDerivWithinAt_matrix_entry {m p : ℕ} {S : Set ℝ}
    {A : ℝ → Matrix (Fin m) (Fin p) ℝ} {A' : Matrix (Fin m) (Fin p) ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' S t) (i : Fin m) (j : Fin p) :
    HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) S t := by
  let P : Matrix (Fin m) (Fin p) ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj j).comp
      ((LinearMap.proj i).comp (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)).toContinuousLinearMap
  exact P.hasFDerivAt.comp_hasDerivWithinAt t hA

private theorem hasDerivWithinAt_mulVec {m p : ℕ} {S : Set ℝ}
    {A : ℝ → Matrix (Fin m) (Fin p) ℝ} {A' : Matrix (Fin m) (Fin p) ℝ}
    {v : ℝ → Fin p → ℝ} {v' : Fin p → ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' S t) (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ v τ) (A' *ᵥ v t + A t *ᵥ v') S t := by
  have hcoord : ∀ i : Fin m,
      HasDerivWithinAt (fun τ ↦ (A τ *ᵥ v τ) i) ((A' *ᵥ v t + A t *ᵥ v') i) S t := by
    intro i
    have hsum : HasDerivWithinAt (fun τ ↦ ∑ j : Fin p, A τ i j * v τ j)
        (∑ j : Fin p, (A' i j * v t j + A t i j * v' j)) S t := by
      refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      have hAj := hasDerivWithinAt_matrix_entry hA i j
      let Qj : (Fin p → ℝ) →L[ℝ] ℝ := (LinearMap.proj j).toContinuousLinearMap
      have hvj : HasDerivWithinAt (fun τ ↦ v τ j) (v' j) S t :=
        Qj.hasFDerivAt.comp_hasDerivWithinAt t hv
      exact (hAj.smul hvj).congr_deriv (by simp only [smul_eq_mul]; ring)
    have hderiv_i :
        (∑ j : Fin p, (A' i j * v t j + A t i j * v' j)) = (A' *ᵥ v t + A t *ᵥ v') i := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    have hfun_i : ∀ τ : ℝ, (A τ *ᵥ v τ) i = ∑ j : Fin p, A τ i j * v τ j :=
      fun τ ↦ by simp [Matrix.mulVec, dotProduct]
    exact (hsum.congr_deriv hderiv_i).congr (fun τ _ ↦ hfun_i τ) (hfun_i t)
  let e : Fin m → Fin m → ℝ := fun i ↦ Pi.single i (1 : ℝ)
  have hvec : HasDerivWithinAt
      (fun τ ↦ ∑ i : Fin m, (A τ *ᵥ v τ) i • e i)
      (∑ i : Fin m, (A' *ᵥ v t + A t *ᵥ v') i • e i) S t := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    exact ((hcoord i).smul (hasDerivWithinAt_const t S (e i))).congr_deriv (by simp)
  have hfun_v : ∀ w : Fin m → ℝ, w = ∑ i : Fin m, w i • e i := by
    intro w
    ext k
    simp [e, Pi.single_apply]
  exact (hvec.congr_deriv (hfun_v _).symm).congr (fun τ _ ↦ hfun_v _) (hfun_v _)

private theorem differentiableOn_mulVec {m p : ℕ} {J : Set ℝ}
    {A : ℝ → Matrix (Fin m) (Fin p) ℝ} {v : ℝ → Fin p → ℝ}
    (hA : DifferentiableOn ℝ A J) (hv : DifferentiableOn ℝ v J) :
    DifferentiableOn ℝ (fun t ↦ A t *ᵥ v t) J :=
  fun t ht ↦ (hasDerivWithinAt_mulVec (hA t ht).hasDerivWithinAt
    (hv t ht).hasDerivWithinAt).differentiableWithinAt

private theorem exists_Icc_subset_mem_nhdsWithin {J : Set ℝ} (hJ : J.OrdConnected)
    (hJn : J.Nontrivial) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∃ p q : ℝ, p < q ∧ Icc p q ⊆ J ∧ t₀ ∈ Icc p q ∧ t ∈ Icc p q ∧
      Icc p q ∈ nhdsWithin t J := by
  by_cases hL : ∃ l ∈ J, l < t
  · obtain ⟨l, hlJ, hlt⟩ := hL
    set p : ℝ := min l t₀
    have hpJ : p ∈ J := by
      dsimp only [p]
      rcases min_choice l t₀ with hp | hp <;> rwa [hp]
    have hpt : p < t := lt_of_le_of_lt (min_le_left l t₀) hlt
    have hpt₀ : p ≤ t₀ := min_le_right l t₀
    by_cases hR : ∃ r ∈ J, t < r
    · obtain ⟨r, hrJ, htr⟩ := hR
      set q : ℝ := max r t₀
      have hqJ : q ∈ J := by
        dsimp only [q]
        rcases max_choice r t₀ with hq | hq <;> rwa [hq]
      have htq : t < q := lt_of_lt_of_le htr (le_max_left r t₀)
      have ht₀q : t₀ ≤ q := le_max_right r t₀
      refine ⟨p, q, hpt.trans htq, hJ.out hpJ hqJ, ⟨hpt₀, ht₀q⟩, ⟨hpt.le, htq.le⟩, ?_⟩
      exact nhdsWithin_le_nhds (Icc_mem_nhds hpt htq)
    · push Not at hR
      refine ⟨p, t, hpt, hJ.out hpJ ht, ⟨hpt₀, hR t₀ ht₀⟩, ⟨hpt.le, le_rfl⟩, ?_⟩
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi p, Ioi_mem_nhds hpt, fun x ⟨hxU, hxJ⟩ ↦ ⟨hxU.le, hR x hxJ⟩⟩
  · push Not at hL
    by_cases hR : ∃ r ∈ J, t < r
    · obtain ⟨r, hrJ, htr⟩ := hR
      set q : ℝ := max r t₀
      have hqJ : q ∈ J := by
        dsimp only [q]
        rcases max_choice r t₀ with hq | hq <;> rwa [hq]
      have htq : t < q := lt_of_lt_of_le htr (le_max_left r t₀)
      have ht₀q : t₀ ≤ q := le_max_right r t₀
      refine ⟨t, q, htq, hJ.out ht hqJ, ⟨hL t₀ ht₀, ht₀q⟩, ⟨le_rfl, htq.le⟩, ?_⟩
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio q, Iio_mem_nhds htq, fun x ⟨hxU, hxJ⟩ ↦ ⟨hL x hxJ, hxU.le⟩⟩
    · push Not at hR
      obtain ⟨y, hyJ, hyt⟩ := hJn.exists_ne t
      exact False.elim (hyt (le_antisymm (hR y hyJ) (hL y hyJ)))

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {f : ℝ → E} (hf : ContinuousOn f J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun τ ↦ ∫ u in s..τ, f u) (f t) J t := by
  obtain ⟨p, q, hpq, hsub, hs_pq, ht_pq, hnhds⟩ :=
    exists_Icc_subset_mem_nhdsWithin hJ hJn hs ht
  let g : ℝ → E := TauCeti.extendIcc p q hpq.le f
  have hg_cont : Continuous g :=
    TauCeti.continuous_extendIcc_of_continuousOn hpq.le (hf.mono hsub)
  have hd_glob : HasDerivAt (fun τ ↦ ∫ u in s..τ, g u) (f t) t := by
    simpa only [g, TauCeti.extendIcc_of_mem hpq.le f ht_pq] using
      (hg_cont.integral_hasStrictDerivAt s t).hasDerivAt
  have heq : EqOn (fun τ ↦ ∫ u in s..τ, f u) (fun τ ↦ ∫ u in s..τ, g u) (Icc p q) := by
    intro τ hτ
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_pq : u ∈ Icc p q := ordConnected_Icc.uIcc_subset hs_pq hτ hu
    exact (TauCeti.extendIcc_of_mem hpq.le f hu_pq).symm
  have hd_pq : HasDerivWithinAt (fun τ ↦ ∫ u in s..τ, f u) (f t) (Icc p q) t :=
    hd_glob.hasDerivWithinAt.congr heq (heq ht_pq)
  exact hd_pq.mono_of_mem_nhdsWithin hnhds

end PrivateHelpers

/-! ### Duhamel factorization and fundamental matrix / inhomogeneous ODE theorems -/

/-- On an order-connected interval $J \subset \mathbb{R}$ where $X$ and $b$ are continuous, the
Duhamel integral $a(t, s)$ factors as $X(t) \int_s^t X(\tau)^{-1} b(\tau)\,d\tau$. -/
theorem odeParticularTerm_eq_mulVec_integral {n : ℕ} {J : Set ℝ} (hJ : J.OrdConnected)
    {X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ} {b : ℝ → Fin n → ℝ}
    (hX : ContinuousOn (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J)
    (hb : ContinuousOn b J) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    odeParticularTerm X b t s =
      (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        ∫ τ in s..t,
          (((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            b τ := by
  have hXinv : ContinuousOn
      (fun τ ↦ (((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J :=
    continuousOn_coe_inv_generalLinearGroup hX
  have hg_cont : ContinuousOn
      (fun τ ↦ (((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        b τ) (uIcc s t) :=
    (continuousOn_mulVec hXinv hb).mono (hJ.uIcc_subset hs ht)
  have hint : IntervalIntegrable
      (fun τ ↦ (((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        b τ) MeasureTheory.volume s t :=
    hg_cont.intervalIntegrable
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (Matrix.mulVecLin (X t : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap
  have hcomm := L.intervalIntegral_comp_comm hint
  rw [odeParticularTerm_def]
  have hcongr :
      (∫ τ in s..t, (odeTransitionMatrix X t τ : Matrix (Fin n) (Fin n) ℝ) *ᵥ b τ) =
        ∫ τ in s..t, L
          ((((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ b τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      simp [L, coe_odeTransitionMatrix, Matrix.mulVec_mulVec]
  rw [hcongr, hcomm]
  rfl

/-- Global linear ODE theorem on any nondegenerate order-connected interval
$J \subset \mathbb{R}$: for $C^k$ maps $B : \mathbb{R} \to \mathrm{M}(n \times n, \mathbb{R})$ and
$b : \mathbb{R} \to \mathbb{R}^n$ on $J$, there exists a fundamental matrix path
$X : \mathbb{R} \to \mathrm{GL}(n, \mathbb{R})$ whose matrix entries and inverse entries are
$C^{k+1}$ on $J$, satisfying $X'(t) = B(t) X(t)$ on $J$, such that for all $s \in J$ and
$\lambda_0 \in \mathbb{R}^n$ the variation-of-constants curve `odeInhomSolution X b s lam₀` is
$C^{k+1}$ on $J$ and is the unique differentiable solution on $J$ of
$\lambda'(t) = B(t)\lambda(t) + b(t)$ with $\lambda(s) = \lambda_0$. -/
theorem exists_fundamentalMatrix_and_unique_inhomogeneous {n k : ℕ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    {B : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ}
    (hB : ContDiffOn ℝ k B J) (hb : ContDiffOn ℝ k b J) :
    ∃ X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ,
      ContDiffOn ℝ ((k : ℕ) + 1) (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J ∧
      ContDiffOn ℝ ((k : ℕ) + 1)
        (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J ∧
      (∀ t ∈ J,
        derivWithin (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J t =
          B t * (X t : Matrix (Fin n) (Fin n) ℝ)) ∧
      ∀ s ∈ J, ∀ lam₀ : Fin n → ℝ,
        ContDiffOn ℝ ((k : ℕ) + 1) (odeInhomSolution X b s lam₀) J ∧
        odeInhomSolution X b s lam₀ s = lam₀ ∧
        (∀ t ∈ J,
          derivWithin (odeInhomSolution X b s lam₀) J t =
            B t *ᵥ odeInhomSolution X b s lam₀ t + b t) ∧
        ∀ μ : ℝ → Fin n → ℝ,
          DifferentiableOn ℝ μ J →
          μ s = lam₀ →
          (∀ t ∈ J, derivWithin μ J t = B t *ᵥ μ t + b t) →
          Set.EqOn μ (odeInhomSolution X b s lam₀) J := by
  classical
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  have hB_cont : ContinuousOn B J := hB.continuousOn
  obtain ⟨t₀, ht₀⟩ := hJn.nonempty
  let X_mat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    if t ∈ J then
      TauCeti.linearPropagator (TauCeti.extendIcc (min t₀ t) (max t₀ t) min_le_max B) t t₀
    else 1
  have hX_unit : ∀ t : ℝ, IsUnit (X_mat t) := by
    intro t
    dsimp only [X_mat]
    split_ifs with ht
    · have hsub : Icc (min t₀ t) (max t₀ t) ⊆ J := hJ.uIcc_subset ht₀ ht
      have hBt : Continuous (TauCeti.extendIcc (min t₀ t) (max t₀ t) min_le_max B) :=
        TauCeti.continuous_extendIcc_of_continuousOn min_le_max (hB_cont.mono hsub)
      exact TauCeti.isUnit_linearPropagator hBt t t₀
    · exact isUnit_one
  let X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ := fun t ↦ (hX_unit t).unit
  have hX_coe : (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) = X_mat :=
    funext fun t ↦ (hX_unit t).unit_spec
  have hX_eq_pq : ∀ {p q : ℝ} (hpq : p ≤ q), Icc p q ⊆ J → t₀ ∈ Icc p q →
      ∀ τ ∈ Icc p q, X_mat τ = TauCeti.linearPropagator (TauCeti.extendIcc p q hpq B) τ t₀ := by
    intro p q hpq hsub ht₀_pq τ hτ_pq
    have hτJ : τ ∈ J := hsub hτ_pq
    have hXτ : X_mat τ =
        TauCeti.linearPropagator (TauCeti.extendIcc (min t₀ τ) (max t₀ τ) min_le_max B) τ t₀ := by
      simp [X_mat, hτJ]
    rw [hXτ]
    have hsub_u : uIcc t₀ τ ⊆ Icc p q := ordConnected_Icc.uIcc_subset ht₀_pq hτ_pq
    have hBp : Continuous (TauCeti.extendIcc p q hpq B) :=
      TauCeti.continuous_extendIcc_of_continuousOn hpq (hB_cont.mono hsub)
    have hBτ : Continuous (TauCeti.extendIcc (min t₀ τ) (max t₀ τ) min_le_max B) :=
      TauCeti.continuous_extendIcc_of_continuousOn min_le_max
        (hB_cont.mono (hsub_u.trans hsub))
    have hdiff := TauCeti.linearPropagator_sub_linearPropagator hBp hBτ τ t₀
    have hint0 :
        (∫ r in t₀..τ,
          TauCeti.linearPropagator (TauCeti.extendIcc p q hpq B) τ r *
            (TauCeti.extendIcc (min t₀ τ) (max t₀ τ) min_le_max B r -
              TauCeti.extendIcc p q hpq B r) *
            TauCeti.linearPropagator
              (TauCeti.extendIcc (min t₀ τ) (max t₀ τ) min_le_max B) r t₀) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ ?_).trans
        intervalIntegral.integral_zero
      have hr_u : r ∈ Icc (min t₀ τ) (max t₀ τ) := hr
      rw [TauCeti.extendIcc_of_mem min_le_max B hr_u,
        TauCeti.extendIcc_of_mem hpq B (hsub_u hr_u), sub_self, mul_zero, zero_mul]
    exact sub_eq_zero.mp (hdiff.trans hint0)
  have hX_hasDeriv : ∀ t ∈ J, HasDerivWithinAt X_mat (B t * X_mat t) J t := by
    intro t ht
    obtain ⟨p, q, hpq, hsub, ht₀_pq, ht_pq, hnhds⟩ :=
      exists_Icc_subset_mem_nhdsWithin hJ hJn ht₀ ht
    have heq : EqOn X_mat (fun τ ↦ TauCeti.linearPropagator (TauCeti.extendIcc p q hpq.le B) τ t₀)
        (Icc p q) :=
      fun τ hτ ↦ hX_eq_pq hpq.le hsub ht₀_pq τ hτ
    have hd_pq : HasDerivWithinAt
        (fun τ ↦ TauCeti.linearPropagator (TauCeti.extendIcc p q hpq.le B) τ t₀)
        (B t * X_mat t) (Icc p q) t := by
      rw [heq ht_pq]
      exact TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_left hpq.le
        (hB_cont.mono hsub) ht_pq t₀
    exact (hd_pq.congr heq (heq ht_pq)).mono_of_mem_nhdsWithin hnhds
  have hX_diff : DifferentiableOn ℝ X_mat J :=
    fun t ht ↦ (hX_hasDeriv t ht).differentiableWithinAt
  have hX_deriv : ∀ t ∈ J, derivWithin X_mat J t = B t * X_mat t :=
    fun t ht ↦ (hX_hasDeriv t ht).derivWithin (hu t ht)
  have hX_boot : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ ((m : ℕ) + 1) X_mat J := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [contDiffOn_succ_iff_derivWithin hu]
      have hmul0 : ContDiffOn ℝ (0 : ℕ) (fun t ↦ B t * X_mat t) J :=
        (contDiffOn_zero.mpr hB_cont).mul (contDiffOn_zero.mpr hX_diff.continuousOn)
      exact ⟨hX_diff, fun h ↦ by simp at h, hmul0.congr hX_deriv⟩
    | succ m ih =>
      intro hm
      have hXm : ContDiffOn ℝ ((m : ℕ) + 1) X_mat J := ih (Nat.le_of_succ_le hm)
      have hBm : ContDiffOn ℝ ((m : ℕ) + 1) B J :=
        hB.of_le (by exact_mod_cast hm)
      rw [contDiffOn_succ_iff_derivWithin hu]
      refine ⟨hX_diff, fun h ↦ by simp at h, ?_⟩
      have hcast : (((m + 1 : ℕ) : WithTop ℕ∞)) = (m : ℕ) + 1 := by norm_cast
      rw [hcast]
      exact (hBm.mul hXm).congr hX_deriv
  have hX_ck1 : ContDiffOn ℝ ((k : ℕ) + 1) (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J := by
    rw [hX_coe]
    exact hX_boot k le_rfl
  have hXinv_ck1 : ContDiffOn ℝ ((k : ℕ) + 1)
      (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J :=
    contDiffOn_coe_inv_generalLinearGroup hX_ck1
  have hX_hasDeriv' : ∀ t ∈ J,
      HasDerivWithinAt (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ))
        (B t * (X t : Matrix (Fin n) (Fin n) ℝ)) J t := by
    rw [hX_coe]
    exact hX_hasDeriv
  have hX_deriv' : ∀ t ∈ J,
      derivWithin (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J t =
        B t * (X t : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hX_coe]
    exact hX_deriv
  refine ⟨X, hX_ck1, hXinv_ck1, hX_deriv', fun s hs lam₀ ↦ ?_⟩
  let g : ℝ → Fin n → ℝ :=
    fun τ ↦ (((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ b τ
  have hXinv_ck : ContDiffOn ℝ k
      (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J :=
    hXinv_ck1.of_le (by exact_mod_cast Nat.le_succ k)
  have hg_ck : ContDiffOn ℝ k g J := contDiffOn_mulVec hXinv_ck hb
  let G : ℝ → Fin n → ℝ := fun t ↦ ∫ τ in s..t, g τ
  have hG_hasDeriv : ∀ t ∈ J, HasDerivWithinAt G (g t) J t :=
    fun t ht ↦ hasDerivWithinAt_intervalIntegral_of_continuousOn hJ hJn hg_ck.continuousOn hs ht
  have hG_ck1 : ContDiffOn ℝ ((k : ℕ) + 1) G J := by
    rw [contDiffOn_succ_iff_derivWithin hu]
    exact ⟨fun t ht ↦ (hG_hasDeriv t ht).differentiableWithinAt, fun h ↦ by simp at h,
      hg_ck.congr fun t ht ↦ (hG_hasDeriv t ht).derivWithin (hu t ht)⟩
  let w : ℝ → Fin n → ℝ :=
    fun t ↦ (((X s)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      lam₀ + G t
  have hw_ck1 : ContDiffOn ℝ ((k : ℕ) + 1) w J := contDiffOn_const.add hG_ck1
  have hsol_eq : EqOn (odeInhomSolution X b s lam₀)
      (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ w t) J := by
    intro t ht
    dsimp only [w]
    rw [odeInhomSolution_apply,
      odeParticularTerm_eq_mulVec_integral hJ hX_ck1.continuousOn hb.continuousOn ht hs,
      coe_odeTransitionMatrix, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hsol_ck1 : ContDiffOn ℝ ((k : ℕ) + 1) (odeInhomSolution X b s lam₀) J :=
    (contDiffOn_mulVec hX_ck1 hw_ck1).congr hsol_eq
  have hsol_hasDeriv : ∀ t ∈ J,
      HasDerivWithinAt (odeInhomSolution X b s lam₀)
        (B t *ᵥ odeInhomSolution X b s lam₀ t + b t) J t := by
    intro t ht
    have hw_hd : HasDerivWithinAt w (g t) J t :=
      (hG_hasDeriv t ht).const_add _
    have hprod_hd : HasDerivWithinAt (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ) *ᵥ w τ)
        ((B t * (X t : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w t +
          (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ g t) J t :=
      hasDerivWithinAt_mulVec (hX_hasDeriv' t ht) hw_hd
    have hcancel : (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ g t = b t := by
      dsimp only [g]
      rw [Matrix.mulVec_mulVec, Units.mul_inv (X t), Matrix.one_mulVec]
    have hsol_t : odeInhomSolution X b s lam₀ t = (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ w t :=
      hsol_eq ht
    have hval :
        (B t * (X t : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w t +
            (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ g t =
          B t *ᵥ odeInhomSolution X b s lam₀ t + b t := by
      rw [hcancel, ← Matrix.mulVec_mulVec, ← hsol_t]
    exact (hprod_hd.congr_deriv hval).congr hsol_eq (hsol_eq ht)
  have hsol_deriv : ∀ t ∈ J,
      derivWithin (odeInhomSolution X b s lam₀) J t =
        B t *ᵥ odeInhomSolution X b s lam₀ t + b t :=
    fun t ht ↦ (hsol_hasDeriv t ht).derivWithin (hu t ht)
  refine ⟨hsol_ck1, odeInhomSolution_self X b s lam₀, hsol_deriv, ?_⟩
  intro μ hμ_diff hμ_s hμ_ode
  let δ : ℝ → Fin n → ℝ := fun t ↦ μ t - odeInhomSolution X b s lam₀ t
  let Z : ℝ → Fin n → ℝ :=
    fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ δ t
  have hXinv_diff : DifferentiableOn ℝ
      (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J :=
    hXinv_ck1.differentiableOn (by simp)
  have hδ_diff : DifferentiableOn ℝ δ J :=
    hμ_diff.sub fun t ht ↦ (hsol_hasDeriv t ht).differentiableWithinAt
  have hZ_diff : DifferentiableOn ℝ Z J :=
    differentiableOn_mulVec hXinv_diff hδ_diff
  have hδ_eq_XZ : ∀ τ : ℝ, δ τ = (X τ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Z τ := by
    intro τ
    dsimp only [Z]
    rw [Matrix.mulVec_mulVec, Units.mul_inv (X τ), Matrix.one_mulVec]
  have hZ_deriv_zero : ∀ t ∈ J, derivWithin Z J t = 0 := by
    intro t ht
    have hμ_hd : HasDerivWithinAt μ (B t *ᵥ μ t + b t) J t := by
      rw [← hμ_ode t ht]
      exact (hμ_diff t ht).hasDerivWithinAt
    have hδ_hd1 : HasDerivWithinAt δ (B t *ᵥ δ t) J t := by
      refine (hμ_hd.sub (hsol_hasDeriv t ht)).congr_deriv ?_
      simp only [δ, Matrix.mulVec_sub]
      abel
    have hδ_hd2 : HasDerivWithinAt δ
        (B t *ᵥ δ t + (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t) J t := by
      have hprod := hasDerivWithinAt_mulVec (hX_hasDeriv' t ht) (hZ_diff t ht).hasDerivWithinAt
      have halg :
          (B t * (X t : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Z t +
              (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t =
            B t *ᵥ δ t + (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t := by
        rw [← Matrix.mulVec_mulVec, ← hδ_eq_XZ t]
      exact (hprod.congr_deriv halg).congr (fun τ _ ↦ hδ_eq_XZ τ) (hδ_eq_XZ t)
    have heq_d :
        B t *ᵥ δ t + (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t = B t *ᵥ δ t :=
      (hδ_hd2.derivWithin (hu t ht)).symm.trans (hδ_hd1.derivWithin (hu t ht))
    have hXZ0 : (X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t = 0 := by
      rw [← add_sub_cancel_left (B t *ᵥ δ t)
        ((X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t), heq_d, sub_self]
    calc
      derivWithin Z J t = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t :=
        (Matrix.one_mulVec _).symm
      _ = ((((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            (X t : Matrix (Fin n) (Fin n) ℝ)) *ᵥ derivWithin Z J t := by
        rw [Units.inv_mul (X t)]
      _ = (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            ((X t : Matrix (Fin n) (Fin n) ℝ) *ᵥ derivWithin Z J t) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hXZ0, Matrix.mulVec_zero]
  have hZ_fderiv : ∀ t ∈ J, fderivWithin ℝ Z J t = 0 := by
    intro t ht
    ext1
    simp [fderivWithin_derivWithin, hZ_deriv_zero t ht]
  have hZ_s : Z s = 0 := by
    simp [Z, δ, hμ_s]
  intro t ht
  have hZt : Z t = 0 :=
    (hJ.convex.is_const_of_fderivWithin_eq_zero hZ_diff hZ_fderiv ht hs).trans hZ_s
  have hδt : δ t = 0 := by
    rw [hδ_eq_XZ t, hZt, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hδt

/-- Open-interval global linear ODE theorem: for an open order-connected interval
$J \subset \mathbb{R}$ and $C^k$ maps $B : \mathbb{R} \to \mathrm{M}(n \times n, \mathbb{R})$ and
$b : \mathbb{R} \to \mathbb{R}^n$ on $J$, there exists a $C^{k+1}$ fundamental matrix path
$X : \mathbb{R} \to \mathrm{GL}(n, \mathbb{R})$ satisfying $X'(t) = B(t) X(t)$ on $J$ such that
for all $s \in J$ and $\lambda_0 \in \mathbb{R}^n$, `odeInhomSolution X b s lam₀` is $C^{k+1}$ on
$J$ and is the unique differentiable solution on $J$ of $\lambda'(t) = B(t)\lambda(t) + b(t)$ with
$\lambda(s) = \lambda_0$. -/
theorem exists_fundamentalMatrix_and_unique_inhomogeneous_isOpen {n k : ℕ} {J : Set ℝ}
    (hJopen : IsOpen J) (hJ : J.OrdConnected)
    {B : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ}
    (hB : ContDiffOn ℝ k B J) (hb : ContDiffOn ℝ k b J) :
    ∃ X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ,
      ContDiffOn ℝ ((k : ℕ) + 1) (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J ∧
      ContDiffOn ℝ ((k : ℕ) + 1)
        (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J ∧
      (∀ t ∈ J,
        deriv (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) t =
          B t * (X t : Matrix (Fin n) (Fin n) ℝ)) ∧
      ∀ s ∈ J, ∀ lam₀ : Fin n → ℝ,
        ContDiffOn ℝ ((k : ℕ) + 1) (odeInhomSolution X b s lam₀) J ∧
        odeInhomSolution X b s lam₀ s = lam₀ ∧
        (∀ t ∈ J,
          deriv (odeInhomSolution X b s lam₀) t =
            B t *ᵥ odeInhomSolution X b s lam₀ t + b t) ∧
        ∀ μ : ℝ → Fin n → ℝ,
          DifferentiableOn ℝ μ J →
          μ s = lam₀ →
          (∀ t ∈ J, deriv μ t = B t *ᵥ μ t + b t) →
          Set.EqOn μ (odeInhomSolution X b s lam₀) J := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ ↦ 1, ?_, ?_, ?_, ?_⟩ <;> simp
  · have hJn : J.Nontrivial := nontrivial_of_isOpen_nonempty hJopen hne
    obtain ⟨X, hX, hXinv, hXderiv, hinhom⟩ :=
      exists_fundamentalMatrix_and_unique_inhomogeneous hJ hJn hB hb
    refine ⟨X, hX, hXinv, ?_, fun s hs lam₀ ↦ ?_⟩
    · intro t ht
      exact (derivWithin_of_isOpen hJopen ht).symm.trans (hXderiv t ht)
    · obtain ⟨hck, hinit, hsol_deriv, huniq⟩ := hinhom s hs lam₀
      refine ⟨hck, hinit, ?_, ?_⟩
      · intro t ht
        exact (derivWithin_of_isOpen hJopen ht).symm.trans (hsol_deriv t ht)
      · intro μ hμ_diff hμ_s hμ_ode
        refine huniq μ hμ_diff hμ_s fun t ht ↦ ?_
        exact (derivWithin_of_isOpen hJopen ht).trans (hμ_ode t ht)

/-! ### Initial-time regularity of the Duhamel particular integral -/

/-- If $X : \mathbb{R} \to \mathrm{GL}(n, \mathbb{R})$ and $b : \mathbb{R} \to \mathbb{R}^n$ are
$C^m$ on a nondegenerate order-connected interval $J \subset \mathbb{R}$, then for every fixed
target time $s \in J$ the map $t \mapsto a(s, t) = \int_t^s A(s, \tau) b(\tau)\,d\tau$ is
$C^{m+1}$ on $J$. -/
theorem contDiffOn_succ_odeParticularTerm_right {n m : ℕ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    {X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ} {b : ℝ → Fin n → ℝ}
    (hX : ContDiffOn ℝ m (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J)
    (hb : ContDiffOn ℝ m b J) {s : ℝ} (hs : s ∈ J) :
    ContDiffOn ℝ ((m : ℕ) + 1) (fun t ↦ odeParticularTerm X b s t) J := by
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  have hXinv : ContDiffOn ℝ m
      (fun t ↦ (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J :=
    contDiffOn_coe_inv_generalLinearGroup hX
  let g : ℝ → Fin n → ℝ :=
    fun τ ↦ (((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ b τ
  have hg_cm : ContDiffOn ℝ m g J := contDiffOn_mulVec hXinv hb
  let G : ℝ → Fin n → ℝ := fun t ↦ ∫ τ in s..t, g τ
  have hG_hd : ∀ t ∈ J, HasDerivWithinAt G (g t) J t :=
    fun t ht ↦ hasDerivWithinAt_intervalIntegral_of_continuousOn hJ hJn hg_cm.continuousOn hs ht
  have hG_cm1 : ContDiffOn ℝ ((m : ℕ) + 1) G J := by
    rw [contDiffOn_succ_iff_derivWithin hu]
    exact ⟨fun t ht ↦ (hG_hd t ht).differentiableWithinAt, fun h ↦ by simp at h,
      hg_cm.congr fun t ht ↦ (hG_hd t ht).derivWithin (hu t ht)⟩
  have heq : EqOn (fun t ↦ odeParticularTerm X b s t)
      (fun t ↦ -((X s : Matrix (Fin n) (Fin n) ℝ) *ᵥ G t)) J := by
    intro t ht
    dsimp only
    rw [odeParticularTerm_eq_mulVec_integral hJ hX.continuousOn hb.continuousOn hs ht,
      intervalIntegral.integral_symm, Matrix.mulVec_neg]
  exact (contDiffOn_mulVec contDiffOn_const hG_cm1).neg.congr heq

/-- If $X : \mathbb{R} \to \mathrm{GL}(n, \mathbb{R})$ and $b : \mathbb{R} \to \mathbb{R}^n$ are
$C^1$ on a nondegenerate order-connected interval $J \subset \mathbb{R}$, then for every fixed
$s \in J$ the map $t \mapsto a(s, t)$ is $C^2$ on $J$. -/
theorem contDiffOn_two_odeParticularTerm_right {n : ℕ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    {X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ} {b : ℝ → Fin n → ℝ}
    (hX : ContDiffOn ℝ 1 (fun t ↦ (X t : Matrix (Fin n) (Fin n) ℝ)) J)
    (hb : ContDiffOn ℝ 1 b J) {s : ℝ} (hs : s ∈ J) :
    ContDiffOn ℝ 2 (fun t ↦ odeParticularTerm X b s t) J := by
  have h := contDiffOn_succ_odeParticularTerm_right (m := 1) hJ hJn hX hb hs
  norm_num at h
  exact h

end Papers.arxiv_2510_10247
