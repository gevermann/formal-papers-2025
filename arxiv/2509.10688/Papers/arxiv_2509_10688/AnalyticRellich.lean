module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.UnitaryPropagator
import PaperLib.Optimization.RobustControl.Rellich.Global
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Real-Analytic Unitary Gauge ODEs and Global Rellich Spectral Decomposition

This module establishes under standard Lean axioms the real-analytic unitary ODE and Hermitian
spectral perturbation engines underlying combined perturbation bounds for Hermitian
eigenstructures and rectangular singular structures:

1. **Entrywise real-analytic matrix paths and linear skew-Hermitian ODE propagators**: algebraic
   and differential closure of `IsEntrywiseAnalytic`, global real-analyticity and unitarity of
   left and right linear skew-Hermitian matrix ODE propagators, and the single-block unitary
   analytic gauge transformation solving `(U(t) P(t))ᴴ d/dt(U(t) P(t)) = Φ(t)`.
2. **Global Kato adiabatic projection transport and Rellich unitary spectral decomposition**: for
   any entrywise real-analytic Hermitian idempotent path `P`, global unitary real-analytic
   intertwining transport `P(t) Q(t) = Q(t) P(t₀)`, and for any entrywise real-analytic Hermitian
   matrix path `H : ℝ → Matrix (Fin d) (Fin d) ℂ` (and in particular `t ↦ A + (t : ℂ) • ΔA`),
   existence of globally real-analytic unitary eigenvectors `U` and real-analytic eigenvalue
   branches `lam` on `ℝ` factoring `H(t) = U(t) * diagonal(lam(t)) * U(t)ᴴ`.

## Main declarations

- `Papers.«arxiv-2509.10688».IsEntrywiseAnalytic`: entrywise real-analyticity of a time-dependent
  complex matrix path on `ℝ`, together with algebraic and derivative closure lemmas.
- `Papers.«arxiv-2509.10688».exists_unitary_analytic_ode_left`,
  `Papers.«arxiv-2509.10688».exists_unitary_analytic_ode_right`: global real-analytic unitary
  solutions of `L'(t) = Ψ(t) L(t)` and `R'(t) = R(t) Φ(t)` for skew-Hermitian real-analytic
  generators.
- `Papers.«arxiv-2509.10688».exists_unitary_analytic_gauge_single`: unitary real-analytic gauge
  transform `P(t)` achieving `(U(t) P(t))ᴴ d/dt(U(t) P(t)) = Φ(t)` for an isometric real-analytic
  frame `U(t)`.
- `Papers.«arxiv-2509.10688».exists_kato_projection_transport`: global real-analytic unitary Kato
  adiabatic commutator transport intertwining an entrywise real-analytic Hermitian projector path.
- `Papers.«arxiv-2509.10688».exists_rellich_unitary_spectral`,
  `Papers.«arxiv-2509.10688».exists_rellich_unitary_spectral_affine`: global Rellich real-analytic
  unitary spectral decomposition on `ℝ`.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 2 (lines 346–428):
  skew-Hermitian unitary analytic ODE gauge construction and Rellich real-analytic Hermitian
  spectral factorization.
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set
open scoped Matrix Topology InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2509_10688

/-! ### 1. Entrywise Real-Analytic Matrix Paths -/

/-- Entrywise real-analyticity of a time-dependent complex matrix family `M : ℝ → Matrix m n ℂ`
across the entire real line `Set.univ`. -/
def IsEntrywiseAnalytic {m n : Type*} (M : ℝ → Matrix m n ℂ) : Prop :=
  ∀ i j, AnalyticOnNhd ℝ (fun t ↦ M t i j) Set.univ

/-- Unfolding lemma for `IsEntrywiseAnalytic`. -/
theorem isEntrywiseAnalytic_def {m n : Type*} (M : ℝ → Matrix m n ℂ) :
    IsEntrywiseAnalytic M ↔ ∀ i j, AnalyticOnNhd ℝ (fun t ↦ M t i j) Set.univ :=
  Iff.rfl

/-- Pointwise `AnalyticAt` extraction from `IsEntrywiseAnalytic`. -/
theorem IsEntrywiseAnalytic.analyticAt {m n : Type*} {M : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) (i : m) (j : n) (t : ℝ) :
    AnalyticAt ℝ (fun s ↦ M s i j) t :=
  hM i j t trivial

/-- Constant matrix paths are entrywise real-analytic. -/
theorem isEntrywiseAnalytic_const {m n : Type*} (A : Matrix m n ℂ) :
    IsEntrywiseAnalytic (fun _ ↦ A) :=
  fun _ _ _ _ ↦ analyticAt_const

/-- Sum of two entrywise real-analytic matrix paths is entrywise real-analytic. -/
theorem isEntrywiseAnalytic_add {m n : Type*} {M N : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) (hN : IsEntrywiseAnalytic N) :
    IsEntrywiseAnalytic (fun t ↦ M t + N t) :=
  fun i j t _ ↦ (hM.analyticAt i j t).add (hN.analyticAt i j t)

/-- Difference of two entrywise real-analytic matrix paths is entrywise real-analytic. -/
theorem isEntrywiseAnalytic_sub {m n : Type*} {M N : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) (hN : IsEntrywiseAnalytic N) :
    IsEntrywiseAnalytic (fun t ↦ M t - N t) :=
  fun i j t _ ↦ (hM.analyticAt i j t).sub (hN.analyticAt i j t)

/-- Negation of an entrywise real-analytic matrix path is entrywise real-analytic. -/
theorem isEntrywiseAnalytic_neg {m n : Type*} {M : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) :
    IsEntrywiseAnalytic (fun t ↦ -M t) :=
  fun i j t _ ↦ (hM.analyticAt i j t).neg

/-- Conjugate transpose of an entrywise real-analytic matrix path is entrywise real-analytic. -/
theorem isEntrywiseAnalytic_conjTranspose {m n : Type*} {M : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) :
    IsEntrywiseAnalytic (fun t ↦ (M t)ᴴ) :=
  fun i j t _ ↦ (Complex.conjCLE.analyticAt _).comp (hM.analyticAt j i t)

private lemma analyticAt_finset_sum_univ {k : Type*} [Fintype k] {f : k → ℝ → ℂ} {t : ℝ}
    (hf : ∀ l, AnalyticAt ℝ (f l) t) :
    AnalyticAt ℝ (fun s ↦ ∑ l : k, f l s) t :=
  Finset.univ.analyticAt_fun_sum fun l _ ↦ hf l

/-- Product of two entrywise real-analytic matrix paths is entrywise real-analytic. -/
theorem isEntrywiseAnalytic_mul {m k n : Type*} [Fintype k] {M : ℝ → Matrix m k ℂ}
    {N : ℝ → Matrix k n ℂ} (hM : IsEntrywiseAnalytic M) (hN : IsEntrywiseAnalytic N) :
    IsEntrywiseAnalytic (fun t ↦ M t * N t) :=
  fun i j t _ ↦ analyticAt_finset_sum_univ fun l ↦
    (hM.analyticAt i l t).mul (hN.analyticAt l j t)

/-- Affine matrix pencil `t ↦ A + (t : ℂ) • ΔA` is entrywise real-analytic. -/
theorem isEntrywiseAnalytic_affine {m n : Type*} (A ΔA : Matrix m n ℂ) :
    IsEntrywiseAnalytic (fun t ↦ A + (t : ℂ) • ΔA) := fun _ _ t _ ↦
  analyticAt_const.add (((Complex.ofRealCLM.analyticAt t).comp analyticAt_id).mul analyticAt_const)

/-- Every entry of an `IsEntrywiseAnalytic` matrix path is differentiable at every `t : ℝ`. -/
theorem IsEntrywiseAnalytic.differentiableAt {m n : Type*} {M : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) (i : m) (j : n) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ M s i j) t :=
  (hM.analyticAt i j t).differentiableAt

/-- An `IsEntrywiseAnalytic` matrix path is continuous for the product (and operator) topology. -/
theorem IsEntrywiseAnalytic.continuous {m n : Type*} {M : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) :
    Continuous M :=
  continuous_matrix fun i j ↦ (hM i j).continuous

private lemma analyticAt_deriv_of_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) :
    AnalyticAt ℝ (deriv f) t₀ := by
  obtain ⟨p, r, hp⟩ := hf
  have happ := (ContinuousLinearMap.apply ℝ E (1 : ℝ)).comp_hasFPowerSeriesOnBall hp.fderiv
  have hfun : (ContinuousLinearMap.apply ℝ E (1 : ℝ)) ∘ fderiv ℝ f = deriv f := by
    ext t; rfl
  rw [hfun] at happ
  exact happ.analyticAt

/-- Entrywise time derivative of an `IsEntrywiseAnalytic` matrix path is again
`IsEntrywiseAnalytic`. -/
theorem IsEntrywiseAnalytic.deriv {m n : Type*} {M : ℝ → Matrix m n ℂ}
    (hM : IsEntrywiseAnalytic M) :
    IsEntrywiseAnalytic (fun t ↦ Matrix.of fun i j ↦ _root_.deriv (fun s ↦ M s i j) t) :=
  fun i j t _ ↦ analyticAt_deriv_of_analyticAt (hM.analyticAt i j t)

/-! ### 2. Global Real-Analytic Skew-Hermitian Linear Matrix ODEs & Gauge Transform -/

section LinearUnitaryODE

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

private def matrixPiCLE (m n : ℕ) : Matrix (Fin m) (Fin n) ℂ ≃L[ℝ] (Fin m → Fin n → ℂ) where
  toFun A i j := A i j
  invFun f := Matrix.of f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
  continuous_invFun := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)

private lemma analyticAt_matrix_fin_iff {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℂ} {t₀ : ℝ} :
    AnalyticAt ℝ M t₀ ↔ ∀ i j, AnalyticAt ℝ (fun t ↦ M t i j) t₀ := by
  let e := matrixPiCLE m n
  constructor
  · intro hM i j
    have hp : AnalyticAt ℝ (fun t ↦ e (M t)) t₀ :=
      (e.toContinuousLinearMap.analyticAt _).comp hM
    exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hp i) j
  · intro h
    have hp : AnalyticAt ℝ (fun t ↦ fun i j ↦ M t i j) t₀ :=
      AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ h i j
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp hp

private lemma hasDerivAt_matrix_mul_entry {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℂ} {A' : Matrix (Fin m) (Fin k) ℂ}
    {B : ℝ → Matrix (Fin k) (Fin n) ℂ} {B' : Matrix (Fin k) (Fin n) ℂ} {t : ℝ}
    (hA : ∀ i l, HasDerivAt (fun s ↦ A s i l) (A' i l) t)
    (hB : ∀ l j, HasDerivAt (fun s ↦ B s l j) (B' l j) t) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k)))
    fun l _ ↦ (hA i l).mul (hB l j)
  convert hs using 1
  ext s
  simp

/-- **Global real-analytic left unitary ODE propagator**: for any entrywise real-analytic
skew-Hermitian path `Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ` and anchor `t₀ : ℝ`, there exists an
entrywise real-analytic unitary path `L` with `L t₀ = 1` solving `L'(t) = Ψ(t) * L(t)` on `ℝ`. -/
theorem exists_unitary_analytic_ode_left {r : ℕ} {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hΨ : IsEntrywiseAnalytic Ψ) (hskew : ∀ t, (Ψ t)ᴴ = -Ψ t) (t₀ : ℝ) :
    ∃ L : ℝ → Matrix (Fin r) (Fin r) ℂ,
      IsEntrywiseAnalytic L ∧
      L t₀ = 1 ∧
      (∀ t, L t ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
      ∀ t i j, HasDerivAt (fun s ↦ L s i j) ((Ψ t * L t) i j) t := by
  have hΨ_cont : Continuous Ψ := hΨ.continuous
  let Ψ_shift : ℝ → Matrix (Fin r) (Fin r) ℂ := fun u ↦ Ψ (t₀ + u)
  have hΨ_shift_cont : Continuous Ψ_shift := hΨ_cont.comp (continuous_const.add continuous_id)
  have hΨ_shift_skew : ∀ u, (Ψ_shift u)ᴴ = -Ψ_shift u := fun u ↦ hskew (t₀ + u)
  let L : ℝ → Matrix (Fin r) (Fin r) ℂ := fun t ↦ TauCeti.dysonSeriesLeft Ψ_shift (t - t₀)
  have hL_t₀ : L t₀ = 1 := by simp [L]
  have hL_unit : ∀ t, L t ∈ Matrix.unitaryGroup (Fin r) ℂ := fun t ↦
    Matrix.dysonSeriesLeft_mem_unitaryGroup hΨ_shift_cont hΨ_shift_skew (t - t₀)
  have hL_deriv_op : ∀ t, HasDerivAt L (Ψ t * L t) t := fun t ↦ by
    have h1 := TauCeti.hasDerivAt_dysonSeriesLeft hΨ_shift_cont (t - t₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hcomp := h1.scomp t h2
    simpa [L, Ψ_shift, Function.comp_def, one_smul, add_sub_cancel] using hcomp
  have hL_deriv_entry : ∀ t i j, HasDerivAt (fun s ↦ L s i j) ((Ψ t * L t) i j) t := by
    intro t i j
    exact (Matrix.linftyOpEntryCLM (m := Fin r) (k := Fin r) i j).hasFDerivAt.comp_hasDerivAt
      t (hL_deriv_op t)
  have hL_ana : IsEntrywiseAnalytic L := by
    intro i j t₁ _
    let E := ℝ × Matrix (Fin r) (Fin r) ℂ
    let F : E → E := fun z ↦ (1, Ψ z.1 * z.2)
    have hF_ana : ∀ z : E, AnalyticAt ℝ F z := fun z ↦ by
      have hΨ_comp : AnalyticAt ℝ (fun p : E ↦ Ψ p.1) z :=
        (analyticAt_matrix_fin_iff.mpr fun a b ↦ hΨ.analyticAt a b z.1).comp analyticAt_fst
      exact analyticAt_const.prod (hΨ_comp.mul analyticAt_snd)
    let Z₁ : ℝ → E := fun s ↦ (s, L s)
    have hZ₁_deriv : ∀ s, HasDerivAt Z₁ (F (Z₁ s)) s := fun s ↦
      (hasDerivAt_id s).prodMk (hL_deriv_op s)
    obtain ⟨Z₂, hZ₂_ana, _, _, hZ₂_uniq⟩ :=
      ODE.exists_unique_analyticAt_autonomous_ode_cauchy (t₀ := t₁) (z₀ := Z₁ t₁) (hF_ana (Z₁ t₁))
    have hev : Z₁ =ᶠ[𝓝 t₁] Z₂ :=
      hZ₂_uniq Z₁ rfl (Filter.Eventually.of_forall hZ₁_deriv)
    have hL_eq : L =ᶠ[𝓝 t₁] fun s ↦ (Z₂ s).2 := hev.mono fun s hs ↦ congrArg Prod.snd hs
    have hL_mat_ana : AnalyticAt ℝ L t₁ := (analyticAt_snd.comp hZ₂_ana).congr hL_eq.symm
    exact analyticAt_matrix_fin_iff.mp hL_mat_ana i j
  exact ⟨L, hL_ana, hL_t₀, hL_unit, hL_deriv_entry⟩

/-- **Global real-analytic right unitary ODE propagator**: for any entrywise real-analytic
skew-Hermitian path `Φ : ℝ → Matrix (Fin r) (Fin r) ℂ` and anchor `t₀ : ℝ`, there exists an
entrywise real-analytic unitary path `R` with `R t₀ = 1` solving `R'(t) = R(t) * Φ(t)` on `ℝ`. -/
theorem exists_unitary_analytic_ode_right {r : ℕ} {Φ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hΦ : IsEntrywiseAnalytic Φ) (hskew : ∀ t, (Φ t)ᴴ = -Φ t) (t₀ : ℝ) :
    ∃ R : ℝ → Matrix (Fin r) (Fin r) ℂ,
      IsEntrywiseAnalytic R ∧
      R t₀ = 1 ∧
      (∀ t, R t ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
      ∀ t i j, HasDerivAt (fun s ↦ R s i j) ((R t * Φ t) i j) t := by
  obtain ⟨L, hL_ana, hL_t₀, hL_unit, hL_deriv⟩ :=
    exists_unitary_analytic_ode_left (Ψ := fun t ↦ -Φ t) (isEntrywiseAnalytic_neg hΦ)
      (fun t ↦ by rw [Matrix.conjTranspose_neg, hskew t, neg_neg]) t₀
  refine ⟨fun t ↦ (L t)ᴴ, isEntrywiseAnalytic_conjTranspose hL_ana,
    by dsimp only; rw [hL_t₀, Matrix.conjTranspose_one],
    fun t ↦ Unitary.star_mem (hL_unit t), fun t i j ↦ ?_⟩
  have hji := (hL_deriv t j i).star
  refine hji.congr_deriv ?_
  have hmat : ((-Φ t) * L t)ᴴ = (L t)ᴴ * Φ t := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hskew t, neg_neg]
  have hij := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) hmat
  simpa [Matrix.conjTranspose_apply] using hij

/-- **Single-block unitary analytic gauge transformation**: given an entrywise real-analytic
isometric frame `U : ℝ → Matrix (Fin n) (Fin r) ℂ` (`(U t)ᴴ * U t = 1`) and an entrywise
real-analytic skew-Hermitian target `Φ : ℝ → Matrix (Fin r) (Fin r) ℂ`, there exists an entrywise
real-analytic unitary path `P` with `P 0 = 1` such that `(U t * P t)ᴴ * d/dt(U t * P t) = Φ t`
for all `t : ℝ`. -/
theorem exists_unitary_analytic_gauge_single {n r : ℕ}
    {U : ℝ → Matrix (Fin n) (Fin r) ℂ} {Φ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hU_ana : IsEntrywiseAnalytic U) (hU_iso : ∀ t, (U t)ᴴ * U t = 1)
    (hΦ_ana : IsEntrywiseAnalytic Φ) (hΦ_skew : ∀ t, (Φ t)ᴴ = -Φ t) :
    ∃ P : ℝ → Matrix (Fin r) (Fin r) ℂ,
      IsEntrywiseAnalytic P ∧
      P 0 = 1 ∧
      (∀ t, P t ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
      ∀ t, (U t * P t)ᴴ * (Matrix.of fun i j ↦ _root_.deriv (fun s ↦ (U s * P s) i j) t) = Φ t := by
  let dU : ℝ → Matrix (Fin n) (Fin r) ℂ :=
    fun t ↦ Matrix.of fun i j ↦ _root_.deriv (fun s ↦ U s i j) t
  have hdU_ana : IsEntrywiseAnalytic dU := hU_ana.deriv
  have hdU_deriv : ∀ t i j, HasDerivAt (fun s ↦ U s i j) (dU t i j) t :=
    fun t i j ↦ (hU_ana.differentiableAt i j t).hasDerivAt
  let Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ := fun t ↦ (U t)ᴴ * dU t
  have hΨ_ana : IsEntrywiseAnalytic Ψ :=
    isEntrywiseAnalytic_mul (isEntrywiseAnalytic_conjTranspose hU_ana) hdU_ana
  have hΨ_skew : ∀ t, (Ψ t)ᴴ = -Ψ t := by
    intro t
    have hzero : (dU t)ᴴ * U t + (U t)ᴴ * dU t = 0 := by
      ext i j
      have h1 : HasDerivAt (fun s ↦ ((U s)ᴴ * U s) i j)
          (((dU t)ᴴ * U t + (U t)ᴴ * dU t) i j) t :=
        hasDerivAt_matrix_mul_entry (A := fun s ↦ (U s)ᴴ) (A' := (dU t)ᴴ)
          (fun a b ↦ (hdU_deriv t b a).star) (hdU_deriv t) i j
      have h2 : HasDerivAt (fun s ↦ ((U s)ᴴ * U s) i j) 0 t := by
        have heq : (fun s ↦ ((U s)ᴴ * U s) i j) = fun _ ↦ (1 : Matrix (Fin r) (Fin r) ℂ) i j :=
          funext fun s ↦ congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) (hU_iso s)
        rw [heq]
        exact hasDerivAt_const t _
      exact h1.unique h2
    have hconj : (Ψ t)ᴴ = (dU t)ᴴ * U t := by
      simp [Ψ, Matrix.conjTranspose_mul]
    rw [hconj, eq_neg_iff_add_eq_zero]
    exact hzero
  obtain ⟨L, hL_ana, hL0, hL_unit, hL_deriv⟩ :=
    exists_unitary_analytic_ode_left (Ψ := fun t ↦ -Ψ t) (isEntrywiseAnalytic_neg hΨ_ana)
      (fun t ↦ by rw [Matrix.conjTranspose_neg, hΨ_skew t, neg_neg]) 0
  obtain ⟨R, hR_ana, hR0, hR_unit, hR_deriv⟩ :=
    exists_unitary_analytic_ode_right hΦ_ana hΦ_skew 0
  let P : ℝ → Matrix (Fin r) (Fin r) ℂ := fun t ↦ L t * R t
  have hP_ana : IsEntrywiseAnalytic P := isEntrywiseAnalytic_mul hL_ana hR_ana
  have hP0 : P 0 = 1 := by simp [P, hL0, hR0]
  have hP_unit : ∀ t, P t ∈ Matrix.unitaryGroup (Fin r) ℂ := fun t ↦
    (Matrix.unitaryGroup (Fin r) ℂ).mul_mem (hL_unit t) (hR_unit t)
  have hP_deriv : ∀ t i j, HasDerivAt (fun s ↦ P s i j)
      ((-Ψ t * P t + P t * Φ t) i j) t := by
    intro t i j
    have h1 := hasDerivAt_matrix_mul_entry (hL_deriv t) (hR_deriv t) i j
    have halg : (-Ψ t * L t) * R t + L t * (R t * Φ t) = -Ψ t * P t + P t * Φ t := by
      simp only [P, Matrix.mul_assoc]
    rwa [halg] at h1
  refine ⟨P, hP_ana, hP0, hP_unit, fun t ↦ ?_⟩
  have hdUP_eq : (Matrix.of fun i j ↦ _root_.deriv (fun s ↦ (U s * P s) i j) t) =
      dU t * P t + U t * (-Ψ t * P t + P t * Φ t) := by
    ext i j
    exact (hasDerivAt_matrix_mul_entry (hdU_deriv t) (hP_deriv t) i j).deriv
  rw [hdUP_eq]
  have hP_star : (P t)ᴴ * P t = 1 := Matrix.mem_unitaryGroup_iff'.mp (hP_unit t)
  calc (U t * P t)ᴴ * (dU t * P t + U t * (-Ψ t * P t + P t * Φ t))
      = (P t)ᴴ * (U t)ᴴ * (dU t * P t) +
          (P t)ᴴ * ((U t)ᴴ * U t) * (-Ψ t * P t + P t * Φ t) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.mul_assoc]
    _ = (P t)ᴴ * Ψ t * P t + (P t)ᴴ * (-Ψ t * P t + P t * Φ t) := by
        simp only [Ψ, hU_iso t, Matrix.mul_one, Matrix.mul_assoc]
    _ = ((P t)ᴴ * P t) * Φ t := by noncomm_ring
    _ = Φ t := by rw [hP_star, Matrix.one_mul]

end LinearUnitaryODE

/-! ### 3. Global Rellich Unitary Spectral Decomposition -/

section RellichUnitary

private lemma analyticAt_real_sqrt {x₀ : ℝ} (hx₀ : 0 < x₀) :
    AnalyticAt ℝ Real.sqrt x₀ := by
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ (1 + y) ^ ((1 : ℝ) / 2)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt
  have h2 : AnalyticAt ℝ (fun x : ℝ ↦ (x₀ : ℝ) ^ ((1 : ℝ) / 2) *
      (1 + (x - x₀) / x₀) ^ ((1 : ℝ) / 2)) x₀ :=
    analyticAt_const.mul (h1.comp_of_eq
      ((analyticAt_id.sub analyticAt_const).div_const) (by simp))
  refine h2.congr ?_
  filter_upwards [Ioi_mem_nhds hx₀] with x hx
  have hx_pos : 0 < x := hx
  rw [← Real.mul_rpow hx₀.le (by
    have : 1 + (x - x₀) / x₀ = x / x₀ := by field_simp [hx₀.ne']; ring
    rw [this]; exact div_nonneg hx_pos.le hx₀.le)]
  have hmul : x₀ * (1 + (x - x₀) / x₀) = x := by field_simp [hx₀.ne']; ring
  rw [hmul, Real.sqrt_eq_rpow]

private lemma analyticAt_vec_norm {d : ℕ} {v : ℝ → Fin d → ℂ} {t₀ : ℝ}
    (hv : ∀ j, AnalyticAt ℝ (fun t ↦ v t j) t₀) (hne : v t₀ ≠ 0) :
    AnalyticAt ℝ (fun t ↦ Real.sqrt (∑ j : Fin d, Complex.normSq (v t j))) t₀ := by
  have hsq : ∀ j : Fin d, AnalyticAt ℝ (fun t ↦ Complex.normSq (v t j)) t₀ := fun j ↦ by
    have hre : AnalyticAt ℝ (fun t ↦ (v t j).re) t₀ :=
      (Complex.reCLM.analyticAt _).comp (hv j)
    have him : AnalyticAt ℝ (fun t ↦ (v t j).im) t₀ :=
      (Complex.imCLM.analyticAt _).comp (hv j)
    have heq : (fun t ↦ Complex.normSq (v t j)) =
        fun t ↦ (v t j).re * (v t j).re + (v t j).im * (v t j).im := by
      ext t; exact Complex.normSq_apply (v t j)
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  have hsum : AnalyticAt ℝ (fun t ↦ ∑ j : Fin d, Complex.normSq (v t j)) t₀ :=
    Finset.univ.analyticAt_fun_sum fun j _ ↦ hsq j
  have hpos : 0 < ∑ j : Fin d, Complex.normSq (v t₀ j) := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, v t₀ j₀ ≠ 0 := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
  exact (analyticAt_real_sqrt hpos).comp_of_eq hsum rfl

/-- Row-elimination induction: if an entrywise real-analytic `m × d` (`d ≥ 1`) matrix family `M`
at `t₀` has a nontrivial kernel at every `t` near `t₀`, then it admits a real-analytic vector path
`v` at `t₀` with `v t₀ ≠ 0` and `M t *ᵥ v t = 0` near `t₀`. -/
private lemma exists_analyticAt_nonzero_mulVec_eq_zero :
    ∀ (m d : ℕ) [NeZero d] {M : ℝ → Matrix (Fin m) (Fin d) ℂ} {t₀ : ℝ},
      (∀ i j, AnalyticAt ℝ (fun t ↦ M t i j) t₀) →
      (∀ᶠ t in 𝓝 t₀, ∃ v : Fin d → ℂ, v ≠ 0 ∧ (M t).mulVec v = 0) →
      ∃ v : ℝ → Fin d → ℂ, (∀ j, AnalyticAt ℝ (fun t ↦ v t j) t₀) ∧
        v t₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 t₀, (M t).mulVec (v t) = 0
  | 0, d, hd, M, t₀, _, _ => by
    let j₀ : Fin d := ⟨0, NeZero.pos d⟩
    refine ⟨fun _ ↦ Pi.single j₀ 1, fun _ ↦ analyticAt_const, fun h ↦ by simpa using congrFun h j₀,
      Filter.Eventually.of_forall fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | m + 1, d, hd, M, t₀, hM, hker => by
    classical
    by_cases hall : ∀ j : Fin d, ∀ᶠ t in 𝓝 t₀, M t 0 j = 0
    · let M' : ℝ → Matrix (Fin m) (Fin d) ℂ := fun t i j ↦ M t i.succ j
      have hker' : ∀ᶠ t in 𝓝 t₀, ∃ v : Fin d → ℂ, v ≠ 0 ∧ (M' t).mulVec v = 0 :=
        hker.mono fun _ ⟨v, hv0, hmv⟩ ↦ ⟨v, hv0, funext fun i ↦ congrFun hmv i.succ⟩
      obtain ⟨v, hv_ana, hv0, hv_ker⟩ :=
        exists_analyticAt_nonzero_mulVec_eq_zero m d (M := M') (fun i j ↦ hM i.succ j) hker'
      refine ⟨v, hv_ana, hv0, ?_⟩
      filter_upwards [eventually_all.mpr hall, hv_ker] with t ht0 htv
      ext i
      exact Fin.cases (by simp [Matrix.mulVec, dotProduct, ht0]) (fun k ↦ congrFun htv k) i
    · let S : Finset (Fin d) := Finset.univ.filter fun j ↦ ¬ ∀ᶠ t in 𝓝 t₀, M t 0 j = 0
      have hSne : S.Nonempty := by
        by_contra hSemp
        rw [Finset.not_nonempty_iff_eq_empty] at hSemp
        exact hall fun j ↦ Classical.not_not.mp fun hj ↦
          Finset.notMem_empty j (hSemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hfac : ∀ j : Fin d, j ∈ S → ∃ (n : ℕ) (g : ℝ → ℂ),
          AnalyticAt ℝ g t₀ ∧ g t₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 t₀, M t 0 j = (t - t₀) ^ n • g t :=
        fun j hj ↦ ((hM 0 j).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr
          (Finset.mem_filter.mp hj).2
      let ord : Fin d → ℕ := fun j ↦ if hj : j ∈ S then (hfac j hj).choose else 0
      obtain ⟨j₀, hj₀S, hj₀_min⟩ := S.exists_min_image ord hSne
      let k₀ : ℕ := ord j₀
      have hk₀_eq : k₀ = (hfac j₀ hj₀S).choose := by simp [k₀, ord, hj₀S]
      have hdiv : ∀ j : Fin d, ∃ h : ℝ → ℂ, AnalyticAt ℝ h t₀ ∧
          (j = j₀ → h t₀ ≠ 0) ∧ ∀ᶠ t in 𝓝 t₀, M t 0 j = ((t - t₀) ^ k₀ : ℝ) • h t := by
        intro j
        by_cases hjS : j ∈ S
        · let nj := (hfac j hjS).choose
          let gj := (hfac j hjS).choose_spec.choose
          have hgj_ana : AnalyticAt ℝ gj t₀ := (hfac j hjS).choose_spec.choose_spec.1
          have hgj_ne : gj t₀ ≠ 0 := (hfac j hjS).choose_spec.choose_spec.2.1
          have hgj_ev : ∀ᶠ t in 𝓝 t₀, M t 0 j = (t - t₀) ^ nj • gj t :=
            (hfac j hjS).choose_spec.choose_spec.2.2
          have hle : k₀ ≤ nj := by simpa [k₀, ord, hj₀S, hjS, nj] using hj₀_min j hjS
          refine ⟨fun t ↦ ((t - t₀) ^ (nj - k₀) : ℝ) • gj t,
            ((analyticAt_id.sub analyticAt_const).pow _).smul hgj_ana, ?_, ?_⟩
          · rintro rfl; simp [nj, ← hk₀_eq, hgj_ne]
          · filter_upwards [hgj_ev] with t ht
            rw [ht, smul_smul, ← pow_add, Nat.add_sub_of_le hle]
        · have hj_zero : ∀ᶠ t in 𝓝 t₀, M t 0 j = 0 :=
            Classical.not_not.mp fun hnot ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
          refine ⟨fun _ ↦ 0, analyticAt_const, fun hjeq ↦ False.elim (hjS (hjeq ▸ hj₀S)), ?_⟩
          filter_upwards [hj_zero] with t ht; simp [ht]
      choose h hh_ana hh_j₀ hh_ev using hdiv
      have hj₀_ne : h j₀ t₀ ≠ 0 := hh_j₀ j₀ rfl
      rcases d with _ | d'
      · exact False.elim (Nat.ne_zero_iff_zero_lt.mpr (NeZero.pos 0) rfl)
      rcases d' with _ | d''
      · exfalso
        have hj₀0 : j₀ = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp j₀.2)
        have hne_near : ∀ᶠ t in 𝓝 t₀, h (0 : Fin 1) t ≠ 0 :=
          (hh_ana 0).continuousAt.eventually_ne (hj₀0 ▸ hj₀_ne)
        have hpunc0 : ∀ᶠ t in 𝓝[≠] t₀, False := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [hker, hh_ev 0, hne_near] with t ⟨v, hv0, hmv⟩ hM00 hh0 ht_ne
          have hv00 : v (0 : Fin 1) ≠ 0 := fun hvz ↦ hv0 (funext fun i ↦ by
            have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.2)
            rw [hi, hvz]; rfl)
          have hm0 : M t 0 (0 : Fin 1) * v (0 : Fin 1) = 0 := by
            simpa [Matrix.mulVec, dotProduct] using congrFun hmv 0
          rw [hM00, Complex.real_smul, Complex.ofReal_pow, mul_assoc] at hm0
          exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht_ne)))
            (mul_ne_zero hh0 hv00) hm0
        exact hpunc0.frequently.exists.elim fun _ ↦ id
      · let d1 := d'' + 1
        have : NeZero d1 := ⟨Nat.succ_ne_zero d''⟩
        let emb : Fin d1 ↪ Fin (d1 + 1) := j₀.succAboveEmb
        let q : Fin d1 → ℝ → ℂ := fun k t ↦ -h (emb k) t / h j₀ t
        have hq_ana : ∀ k : Fin d1, AnalyticAt ℝ (q k) t₀ := fun k ↦
          ((hh_ana (emb k)).neg).div (hh_ana j₀) hj₀_ne
        let C : ℝ → Matrix (Fin (d1 + 1)) (Fin d1) ℂ := fun t i k ↦
          if i = j₀ then q k t else if emb k = i then 1 else 0
        have hC_ana : ∀ i k, AnalyticAt ℝ (fun t ↦ C t i k) t₀ := fun i k ↦ by
          by_cases hij : i = j₀
          · simp only [C, hij, ↓reduceIte]; exact hq_ana k
          · by_cases hemb : emb k = i <;> simp [C, hij, hemb, analyticAt_const]
        have hC_emb : ∀ t (w : Fin d1 → ℂ) (k : Fin d1), ((C t).mulVec w) (emb k) = w k := by
          intro t w k
          have hne : emb k ≠ j₀ := Fin.succAbove_ne j₀ k
          simp only [Matrix.mulVec, dotProduct, C, hne, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk
            have : emb l ≠ emb k := fun heq ↦ hlk (emb.injective heq)
            simp [this]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        have hC_j₀ : ∀ t (w : Fin d1 → ℂ), ((C t).mulVec w) j₀ = ∑ k : Fin d1, q k t * w k :=
          fun _ _ ↦ by simp [Matrix.mulVec, dotProduct, C]
        have hrow0_kill : ∀ᶠ t in 𝓝 t₀, ∀ w : Fin d1 → ℂ,
            ∑ j : Fin (d1 + 1), h j t * ((C t).mulVec w) j = 0 := by
          filter_upwards [(hh_ana j₀).continuousAt.eventually_ne hj₀_ne] with t hne w
          rw [Fin.sum_univ_succAbove _ j₀, hC_j₀]
          have hsum_emb : ∑ k : Fin d1, h (j₀.succAbove k) t * ((C t).mulVec w) (j₀.succAbove k) =
              ∑ k : Fin d1, h (emb k) t * w k :=
            Finset.sum_congr rfl fun k _ ↦ by
              change h (emb k) t * ((C t).mulVec w) (emb k) = h (emb k) t * w k
              rw [hC_emb]
          rw [hsum_emb, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun k _ ↦ by dsimp only [q]; field_simp [hne]; ring
        let M_sub : ℝ → Matrix (Fin m) (Fin (d1 + 1)) ℂ := fun t i j ↦ M t i.succ j
        let M' : ℝ → Matrix (Fin m) (Fin d1) ℂ := fun t ↦ M_sub t * C t
        have hM'_ana : ∀ i k, AnalyticAt ℝ (fun t ↦ M' t i k) t₀ := fun i k ↦
          analyticAt_finset_sum_univ fun j ↦ (hM i.succ j).mul (hC_ana j k)
        have hM'_ker : ∀ᶠ t in 𝓝 t₀, ∃ w : Fin d1 → ℂ, w ≠ 0 ∧ (M' t).mulVec w = 0 := by
          have hpunc : ∀ᶠ t in 𝓝 t₀, t ≠ t₀ → ∃ w : Fin d1 → ℂ, w ≠ 0 ∧ (M' t).mulVec w = 0 := by
            filter_upwards [hker, eventually_all.mpr hh_ev,
              (hh_ana j₀).continuousAt.eventually_ne hj₀_ne] with t ⟨v, hv0, hmv⟩ hM0 hhj₀ ht_ne
            let w : Fin d1 → ℂ := fun k ↦ v (emb k)
            have hrow0 : ∑ j : Fin (d1 + 1), h j t * v j = 0 := by
              have hm0 := congrFun hmv 0
              simp only [Matrix.mulVec, dotProduct, hM0, Complex.real_smul,
                Complex.ofReal_pow, mul_assoc, ← Finset.mul_sum] at hm0
              exact (mul_eq_zero.mp hm0).resolve_left
                (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht_ne)))
            have hv_j₀ : v j₀ = ∑ k : Fin d1, q k t * w k := by
              rw [Fin.sum_univ_succAbove _ j₀] at hrow0
              have hv1 : h j₀ t * v j₀ = -∑ k : Fin d1, h (emb k) t * w k :=
                eq_neg_of_add_eq_zero_left hrow0
              calc v j₀ = (h j₀ t)⁻¹ * (-∑ k : Fin d1, h (emb k) t * w k) := by
                    rw [← hv1]; field_simp [hhj₀]
                _ = ∑ k : Fin d1, q k t * w k := by
                    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [q]; field_simp [hhj₀]
            have hv_eq_Cw : (C t).mulVec w = v := by
              ext i
              by_cases hij : i = j₀
              · subst hij; rw [hC_j₀, hv_j₀]
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; exact hC_emb t w k
            refine ⟨w, fun hwz ↦ hv0 (by rw [← hv_eq_Cw, hwz, Matrix.mulVec_zero]), ?_⟩
            dsimp only [M']; rw [← Matrix.mulVec_mulVec, hv_eq_Cw]
            exact funext fun i ↦ congrFun hmv i.succ
          have hgram_ker : ∀ A : Matrix (Fin m) (Fin d1) ℂ,
              (∃ w : Fin d1 → ℂ, w ≠ 0 ∧ A.mulVec w = 0) ↔ (Aᴴ * A).det = 0 := fun A ↦ by
            rw [← Matrix.exists_mulVec_eq_zero_iff]
            refine ⟨fun ⟨w, hw0, hAw⟩ ↦ ⟨w, hw0, by
              rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero]⟩,
              fun ⟨w, hw0, hGAw⟩ ↦ ⟨w, hw0, ?_⟩⟩
            have hdot : star (A.mulVec w) ⬝ᵥ A.mulVec w = 0 := by
              have h1 : star w ⬝ᵥ ((Aᴴ * A).mulVec w) = 0 := by rw [hGAw, dotProduct_zero]
              rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                Matrix.vecMul_conjTranspose, star_star] at h1
            have hsum0 : ∑ l : Fin m, Complex.normSq ((A.mulVec w) l) = 0 := by
              have hre := congrArg Complex.re hdot
              simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum] at hre
              exact (Finset.sum_congr rfl fun l _ ↦ by
                rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]).trans hre
            ext i
            exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
              fun _ _ ↦ Complex.normSq_nonneg _).mp hsum0 i (Finset.mem_univ i))
          let G : ℝ → Matrix (Fin d1) (Fin d1) ℂ := fun t ↦ (M' t)ᴴ * M' t
          have hG_ana : ∀ a b : Fin d1, AnalyticAt ℝ (fun t ↦ G t a b) t₀ := fun a b ↦
            analyticAt_finset_sum_univ fun l ↦
              ((Complex.conjCLE.analyticAt _).comp (hM'_ana l a)).mul (hM'_ana l b)
          have hdet_ana : AnalyticAt ℝ (fun t ↦ (G t).det) t₀ := by
            have heq : (fun t ↦ (G t).det) = fun t ↦
                ∑ σ : Equiv.Perm (Fin d1), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                  ∏ i : Fin d1, G t (σ i) i := funext fun _ ↦ by simp [Matrix.det_apply']
            rw [heq]
            exact analyticAt_finset_sum_univ fun σ ↦
              analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ ↦ hG_ana (σ i) i)
          have hfreq0 : ∃ᶠ t in 𝓝[≠] t₀, (G t).det = 0 :=
            (eventually_nhdsWithin_iff.mpr
              (hpunc.mono fun t ht hne ↦ (hgram_ker (M' t)).mp (ht hne))).frequently
          filter_upwards [hdet_ana.frequently_zero_iff_eventually_zero.mp hfreq0] with t ht
          exact (hgram_ker (M' t)).mpr ht
        obtain ⟨w, hw_ana, hw0, hw_ker⟩ :=
          exists_analyticAt_nonzero_mulVec_eq_zero m d1 (M := M') hM'_ana hM'_ker
        let v : ℝ → Fin (d1 + 1) → ℂ := fun t ↦ (C t).mulVec (w t)
        have hv_ana : ∀ i, AnalyticAt ℝ (fun t ↦ v t i) t₀ := fun i ↦ by
          dsimp only [v, Matrix.mulVec, dotProduct]
          exact analyticAt_finset_sum_univ fun k ↦ (hC_ana i k).mul (hw_ana k)
        have hv0 : v t₀ ≠ 0 := by
          obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hw0
          intro hvz
          apply hk₀
          have := congrFun hvz (emb k₀)
          simpa [v, hC_emb] using this
        refine ⟨v, hv_ana, hv0, ?_⟩
        filter_upwards [eventually_all.mpr hh_ev, hrow0_kill, hw_ker] with t hM0 hkill hwk
        ext i
        refine Fin.cases ?_ (fun r ↦ ?_) i
        · simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, hM0, Complex.real_smul,
            Complex.ofReal_pow, mul_assoc, ← Finset.mul_sum]
          rw [hkill (w t), mul_zero]
        · have hr := congrFun hwk r
          dsimp only [M'] at hr
          rw [← Matrix.mulVec_mulVec] at hr
          exact hr

/-- **Local real-analytic unit eigenvector at `t₀`**: if `H` is entrywise real-analytic at `t₀` and
`lam0 : ℝ → ℝ` is real-analytic at `t₀` with `(H t).charpoly.IsRoot (lam0 t : ℂ)` near `t₀`, then
there exist `δ > 0` and a real-analytic unit eigenvector path `u` on `(t₀ - δ, t₀ + δ)`. -/
private lemma exists_local_analytic_unit_eigenvector {n : ℕ}
    {H : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {lam0 : ℝ → ℝ} {t₀ : ℝ}
    (hH_ana : ∀ i j, AnalyticAt ℝ (fun t ↦ H t i j) t₀)
    (hlam_ana : AnalyticAt ℝ lam0 t₀)
    (hroot : ∀ᶠ t in 𝓝 t₀, (H t).charpoly.IsRoot (lam0 t : ℂ)) :
    ∃ δ > 0, ∃ u : ℝ → Fin (n + 1) → ℂ,
      (∀ i, AnalyticOnNhd ℝ (fun t ↦ u t i) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), star (u t) ⬝ᵥ u t = 1) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), (H t).mulVec (u t) = (lam0 t : ℂ) • u t := by
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  let M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun t ↦ H t - Matrix.scalar (Fin (n + 1)) (lam0 t : ℂ)
  have hM_ana : ∀ i j, AnalyticAt ℝ (fun t ↦ M t i j) t₀ := fun i j ↦ by
    dsimp only [M, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      exact (hH_ana i i).sub ((Complex.ofRealCLM.analyticAt _).comp hlam_ana)
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]
      exact hH_ana i j
  have hM_ker : ∀ᶠ t in 𝓝 t₀, ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ (M t).mulVec v = 0 := by
    filter_upwards [hroot] with t ht
    obtain ⟨v, hv0, hmv⟩ := RobustControl.exists_nonzero_mulVec_of_charpoly_isRoot ht
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, hmv]
    ext i
    simp [Matrix.scalar_apply]
  obtain ⟨v, hv_ana, hv0, hv_ker⟩ :=
    exists_analyticAt_nonzero_mulVec_eq_zero (n + 1) (n + 1) (M := M) hM_ana hM_ker
  let nrm : ℝ → ℝ := fun t ↦ Real.sqrt (∑ i : Fin (n + 1), Complex.normSq (v t i))
  have hnrm_ana : AnalyticAt ℝ nrm t₀ := analyticAt_vec_norm hv_ana hv0
  have hnrm_pos : 0 < nrm t₀ := by
    dsimp only [nrm]
    refine Real.sqrt_pos.mpr ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  let u : ℝ → Fin (n + 1) → ℂ := fun t i ↦ ((nrm t)⁻¹ : ℝ) • v t i
  have hu_ana_at : ∀ i, AnalyticAt ℝ (fun t ↦ u t i) t₀ := fun i ↦
    (hnrm_ana.inv hnrm_pos.ne').smul (hv_ana i)
  have hunit_ev : ∀ᶠ t in 𝓝 t₀, star (u t) ⬝ᵥ u t = 1 := by
    filter_upwards [hnrm_ana.continuousAt.eventually (Ioi_mem_nhds hnrm_pos)] with t ht
    have ht_pos : 0 < nrm t := ht
    have hsq : nrm t ^ 2 = ∑ i : Fin (n + 1), Complex.normSq (v t i) :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _)
    simp only [u, dotProduct, Pi.star_apply, RCLike.star_def, Complex.real_smul]
    have hterm : ∀ i : Fin (n + 1),
        (starRingEnd ℂ) ((((nrm t)⁻¹ : ℝ) : ℂ) * v t i) * ((((nrm t)⁻¹ : ℝ) : ℂ) * v t i) =
          ((((nrm t)⁻¹ ^ 2 : ℝ) : ℂ) * (Complex.normSq (v t i) : ℂ)) := fun i ↦ by
      rw [map_mul, Complex.conj_ofReal]
      calc (((nrm t)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v t i) * ((((nrm t)⁻¹ : ℝ) : ℂ) * v t i)
          = ((((nrm t)⁻¹ : ℝ) : ℂ) * (((nrm t)⁻¹ : ℝ) : ℂ)) *
              ((starRingEnd ℂ) (v t i) * v t i) := by ring
        _ = ((((nrm t)⁻¹ ^ 2 : ℝ) : ℂ) * (Complex.normSq (v t i) : ℂ)) := by
              rw [mul_comm ((starRingEnd ℂ) (v t i)), Complex.mul_conj]
              push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, ← hsq]
    push_cast
    field_simp [ht_pos.ne']
  have heig_ev : ∀ᶠ t in 𝓝 t₀, (H t).mulVec (u t) = (lam0 t : ℂ) • u t := by
    filter_upwards [hv_ker] with t ht
    have heq : u t = (((nrm t)⁻¹ : ℝ) : ℂ) • v t := by
      ext i; simp [u, Complex.real_smul]
    have hm0 : (M t).mulVec (u t) = 0 := by
      rw [heq, Matrix.mulVec_smul, ht, smul_zero]
    rw [Matrix.sub_mulVec, sub_eq_zero] at hm0
    rw [hm0]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hana_ev : ∀ i, ∀ᶠ t in 𝓝 t₀, AnalyticAt ℝ (fun s ↦ u s i) t := fun i ↦ by
    obtain ⟨p, r, hp⟩ := hu_ana_at i
    filter_upwards [Metric.eball_mem_nhds t₀ hp.r_pos] with t ht
    exact hp.analyticAt_of_mem ht
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_all.mpr hana_ev).and (hunit_ev.and heig_ev))
  have hIoo_ball : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := fun t ht ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨δ, hδ, u, fun i t ht ↦ (hball (hIoo_ball t ht)).1 i,
    fun t ht ↦ (hball (hIoo_ball t ht)).2.1,
    fun t ht ↦ (hball (hIoo_ball t ht)).2.2⟩

/-- Orthonormal column completion of a single unit vector `u₀ : Fin (n + 1) → ℂ` to a unitary
matrix `Q₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ` whose `0`-th column is `u₀`. -/
private lemma exists_unitary_first_col {n : ℕ} {u₀ : Fin (n + 1) → ℂ}
    (hu₀ : star u₀ ⬝ᵥ u₀ = 1) :
    ∃ Q₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Q₀ ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ ∧ ∀ i, Q₀ i 0 = u₀ i := by
  let V : Matrix (Fin 1) (Fin (n + 1)) ℂ := Matrix.of fun _ i ↦ starRingEnd ℂ (u₀ i)
  have hVV : V * Vᴴ = 1 := by
    ext a b
    have ha : a = 0 := Fin.ext (Nat.lt_one_iff.mp a.2)
    have hb : b = 0 := Fin.ext (Nat.lt_one_iff.mp b.2)
    subst ha; subst hb
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu₀
  have hinj : Function.Injective (fun _ : Fin 1 ↦ (0 : Fin (n + 1))) := fun a b _ ↦
    Fin.ext ((Nat.lt_one_iff.mp a.2).trans (Nat.lt_one_iff.mp b.2).symm)
  obtain ⟨Q, hQ, hsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq V hinj hVV
  have hQ_unit : Qᴴ ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
    have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr hQ
    exact Unitary.star_mem hQ_mem
  refine ⟨Qᴴ, hQ_unit, fun i ↦ ?_⟩
  have hrow := congrArg (fun M : Matrix (Fin 1) (Fin (n + 1)) ℂ ↦ M 0 i) hsub
  dsimp only [Matrix.submatrix_apply, id_eq, V, Matrix.of_apply] at hrow
  rw [Matrix.conjTranspose_apply, RCLike.star_def, hrow, starRingEnd_self_apply]

/-- **Global Kato adiabatic projection commutator transport**: for any entrywise real-analytic
Hermitian idempotent path `P : ℝ → Matrix (Fin m) (Fin m) ℂ` (`(P t)ᴴ = P t` and `P t * P t = P t`)
and anchor `t₀ : ℝ`, the solution `Q` of `Q'(t) = [P'(t), P(t)] * Q(t)`, `Q(t₀) = 1` is entrywise
real-analytic, unitary everywhere on `ℝ`, and intertwines `P t * Q t = Q t * P t₀`. -/
theorem exists_kato_projection_transport {m : ℕ} {P : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP_ana : IsEntrywiseAnalytic P) (hP_herm : ∀ t, (P t)ᴴ = P t)
    (hP_idem : ∀ t, P t * P t = P t) (t₀ : ℝ) :
    ∃ Q : ℝ → Matrix (Fin m) (Fin m) ℂ,
      IsEntrywiseAnalytic Q ∧
      Q t₀ = 1 ∧
      (∀ t, Q t ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      ∀ t, P t * Q t = Q t * P t₀ := by
  let dP : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun t ↦ Matrix.of fun i j ↦ _root_.deriv (fun s ↦ P s i j) t
  have hdP_ana : IsEntrywiseAnalytic dP := hP_ana.deriv
  have hdP_deriv : ∀ t i j, HasDerivAt (fun s ↦ P s i j) (dP t i j) t :=
    fun t i j ↦ (hP_ana.differentiableAt i j t).hasDerivAt
  have hdP_herm : ∀ t, (dP t)ᴴ = dP t := by
    intro t; ext i j
    have h1 : HasDerivAt (fun s ↦ (P s)ᴴ i j) ((dP t)ᴴ i j) t := (hdP_deriv t j i).star
    have h2 : HasDerivAt (fun s ↦ (P s)ᴴ i j) (dP t i j) t := by
      have heq : (fun s ↦ (P s)ᴴ i j) = fun s ↦ P s i j :=
        funext fun s ↦ congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) (hP_herm s)
      rw [heq]; exact hdP_deriv t i j
    exact h1.unique h2
  have hdP_idem : ∀ t, dP t * P t + P t * dP t = dP t := by
    intro t; ext i j
    have h1 := hasDerivAt_matrix_mul_entry (hdP_deriv t) (hdP_deriv t) i j
    have h2 : HasDerivAt (fun s ↦ (P s * P s) i j) (dP t i j) t := by
      have heq : (fun s ↦ (P s * P s) i j) = fun s ↦ P s i j :=
        funext fun s ↦ congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) (hP_idem s)
      rw [heq]; exact hdP_deriv t i j
    exact h1.unique h2
  have hPdPP : ∀ t, P t * dP t * P t = 0 := by
    intro t
    have hmul := congrArg (fun M ↦ P t * M * P t) (hdP_idem t)
    have hsimp : P t * (dP t * P t + P t * dP t) * P t = 2 • (P t * dP t * P t) := by
      rw [Matrix.mul_add, Matrix.add_mul, two_smul]
      have h1 : P t * (dP t * P t) * P t = P t * dP t * P t := by
        simp only [Matrix.mul_assoc, hP_idem t]
      have h2 : P t * (P t * dP t) * P t = P t * dP t * P t := by
        rw [← Matrix.mul_assoc (P t) (P t), hP_idem t]
      rw [h1, h2]
    have hrhs : P t * dP t * P t = 2 • (P t * dP t * P t) := hmul.symm.trans hsimp
    rw [two_smul] at hrhs
    exact add_eq_left.mp hrhs.symm
  let K : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ dP t * P t - P t * dP t
  have hK_ana : IsEntrywiseAnalytic K :=
    isEntrywiseAnalytic_sub (isEntrywiseAnalytic_mul hdP_ana hP_ana)
      (isEntrywiseAnalytic_mul hP_ana hdP_ana)
  have hK_skew : ∀ t, (K t)ᴴ = -K t := by
    intro t
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP_herm t, hdP_herm t]
    abel
  obtain ⟨Q, hQ_ana, hQt₀, hQ_unit, hQ_deriv⟩ :=
    exists_unitary_analytic_ode_left hK_ana hK_skew t₀
  refine ⟨Q, hQ_ana, hQt₀, hQ_unit, fun t ↦ ?_⟩
  let F : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ (Q s)ᴴ * P s * Q s
  have hQt_star_r : ∀ s, Q s * (Q s)ᴴ = 1 := fun s ↦ Matrix.mem_unitaryGroup_iff.mp (hQ_unit s)
  have hF_const : F t = F t₀ := by
    ext i j
    have hF_deriv : ∀ s, HasDerivAt (fun u ↦ F u i j) 0 s := by
      intro s
      have hQP : ∀ a b, HasDerivAt (fun u ↦ ((Q u)ᴴ * P u) a b)
          (((K s * Q s)ᴴ * P s + (Q s)ᴴ * dP s) a b) s := fun a b ↦
        hasDerivAt_matrix_mul_entry (A := fun u ↦ (Q u)ᴴ) (A' := (K s * Q s)ᴴ)
          (fun c d ↦ (hQ_deriv s d c).star) (hdP_deriv s) a b
      have hQPQ := hasDerivAt_matrix_mul_entry hQP (hQ_deriv s) i j
      refine hQPQ.congr_deriv ?_
      have halg : ((K s * Q s)ᴴ * P s + (Q s)ᴴ * dP s) * Q s +
          (Q s)ᴴ * P s * (K s * Q s) = 0 := by
        have hkconj : (K s * Q s)ᴴ = -(Q s)ᴴ * K s := by
          rw [Matrix.conjTranspose_mul, hK_skew s, Matrix.mul_neg, Matrix.neg_mul]
        have hcomm : -K s * P s + dP s + P s * K s = 0 := by
          dsimp only [K]
          calc -(dP s * P s - P s * dP s) * P s + dP s + P s * (dP s * P s - P s * dP s)
              = -(dP s * (P s * P s)) + (P s * dP s * P s) + dP s +
                  (P s * dP s * P s) - (P s * P s) * dP s := by noncomm_ring
            _ = -(dP s * P s) + 0 + dP s + 0 - P s * dP s := by rw [hP_idem s, hPdPP s]
            _ = dP s - (dP s * P s + P s * dP s) := by noncomm_ring
            _ = 0 := by rw [hdP_idem s, sub_self]
        calc ((K s * Q s)ᴴ * P s + (Q s)ᴴ * dP s) * Q s + (Q s)ᴴ * P s * (K s * Q s)
            = (Q s)ᴴ * (-K s * P s + dP s + P s * K s) * Q s := by rw [hkconj]; noncomm_ring
          _ = 0 := by rw [hcomm, Matrix.mul_zero, Matrix.zero_mul]
      exact congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) halg
    exact is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
      (fun s ↦ (hF_deriv s).deriv) t t₀
  have hFt₀ : F t₀ = P t₀ := by simp [F, hQt₀]
  calc P t * Q t = (Q t * (Q t)ᴴ) * P t * Q t := by rw [hQt_star_r t, Matrix.one_mul]
    _ = Q t * F t := by simp only [F, Matrix.mul_assoc]
    _ = Q t * P t₀ := by rw [hF_const, hFt₀]

/-- Global real-analytic unitary completion of a global real-analytic unit vector on `ℝ`. -/
private lemma exists_global_unitary_first_col {n : ℕ} {u : ℝ → Fin (n + 1) → ℂ}
    (hu_ana : ∀ i, AnalyticOnNhd ℝ (fun t ↦ u t i) Set.univ)
    (hu_unit : ∀ t, star (u t) ⬝ᵥ u t = 1) :
    ∃ Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      IsEntrywiseAnalytic Q ∧
      (∀ t, Q t ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) ∧
      ∀ t i, Q t i 0 = u t i := by
  obtain ⟨Q₀, hQ₀_unit, hQ₀_col0⟩ := exists_unitary_first_col (hu_unit 0)
  let P : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun t ↦ Matrix.of fun i j ↦ u t i * starRingEnd ℂ (u t j)
  have hP_ana : IsEntrywiseAnalytic P := fun i j t _ ↦
    (hu_ana i t trivial).mul ((Complex.conjCLE.analyticAt _).comp (hu_ana j t trivial))
  have hP_herm : ∀ t, (P t)ᴴ = P t := fun t ↦ by
    ext i j; simp [P, Matrix.conjTranspose_apply, mul_comm]
  have hP_idem : ∀ t, P t * P t = P t := fun t ↦ by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ k : Fin (n + 1),
          (u t i * starRingEnd ℂ (u t k)) * (u t k * starRingEnd ℂ (u t j))
        = u t i * (∑ k : Fin (n + 1), starRingEnd ℂ (u t k) * u t k) *
            starRingEnd ℂ (u t j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = u t i * 1 * starRingEnd ℂ (u t j) := by
          congr 2
          simpa [dotProduct, Pi.star_apply, RCLike.star_def] using hu_unit t
      _ = u t i * starRingEnd ℂ (u t j) := by ring
  obtain ⟨W, hW_ana, _, hW_unit, hPW⟩ :=
    exists_kato_projection_transport hP_ana hP_herm hP_idem 0
  let V_mat : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t ↦ W t * Q₀
  have hV_ana : IsEntrywiseAnalytic V_mat :=
    isEntrywiseAnalytic_mul hW_ana (isEntrywiseAnalytic_const Q₀)
  let Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun t ↦ Matrix.of fun i j ↦ if j = 0 then u t i else V_mat t i j
  refine ⟨Q, fun i j t _ ↦ ?_, fun t ↦ ?_, fun _ _ ↦ by simp [Q]⟩
  · by_cases hj : j = 0
    · simp only [Q, Matrix.of_apply, hj, ↓reduceIte]; exact hu_ana i t trivial
    · simp only [Q, Matrix.of_apply, hj, ↓reduceIte]; exact hV_ana.analyticAt i j t
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    have hVQ₀_unit : V_mat t ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
      (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem (hW_unit t) hQ₀_unit
    have hVQ₀_orth : (V_mat t)ᴴ * V_mat t = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hVQ₀_unit
    have hQ₀_orth : Q₀ᴴ * Q₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ₀_unit
    have horth_u : ∀ j : Fin (n + 1), j ≠ 0 →
        ∑ i : Fin (n + 1), starRingEnd ℂ (u t i) * V_mat t i j = 0 := by
      intro j hj
      have hP0Q0 : ∀ l : Fin (n + 1), (P 0 * Q₀) l j = 0 := fun l ↦ by
        simp only [P, Matrix.mul_apply, Matrix.of_apply]
        have hdot0 : ∑ k : Fin (n + 1), starRingEnd ℂ (u 0 k) * Q₀ k j = 0 := by
          have hentry := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M 0 j) hQ₀_orth
          have hj0 : 0 ≠ j := Ne.symm hj
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hQ₀_col0, hj0] using hentry
        calc ∑ k : Fin (n + 1), u 0 l * starRingEnd ℂ (u 0 k) * Q₀ k j
            = u 0 l * ∑ k : Fin (n + 1), starRingEnd ℂ (u 0 k) * Q₀ k j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hdot0, mul_zero]
      have hPWQ : P t * V_mat t = W t * (P 0 * Q₀) := by
        dsimp only [V_mat]
        rw [← Matrix.mul_assoc, hPW t, Matrix.mul_assoc]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, u t i₀ ≠ 0 := by
        by_contra hall0; push Not at hall0
        have := hu_unit t
        simp [dotProduct, hall0] at this
      have hentry0 : ∑ k : Fin (n + 1), P t i₀ k * V_mat t k j = 0 := by
        change (P t * V_mat t) i₀ j = 0
        rw [hPWQ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hP0Q0 l, mul_zero]
      simp only [P, Matrix.of_apply] at hentry0
      have hfac : u t i₀ * ∑ k : Fin (n + 1), starRingEnd ℂ (u t k) * V_mat t k j = 0 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hentry0
      exact (mul_eq_zero.mp hfac).resolve_left hi₀
    ext a b
    change ((Q t)ᴴ * Q t) a b = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, Matrix.of_apply,
      Matrix.one_apply, RCLike.star_def]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb
      simpa [dotProduct, Pi.star_apply, RCLike.star_def] using hu_unit t
    · subst ha
      have hb0 : 0 ≠ b := Ne.symm hb
      simp only [↓reduceIte, hb, hb0]
      exact horth_u b hb
    · subst hb
      simp only [ha, ↓reduceIte]
      have hconj := congrArg (starRingEnd ℂ) (horth_u a ha)
      simpa [map_sum, map_mul, mul_comm] using hconj
    · simp only [ha, hb, ↓reduceIte]
      have hentry := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M a b) hVQ₀_orth
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        RCLike.star_def] using hentry

/-- Real-analytic diffeomorphism `s ↦ t₀ + δ * s / √(1 + s^2)` from `ℝ` onto `(t₀ - δ, t₀ + δ)`
with inverse-free anchor `0 ↦ t₀`, pulling any local real-analytic path on `(t₀ - δ, t₀ + δ)` back
to a global path on `ℝ`. -/
private lemma analyticAt_squash (t₀ δ s : ℝ) :
    AnalyticAt ℝ (fun u : ℝ ↦ t₀ + δ * u * (Real.sqrt (1 + u * u))⁻¹) s := by
  have hpos : 0 < 1 + s * s := by nlinarith
  have hinner : AnalyticAt ℝ (fun u : ℝ ↦ 1 + u * u) s :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_id)
  have hsq : AnalyticAt ℝ (fun u : ℝ ↦ Real.sqrt (1 + u * u)) s :=
    (analyticAt_real_sqrt hpos).comp_of_eq hinner rfl
  exact analyticAt_const.add
    ((analyticAt_const.mul analyticAt_id).mul (hsq.inv (Real.sqrt_pos.mpr hpos).ne'))

private lemma squash_mem_Ioo {t₀ δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    t₀ + δ * s * (Real.sqrt (1 + s * s))⁻¹ ∈ Ioo (t₀ - δ) (t₀ + δ) := by
  have hpos : 0 < Real.sqrt (1 + s * s) := Real.sqrt_pos.mpr (by nlinarith)
  have hlt : |s| < Real.sqrt (1 + s * s) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by nlinarith)
  have habs : |δ * s * (Real.sqrt (1 + s * s))⁻¹| < δ := by
    rw [abs_mul, abs_mul, abs_of_pos hδ, abs_inv, abs_of_pos hpos, mul_assoc]
    calc δ * (|s| * (Real.sqrt (1 + s * s))⁻¹)
        < δ * (Real.sqrt (1 + s * s) * (Real.sqrt (1 + s * s))⁻¹) := by
          gcongr
      _ = δ := by field_simp [hpos.ne']
  rw [abs_lt] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private lemma analyticAt_unsquash {t₀ δ t : ℝ} (ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)) :
    AnalyticAt ℝ (fun x : ℝ ↦ (x - t₀) * (Real.sqrt (δ * δ - (x - t₀) * (x - t₀)))⁻¹) t := by
  have hδ : 0 < δ := by linarith [ht.1, ht.2]
  have habs : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : 0 < δ * δ - (t - t₀) * (t - t₀) := by
    have hsq : (t - t₀) ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ])
    nlinarith
  have hdiff : AnalyticAt ℝ (fun x : ℝ ↦ x - t₀) t := analyticAt_id.sub analyticAt_const
  have hinner : AnalyticAt ℝ (fun x : ℝ ↦ δ * δ - (x - t₀) * (x - t₀)) t :=
    analyticAt_const.sub (hdiff.mul hdiff)
  have hrad : AnalyticAt ℝ (fun x : ℝ ↦ Real.sqrt (δ * δ - (x - t₀) * (x - t₀))) t :=
    (analyticAt_real_sqrt hpos).comp_of_eq hinner rfl
  exact hdiff.mul (hrad.inv (Real.sqrt_pos.mpr hpos).ne')

private lemma squash_unsquash {t₀ δ t : ℝ} (ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)) :
    let u := (t - t₀) * (Real.sqrt (δ * δ - (t - t₀) * (t - t₀)))⁻¹
    t₀ + δ * u * (Real.sqrt (1 + u * u))⁻¹ = t := by
  intro u
  have hδ : 0 < δ := by linarith [ht.1, ht.2]
  have habs : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : 0 < δ * δ - (t - t₀) * (t - t₀) := by
    have hsq : (t - t₀) ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ])
    nlinarith
  let r := Real.sqrt (δ * δ - (t - t₀) * (t - t₀))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r * r = δ * δ - (t - t₀) * (t - t₀) := Real.mul_self_sqrt hpos.le
  have h1u : 1 + u * u = (δ / r) ^ 2 := by
    change 1 + ((t - t₀) * r⁻¹) * ((t - t₀) * r⁻¹) = (δ / r) ^ 2
    field_simp [hr_pos.ne']
    nlinarith [hr_sq]
  have hsqrt : Real.sqrt (1 + u * u) = δ / r := by
    rw [h1u, Real.sqrt_sq (div_nonneg hδ.le hr_pos.le)]
  change t₀ + δ * ((t - t₀) * r⁻¹) * (Real.sqrt (1 + u * u))⁻¹ = t
  rw [hsqrt]
  field_simp [hδ.ne', hr_pos.ne']
  ring

/-- Local real-analytic unitary completion of a local real-analytic unit vector on
`(t₀ - δ, t₀ + δ)`. -/
private lemma exists_local_unitary_first_col {n : ℕ} {u : ℝ → Fin (n + 1) → ℂ} {t₀ δ : ℝ}
    (hδ : 0 < δ)
    (hu_ana : ∀ i, AnalyticOnNhd ℝ (fun t ↦ u t i) (Ioo (t₀ - δ) (t₀ + δ)))
    (hu_unit : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), star (u t) ⬝ᵥ u t = 1) :
    ∃ Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (∀ i j, AnalyticOnNhd ℝ (fun t ↦ Q t i j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Q t ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ i, Q t i 0 = u t i := by
  let φ : ℝ → ℝ := fun s ↦ t₀ + δ * s * (Real.sqrt (1 + s * s))⁻¹
  obtain ⟨Q_glob, hQ_ana, hQ_unit, hQ_col0⟩ :=
    exists_global_unitary_first_col (u := fun s ↦ u (φ s))
      (fun i s _ ↦ (hu_ana i (φ s) (squash_mem_Ioo hδ s)).comp (analyticAt_squash t₀ δ s))
      (fun s ↦ hu_unit (φ s) (squash_mem_Ioo hδ s))
  let ψ : ℝ → ℝ := fun t ↦ (t - t₀) * (Real.sqrt (δ * δ - (t - t₀) * (t - t₀)))⁻¹
  refine ⟨fun t ↦ Q_glob (ψ t), fun i j t ht ↦ ?_, fun t _ ↦ hQ_unit (ψ t), fun t ht i ↦ ?_⟩
  · exact (hQ_ana.analyticAt i j (ψ t)).comp (analyticAt_unsquash ht)
  · dsimp only
    rw [hQ_col0 (ψ t) i]
    exact congrFun (congrArg u (squash_unsquash ht)) i

private def liftUnitarySucc {n : ℕ} (U_red : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
    (fun a ↦ Fin.cases 0 (fun b ↦ U_red a b) j) i

private lemma isEntrywiseAnalytic_liftUnitarySucc {n : ℕ}
    {U_red : ℝ → Matrix (Fin n) (Fin n) ℂ} (hU : IsEntrywiseAnalytic U_red) :
    IsEntrywiseAnalytic (fun t ↦ liftUnitarySucc (U_red t)) := fun i j t _ ↦ by
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simpa [liftUnitarySucc] using analyticAt_const
  · simpa [liftUnitarySucc] using analyticAt_const
  · simpa [liftUnitarySucc] using analyticAt_const
  · simpa [liftUnitarySucc] using hU.analyticAt a b t

private lemma liftUnitarySucc_mem_unitaryGroup {n : ℕ} {U_red : Matrix (Fin n) (Fin n) ℂ}
    (hU : U_red ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    liftUnitarySucc U_red ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hUr : U_redᴴ * U_red = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext i j
  change ((liftUnitarySucc U_red)ᴴ * liftUnitarySucc U_red) i j =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp [liftUnitarySucc]
  · simp [liftUnitarySucc, (Fin.succ_ne_zero b).symm]
  · simp [liftUnitarySucc]
  · have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) hUr
    simpa [liftUnitarySucc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.succ_inj] using hab

private lemma deflate_unitary_spectral_step {n : ℕ}
    {H Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {lam0 : ℝ}
    {U_red : Matrix (Fin n) (Fin n) ℂ} {lam_red : Fin n → ℝ}
    (hHerm : H.IsHermitian)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (heig : H.mulVec (fun i ↦ Q i 0) = (lam0 : ℂ) • fun i ↦ Q i 0)
    (hred : (Matrix.of fun a b ↦ (Qᴴ * H * Q) a.succ b.succ) =
      U_red * Matrix.diagonal (fun a ↦ (lam_red a : ℂ)) * U_redᴴ) :
    H = (Q * liftUnitarySucc U_red) *
      Matrix.diagonal (fun i ↦ (Fin.cases (motive := fun _ ↦ ℝ) lam0 (fun a ↦ lam_red a) i : ℂ)) *
      (Q * liftUnitarySucc U_red)ᴴ := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Qᴴ * H * Q
  let d : Fin (n + 1) → ℂ :=
    fun i ↦ (Fin.cases (motive := fun _ ↦ ℝ) lam0 (fun a ↦ lam_red a) i : ℂ)
  have hQ_r : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hQ_l : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have hB_col0 : ∀ i : Fin (n + 1), B i 0 = if i = 0 then (lam0 : ℂ) else 0 := fun i ↦ by
    have hHQ0 : ∀ k, (H * Q) k 0 = (lam0 : ℂ) * Q k 0 := fun k ↦ by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun heig k
    calc B i 0 = ∑ k : Fin (n + 1), starRingEnd ℂ (Q k i) * (H * Q) k 0 := by
          simp [B, Matrix.mul_assoc, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = (lam0 : ℂ) * ∑ k : Fin (n + 1), starRingEnd ℂ (Q k i) * Q k 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hHQ0 k]; ring
      _ = (lam0 : ℂ) * (Qᴴ * Q) i 0 := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = if i = 0 then (lam0 : ℂ) else 0 := by
          rw [hQ_l, Matrix.one_apply]; split_ifs <;> ring
  have hB_row0 : ∀ j : Fin (n + 1), B 0 j = if j = 0 then (lam0 : ℂ) else 0 := fun j ↦ by
    have hB_herm : Bᴴ = B := by
      simp [B, Matrix.conjTranspose_mul, hHerm.eq, Matrix.mul_assoc]
    have h0j : B 0 j = starRingEnd ℂ (B j 0) := by
      have := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M 0 j) hB_herm
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [h0j, hB_col0 j]
    split_ifs <;> simp
  have hB_diag : B = liftUnitarySucc U_red * Matrix.diagonal d * (liftUnitarySucc U_red)ᴴ := by
    ext i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · rw [hB_col0 0]
      simp [liftUnitarySucc, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
    · rw [hB_row0 b.succ]
      simp [liftUnitarySucc, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
    · rw [hB_col0 a.succ]
      simp [liftUnitarySucc, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
    · have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) hred
      dsimp only [Matrix.of_apply] at hab
      change (Qᴴ * H * Q) a.succ b.succ = _
      rw [hab]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_succ, liftUnitarySucc, d]
  calc H = (Q * Qᴴ) * H * (Q * Qᴴ) := by simp [hQ_r]
    _ = Q * B * Qᴴ := by simp only [B, Matrix.mul_assoc]
    _ = Q * (liftUnitarySucc U_red * Matrix.diagonal d * (liftUnitarySucc U_red)ᴴ) * Qᴴ := by
        rw [hB_diag]
    _ = (Q * liftUnitarySucc U_red) * Matrix.diagonal d * (Q * liftUnitarySucc U_red)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Local Rellich unitary spectral decomposition by induction on matrix size `d`. -/
private lemma exists_local_rellich_unitary :
    ∀ (d : ℕ) {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {t₀ : ℝ},
      (∀ i j, AnalyticAt ℝ (fun t ↦ H t i j) t₀) →
      (∀ᶠ t in 𝓝 t₀, (H t).IsHermitian) →
      ∃ δ > 0, ∃ (U : ℝ → Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ → ℝ),
        (∀ i j, AnalyticOnNhd ℝ (fun t ↦ U t i j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
        (∀ i, AnalyticOnNhd ℝ (lam i) (Ioo (t₀ - δ) (t₀ + δ))) ∧
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), U t ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          H t = U t * Matrix.diagonal (fun i ↦ (lam i t : ℂ)) * (U t)ᴴ
  | 0, H, t₀, _, _ =>
    ⟨1, zero_lt_one, fun _ ↦ 1, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun _ _ ↦ (Matrix.unitaryGroup (Fin 0) ℂ).one_mem,
      fun _ _ ↦ Matrix.ext fun i ↦ Fin.elim0 i⟩
  | n + 1, H, t₀, hH_ana, hH_herm => by
    obtain ⟨δ₁, hδ₁, μ, hμ_ana, hμ_fac⟩ :=
      RobustControl.exists_analyticOnNhd_charpoly_eq_prod_of_isHermitian hH_ana hH_herm
    let lam0 : ℝ → ℝ := μ 0
    have hlam0_ana : AnalyticAt ℝ lam0 t₀ := hμ_ana 0 t₀ ⟨by linarith, by linarith⟩
    have hroot : ∀ᶠ t in 𝓝 t₀, (H t).charpoly.IsRoot (lam0 t : ℂ) := by
      filter_upwards [Ioo_mem_nhds (by linarith : t₀ - δ₁ < t₀) (by linarith : t₀ < t₀ + δ₁)]
        with t ht
      rw [hμ_fac t ht, IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp [lam0])
    obtain ⟨δ₂, hδ₂, u, hu_ana, hu_unit, hu_eig⟩ :=
      exists_local_analytic_unit_eigenvector hH_ana hlam0_ana hroot
    obtain ⟨Q, hQ_ana, hQ_unit, hQ_col0⟩ :=
      exists_local_unitary_first_col hδ₂ hu_ana hu_unit
    let B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t ↦ (Q t)ᴴ * H t * Q t
    let H_red : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ Matrix.of fun a b ↦ B t a.succ b.succ
    have ht₀_2 : t₀ ∈ Ioo (t₀ - δ₂) (t₀ + δ₂) := ⟨by linarith, by linarith⟩
    have hB_ana_at : ∀ i j, AnalyticAt ℝ (fun t ↦ B t i j) t₀ := fun i j ↦ by
      dsimp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact analyticAt_finset_sum_univ fun l ↦
        (analyticAt_finset_sum_univ fun k ↦
          ((Complex.conjCLE.analyticAt _).comp (hQ_ana k i t₀ ht₀_2)).mul (hH_ana k l)).mul
          (hQ_ana l j t₀ ht₀_2)
    have hH_red_herm : ∀ᶠ t in 𝓝 t₀, (H_red t).IsHermitian := by
      filter_upwards [hH_herm] with t ht
      rw [Matrix.IsHermitian]
      ext a b
      have hB_herm : (B t)ᴴ = B t := by
        simp [B, Matrix.conjTranspose_mul, ht.eq, Matrix.mul_assoc]
      simpa [H_red, Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M a.succ b.succ) hB_herm
    obtain ⟨δ₄, hδ₄, U_red, lam_red, hU_red_ana, hlam_red_ana, hU_red_unit, hH_red_eq⟩ :=
      exists_local_rellich_unitary n (H := H_red) (t₀ := t₀)
        (fun a b ↦ hB_ana_at a.succ b.succ) hH_red_herm
    obtain ⟨δ₅, hδ₅, hH_herm_ball⟩ := Metric.eventually_nhds_iff.mp hH_herm
    let δ := min δ₁ (min δ₂ (min δ₄ δ₅))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₄ hδ₅))
    have hle1 : δ ≤ δ₁ := min_le_left _ _
    have hle2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hle4 : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hle5 : δ ≤ δ₅ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let U : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t ↦ Q t * liftUnitarySucc (U_red t)
    let lam : Fin (n + 1) → ℝ → ℝ := fun i t ↦ Fin.cases (lam0 t) (fun a ↦ lam_red a t) i
    refine ⟨δ, hδ, U, lam, fun i j t ht ↦ ?_, fun i t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht2 : t ∈ Ioo (t₀ - δ₂) (t₀ + δ₂) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht4 : t ∈ Ioo (t₀ - δ₄) (t₀ + δ₄) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp only [U, Matrix.mul_apply]
      refine analyticAt_finset_sum_univ fun l ↦ (hQ_ana i l t ht2).mul ?_
      refine Fin.cases ?_ (fun a ↦ ?_) l <;> refine Fin.cases ?_ (fun b ↦ ?_) j
      · simpa [liftUnitarySucc] using analyticAt_const
      · simpa [liftUnitarySucc] using analyticAt_const
      · simpa [liftUnitarySucc] using analyticAt_const
      · simpa [liftUnitarySucc] using hU_red_ana a b t ht4
    · have ht1 : t ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht4 : t ∈ Ioo (t₀ - δ₄) (t₀ + δ₄) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine Fin.cases ?_ (fun a ↦ ?_) i
      · simpa [lam, lam0] using hμ_ana 0 t ht1
      · simpa [lam] using hlam_red_ana a t ht4
    · have ht2 : t ∈ Ioo (t₀ - δ₂) (t₀ + δ₂) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht4 : t ∈ Ioo (t₀ - δ₄) (t₀ + δ₄) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem (hQ_unit t ht2)
        (liftUnitarySucc_mem_unitaryGroup (hU_red_unit t ht4))
    · have ht2 : t ∈ Ioo (t₀ - δ₂) (t₀ + δ₂) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht4 : t ∈ Ioo (t₀ - δ₄) (t₀ + δ₄) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht5 : dist t t₀ < δ₅ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcol : (fun i ↦ Q t i 0) = u t := funext (hQ_col0 t ht2)
      exact deflate_unitary_spectral_step (hH_herm_ball ht5) (hQ_unit t ht2)
        (hcol ▸ hu_eig t ht2) (hH_red_eq t ht4)

/-- **Global Rellich unitary spectral decomposition on `ℝ`**: for any entrywise real-analytic
Hermitian matrix path `H : ℝ → Matrix (Fin d) (Fin d) ℂ`, there exist an entrywise real-analytic
unitary matrix path `U` and real-analytic scalar eigenvalue branches `lam : Fin d → ℝ → ℝ` on
`Set.univ` such that `H t = U t * Matrix.diagonal (fun i ↦ (lam i t : ℂ)) * (U t)ᴴ` for all
`t : ℝ`. -/
theorem exists_rellich_unitary_spectral {d : ℕ} {H : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hH_ana : IsEntrywiseAnalytic H) (hH_herm : ∀ t, (H t).IsHermitian) :
    ∃ (U : ℝ → Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ → ℝ),
      IsEntrywiseAnalytic U ∧
      (∀ i, AnalyticOnNhd ℝ (lam i) Set.univ) ∧
      (∀ t, U t ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      ∀ t, H t = U t * Matrix.diagonal (fun i ↦ (lam i t : ℂ)) * (U t)ᴴ := by
  induction d with
  | zero =>
    exact ⟨fun _ ↦ 1, fun i ↦ Fin.elim0 i, isEntrywiseAnalytic_const 1,
      fun i ↦ Fin.elim0 i, fun _ ↦ (Matrix.unitaryGroup (Fin 0) ℂ).one_mem,
      fun _ ↦ Matrix.ext fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    classical
    obtain ⟨μ, hμ_ana, hμ_fac⟩ :=
      RobustControl.exists_analyticOnNhd_charpoly_eq_prod_univ hH_ana hH_herm
    let lam0 : ℝ → ℝ := μ 0
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ ∀ t : ℝ, μ j t = lam0 t
    have h0S : (0 : Fin (n + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, fun _ ↦ rfl⟩
    have hchart : ∀ t₀ : ℝ, ∃ (δ : ℝ) (U_loc : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (ν_loc : Fin (n + 1) → ℝ → ℝ) (σ : Equiv.Perm (Fin (n + 1))),
        0 < δ ∧
        (∀ i j, AnalyticOnNhd ℝ (fun t ↦ U_loc t i j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), U_loc t ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) ∧
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          H t = U_loc t * Matrix.diagonal (fun k ↦ (ν_loc k t : ℂ)) * (U_loc t)ᴴ) ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ i, μ i t = ν_loc (σ i) t := fun t₀ ↦ by
      obtain ⟨δ, hδ, U_loc, ν_loc, hU_ana, hν_ana, hU_unit, hH_eq⟩ :=
        exists_local_rellich_unitary (n + 1) (fun i j ↦ hH_ana.analyticAt i j t₀)
          (Filter.Eventually.of_forall hH_herm)
      have hchar : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          ∏ i, (X - C ((μ i t : ℝ) : ℂ)) = ∏ k, (X - C ((ν_loc k t : ℝ) : ℂ)) := fun t ht ↦ by
        have hUl : (U_loc t)ᴴ * U_loc t = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU_unit t ht)
        rw [← hμ_fac t, hH_eq t ht, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
          hUl, Matrix.one_mul, Matrix.charpoly_diagonal]
      obtain ⟨σ, hσ⟩ := RobustControl.rellich_perm_eq_of_Ioo (by linarith : t₀ - δ < t₀ + δ)
        (fun i ↦ (hμ_ana i).mono (subset_univ _)) hν_ana hchar
      exact ⟨δ, U_loc, ν_loc, σ, hδ, hU_ana, hU_unit, hH_eq, hσ⟩
    choose δ U_loc ν_loc σ hδ hU_loc_ana hU_loc_unit hH_loc_eq hσ_eq using hchart
    let D_proj : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun t₀ ↦ Matrix.diagonal fun k ↦ if (σ t₀).symm k ∈ S then (1 : ℂ) else 0
    let P_loc : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun t₀ t ↦ U_loc t₀ t * D_proj t₀ * (U_loc t₀ t)ᴴ
    have hD_herm : ∀ t₀, (D_proj t₀)ᴴ = D_proj t₀ := fun t₀ ↦ by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [D_proj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
        split_ifs <;> simp
      · simp [D_proj, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hD_idem : ∀ t₀, D_proj t₀ * D_proj t₀ = D_proj t₀ := fun t₀ ↦ by
      simp only [D_proj, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; split_ifs <;> ring
    have hP_loc_ana : ∀ t₀ i j,
        AnalyticOnNhd ℝ (fun t ↦ P_loc t₀ t i j) (Ioo (t₀ - δ t₀) (t₀ + δ t₀)) :=
      fun t₀ i j t ht ↦ by
        dsimp only [P_loc, Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact analyticAt_finset_sum_univ fun l ↦
          (analyticAt_finset_sum_univ fun k ↦
            (hU_loc_ana t₀ i k t ht).mul analyticAt_const).mul
            ((Complex.conjCLE.analyticAt _).comp (hU_loc_ana t₀ j l t ht))
    have hP_loc_herm : ∀ t₀ t, (P_loc t₀ t)ᴴ = P_loc t₀ t := fun t₀ t ↦ by
      simp [P_loc, Matrix.conjTranspose_mul, hD_herm t₀, Matrix.mul_assoc]
    have hP_loc_idem : ∀ t₀, ∀ t ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀),
        P_loc t₀ t * P_loc t₀ t = P_loc t₀ t := fun t₀ t ht ↦ by
      have hUl : (U_loc t₀ t)ᴴ * U_loc t₀ t = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (hU_loc_unit t₀ t ht)
      calc P_loc t₀ t * P_loc t₀ t
          = U_loc t₀ t * D_proj t₀ * ((U_loc t₀ t)ᴴ * U_loc t₀ t) *
              D_proj t₀ * (U_loc t₀ t)ᴴ := by simp only [P_loc, Matrix.mul_assoc]
        _ = U_loc t₀ t * (D_proj t₀ * D_proj t₀) * (U_loc t₀ t)ᴴ := by
              rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P_loc t₀ t := by rw [hD_idem t₀]
    have hHP_loc : ∀ t₀, ∀ t ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀),
        H t * P_loc t₀ t = (lam0 t : ℂ) • P_loc t₀ t := fun t₀ t ht ↦ by
      have hUl : (U_loc t₀ t)ᴴ * U_loc t₀ t = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (hU_loc_unit t₀ t ht)
      have hdiag : Matrix.diagonal (fun k ↦ (ν_loc t₀ k t : ℂ)) * D_proj t₀ =
          (lam0 t : ℂ) • D_proj t₀ := by
        simp only [D_proj, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
        congr 1; ext k
        by_cases hk : (σ t₀).symm k ∈ S
        · have hμk : μ ((σ t₀).symm k) t = lam0 t := (Finset.mem_filter.mp hk).2 t
          have hνk : ν_loc t₀ k t = lam0 t := by
            have := hσ_eq t₀ t ht ((σ t₀).symm k)
            simpa using this.symm.trans hμk
          simp [hk, hνk]
        · simp [hk]
      calc H t * P_loc t₀ t
          = U_loc t₀ t * Matrix.diagonal (fun k ↦ (ν_loc t₀ k t : ℂ)) *
              ((U_loc t₀ t)ᴴ * U_loc t₀ t) * D_proj t₀ * (U_loc t₀ t)ᴴ := by
            rw [hH_loc_eq t₀ t ht]; simp only [P_loc, Matrix.mul_assoc]
        _ = U_loc t₀ t * (Matrix.diagonal (fun k ↦ (ν_loc t₀ k t : ℂ)) * D_proj t₀) *
              (U_loc t₀ t)ᴴ := by rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (lam0 t : ℂ) • P_loc t₀ t := by
            rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    have hmul_nc : ∀ (t₁ t₂ t : ℝ),
        t ∈ Ioo (t₁ - δ t₁) (t₁ + δ t₁) →
        t ∈ Ioo (t₂ - δ t₂) (t₂ + δ t₂) →
        (∀ j, j ∉ S → μ j t ≠ lam0 t) →
        P_loc t₁ t * P_loc t₂ t = P_loc t₂ t := fun t₁ t₂ t ht₁ ht₂ hnc ↦ by
      have hU1_l : (U_loc t₁ t)ᴴ * U_loc t₁ t = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (hU_loc_unit t₁ t ht₁)
      have hU1_r : U_loc t₁ t * (U_loc t₁ t)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (hU_loc_unit t₁ t ht₁)
      have hU1H : (U_loc t₁ t)ᴴ * H t =
          Matrix.diagonal (fun k ↦ (ν_loc t₁ k t : ℂ)) * (U_loc t₁ t)ᴴ := by
        rw [hH_loc_eq t₁ t ht₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1_l, Matrix.one_mul]
      have hrel : Matrix.diagonal (fun k ↦ (ν_loc t₁ k t : ℂ)) * ((U_loc t₁ t)ᴴ * P_loc t₂ t) =
          (lam0 t : ℂ) • ((U_loc t₁ t)ᴴ * P_loc t₂ t) := by
        calc Matrix.diagonal (fun k ↦ (ν_loc t₁ k t : ℂ)) * ((U_loc t₁ t)ᴴ * P_loc t₂ t)
            = ((U_loc t₁ t)ᴴ * H t) * P_loc t₂ t := by rw [hU1H, Matrix.mul_assoc]
          _ = (U_loc t₁ t)ᴴ * (H t * P_loc t₂ t) := by rw [Matrix.mul_assoc]
          _ = (lam0 t : ℂ) • ((U_loc t₁ t)ᴴ * P_loc t₂ t) := by
                rw [hHP_loc t₂ t ht₂, Matrix.mul_smul]
      have hD1 : D_proj t₁ * ((U_loc t₁ t)ᴴ * P_loc t₂ t) = (U_loc t₁ t)ᴴ * P_loc t₂ t := by
        ext k l
        simp only [D_proj, Matrix.diagonal_mul]
        by_cases hk : (σ t₁).symm k ∈ S
        · simp [hk]
        · simp only [hk, ↓reduceIte, zero_mul]
          have hentry := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M k l) hrel
          simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hentry
          have hsub :
              ((ν_loc t₁ k t : ℂ) - (lam0 t : ℂ)) * ((U_loc t₁ t)ᴴ * P_loc t₂ t) k l = 0 := by
            linear_combination hentry
          have hν_eq : ν_loc t₁ k t = μ ((σ t₁).symm k) t := by
            simpa using (hσ_eq t₁ t ht₁ ((σ t₁).symm k)).symm
          have hne : (ν_loc t₁ k t : ℂ) - (lam0 t : ℂ) ≠ 0 := by
            rw [hν_eq, sub_ne_zero, ne_eq, Complex.ofReal_inj]
            exact hnc _ hk
          exact ((mul_eq_zero.mp hsub).resolve_left hne).symm
      calc P_loc t₁ t * P_loc t₂ t
          = U_loc t₁ t * (D_proj t₁ * ((U_loc t₁ t)ᴴ * P_loc t₂ t)) := by
            simp only [P_loc, Matrix.mul_assoc]
        _ = (U_loc t₁ t * (U_loc t₁ t)ᴴ) * P_loc t₂ t := by rw [hD1, Matrix.mul_assoc]
        _ = P_loc t₂ t := by rw [hU1_r, Matrix.one_mul]
    have hP_ovlp : ∀ (t₁ t₂ x : ℝ),
        x ∈ Ioo (t₁ - δ t₁) (t₁ + δ t₁) →
        x ∈ Ioo (t₂ - δ t₂) (t₂ + δ t₂) →
        P_loc t₁ x = P_loc t₂ x := fun t₁ t₂ x hx₁ hx₂ ↦ by
      have hnc_ev : ∀ j : Fin (n + 1), ∀ᶠ t in 𝓝[≠] x, j ∉ S → μ j t ≠ lam0 t := fun j ↦ by
        by_cases hjS : j ∈ S
        · exact Filter.Eventually.of_forall fun _ hnot ↦ False.elim (hnot hjS)
        · rcases (hμ_ana j x trivial).eventually_eq_or_eventually_ne (hμ_ana 0 x trivial) with
            heq_ev | hne_ev
          · exfalso
            have hall := (hμ_ana j).eqOn_of_preconnected_of_eventuallyEq (hμ_ana 0)
              isPreconnected_univ trivial heq_ev
            exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun t ↦ hall trivial⟩)
          · exact hne_ev.mono fun _ ht _ ↦ ht
      have heq_punc : ∀ᶠ t in 𝓝[≠] x, P_loc t₁ t = P_loc t₂ t := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₁),
          nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₂),
          eventually_all.mpr hnc_ev] with t ht₁ ht₂ hnc
        have h12 : P_loc t₁ t * P_loc t₂ t = P_loc t₂ t := hmul_nc t₁ t₂ t ht₁ ht₂ hnc
        have h21 : P_loc t₂ t * P_loc t₁ t = P_loc t₁ t := hmul_nc t₂ t₁ t ht₂ ht₁ hnc
        calc P_loc t₁ t = P_loc t₂ t * P_loc t₁ t := h21.symm
          _ = (P_loc t₁ t * P_loc t₂ t)ᴴ := by
                rw [Matrix.conjTranspose_mul, hP_loc_herm t₁ t, hP_loc_herm t₂ t]
          _ = (P_loc t₂ t)ᴴ := by rw [h12]
          _ = P_loc t₂ t := hP_loc_herm t₂ t
      ext a b
      have hfreq : ∃ᶠ t in 𝓝[≠] x, P_loc t₁ t a b = P_loc t₂ t a b :=
        (heq_punc.mono fun t ht ↦ congrArg (fun M ↦ M a b) ht).frequently
      have hev_nhds : (fun t ↦ P_loc t₁ t a b) =ᶠ[𝓝 x] fun t ↦ P_loc t₂ t a b :=
        ((hP_loc_ana t₁ a b x hx₁).frequently_eq_iff_eventually_eq
          (hP_loc_ana t₂ a b x hx₂)).mp hfreq
      exact hev_nhds.eq_of_nhds
    have hself_mem : ∀ x : ℝ, x ∈ Ioo (x - δ x) (x + δ x) :=
      fun x ↦ ⟨by linarith [hδ x], by linarith [hδ x]⟩
    let P_glob : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun x ↦ P_loc x x
    have hP_glob_ana : IsEntrywiseAnalytic P_glob := fun a b t₀ _ ↦ by
      have hev : (fun x ↦ P_glob x a b) =ᶠ[𝓝 t₀] fun x ↦ P_loc t₀ x a b := by
        filter_upwards [isOpen_Ioo.mem_nhds (hself_mem t₀)] with x hx
        exact congrArg (fun M ↦ M a b) (hP_ovlp x t₀ x (hself_mem x) hx)
      exact (hP_loc_ana t₀ a b t₀ (hself_mem t₀)).congr hev.symm
    have hP_glob_herm : ∀ t, (P_glob t)ᴴ = P_glob t := fun t ↦ hP_loc_herm t t
    have hP_glob_idem : ∀ t, P_glob t * P_glob t = P_glob t :=
      fun t ↦ hP_loc_idem t t (hself_mem t)
    have hHP_glob : ∀ t, H t * P_glob t = (lam0 t : ℂ) • P_glob t :=
      fun t ↦ hHP_loc t t (hself_mem t)
    let k₀ : Fin (n + 1) := σ 0 0
    let u₀ : Fin (n + 1) → ℂ := fun i ↦ U_loc 0 0 i k₀
    have hU0_l : (U_loc 0 0)ᴴ * U_loc 0 0 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (hU_loc_unit 0 0 (hself_mem 0))
    have hu₀_unit : star u₀ ⬝ᵥ u₀ = 1 := by
      have hentry := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M k₀ k₀) hU0_l
      simpa [u₀, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
        using hentry
    have hu₀_proj : (P_glob 0).mulVec u₀ = u₀ := by
      have hu₀_single : u₀ = (U_loc 0 0).mulVec (Pi.single k₀ 1) := by
        ext i; simp [u₀, Matrix.mulVec_single]
      have hk₀S : (σ 0).symm k₀ ∈ S := by simpa [k₀] using h0S
      have hDk₀ : (D_proj 0).mulVec (Pi.single k₀ 1) = Pi.single k₀ 1 := by
        simp [D_proj, hk₀S]
      calc (P_glob 0).mulVec u₀
          = (U_loc 0 0 * D_proj 0 * ((U_loc 0 0)ᴴ * U_loc 0 0)).mulVec (Pi.single k₀ 1) := by
            dsimp only [P_glob, P_loc]
            rw [hu₀_single, Matrix.mulVec_mulVec]
            simp only [Matrix.mul_assoc]
        _ = (U_loc 0 0).mulVec ((D_proj 0).mulVec (Pi.single k₀ 1)) := by
            rw [hU0_l, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = u₀ := by rw [hDk₀, ← hu₀_single]
    obtain ⟨W, hW_ana, _, hW_unit, hPW⟩ :=
      exists_kato_projection_transport hP_glob_ana hP_glob_herm hP_glob_idem 0
    let u : ℝ → Fin (n + 1) → ℂ := fun t ↦ (W t).mulVec u₀
    have hu_ana : ∀ i, AnalyticOnNhd ℝ (fun t ↦ u t i) Set.univ := fun i t _ ↦
      analyticAt_finset_sum_univ fun j ↦ (hW_ana.analyticAt i j t).mul analyticAt_const
    have hu_unit : ∀ t, star (u t) ⬝ᵥ u t = 1 := fun t ↦ by
      have hWl : (W t)ᴴ * W t = 1 := Matrix.mem_unitaryGroup_iff'.mp (hW_unit t)
      calc star (u t) ⬝ᵥ u t
          = star u₀ ⬝ᵥ (((W t)ᴴ * W t).mulVec u₀) := by
            dsimp only [u]
            symm
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_conjTranspose, star_star]
        _ = star u₀ ⬝ᵥ u₀ := by rw [hWl, Matrix.one_mulVec]
        _ = 1 := hu₀_unit
    have hu_eig : ∀ t, (H t).mulVec (u t) = (lam0 t : ℂ) • u t := fun t ↦ by
      have hPu : (P_glob t).mulVec (u t) = u t := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, hPW t, ← Matrix.mulVec_mulVec, hu₀_proj]
      calc (H t).mulVec (u t)
          = (H t * P_glob t).mulVec (u t) := by rw [← Matrix.mulVec_mulVec, hPu]
        _ = (lam0 t : ℂ) • u t := by rw [hHP_glob t, Matrix.smul_mulVec, hPu]
    obtain ⟨Q, hQ_ana, hQ_unit, hQ_col0⟩ := exists_global_unitary_first_col hu_ana hu_unit
    let B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t ↦ (Q t)ᴴ * H t * Q t
    have hB_ana : IsEntrywiseAnalytic B :=
      isEntrywiseAnalytic_mul
        (isEntrywiseAnalytic_mul (isEntrywiseAnalytic_conjTranspose hQ_ana) hH_ana) hQ_ana
    let H_red : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ Matrix.of fun a b ↦ B t a.succ b.succ
    have hH_red_ana : IsEntrywiseAnalytic H_red := fun a b ↦ hB_ana a.succ b.succ
    have hH_red_herm : ∀ t, (H_red t).IsHermitian := fun t ↦ by
      rw [Matrix.IsHermitian]
      ext a b
      have hB_herm : (B t)ᴴ = B t := by
        simp [B, Matrix.conjTranspose_mul, (hH_herm t).eq, Matrix.mul_assoc]
      simpa [H_red, Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M a.succ b.succ) hB_herm
    obtain ⟨U_red, lam_red, hU_red_ana, hlam_red_ana, hU_red_unit, hH_red_eq⟩ :=
      ih hH_red_ana hH_red_herm
    refine ⟨fun t ↦ Q t * liftUnitarySucc (U_red t),
      fun i t ↦ Fin.cases (lam0 t) (fun a ↦ lam_red a t) i,
      isEntrywiseAnalytic_mul hQ_ana (isEntrywiseAnalytic_liftUnitarySucc hU_red_ana),
      fun i ↦ Fin.cases (hμ_ana 0) hlam_red_ana i,
      fun t ↦ (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem (hQ_unit t)
        (liftUnitarySucc_mem_unitaryGroup (hU_red_unit t)),
      fun t ↦ deflate_unitary_spectral_step (hH_herm t) (hQ_unit t) ?_ (hH_red_eq t)⟩
    have hcol : (fun i ↦ Q t i 0) = u t := funext (hQ_col0 t)
    rw [hcol]
    exact hu_eig t

/-- **Global Rellich unitary spectral decomposition for affine Hermitian pencils**: for any pair of
Hermitian matrices `A, ΔA : Matrix (Fin d) (Fin d) ℂ`, there exist an entrywise real-analytic
unitary matrix path `U` and real-analytic scalar eigenvalue branches `lam : Fin d → ℝ → ℝ` on
`Set.univ` factoring `A + (t : ℂ) • ΔA = U t * Matrix.diagonal (fun i ↦ (lam i t : ℂ)) * (U t)ᴴ`
for all `t : ℝ`. -/
theorem exists_rellich_unitary_spectral_affine {d : ℕ} {A ΔA : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian) :
    ∃ (U : ℝ → Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ → ℝ),
      IsEntrywiseAnalytic U ∧
      (∀ i, AnalyticOnNhd ℝ (lam i) Set.univ) ∧
      (∀ t, U t ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * Matrix.diagonal (fun i ↦ (lam i t : ℂ)) * (U t)ᴴ := by
  refine exists_rellich_unitary_spectral (isEntrywiseAnalytic_affine A ΔA) fun t ↦ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, hA.eq, hΔA.eq]

end RellichUnitary

end Papers.arxiv_2509_10688
end
