module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.QuantumFisher
public import Papers.arxiv_2512_12944.NLayer
public import Papers.arxiv_2512_12944.Curvature

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# N–Q–S Architecture, Main Structural Result, and Examples (`arXiv:2512.12944v1`, §§1, 8)

Formalizes Section 1 (Definition 1.1 and Theorem 1.2) and Section 8 (Sections 8.1 and 8.2) of
Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A Riemannian-Style Framework for
Quantum Channels* (`arXiv:2512.12944v1`), proved entirely under standard Lean axioms:

- **Example 8.1: Finite Markov chain as a 3-context line** (`chain3Graph`, `resetSemigroup`,
  `resetSemigroup_doeblin`, `resetSemigroup_contraction`, `chain3_intrinsicMetric`,
  `chain3_laplacian_eq`, `chain3LocalF`, `chain3_globalAction_eq`,
  `chain3_globalActionGeneral_eq`, `chain3_globalActionGeneral_factor2_eq`,
  `chain3_stationary_iff`):
  CPTP depolarizing/reset channel semigroup with exact spectral gap `g(C_i) = κ_i`, Doeblin
  minorization, S-layer intrinsic metric `g(C_i) = k_i + λ deg(C_i)`, N-layer context Laplacian,
  exact global action, and discrete Euler–Lagrange self-consistency equations.
- **Example 8.2: Qutrit pointer with `SU(3)` internal symmetry**
  (`qutrit_quadratic_intrinsicMetric`, `qutritCartanDiag`, `qutritGibbsState`, `qutritGibbsProb`,
  `qutritGibbsState_eq_diagonal`, `qutritGibbs_hessian_eq_beta_sq_cov`): quadratic Cartan-space
  intrinsic metric `g = K`, explicit `SU(3)`-covariant Gibbs family built via `Matrix.gibbsDensity`,
  and exact Hessian covariance identity `g_{ij}(C) = β² Cov_{ρ(β, h⋆)}(H_i, H_j)` via
  `classicalFisherLimit_hessian_diagonal` (see `README.md` `## Formalization Notes` for `β²`).
- **Section 1: N–Q–S architecture and main structural result** (`NQSArchitecture`,
  `NQSArchitecture.isSelfConsistentCharges`, `main_structural_result`, `chain3NQSArchitecture`):
  Definition 1.1 bundling the N-, Q-, and S-layers (fixing a uniform finite pointer dimension `n`
  and Cartan rank `r` across contexts `V`, coupling `qStar` to the Q-layer stationary Cartan
  charges and S-layer local optimality, and taking positive definiteness of the Hessian as part of
  Definition 1.1), Theorem 1.2 uniting self-consistent positive-definite intrinsic metrics,
  Doeblin-certified primitivity with Poisson sensitivity and Cartan response bounds, and discrete
  N-layer Euler–Lagrange stationarity, together with a concrete non-vacuity witness on a biased
  3-context qubit chain. The quantum Fisher / KMB / SLD metric clauses, NQS-connection and
  holonomy curvature clauses, and classical Riemannian geodesic / Fisher-limit clauses of informal
  Theorem 1.2 are proved in the dedicated modules `QuantumFisher.lean`, `Curvature.lean`, and
  `RiemannianLimit.lean`.

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`):
- Section 1, Definition 1.1 (`\label{def:NQS-architecture}`): `NQSArchitecture`,
  `chain3NQSArchitecture`.
- Section 1, Theorem 1.2 (`\label{thm:main-struct}`): `main_structural_result`.
- Section 8.1 (Finite Markov chain as a context line): `chain3Graph`, `resetSemigroup`,
  `resetSemigroup_doeblin`, `resetSemigroup_contraction`, `chain3_intrinsicMetric`,
  `chain3_laplacian_eq`, `chain3LocalF`, `chain3_globalAction_eq`,
  `chain3_globalActionGeneral_eq`, `chain3_globalActionGeneral_factor2_eq`,
  `chain3_stationary_iff`.
- Section 8.2 (A qutrit pointer with `SU(3)` internal symmetry): `qutrit_quadratic_intrinsicMetric`,
  `qutritCartanDiag`, `qutritGibbsState`, `qutritGibbsProb`, `qutritGibbsState_eq_diagonal`,
  `qutritGibbs_hessian_eq_beta_sq_cov`.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_12944

/-! ### Private Calculus and Matrix Helpers -/

section PrivateHelpers

private lemma hasDerivAt_matrix_of_pi {n : Type*} [Finite n]
    {f : ℝ → n → n → ℂ} {f' : n → n → ℂ} {t : ℝ}
    (hf : ∀ a b : n, HasDerivAt (fun s : ℝ ↦ f s a b) (f' a b) t) :
    HasDerivAt (fun s : ℝ ↦ (f s : Matrix n n ℂ)) (f' : Matrix n n ℂ) t := by
  have : Fintype n := Fintype.ofFinite n
  have hpi : HasFDerivAt (fun s : ℝ ↦ fun a : n ↦ f s a)
      (ContinuousLinearMap.pi fun a : n ↦
        ContinuousLinearMap.pi fun b : n ↦
          ContinuousLinearMap.toSpanSingleton ℝ (f' a b)) t :=
    (hasFDerivAt_pi (φ := fun a : n ↦ fun s : ℝ ↦ f s a)).mpr fun a ↦
      (hasFDerivAt_pi (φ := fun b : n ↦ fun s : ℝ ↦ f s a b)).mpr fun b ↦ (hf a b).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  suffices heq :
      ContinuousLinearMap.toSpanSingleton ℝ f' =
        ContinuousLinearMap.pi fun a : n ↦
          ContinuousLinearMap.pi fun b : n ↦
            ContinuousLinearMap.toSpanSingleton ℝ (f' a b) by
    rwa [heq]
  ext c a
  simp

end PrivateHelpers

/-! ### Section 8.1: Finite Markov Chain as a 3-Context Line -/

section Chain3Example

/-- Nearest-neighbour graph on `Fin 3` (`0 ~ 1 ~ 2`, `0 ≁ 2`) with uniform coupling `w ≥ 0`
(Section 8.1). -/
def chain3Graph (w : ℝ) (hw : 0 ≤ w) : ContextGraph (Fin 3) where
  graph :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
      loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩ }
  weight i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
    then w else 0
  weight_nonneg i j := by split_ifs <;> linarith
  weight_symm i j := by fin_cases i <;> fin_cases j <;> simp
  weight_eq_zero_of_not_adj i j hadj := by
    dsimp only at hadj
    simp only [hadj, ↓reduceIte]

theorem chain3Graph_weight (w : ℝ) (hw : 0 ≤ w) (i j : Fin 3) :
    (chain3Graph w hw).weight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      then w else 0 := by rfl

/-- Depolarizing / reset CPTP quantum channel semigroup
`Φ_t(A) = e^{-κ t} A + (1 - e^{-κ t}) (Tr A) ρ₀` with GKLS generator
`L(A) = κ ((Tr A) ρ₀ - A)` (`κ > 0`, Section 8.1). -/
noncomputable def resetSemigroup {n : Type*} [Fintype n]
    (ρ₀ : Matrix n n ℂ) (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (κ : ℝ) (hκ : 0 < κ) : NQSChannelSemigroup n where
  channel t :=
    ((Real.exp (-κ * t) : ℝ) : ℂ) • LinearMap.id +
      ((1 - Real.exp (-κ * t) : ℝ) : ℂ) • replaceChannel ρ₀
  generator := (κ : ℂ) • (replaceChannel ρ₀ - LinearMap.id)
  stationaryState := ρ₀
  channel_zero := by
    ext A a b
    simp
  channel_add t s _ _ := by
    ext A a b
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, replaceChannel_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.trace_add, Matrix.trace_smul, hρ₀_dens.trace, mul_one, smul_eq_mul]
    have hexp : Real.exp (-κ * (t + s)) = Real.exp (-κ * t) * Real.exp (-κ * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    push_cast
    ring
  channel_cptp t ht := by
    have hp : 0 ≤ Real.exp (-κ * t) := (Real.exp_pos _).le
    have hq : 0 ≤ 1 - Real.exp (-κ * t) := by
      have hle : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    exact isQuantumChannel_convex_combo Matrix.IsQuantumChannel.id
      (isQuantumChannel_replaceChannel hρ₀_dens) hp hq (by ring)
  stationary_isDensity := hρ₀_dens
  stationary_posDef := hρ₀_pos
  stationary_fixed t _ := by
    ext a b
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      replaceChannel_apply, hρ₀_dens.trace, one_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  stationary_unique ρ hρ hfix := by
    have h1 := hfix 1 zero_le_one
    have hne : ((1 - Real.exp (-κ) : ℝ) : ℂ) ≠ 0 := by
      have hlt : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    ext a b
    have hab := congr_fun (congr_fun h1 a) b
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      replaceChannel_apply, hρ.trace, one_smul, mul_one, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one] at hab
    have hmul : ((1 - Real.exp (-κ) : ℝ) : ℂ) * (ρ a b - ρ₀ a b) = 0 := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination -hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  hasDerivAt_channel t _ A := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-κ * s)) (Real.exp (-κ * t) * (-κ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -κ * s) (-κ) t := by
        simpa using (hasDerivAt_id t).const_mul (-κ)
      exact (Real.hasDerivAt_exp (-κ * t)).comp t hlin
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-κ * s)) (-(Real.exp (-κ * t) * (-κ))) t :=
      hd1.const_sub 1
    have hentry : ∀ a b : n,
        HasDerivAt
          (fun s : ℝ ↦
            (Real.exp (-κ * s) : ℂ) * A a b +
              ((1 - Real.exp (-κ * s) : ℝ) : ℂ) * (A.trace * ρ₀ a b))
          (((Real.exp (-κ * t) * (-κ) : ℝ) : ℂ) * A a b +
            (((-(Real.exp (-κ * t) * (-κ)) : ℝ) : ℂ) * (A.trace * ρ₀ a b))) t :=
      fun a b ↦ (hd1.ofReal_comp.mul_const (A a b)).add
        (hd2.ofReal_comp.mul_const (A.trace * ρ₀ a b))
    have hmat := hasDerivAt_matrix_of_pi hentry
    let idMap : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.id
    suffices heq :
        (fun s : ℝ ↦
          (((Real.exp (-κ * s) : ℝ) : ℂ) • idMap +
            ((1 - Real.exp (-κ * s) : ℝ) : ℂ) • replaceChannel ρ₀) A) =
        (fun s : ℝ ↦
          ((fun a b : n ↦
            (Real.exp (-κ * s) : ℂ) * A a b +
              ((1 - Real.exp (-κ * s) : ℝ) : ℂ) * (A.trace * ρ₀ a b)) : Matrix n n ℂ)) ∧
        ((((Real.exp (-κ * t) : ℝ) : ℂ) • idMap +
            ((1 - Real.exp (-κ * t) : ℝ) : ℂ) • replaceChannel ρ₀)
          (((κ : ℂ) • (replaceChannel ρ₀ - idMap)) A)) =
        ((fun a b : n ↦
          ((Real.exp (-κ * t) * (-κ) : ℝ) : ℂ) * A a b +
            (((-(Real.exp (-κ * t) * (-κ)) : ℝ) : ℂ) * (A.trace * ρ₀ a b))) : Matrix n n ℂ) by
      change HasDerivAt
        (fun s : ℝ ↦
          (((Real.exp (-κ * s) : ℝ) : ℂ) • idMap +
            ((1 - Real.exp (-κ * s) : ℝ) : ℂ) • replaceChannel ρ₀) A) _ t
      rw [heq.1, heq.2]
      exact hmat
    refine ⟨?_, ?_⟩
    · ext s a b
      simp [idMap]
    · ext a b
      simp only [idMap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, replaceChannel_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.trace_sub, Matrix.trace_smul, hρ₀_dens.trace, mul_one,
        smul_eq_mul]
      push_cast
      ring
  generator_commute t _ := by
    ext A a b
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, replaceChannel_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, hρ₀_dens.trace, mul_one, smul_eq_mul]
    push_cast
    ring

@[simp]
theorem resetSemigroup_stationaryState {n : Type*} [Fintype n]
    (ρ₀ : Matrix n n ℂ) (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (κ : ℝ) (hκ : 0 < κ) :
    (resetSemigroup ρ₀ hρ₀_dens hρ₀_pos κ hκ).stationaryState = ρ₀ := by rfl

@[simp]
theorem resetSemigroup_channel_apply {n : Type*} [Fintype n]
    (ρ₀ : Matrix n n ℂ) (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (A : Matrix n n ℂ) :
    (resetSemigroup ρ₀ hρ₀_dens hρ₀_pos κ hκ).channel t A =
      ((Real.exp (-κ * t) : ℝ) : ℂ) • A +
        ((1 - Real.exp (-κ * t) : ℝ) : ℂ) • (A.trace • ρ₀) := by
  simp [resetSemigroup]

@[simp]
theorem resetSemigroup_generator_apply {n : Type*} [Fintype n]
    (ρ₀ : Matrix n n ℂ) (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (A : Matrix n n ℂ) :
    (resetSemigroup ρ₀ hρ₀_dens hρ₀_pos κ hκ).generator A =
      (κ : ℂ) • (A.trace • ρ₀ - A) := by
  simp [resetSemigroup]

/-- The reset semigroup satisfies Doeblin minorization at `t₀ = 1` with `ε = 1 - e^{-κ} > 0`. -/
theorem resetSemigroup_doeblin {n : Type*} [Fintype n]
    (ρ₀ : Matrix n n ℂ) (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (κ : ℝ) (hκ : 0 < κ) :
    HasDoeblinMinorization
      (resetSemigroup ρ₀ hρ₀_dens hρ₀_pos κ hκ).channel ρ₀ := by
  rw [hasDoeblinMinorization_iff]
  refine ⟨1, zero_lt_one, 1 - Real.exp (-κ), ?_, fun ρ hρ ↦ ?_⟩
  · have hlt : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · have hdiff :
        (resetSemigroup ρ₀ hρ₀_dens hρ₀_pos κ hκ).channel 1 ρ - (1 - Real.exp (-κ)) • ρ₀ =
          Real.exp (-κ) • ρ := by
      ext a b
      simp [hρ.trace, Complex.real_smul]
    rw [hdiff]
    exact hρ.posSemidef.smul (Real.exp_pos _).le

/-- Exact exponential contraction `‖Φ_t(ρ) - ρ₀‖₁ = e^{-κ t} ‖ρ - ρ₀‖₁` of the reset semigroup
in canonical `Matrix.traceNorm` (Section 8.1, exact spectral gap `g(C_i) = κ_i`, unit prefactor
`M = 1`). -/
theorem resetSemigroup_contraction {n : Type*} [Fintype n]
    (ρ₀ : Matrix n n ℂ) (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (κ : ℝ) (hκ : 0 < κ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (t : ℝ) :
    ((resetSemigroup ρ₀ hρ₀_dens hρ₀_pos κ hκ).channel t ρ - ρ₀).traceNorm =
      Real.exp (-κ * t) * (ρ - ρ₀).traceNorm := by
  have hdiff :
      (resetSemigroup ρ₀ hρ₀_dens hρ₀_pos κ hκ).channel t ρ - ρ₀ =
        Real.exp (-κ * t) • (ρ - ρ₀) := by
    ext a b
    simp only [resetSemigroup_channel_apply, hρ.trace, one_smul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  rw [hdiff, traceNorm_real_smul, abs_of_pos (Real.exp_pos _)]

/-- Intrinsic metric on the 3-context line (Section 8.1):
`g(C_0) = k_0 + λ`, `g(C_1) = k_1 + 2λ`, `g(C_2) = k_2 + λ`. -/
theorem chain3_intrinsicMetric (lam : ℝ) (hlam : 0 ≤ lam)
    (k : Fin 3 → ℝ) (pBar pStar : Fin 3 → EuclideanSpace ℝ (Fin 1))
    (p₀ : EuclideanSpace ℝ (Fin 1)) :
    let K : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun i _ _ ↦ k i
    let F : Fin 3 → (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ :=
      quadraticSelfPreservation (chain3Graph lam hlam) K pBar
    intrinsicMetric (fun x ↦ F 0 (Function.update pStar 0 x)) p₀ 0 0 = k 0 + lam ∧
    intrinsicMetric (fun x ↦ F 1 (Function.update pStar 1 x)) p₀ 0 0 = k 1 + 2 * lam ∧
    intrinsicMetric (fun x ↦ F 2 (Function.update pStar 2 x)) p₀ 0 0 = k 2 + lam := by
  intro K F
  have hK : ∀ c : Fin 3, (K c).IsSymm := fun c ↦ by ext a b; fin_cases a; fin_cases b; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [intrinsicMetric_quadraticSelfPreservation (chain3Graph lam hlam) hK pBar pStar 0 p₀ 0 0]
    simp [K, chain3Graph_weight]
  · rw [intrinsicMetric_quadraticSelfPreservation (chain3Graph lam hlam) hK pBar pStar 1 p₀ 0 0]
    simp [K, chain3Graph_weight, Fin.sum_univ_three]
    ring
  · rw [intrinsicMetric_quadraticSelfPreservation (chain3Graph lam hlam) hK pBar pStar 2 p₀ 0 0]
    simp [K, chain3Graph_weight]

/-- Explicit context Laplacian on the 3-context chain (Section 8.1). -/
theorem chain3_laplacian_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℝ) (hw : 0 ≤ w) (f : Fin 3 → E) :
    contextLaplacian (chain3Graph w hw) f 0 = w • (f 0 - f 1) ∧
    contextLaplacian (chain3Graph w hw) f 1 = w • ((2 : ℝ) • f 1 - f 0 - f 2) ∧
    contextLaplacian (chain3Graph w hw) f 2 = w • (f 2 - f 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [chain3Graph_weight]
  · simp only [contextLaplacian_apply, chain3Graph_weight, Fin.sum_univ_three]
    norm_num
    module
  · simp [chain3Graph_weight]

/-- Local quadratic self-preservation term `(1/2) k_i (p_i - p̄_i)^2` on the 3-context line
(Section 8.1). -/
noncomputable def chain3LocalF (k pBar : Fin 3 → ℝ) (i : Fin 3) (v : Fin 1 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * k i * (v 0 - pBar i) ^ 2

theorem chain3LocalF_def (k pBar : Fin 3 → ℝ) (i : Fin 3) (v : Fin 1 → ℝ) :
    chain3LocalF k pBar i v = (1 / 2 : ℝ) * k i * (v 0 - pBar i) ^ 2 := by rfl

@[simp]
theorem chain3LocalF_apply (k pBar : Fin 3 → ℝ) (i : Fin 3) (v : Fin 1 → ℝ) :
    chain3LocalF k pBar i v = (1 / 2 : ℝ) * k i * (v 0 - pBar i) ^ 2 := by rfl

/-- Exact global action formula on the 3-context line (Section 8.1):
`S[p] = ∑_i (1/2) k_i (p_i - p̄_i)^2 + ((w + λ)/2) ((p_0 - p_1)^2 + (p_1 - p_2)^2)`. -/
theorem chain3_globalAction_eq (w lam : ℝ) (hw : 0 ≤ w) (hlam : 0 ≤ lam)
    (k pBar : Fin 3 → ℝ) (p : Fin 3 → (Fin 1 → ℝ)) :
    globalAction (chain3Graph (w + lam) (add_nonneg hw hlam)) (chain3LocalF k pBar) p =
      (∑ i : Fin 3, (1 / 2 : ℝ) * k i * (p i 0 - pBar i) ^ 2) +
        ((w + lam) / 2) * ((p 0 0 - p 1 0) ^ 2 + (p 1 0 - p 2 0) ^ 2) := by
  rw [globalAction_def]
  simp only [chain3LocalF_apply, Fin.sum_univ_one]
  congr 1
  simp only [Fin.sum_univ_three, chain3Graph_weight]
  norm_num
  ring

/-- Global action identity on the 3-context line formulated via `globalActionGeneral` and
`quadraticSelfPreservation` with each undirected edge's `λ / 2` coupling split evenly as `λ / 4`
per endpoint (`chain3Graph (lam / 2)`), recovering the Section 8.1 coupling `(w + λ) / 2`. -/
theorem chain3_globalActionGeneral_eq (w lam : ℝ) (hw : 0 ≤ w) (hlam : 0 ≤ lam)
    (k pBar : Fin 3 → ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    let K : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun i _ _ ↦ k i
    let qBar : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ pBar i)
    globalActionGeneral (chain3Graph w hw)
      (fun i q ↦ quadraticSelfPreservation
        (chain3Graph (lam / 2) (div_nonneg hlam (by norm_num))) K qBar i
        (fun j ↦ WithLp.toLp 2 (q j)))
      (fun i ↦ (p i : Fin 1 → ℝ)) =
      (∑ i : Fin 3, (1 / 2 : ℝ) * k i * (p i 0 - pBar i) ^ 2) +
        ((w + lam) / 2) * ((p 0 0 - p 1 0) ^ 2 + (p 1 0 - p 2 0) ^ 2) := by
  intro K qBar
  rw [globalActionGeneral_def]
  simp_rw [quadraticSelfPreservation_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toLpLin_apply, Matrix.mulVec]
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, chain3Graph_weight, K, qBar,
    Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  norm_num
  ring

/-- Literal Section 8.1 sum `∑_i F_{C_i}(p_i; {p_j}_{j ~ i}) + (1/2) ∑_{i ~ j} w_{ij} (p_i - p_j)²`
where each site's `quadraticSelfPreservation` carries `(λ / 2) ∑_{j ~ i} (p_i - p_j)²`
(`chain3Graph lam hlam`), counting each undirected edge twice across sites and yielding the
coupling `(w + 2 * λ) / 2`. -/
theorem chain3_globalActionGeneral_factor2_eq (w lam : ℝ) (hw : 0 ≤ w) (hlam : 0 ≤ lam)
    (k pBar : Fin 3 → ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    let K : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun i _ _ ↦ k i
    let qBar : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ pBar i)
    globalActionGeneral (chain3Graph w hw)
      (fun i q ↦ quadraticSelfPreservation (chain3Graph lam hlam) K qBar i
        (fun j ↦ WithLp.toLp 2 (q j)))
      (fun i ↦ (p i : Fin 1 → ℝ)) =
      (∑ i : Fin 3, (1 / 2 : ℝ) * k i * (p i 0 - pBar i) ^ 2) +
        ((w + 2 * lam) / 2) * ((p 0 0 - p 1 0) ^ 2 + (p 1 0 - p 2 0) ^ 2) := by
  intro K qBar
  rw [globalActionGeneral_def]
  simp_rw [quadraticSelfPreservation_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toLpLin_apply, Matrix.mulVec]
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, chain3Graph_weight, K, qBar,
    Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  norm_num
  ring

private lemma hasFDerivAt_chain3LocalF (k pBar : Fin 3 → ℝ) (i : Fin 3) (v : Fin 1 → ℝ) :
    HasFDerivAt (chain3LocalF k pBar i)
      ((k i * (v 0 - pBar i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) v := by
  have hproj : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0 - pBar i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt.sub_const
      (pBar i)
  have hsq : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (x 0 - pBar i) ^ 2)
      ((2 * (v 0 - pBar i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) v := by
    convert hproj.mul hproj using 1
    · ext x; simp [pow_two]
    · ext h; simp [smul_eq_mul]; ring
  have hmul := hsq.const_mul ((1 / 2 : ℝ) * k i)
  have heq :
      ((1 / 2 : ℝ) * k i) •
        ((2 * (v 0 - pBar i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) =
      (k i * (v 0 - pBar i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) := by
    ext h
    simp [smul_eq_mul]
    ring
  rw [heq] at hmul
  exact hmul

/-- **Discrete self-consistency equations on the 3-context line** (Section 8.1):
`D S[p] = 0` iff the three nearest-neighbour Euler–Lagrange equations hold. -/
theorem chain3_stationary_iff (w lam : ℝ) (hw : 0 ≤ w) (hlam : 0 ≤ lam)
    (k pBar : Fin 3 → ℝ) (p : Fin 3 → (Fin 1 → ℝ)) :
    fderiv ℝ (globalAction (chain3Graph (w + lam) (add_nonneg hw hlam)) (chain3LocalF k pBar)) p =
        0 ↔
      k 0 * (p 0 0 - pBar 0) + (w + lam) * (p 0 0 - p 1 0) = 0 ∧
      k 1 * (p 1 0 - pBar 1) + (w + lam) * (2 * p 1 0 - p 0 0 - p 2 0) = 0 ∧
      k 2 * (p 2 0 - pBar 2) + (w + lam) * (p 2 0 - p 1 0) = 0 := by
  rw [fderiv_globalAction_eq_zero_iff (chain3Graph (w + lam) (add_nonneg hw hlam))
    (fun i ↦ (hasFDerivAt_chain3LocalF k pBar i (p i)).differentiableAt)]
  have hfd : ∀ i : Fin 3,
      fderiv ℝ (chain3LocalF k pBar i) (p i) (Pi.single (0 : Fin 1) 1) =
        k i * (p i 0 - pBar i) := fun i ↦ by
    rw [(hasFDerivAt_chain3LocalF k pBar i (p i)).fderiv]
    simp
  have hlap := chain3_laplacian_eq (w + lam) (add_nonneg hw hlam) p
  simp only [Fin.forall_fin_one, hfd]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h 0; rw [hlap.1] at h0; simpa [smul_eq_mul] using h0
    · have h1 := h 1; rw [hlap.2.1] at h1; simpa [smul_eq_mul] using h1
    · have h2 := h 2; rw [hlap.2.2] at h2; simpa [smul_eq_mul] using h2
  · rintro ⟨h0, h1, h2⟩ u
    fin_cases u
    · change k 0 * (p 0 0 - pBar 0) +
          contextLaplacian (chain3Graph (w + lam) (add_nonneg hw hlam)) p 0 0 = 0
      rw [hlap.1]; simpa [smul_eq_mul] using h0
    · change k 1 * (p 1 0 - pBar 1) +
          contextLaplacian (chain3Graph (w + lam) (add_nonneg hw hlam)) p 1 0 = 0
      rw [hlap.2.1]; simpa [smul_eq_mul] using h1
    · change k 2 * (p 2 0 - pBar 2) +
          contextLaplacian (chain3Graph (w + lam) (add_nonneg hw hlam)) p 2 0 = 0
      rw [hlap.2.2]; simpa [smul_eq_mul] using h2

end Chain3Example

/-! ### Section 8.2: Qutrit Pointer with `SU(3)` Internal Symmetry -/

section QutritGibbsExample

/-- For a symmetric `2 × 2` stiffness matrix `K`, the quadratic self-preservation functional
`F(q) = (1/2) ⟨q - q⋆, K (q - q⋆)⟩` has constant intrinsic metric `g(q) = K` (Section 8.2). -/
theorem qutrit_quadratic_intrinsicMetric {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.IsSymm)
    (qStar q : EuclideanSpace ℝ (Fin 2)) :
    intrinsicMetric
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * inner ℝ (x - qStar) (Matrix.toEuclideanLin K (x - qStar)))
      q = K := by
  let G : ContextGraph PUnit :=
    { graph := ⊥
      weight := fun _ _ ↦ 0
      weight_symm := fun _ _ ↦ rfl
      weight_nonneg := fun _ _ ↦ le_rfl
      weight_eq_zero_of_not_adj := fun _ _ _ ↦ rfl }
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        quadraticSelfPreservation G (fun _ ↦ K) (fun _ ↦ qStar) ()
          (Function.update (fun _ ↦ qStar) () x)) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * inner ℝ (x - qStar) (Matrix.toEuclideanLin K (x - qStar))) := by
    ext x
    simp [quadraticSelfPreservation_def, G]
  rw [← hfun]
  exact intrinsicMetric_quadraticSelfPreservation_isolated G (fun _ _ ↦ rfl)
    (fun _ ↦ hK) (fun _ ↦ qStar) (fun _ ↦ qStar) () q

/-- Real diagonal eigenvalues of the `SU(3)` Gell-Mann Cartan generators `H₃ = λ₃` and
`H₈ = λ₈` (`qutritCartanFamily` from `Curvature.lean`). -/
noncomputable def qutritCartanDiag (i : Fin 2) (x : Fin 3) : ℝ :=
  RCLike.re (qutritCartanFamily i x x)

theorem qutritCartanDiag_def (i : Fin 2) (x : Fin 3) :
    qutritCartanDiag i x = RCLike.re (qutritCartanFamily i x x) := by rfl

lemma qutritCartanDiag_eq (i : Fin 2) (x : Fin 3) :
    qutritCartanDiag i x =
      (![ ![1, -1, 0], ![1 / Real.sqrt 3, 1 / Real.sqrt 3, -2 / Real.sqrt 3] ] :
        Fin 2 → Fin 3 → ℝ) i x := by
  rw [qutritCartanDiag_def, qutritCartanFamily_def, qutritGellMann3_def, qutritGellMann8_def]
  fin_cases i <;> fin_cases x <;> simp <;> field_simp <;> norm_num

/-- Qutrit Gibbs density matrix `ρ(β, h) = Z(β, h)⁻¹ exp(-β (h₃ H₃ + h₈ H₈))` built from
`Matrix.gibbsDensity` and the Gell-Mann Cartan generators `H₃ = λ₃, H₈ = λ₈` (Section 8.2). -/
noncomputable def qutritGibbsState (β h₃ h₈ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.gibbsDensity (β • (h₃ • qutritGellMann3 + h₈ • qutritGellMann8)) 1

theorem qutritGibbsState_def (β h₃ h₈ : ℝ) :
    qutritGibbsState β h₃ h₈ =
      Matrix.gibbsDensity (β • (h₃ • qutritGellMann3 + h₈ • qutritGellMann8)) 1 := by rfl

/-- Diagonal Gibbs probabilities `p_x(β, h) = exp(-β (h₃ H₃(x) + h₈ H₈(x))) / Z(β, h)` for the
qutrit Gibbs family with Gell-Mann Cartan generators `H₃ = λ₃` and `H₈ = λ₈` (Section 8.2). -/
noncomputable def qutritGibbsProb (β : ℝ) (h : EuclideanSpace ℝ (Fin 2)) (x : Fin 3) : ℝ :=
  let e : Fin 3 → ℝ := fun y ↦
    Real.exp (-β * (h 0 * qutritCartanDiag 0 y + h 1 * qutritCartanDiag 1 y))
  e x / (e 0 + e 1 + e 2)

theorem qutritGibbsProb_def (β : ℝ) (h : EuclideanSpace ℝ (Fin 2)) (x : Fin 3) :
    qutritGibbsProb β h x =
      let e : Fin 3 → ℝ := fun y ↦
        Real.exp (-β * (h 0 * qutritCartanDiag 0 y + h 1 * qutritCartanDiag 1 y))
      e x / (e 0 + e 1 + e 2) := by rfl

theorem qutritGibbsProb_pos (β : ℝ) (h : EuclideanSpace ℝ (Fin 2)) (x : Fin 3) :
    0 < qutritGibbsProb β h x := by
  rw [qutritGibbsProb_def]
  positivity

theorem qutritGibbsProb_sum (β : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    ∑ x : Fin 3, qutritGibbsProb β h x = 1 := by
  rw [Fin.sum_univ_three]
  simp only [qutritGibbsProb_def]
  have hpos :
      0 < Real.exp (-β * (h 0 * qutritCartanDiag 0 0 + h 1 * qutritCartanDiag 1 0)) +
        Real.exp (-β * (h 0 * qutritCartanDiag 0 1 + h 1 * qutritCartanDiag 1 1)) +
        Real.exp (-β * (h 0 * qutritCartanDiag 0 2 + h 1 * qutritCartanDiag 1 2)) := by
    positivity
  field_simp [hpos.ne']

/-- Exact diagonal form connecting `qutritGibbsState` (built via `Matrix.gibbsDensity` and
`qutritGellMann3`, `qutritGellMann8`) to `qutritGibbsProb`. -/
theorem qutritGibbsState_eq_diagonal (β : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    qutritGibbsState β (h 0) (h 1) =
      Matrix.diagonal (fun x : Fin 3 ↦ (qutritGibbsProb β h x : ℂ)) := by
  let d : Fin 3 → ℝ := fun x ↦
    -β * (h 0 * qutritCartanDiag 0 x + h 1 * qutritCartanDiag 1 x)
  have hham : -((1 : ℝ)⁻¹ • (β • (h 0 • qutritGellMann3 + h 1 • qutritGellMann8))) =
      Matrix.diagonal (fun x : Fin 3 ↦ (d x : ℂ)) := by
    rw [qutritGellMann3_def, qutritGellMann8_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, qutritCartanDiag_eq, Complex.real_smul] <;> ring
  have hexp : NormedSpace.exp (Matrix.diagonal (fun x : Fin 3 ↦ (d x : ℂ))) =
      Matrix.diagonal (fun x : Fin 3 ↦ (Real.exp (d x) : ℂ)) := by
    rw [Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    ext x
    rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [qutritGibbsState_def, Matrix.gibbsDensity_def, hham, hexp]
  ext i j
  simp only [Matrix.trace_diagonal, Fin.sum_univ_three, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul, Matrix.diagonal_apply, qutritGibbsProb_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, d, RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re]
    rw [Complex.ofReal_div, div_eq_inv_mul]
    congr 2
    exact Complex.ofReal_inv _
  · simp [hij]

/-- **Qutrit Gibbs Hessian and covariance** (Section 8.2, with exact `β²` scaling):
for the qutrit Gibbs family `ρ(β, h) = Z(β, h)⁻¹ exp(-β (h₃ H₃ + h₈ H₈))` with Gell-Mann Cartan
generators `H₃ = λ₃` and `H₈ = λ₈` (`qutritCartanFamily`), the Hessian of
`F_C(h) = D(ρ(β, h) ‖ ρ(β, h⋆))` at `h = h⋆` equals
`β² (∑_x p_{h⋆}(x) H_i(x) H_j(x) - (∑_x p_{h⋆}(x) H_i(x))(∑_x p_{h⋆}(x) H_j(x)))`. -/
theorem qutritGibbs_hessian_eq_beta_sq_cov (β : ℝ) (hStar : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    let H_diag : Fin 2 → Fin 3 → ℝ := fun a x ↦ RCLike.re (qutritCartanFamily a x x)
    let pStar : Fin 3 → ℝ := qutritGibbsProb β hStar
    let expVal : (Fin 3 → ℝ) → ℝ := fun f ↦ ∑ x : Fin 3, pStar x * f x
    intrinsicMetric
      (entropySelfPreservation (fun h ↦ qutritGibbsState β (h 0) (h 1)) hStar)
      hStar i j =
      β ^ 2 *
        (expVal (fun x ↦ H_diag i x * H_diag j x) - expVal (H_diag i) * expVal (H_diag j)) := by
  intro H_diag pStar expVal
  have hstate_eq : (fun h : EuclideanSpace ℝ (Fin 2) ↦ qutritGibbsState β (h 0) (h 1)) =
      fun h ↦ Matrix.diagonal (fun x : Fin 3 ↦ (qutritGibbsProb β h x : ℂ)) := by
    ext h a b
    exact congr_fun (congr_fun (qutritGibbsState_eq_diagonal β h) a) b
  rw [hstate_eq]
  let p0CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).toContinuousLinearMap
  let p1CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).toContinuousLinearMap
  have hp0_single : ∀ m : Fin 2, p0CLM (EuclideanSpace.single m 1) = if m = 0 then 1 else 0 := by
    intro m; fin_cases m <;> rfl
  have hp1_single : ∀ m : Fin 2, p1CLM (EuclideanSpace.single m 1) = if m = 1 then 1 else 0 := by
    intro m; fin_cases m <;> rfl
  let arg : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun y h ↦
    -β * (h 0 * qutritCartanDiag 0 y + h 1 * qutritCartanDiag 1 y)
  let argCLM : Fin 3 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun y ↦
    (-β) • (qutritCartanDiag 0 y • p0CLM + qutritCartanDiag 1 y • p1CLM)
  have harg_deriv : ∀ (y : Fin 3) (h : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (arg y) (argCLM y) h := fun y h ↦ by
    have hfun : arg y = fun η ↦ argCLM y η := by
      ext η
      simp [arg, argCLM, p0CLM, p1CLM]
      ring
    rw [hfun]
    exact (argCLM y).hasFDerivAt
  have harg_single : ∀ (m : Fin 2) (y : Fin 3),
      argCLM y (EuclideanSpace.single m 1) = -β * qutritCartanDiag m y := by
    intro m y
    fin_cases m <;> simp [argCLM, hp0_single, hp1_single]
  let e : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun y h ↦ Real.exp (arg y h)
  have he_deriv : ∀ (y : Fin 3) (h : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (e y) ((e y h) • argCLM y) h := fun y h ↦ by
    simpa [e, Function.comp_def] using
      (Real.hasDerivAt_exp (arg y h)).comp_hasFDerivAt h (harg_deriv y h)
  let Z : EuclideanSpace ℝ (Fin 2) → ℝ := fun h ↦ e 0 h + e 1 h + e 2 h
  have hZ_pos : ∀ h, 0 < Z h := fun h ↦ by dsimp [Z, e]; positivity
  have hZ_deriv : ∀ h,
      HasFDerivAt Z ((e 0 h) • argCLM 0 + (e 1 h) • argCLM 1 + (e 2 h) • argCLM 2) h :=
    fun h ↦ ((he_deriv 0 h).add (he_deriv 1 h)).add (he_deriv 2 h)
  have hZ_diff : Differentiable ℝ Z := fun h ↦ (hZ_deriv h).differentiableAt
  have hp_diff : ∀ x : Fin 3, Differentiable ℝ (fun h ↦ qutritGibbsProb β h x) := by
    intro x h
    have hfun : (fun η ↦ qutritGibbsProb β η x) = fun η ↦ e x η * (Z η)⁻¹ := by
      ext η; simp [qutritGibbsProb_def, Z, e, arg, div_eq_mul_inv]
    rw [hfun]
    exact ((he_deriv x h).differentiableAt).mul ((hZ_diff h).inv (hZ_pos h).ne')
  have hZ_dir : ∀ (m : Fin 2) (h : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ Z h (EuclideanSpace.single m 1) =
        -β * Z h * ∑ x : Fin 3, qutritGibbsProb β h x * qutritCartanDiag m x := by
    intro m h
    rw [(hZ_deriv h).fderiv]
    have hZ0 : e 0 h + e 1 h + e 2 h ≠ 0 := (hZ_pos h).ne'
    simp only [add_apply, smul_apply, smul_eq_mul, harg_single, Fin.sum_univ_three,
      qutritGibbsProb_def]
    change e 0 h * (-β * qutritCartanDiag m 0) + e 1 h * (-β * qutritCartanDiag m 1) +
        e 2 h * (-β * qutritCartanDiag m 2) =
      -β * (e 0 h + e 1 h + e 2 h) *
        (e 0 h / (e 0 h + e 1 h + e 2 h) * qutritCartanDiag m 0 +
         e 1 h / (e 0 h + e 1 h + e 2 h) * qutritCartanDiag m 1 +
         e 2 h / (e 0 h + e 1 h + e 2 h) * qutritCartanDiag m 2)
    field_simp [hZ0]
    ring
  have hlog_deriv : ∀ (m : Fin 2) (h : EuclideanSpace ℝ (Fin 2)) (x : Fin 3),
      fderiv ℝ (fun η ↦ Real.log (qutritGibbsProb β η x)) h (EuclideanSpace.single m 1) =
        -β *
          (qutritCartanDiag m x -
            ∑ y : Fin 3, qutritGibbsProb β h y * qutritCartanDiag m y) := by
    intro m h x
    have hlog_eq : (fun η ↦ Real.log (qutritGibbsProb β η x)) =
        fun η ↦ arg x η - Real.log (Z η) := by
      ext η
      simp only [qutritGibbsProb_def, Z, e, arg]
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    rw [hlog_eq]
    have hlogZ : HasFDerivAt (fun η ↦ Real.log (Z η)) ((Z h)⁻¹ • fderiv ℝ Z h) h :=
      (Real.hasDerivAt_log (hZ_pos h).ne').comp_hasFDerivAt h (hZ_diff h).hasFDerivAt
    have hd := (harg_deriv x h).sub hlogZ
    change (fderiv ℝ (arg x - fun η ↦ Real.log (Z η)) h) (EuclideanSpace.single m 1) = _
    rw [hd.fderiv]
    have hZ0 : Z h ≠ 0 := (hZ_pos h).ne'
    simp only [sub_apply, smul_apply, smul_eq_mul, harg_single, hZ_dir m h]
    field_simp [hZ0]
    ring
  have hp_diff2 : ∀ (m : Fin 2) (x : Fin 3),
      DifferentiableAt ℝ
        (fun h ↦ fderiv ℝ (fun η ↦ qutritGibbsProb β η x) h (EuclideanSpace.single m 1)) hStar := by
    intro m x
    have heq : (fun h ↦ fderiv ℝ (fun η ↦ qutritGibbsProb β η x) h (EuclideanSpace.single m 1)) =
        fun h ↦ qutritGibbsProb β h x *
          (-β * (qutritCartanDiag m x -
            ∑ y : Fin 3, qutritGibbsProb β h y * qutritCartanDiag m y)) := by
      ext h
      have hd_log : HasFDerivAt (fun η ↦ Real.log (qutritGibbsProb β η x))
          ((qutritGibbsProb β h x)⁻¹ • fderiv ℝ (fun η ↦ qutritGibbsProb β η x) h) h := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (qutritGibbsProb_pos β h x).ne').comp_hasFDerivAt h
            (hp_diff x h).hasFDerivAt
      have hval := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single m 1)) hd_log.fderiv
      simp only [smul_apply, smul_eq_mul] at hval
      rw [hlog_deriv m h x] at hval
      have hp0 : qutritGibbsProb β h x ≠ 0 := (qutritGibbsProb_pos β h x).ne'
      calc
        fderiv ℝ (fun η ↦ qutritGibbsProb β η x) h (EuclideanSpace.single m 1)
          = qutritGibbsProb β h x *
              ((qutritGibbsProb β h x)⁻¹ *
                fderiv ℝ (fun η ↦ qutritGibbsProb β η x) h (EuclideanSpace.single m 1)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
        _ = qutritGibbsProb β h x *
              (-β * (qutritCartanDiag m x -
                ∑ y : Fin 3, qutritGibbsProb β h y * qutritCartanDiag m y)) := by
            rw [hval]
    rw [heq]
    refine (hp_diff x hStar).mul ?_
    refine DifferentiableAt.const_mul ?_ (-β)
    refine (differentiableAt_const _).sub ?_
    refine DifferentiableAt.fun_sum fun y _ ↦ (hp_diff y hStar).mul (differentiableAt_const _)
  rw [classicalFisherLimit_hessian_diagonal (qutritGibbsProb β) (qutritGibbsProb_pos β)
    (qutritGibbsProb_sum β) hp_diff hStar hp_diff2 i j]
  simp_rw [hlog_deriv i hStar, hlog_deriv j hStar]
  have hdiag_eq : ∀ a x, qutritCartanDiag a x = H_diag a x := fun _ _ ↦ rfl
  simp_rw [hdiag_eq]
  dsimp [expVal, pStar]
  have hsum1 : ∑ x : Fin 3, qutritGibbsProb β hStar x = 1 := qutritGibbsProb_sum β hStar
  simp only [Fin.sum_univ_three] at hsum1 ⊢
  calc
    qutritGibbsProb β hStar 0 * (-β * (H_diag i 0 -
          (qutritGibbsProb β hStar 0 * H_diag i 0 + qutritGibbsProb β hStar 1 * H_diag i 1 +
            qutritGibbsProb β hStar 2 * H_diag i 2))) *
        (-β * (H_diag j 0 -
          (qutritGibbsProb β hStar 0 * H_diag j 0 + qutritGibbsProb β hStar 1 * H_diag j 1 +
            qutritGibbsProb β hStar 2 * H_diag j 2))) +
      qutritGibbsProb β hStar 1 * (-β * (H_diag i 1 -
          (qutritGibbsProb β hStar 0 * H_diag i 0 + qutritGibbsProb β hStar 1 * H_diag i 1 +
            qutritGibbsProb β hStar 2 * H_diag i 2))) *
        (-β * (H_diag j 1 -
          (qutritGibbsProb β hStar 0 * H_diag j 0 + qutritGibbsProb β hStar 1 * H_diag j 1 +
            qutritGibbsProb β hStar 2 * H_diag j 2))) +
      qutritGibbsProb β hStar 2 * (-β * (H_diag i 2 -
          (qutritGibbsProb β hStar 0 * H_diag i 0 + qutritGibbsProb β hStar 1 * H_diag i 1 +
            qutritGibbsProb β hStar 2 * H_diag i 2))) *
        (-β * (H_diag j 2 -
          (qutritGibbsProb β hStar 0 * H_diag j 0 + qutritGibbsProb β hStar 1 * H_diag j 1 +
            qutritGibbsProb β hStar 2 * H_diag j 2)))
      = β ^ 2 *
          ((qutritGibbsProb β hStar 0 * (H_diag i 0 * H_diag j 0) +
              qutritGibbsProb β hStar 1 * (H_diag i 1 * H_diag j 1) +
              qutritGibbsProb β hStar 2 * (H_diag i 2 * H_diag j 2)) -
            (qutritGibbsProb β hStar 0 * H_diag i 0 + qutritGibbsProb β hStar 1 * H_diag i 1 +
              qutritGibbsProb β hStar 2 * H_diag i 2) *
            (qutritGibbsProb β hStar 0 * H_diag j 0 + qutritGibbsProb β hStar 1 * H_diag j 1 +
              qutritGibbsProb β hStar 2 * H_diag j 2)) -
        β ^ 2 * (1 - (qutritGibbsProb β hStar 0 + qutritGibbsProb β hStar 1 +
          qutritGibbsProb β hStar 2)) *
          (qutritGibbsProb β hStar 0 * H_diag i 0 + qutritGibbsProb β hStar 1 * H_diag i 1 +
            qutritGibbsProb β hStar 2 * H_diag i 2) *
          (qutritGibbsProb β hStar 0 * H_diag j 0 + qutritGibbsProb β hStar 1 * H_diag j 1 +
            qutritGibbsProb β hStar 2 * H_diag j 2) := by ring
    _ = β ^ 2 *
          ((qutritGibbsProb β hStar 0 * (H_diag i 0 * H_diag j 0) +
              qutritGibbsProb β hStar 1 * (H_diag i 1 * H_diag j 1) +
              qutritGibbsProb β hStar 2 * (H_diag i 2 * H_diag j 2)) -
            (qutritGibbsProb β hStar 0 * H_diag i 0 + qutritGibbsProb β hStar 1 * H_diag i 1 +
              qutritGibbsProb β hStar 2 * H_diag i 2) *
            (qutritGibbsProb β hStar 0 * H_diag j 0 + qutritGibbsProb β hStar 1 * H_diag j 1 +
              qutritGibbsProb β hStar 2 * H_diag j 2)) := by
          rw [hsum1]; ring

end QutritGibbsExample

/-! ### Section 1: N–Q–S Architecture (Definition 1.1) and Main Structural Result (Theorem 1.2) -/

section NQSArchitectureSection

/-- **N–Q–S architecture** (Definition 1.1):
bundles an N-layer undirected weighted context graph `contextGraph`, a Q-layer family of CPTP
channel semigroups `semigroup` certified by Doeblin minorization `doeblin`, Cartan pointer
observables `cartan`, and S-layer differentiable self-preservation functionals `localF` minimized
at the stationary Cartan charges `qStar`, whose Hessians define positive-definite intrinsic
metrics (`metric_posDef`, as assumed in Definition 1.1).

Structural scope note: `NQSArchitecture` fixes a uniform finite pointer dimension `n` (matching
Definition 1.1's fixed operator algebra) and uniform Cartan rank `r` across contexts `c : V`,
uses an undirected weighted `ContextGraph V` (Section 5.1; directed quivers are formalized in
`Curvature.lean`), and assumes `metric_posDef` directly as part of Definition 1.1 (from which
Hessian symmetry follows via `PosDef.isHermitian`). -/
structure NQSArchitecture (V : Type*) [Fintype V] (n : Type*) [Fintype n] (r : ℕ) where
  /-- N-layer context graph with symmetric non-negative coupling weights. -/
  contextGraph : ContextGraph V
  /-- Q-layer CPTP channel semigroup at each context `c : V`. -/
  semigroup : V → NQSChannelSemigroup n
  /-- Doeblin minorization certificate at each context `c : V`. -/
  doeblin : ∀ c : V, HasDoeblinMinorization (semigroup c).channel (semigroup c).stationaryState
  /-- Pointer-algebra Cartan generators at each context `c : V`. -/
  cartan : V → Fin r → Matrix n n ℂ
  /-- Commuting Hermitian Cartan family condition at each context `c : V`. -/
  isCartan : ∀ c : V, IsCartanFamily (cartan c)
  /-- S-layer local self-preservation functional at each context `c : V`. -/
  localF : V → EuclideanSpace ℝ (Fin r) → ℝ
  /-- Differentiability of each local self-preservation functional. -/
  localF_diff : ∀ c : V, Differentiable ℝ (localF c)
  /-- Self-consistent Cartan charge configuration at each context `c : V`. -/
  qStar : V → EuclideanSpace ℝ (Fin r)
  /-- Coupling of `qStar` to the Q-layer stationary state via the pointer Cartan generators. -/
  qStar_eq_cartan : ∀ c : V, qStar c = cartanChargeVec (cartan c) (semigroup c).stationaryState
  /-- Local variational optimality (self-consistency) of `qStar c` for `localF c`. -/
  qStar_min : ∀ c : V, ∀ v : EuclideanSpace ℝ (Fin r), localF c (qStar c) ≤ localF c v
  /-- Positive definiteness (hence also symmetry) of the intrinsic Hessian metric at each context
  `c : V`, as assumed in Definition 1.1. -/
  metric_posDef : ∀ c : V, (intrinsicMetric (localF c) (qStar c)).PosDef

/-- Every `NQSArchitecture` satisfies `IsSelfConsistentCharges` for its on-site self-preservation
functionals `fun c q ↦ A.localF c (q c)` at `A.qStar`. -/
theorem NQSArchitecture.isSelfConsistentCharges {V n : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] {r : ℕ} (A : NQSArchitecture V n r) :
    IsSelfConsistentCharges (fun c q ↦ A.localF c (q c)) A.qStar := by
  rw [isSelfConsistentCharges_iff]
  intro c v
  simpa only [Function.update_self] using A.qStar_min c v

/-- **Main structural result** (Theorem 1.2):
for any N–Q–S architecture `A`,
(i) at each context `c`, `A.qStar c` equals the Cartan charge vector of the Q-layer stationary
state, is a first-order stationary point of `A.localF c`, and the Hessian
`intrinsicMetric (A.localF c) (A.qStar c)` is symmetric positive definite (defining a strictly
positive quadratic form on nonzero charge variations);
(ii) at each context `c`, the channel semigroup is primitive and admits Doeblin-certified
constants `g > 0`, `M ≥ 1` simultaneously controlling every Poisson pair `(δL, δρ)` in
state-action norm, `1 → 1` operator norm, and second-order Cartan response cost (note that
`response_cost_bound_cartan` holds for arbitrary matrix families without needing `A.isCartan`,
which is enforced in `NQSArchitecture` per Definition 1.1);
(iii) stationary points of the N-layer global action are characterized by the discrete
Euler–Lagrange self-consistency equations.

The remaining clauses of informal Theorem 1.2 are proved in dedicated modules: quantum Fisher /
KMB / SLD metrics (Proposition 4.6) and classical Fisher limits (Proposition 7.5) in
`QuantumFisher.lean`, NQS-connections and holonomy curvature (Proposition 6.6) in `Curvature.lean`,
and charge-manifold pullback metrics and Riemannian geodesics (Proposition 7.2) in
`RiemannianLimit.lean`. -/
theorem main_structural_result {V n : Type*} [Fintype V] [Fintype n] [DecidableEq n] {r : ℕ}
    (A : NQSArchitecture V n r) :
    (∀ c : V,
      A.qStar c = cartanChargeVec (A.cartan c) (A.semigroup c).stationaryState ∧
      fderiv ℝ (A.localF c) (A.qStar c) = 0 ∧
      (intrinsicMetric (A.localF c) (A.qStar c)).IsSymm ∧
      (intrinsicMetric (A.localF c) (A.qStar c)).PosDef ∧
      ∀ v : EuclideanSpace ℝ (Fin r), v ≠ 0 →
        0 < inner ℝ v (Matrix.toEuclideanLin (intrinsicMetric (A.localF c) (A.qStar c)) v)) ∧
    (∀ c : V,
      IsPrimitiveChannel (A.semigroup c).channel (A.semigroup c).stationaryState ∧
      ∃ g > (0 : ℝ), ∃ M ≥ (1 : ℝ),
        ∀ (δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (δρ : Matrix n n ℂ),
          IsPoissonPair (A.semigroup c).generator (A.semigroup c).stationaryState δL δρ →
          δρ.traceNorm ≤ (M / g) * (δL (A.semigroup c).stationaryState).traceNorm ∧
          δρ.traceNorm ≤ (M / g) * Matrix.inducedTraceNorm δL ∧
          (open scoped Matrix.Norms.L2Operator in
            let gC : Matrix (Fin r) (Fin r) ℝ := intrinsicMetric (A.localF c) (A.qStar c)
            let δq : EuclideanSpace ℝ (Fin r) := cartanChargeVec (A.cartan c) δρ
            let L_H : ℝ := Real.sqrt (∑ a : Fin r, ‖A.cartan c a‖ ^ 2)
            let Λ_g : ℝ := ‖(Matrix.toEuclideanLin gC).toContinuousLinearMap‖
            (1 / 2 : ℝ) * |inner ℝ δq (Matrix.toEuclideanLin gC δq)| ≤
              (Λ_g * L_H ^ 2 / (2 * g ^ 2)) *
                (M * (δL (A.semigroup c).stationaryState).traceNorm) ^ 2)) ∧
    (let F_coord : V → (Fin r → ℝ) → ℝ := fun c v ↦ A.localF c (WithLp.toLp 2 v)
      ∀ q : V → (Fin r → ℝ),
        fderiv ℝ (globalAction A.contextGraph F_coord) q = 0 ↔
          ∀ (c : V) (a : Fin r),
            fderiv ℝ (F_coord c) (q c) (Pi.single a 1) +
              contextLaplacian A.contextGraph q c a = 0) := by
  classical
  refine ⟨fun c ↦ ⟨A.qStar_eq_cartan c, ?_, (A.metric_posDef c).isHermitian, A.metric_posDef c,
      fun v hv ↦ ?_⟩, fun c ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa only [Function.update_self] using
      isSelfConsistentCharges_fderiv_eq_zero A.isSelfConsistentCharges c
  · have hv' : (v : Fin r → ℝ) ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun h0 i)
    have hpos := (A.metric_posDef c).dotProduct_mulVec_pos hv'
    simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm]
    simpa only [star_trivial] using hpos
  · exact doeblin_implies_primitive (A.semigroup c) (A.doeblin c)
  · obtain ⟨g, hg, M, hM, hgap⟩ := doeblin_spectral_gap_bound (A.semigroup c) (A.doeblin c)
    refine ⟨g, hg, M, hM, fun δL δρ hpoisson ↦ ⟨?_, ?_, ?_⟩⟩
    · exact gap_sensitivity_bound (A.semigroup c) hg (by linarith) hgap hpoisson
    · exact gap_sensitivity_operator_bound (A.semigroup c) hg (by linarith) hgap hpoisson
    · exact response_cost_bound_cartan (A.semigroup c) hg (by linarith) hgap hpoisson
        (A.cartan c) (intrinsicMetric (A.localF c) (A.qStar c))
  · intro F_coord q
    have hF_diff : ∀ c : V, DifferentiableAt ℝ (F_coord c) (q c) := fun c ↦ by
      have hcomp : F_coord c = A.localF c ∘ (EuclideanSpace.equiv (Fin r) ℝ).symm := rfl
      rw [hcomp]
      exact (A.localF_diff c _).comp (q c)
        (EuclideanSpace.equiv (Fin r) ℝ).symm.differentiableAt
    exact fderiv_globalAction_eq_zero_iff A.contextGraph hF_diff

private noncomputable def biasedQubitDensity : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)

private lemma biasedQubitDensity_posDef : biasedQubitDensity.PosDef := by
  rw [biasedQubitDensity, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp

private lemma biasedQubitDensity_isDensity : biasedQubitDensity.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨biasedQubitDensity_posDef.posSemidef, ?_⟩
  simp [biasedQubitDensity, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num

private noncomputable def qubitPauliZCartan : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ ↦ Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else (-1 : ℂ)

private lemma isCartanFamily_qubitPauliZ : IsCartanFamily qubitPauliZCartan := by
  rw [isCartanFamily_iff]
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ Commute.refl _⟩
  rw [qubitPauliZCartan, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

private lemma chain3Witness_intrinsicMetric (c : Fin 3) (q₀ : EuclideanSpace ℝ (Fin 1)) :
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ ((c : ℕ) + 1 : ℝ))
    let qS : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    intrinsicMetric
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * inner ℝ (x - qS) (Matrix.toEuclideanLin K (x - qS)))
      q₀ = K := by
  intro K qS
  let G : ContextGraph PUnit :=
    { graph := ⊥
      weight := fun _ _ ↦ 0
      weight_symm := fun _ _ ↦ rfl
      weight_nonneg := fun _ _ ↦ le_rfl
      weight_eq_zero_of_not_adj := fun _ _ _ ↦ rfl }
  have hK_symm : K.IsSymm := by ext a b; fin_cases a; fin_cases b; rfl
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        quadraticSelfPreservation G (fun _ ↦ K) (fun _ ↦ qS) ()
          (Function.update (fun _ ↦ qS) () x)) =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * inner ℝ (x - qS) (Matrix.toEuclideanLin K (x - qS))) := by
    ext x
    simp [quadraticSelfPreservation_def, G]
  rw [← hfun]
  exact intrinsicMetric_quadraticSelfPreservation_isolated G (fun _ _ ↦ rfl)
    (fun _ ↦ hK_symm) (fun _ ↦ qS) (fun _ ↦ qS) () q₀

/-- **Non-vacuity witness** for `NQSArchitecture`: an explicit 3-context qubit chain with
nearest-neighbour coupling `w = 1`, CPTP reset semigroups at rates `κ_i = i + 1` toward the
biased faithful qubit state `diag(3/4, 1/4)`, Pauli-`Z` Cartan generator, and strictly convex
quadratic self-preservation functionals with stiffness `k_i = i + 1`. -/
noncomputable def chain3NQSArchitecture : NQSArchitecture (Fin 3) (Fin 2) 1 where
  contextGraph := chain3Graph 1 zero_le_one
  semigroup c :=
    resetSemigroup biasedQubitDensity biasedQubitDensity_isDensity biasedQubitDensity_posDef
      ((c : ℕ) + 1 : ℝ) (by positivity)
  doeblin c :=
    resetSemigroup_doeblin biasedQubitDensity biasedQubitDensity_isDensity biasedQubitDensity_posDef
      ((c : ℕ) + 1 : ℝ) (by positivity)
  cartan _ := qubitPauliZCartan
  isCartan _ := isCartanFamily_qubitPauliZ
  localF c x :=
    (1 / 2 : ℝ) *
      inner ℝ (x - WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))
        (Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ ((c : ℕ) + 1 : ℝ)))
          (x - WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))))
  localF_diff c := by
    intro v
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ ((c : ℕ) + 1 : ℝ))
    let qS : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    let G : ContextGraph PUnit :=
      { graph := ⊥
        weight := fun _ _ ↦ 0
        weight_symm := fun _ _ ↦ rfl
        weight_nonneg := fun _ _ ↦ le_rfl
        weight_eq_zero_of_not_adj := fun _ _ _ ↦ rfl }
    have hK_symm : K.IsSymm := by ext a b; fin_cases a; fin_cases b; rfl
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          quadraticSelfPreservation G (fun _ ↦ K) (fun _ ↦ qS) ()
            (Function.update (fun _ ↦ qS) () x)) =
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) * inner ℝ (x - qS) (Matrix.toEuclideanLin K (x - qS))) := by
      ext x
      simp [quadraticSelfPreservation_def, G]
    have hd := hasFDerivAt_quadraticSelfPreservation_local G (fun _ ↦ hK_symm)
      (fun _ ↦ qS) (fun _ ↦ qS) () v
    rw [hfun] at hd
    exact hd.differentiableAt
  qStar _ := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  qStar_eq_cartan _ := by
    ext a
    simp [cartanChargeVec_apply, cartanCharge_def, resetSemigroup_stationaryState,
      biasedQubitDensity, qubitPauliZCartan, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, RCLike.re_to_complex]
    norm_num
  qStar_min c v := by
    simp only [sub_self, map_zero, inner_zero_right, mul_zero]
    set u : EuclideanSpace ℝ (Fin 1) := v - WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    by_cases hu : u = 0
    · simp [hu]
    · have hu' : (u : Fin 1 → ℝ) ≠ 0 := fun h0 ↦ hu (by ext i; exact congr_fun h0 i)
      have hK_pos : (Matrix.diagonal (fun _ : Fin 1 ↦ ((c : ℕ) + 1 : ℝ))).PosDef := by
        rw [Matrix.posDef_diagonal_iff]
        intro _
        positivity
      have hpos := hK_pos.dotProduct_mulVec_pos hu'
      have hinner : 0 < inner ℝ u (Matrix.toEuclideanLin
          (Matrix.diagonal (fun _ : Fin 1 ↦ ((c : ℕ) + 1 : ℝ))) u) := by
        simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [dotProduct_comm]
        simpa only [star_trivial] using hpos
      linarith
  metric_posDef c := by
    rw [chain3Witness_intrinsicMetric c, Matrix.posDef_diagonal_iff]
    intro _
    positivity

end NQSArchitectureSection

end Papers.arxiv_2512_12944
