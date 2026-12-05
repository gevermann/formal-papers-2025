module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Linear Observability, Popov–Belevitch–Hautus Criterion, and Observability Gramian Reconstruction

Formalization of Section 3.1 (eq. `\eqref{eq:ObservabilityMatrix}` and Theorem 3
`\label{theo:linObs}`, together with Definition 1(i) `\label{def:Observability}` specialized to
linear dynamics) and Appendix A.2 (eqs. `\eqref{eq:output_map}`–`\eqref{eq:recon_maps}`) of
Edmund Ross, Claudia Drygala, Leonhard Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten,
and Hanno Gottschalk, *When do World Models Successfully Learn Dynamical Systems?*
(`arXiv:2507.04898`, `main.tex`).

## Main declarations

* `Papers.arxiv_2507_04898.linearOutputMap`: the continuous-time linear output map
  $t \mapsto H e^{t A} x_0$ (`\eqref{eq:output_map}`), with continuity and differentiability
  lemmas `Papers.arxiv_2507_04898.continuous_linearOutputMap`,
  `Papers.arxiv_2507_04898.hasDerivAt_linearOutputMap`, and
  `Papers.arxiv_2507_04898.linearOutputMap_nat_mul`.
* `Papers.arxiv_2507_04898.IsLinearContObservable`,
  `Papers.arxiv_2507_04898.IsLinearDiscObservable`: continuous-time and discrete-time sampled
  (`S_Δ(x) = e^{Δ A} x`) observability predicates matching `\label{def:Observability}`(i) and
  Appendix A.2.
* `Papers.arxiv_2507_04898.isLinearContObservable_iff_isObservable`,
  `Papers.arxiv_2507_04898.isLinearContObservable_iff_forall_pos`,
  `Papers.arxiv_2507_04898.isLinearContObservable_iff_injective_outputMap`,
  `Papers.arxiv_2507_04898.isLinearContObservable_iff_isTrajectoryObservable`,
  `Papers.arxiv_2507_04898.isLinearDiscObservable_iff_isObservable`,
  `Papers.arxiv_2507_04898.observabilityMatrix_rank_eq_iff_isObservable`,
  `Papers.arxiv_2507_04898.not_isLinearContObservable_of_real_eigenvector`: exact equivalences
  with canonical Kalman algebraic observability `Matrix.IsObservable` and
  `Matrix.IsTrajectoryObservable`.
* `Papers.arxiv_2507_04898.exists_real_eigenvector_test_counterexample`: `2 × 2` rotation
  counterexample to the real-eigenvector reading of `\label{theo:linObs}`(iii).
* `Papers.arxiv_2507_04898.linearObservability_tfae`: repaired four-way `List.TFAE`
  characterization uniting continuous-time observability, discrete-time
  sampled observability, full Kalman observability rank `n` (`\eqref{eq:ObservabilityMatrix}`),
  and the complexified Popov–Belevitch–Hautus eigenvector criterion.
* `Papers.arxiv_2507_04898.exists_fin_two_observable_witness`,
  `Papers.arxiv_2507_04898.exists_fin_two_unobservable_witness`: nontrivial `Fin 2` observable
  and partially unobservable witnesses.
* `Papers.arxiv_2507_04898.observabilityGramian`,
  `Papers.arxiv_2507_04898.observabilityGramian_eq_integral`,
  `Papers.arxiv_2507_04898.dotProduct_observabilityGramian_mulVec`,
  `Papers.arxiv_2507_04898.posSemidef_observabilityGramian`,
  `Papers.arxiv_2507_04898.posDef_observabilityGramian_of_isObservable`,
  `Papers.arxiv_2507_04898.isObservable_of_posDef_observabilityGramian`,
  `Papers.arxiv_2507_04898.isObservable_iff_posDef_observabilityGramian`,
  `Papers.arxiv_2507_04898.isUnit_observabilityGramian_of_isObservable`: continuous-time
  observability Gramian via duality with `Matrix.weightedControllabilityGramian`.
* `Papers.arxiv_2507_04898.linearInverseOutput`,
  `Papers.arxiv_2507_04898.linearContReconstruction`,
  `Papers.arxiv_2507_04898.hasDerivAt_linearContReconstruction`,
  `Papers.arxiv_2507_04898.linearInverseOutput_linearOutputMap_eq`,
  `Papers.arxiv_2507_04898.linearContReconstruction_linearOutputMap_eq`: explicit Gramian inverse
  output and state trajectory reconstruction identities
  (`\eqref{eq:recon_map}`–`\eqref{eq:recon_maps}`).

## Source correspondence

* `Content/Theoretical_Foundations.tex`:
  - `\label{def:Observability}`(i): `Papers.arxiv_2507_04898.IsLinearDiscObservable`.
  - `\label{eq:ObservabilityMatrix}`: `Matrix.observabilityMatrix`.
  - `\label{theo:linObs}`: `Papers.arxiv_2507_04898.linearObservability_tfae`,
    `Papers.arxiv_2507_04898.exists_real_eigenvector_test_counterexample`.
* `Content/Appendix/A_2.tex`:
  - `\label{eq:output_map}`: `Papers.arxiv_2507_04898.linearOutputMap`,
    `Papers.arxiv_2507_04898.IsLinearContObservable`.
  - `\label{eq:recon_map}`–`\label{eq:recon_maps}`:
    `Papers.arxiv_2507_04898.observabilityGramian`,
    `Papers.arxiv_2507_04898.observabilityGramian_eq_integral`,
    `Papers.arxiv_2507_04898.posDef_observabilityGramian_of_isObservable`,
    `Papers.arxiv_2507_04898.isUnit_observabilityGramian_of_isObservable`,
    `Papers.arxiv_2507_04898.linearInverseOutput`,
    `Papers.arxiv_2507_04898.linearContReconstruction`,
    `Papers.arxiv_2507_04898.linearInverseOutput_linearOutputMap_eq`,
    `Papers.arxiv_2507_04898.linearContReconstruction_linearOutputMap_eq`.

## Formalization Notes

* Statement discrepancy in `Theoretical_Foundations.tex`, Section 3.1 (`\label{theo:linObs}`(iii)):
  for real matrices $A \in \mathbb{R}^{n \times n}$ and $h \in \mathbb{R}^{m \times n}$, the
  condition "$hv \neq 0$ for all eigenvectors $v$ of $A$" is false over $\mathbb{R}$ (where complex
  conjugate eigenvalues produce no real eigenvectors), as witnessed by
  `Papers.arxiv_2507_04898.exists_real_eigenvector_test_counterexample`. Over $\mathbb{C}$
  (complex eigenvectors of $A$), the Popov–Belevitch–Hautus criterion holds
  (`Papers.arxiv_2507_04898.linearObservability_tfae`).
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_04898

/-! ### Linear Output Map and Continuous/Discrete Observability -/

section ObservabilityDefs

/-- Continuous-time linear output map $t \mapsto H e^{t A} x_0$ associated with generator
`A : Matrix (Fin n) (Fin n) ℝ`, output matrix `H : Matrix (Fin m) (Fin n) ℝ`, and initial state
`x₀ : Fin n → ℝ`. -/
noncomputable def linearOutputMap {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) (t : ℝ) : Fin m → ℝ :=
  H *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)

/-- Definitional unfolding of `linearOutputMap`. -/
theorem linearOutputMap_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    linearOutputMap A H x₀ t = H *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) := by
  rfl

/-- At `t = 0`, `linearOutputMap` evaluates to `H *ᵥ x₀`. -/
@[simp, grind =]
theorem linearOutputMap_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    linearOutputMap A H x₀ 0 = H *ᵥ x₀ := by
  simp [linearOutputMap_def]

/-- Additivity of `linearOutputMap` in the initial state `x₀`. -/
theorem linearOutputMap_add {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ x₁ : Fin n → ℝ) (t : ℝ) :
    linearOutputMap A H (x₀ + x₁) t = linearOutputMap A H x₀ t + linearOutputMap A H x₁ t := by
  simp [linearOutputMap_def, Matrix.mulVec_add]

/-- Negation of `linearOutputMap` in the initial state `x₀`. -/
theorem linearOutputMap_neg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    linearOutputMap A H (-x₀) t = -linearOutputMap A H x₀ t := by
  simp [linearOutputMap_def, Matrix.mulVec_neg]

/-- Subtraction of `linearOutputMap` in the initial state. -/
theorem linearOutputMap_sub {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ x₁ : Fin n → ℝ) (t : ℝ) :
    linearOutputMap A H (x₀ - x₁) t = linearOutputMap A H x₀ t - linearOutputMap A H x₁ t := by
  simp [linearOutputMap_def, Matrix.mulVec_sub]

/-- Scalar homogeneity of `linearOutputMap` in the initial state `x₀`. -/
theorem linearOutputMap_smul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    linearOutputMap A H (c • x₀) t = c • linearOutputMap A H x₀ t := by
  simp [linearOutputMap_def, Matrix.mulVec_smul]

/-- Continuity of `linearOutputMap` in time `t`. -/
theorem continuous_linearOutputMap {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    Continuous (linearOutputMap A H x₀) := by
  have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ x₀ :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Matrix.hasDerivAt_exp_smul_mulVec A x₀ t).continuousAt
  exact H.mulVecLin.toContinuousLinearMap.continuous.comp hexp

/-- Time derivative of `linearOutputMap`:
`d/dt (H *ᵥ (exp (t • A) *ᵥ x₀)) = (H * A) *ᵥ (exp (t • A) *ᵥ x₀)`. -/
theorem hasDerivAt_linearOutputMap {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (linearOutputMap A H x₀) ((H * A) *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
  have hfun : linearOutputMap A H x₀ =
      fun s ↦ H.mulVecLin.toContinuousLinearMap (NormedSpace.exp (s • A) *ᵥ x₀) :=
    funext fun s ↦ linearOutputMap_def A H x₀ s
  rw [hfun]
  have hd := H.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (Matrix.hasDerivAt_exp_smul_mulVec A x₀ t)
  refine hd.congr_deriv ?_
  change H *ᵥ ((A * NormedSpace.exp (t • A)) *ᵥ x₀) = _
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Continuous-time linear observability: for every initial state `x₀`, there exists a horizon
`T > 0` such that no distinct initial state `x₁` produces the same output trajectory
`t ↦ H *ᵥ (NormedSpace.exp (t • A) *ᵥ x)` on `[0, T]`. -/
def IsLinearContObservable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ x₀ : Fin n → ℝ, ∃ T : ℝ, 0 < T ∧
    ∀ x₁ : Fin n → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) T, linearOutputMap A H x₀ t = linearOutputMap A H x₁ t) →
      x₁ = x₀

/-- Definitional unfolding of `IsLinearContObservable`. -/
theorem isLinearContObservable_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearContObservable A H =
      (∀ x₀ : Fin n → ℝ, ∃ T : ℝ, 0 < T ∧
        ∀ x₁ : Fin n → ℝ,
          (∀ t ∈ Set.Icc (0 : ℝ) T, linearOutputMap A H x₀ t = linearOutputMap A H x₁ t) →
          x₁ = x₀) := by
  rfl

/-- Characterization of `IsLinearContObservable`. -/
@[grind =]
theorem isLinearContObservable_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearContObservable A H ↔
      ∀ x₀ : Fin n → ℝ, ∃ T : ℝ, 0 < T ∧
        ∀ x₁ : Fin n → ℝ,
          (∀ t ∈ Set.Icc (0 : ℝ) T, linearOutputMap A H x₀ t = linearOutputMap A H x₁ t) →
          x₁ = x₀ := by
  rfl

/-- Discrete-time sampled linear observability: for every initial state `x₀`, there exist a
sampling step `Δ > 0`, a horizon `T > 0`, and an integer `k` with `T = k * Δ` such that any state
`x₁` matching the outputs of `x₀` along the iterates of `x ↦ NormedSpace.exp (Δ • A) *ᵥ x` at
times `j = 0, …, k` coincides with `x₀`. -/
def IsLinearDiscObservable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ x₀ : Fin n → ℝ, ∃ Δ T : ℝ, 0 < Δ ∧ 0 < T ∧
    ∃ k : ℕ, T = (k : ℝ) * Δ ∧
      ∀ x₁ : Fin n → ℝ,
        (∀ j ≤ k,
          H *ᵥ ((fun x ↦ NormedSpace.exp (Δ • A) *ᵥ x)^[j] x₀) =
            H *ᵥ ((fun x ↦ NormedSpace.exp (Δ • A) *ᵥ x)^[j] x₁)) →
        x₁ = x₀

/-- Definitional unfolding of `IsLinearDiscObservable`. -/
theorem isLinearDiscObservable_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearDiscObservable A H =
      (∀ x₀ : Fin n → ℝ, ∃ Δ T : ℝ, 0 < Δ ∧ 0 < T ∧
        ∃ k : ℕ, T = (k : ℝ) * Δ ∧
          ∀ x₁ : Fin n → ℝ,
            (∀ j ≤ k,
              H *ᵥ ((fun x ↦ NormedSpace.exp (Δ • A) *ᵥ x)^[j] x₀) =
                H *ᵥ ((fun x ↦ NormedSpace.exp (Δ • A) *ᵥ x)^[j] x₁)) →
            x₁ = x₀) := by
  rfl

/-- Characterization of `IsLinearDiscObservable`. -/
@[grind =]
theorem isLinearDiscObservable_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearDiscObservable A H ↔
      ∀ x₀ : Fin n → ℝ, ∃ Δ T : ℝ, 0 < Δ ∧ 0 < T ∧
        ∃ k : ℕ, T = (k : ℝ) * Δ ∧
          ∀ x₁ : Fin n → ℝ,
            (∀ j ≤ k,
              H *ᵥ ((fun x ↦ NormedSpace.exp (Δ • A) *ᵥ x)^[j] x₀) =
                H *ᵥ ((fun x ↦ NormedSpace.exp (Δ • A) *ᵥ x)^[j] x₁)) →
            x₁ = x₀ := by
  rfl

end ObservabilityDefs

/-! ### Bridges to Canonical Kalman Observability -/

section ObservabilityBridges

private lemma exp_smul_mulVec_eq_zero_of_forall_pow {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : ∀ k : ℕ, (H * A ^ k) *ᵥ v = 0) (t : ℝ) :
    H *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = 0 := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun M ↦ H *ᵥ (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin m → ℝ) := L₀.toContinuousLinearMap
  have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (t • A) ^ k)
      (NormedSpace.exp (t • A)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq (t • A) k).hasSum
  have hmap : HasSum (fun _ : ℕ ↦ (0 : Fin m → ℝ)) (L (NormedSpace.exp (t • A))) := by
    refine (hsum.map L.toAddMonoidHom L.continuous).congr_fun fun k ↦ Eq.symm ?_
    change L₀ ((Nat.factorial k : ℝ)⁻¹ • (t • A) ^ k) = 0
    rw [map_smul, smul_pow, map_smul]
    change (Nat.factorial k : ℝ)⁻¹ • (t ^ k • (H *ᵥ ((A ^ k) *ᵥ v))) = 0
    rw [Matrix.mulVec_mulVec, hv k, smul_zero, smul_zero]
  exact (hasSum_zero.unique hmap).symm

private lemma iterate_mulVec_eq_pow_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (x : Fin n → ℝ) :
    (fun y ↦ M *ᵥ y)^[j] x = (M ^ j) *ᵥ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.mulVec_mulVec]

private lemma exp_smul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (Δ : ℝ) :
    (NormedSpace.exp (Δ • A)) ^ j = NormedSpace.exp (((j : ℝ) * Δ) • A) := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ j (Δ • A), smul_smul]

/-- Iterated discrete-time sampled linear output coincides with `linearOutputMap` at
`t = j * Δ`. -/
theorem linearOutputMap_nat_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) (j : ℕ) (Δ : ℝ) :
    H *ᵥ ((fun x ↦ NormedSpace.exp (Δ • A) *ᵥ x)^[j] x₀) =
      linearOutputMap A H x₀ ((j : ℝ) * Δ) := by
  rw [iterate_mulVec_eq_pow_mulVec, exp_smul_pow, linearOutputMap_def]

private lemma neg_pow_eq_neg_one_pow_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (-A) ^ k = (-1 : ℝ) ^ k • A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.mul_neg, Matrix.smul_mul, ← neg_one_smul ℝ, smul_smul, ← pow_succ',
      ← pow_succ]

private lemma isObservable_neg_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.IsObservable (-A) H ↔ Matrix.IsObservable A H := by
  simp only [Matrix.isObservable_iff_forall_eq_zero]
  constructor <;> intro h x hx <;> refine h x fun k ↦ ?_
  · rw [neg_pow_eq_neg_one_pow_smul, Matrix.mul_smul, Matrix.smul_mulVec, hx k, smul_zero]
  · have h0 : (-1 : ℝ) ^ k • ((H * A ^ k) *ᵥ x) = 0 := by
      have hk := hx k
      rwa [neg_pow_eq_neg_one_pow_smul, Matrix.mul_smul, Matrix.smul_mulVec] at hk
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero k (by norm_num))

/-- Continuous-time linear observability `IsLinearContObservable` is equivalent to
canonical Kalman algebraic observability `Matrix.IsObservable`. -/
theorem isLinearContObservable_iff_isObservable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearContObservable A H ↔ Matrix.IsObservable A H := by
  constructor
  · intro hcont
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    obtain ⟨T, _, huniq⟩ := hcont 0
    refine huniq v fun t _ ↦ ?_
    rw [linearOutputMap_def, linearOutputMap_def, Matrix.mulVec_zero, Matrix.mulVec_zero,
      exp_smul_mulVec_eq_zero_of_forall_pow hv t]
  · intro hobs x₀
    refine ⟨1, zero_lt_one, fun x₁ hEq ↦ ?_⟩
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, H *ᵥ (NormedSpace.exp (t • A) *ᵥ (x₁ - x₀)) = 0 := by
      intro t ht
      have hsub := linearOutputMap_sub A H x₁ x₀ t
      rw [linearOutputMap_def] at hsub
      rw [hsub, hEq t (Set.Ioo_subset_Icc_self ht), sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_exp_smul_mulVec_eq_zero_on_Ioo hobs zero_lt_one hdiff)

/-- Under continuous-time linear observability, the output map is injective on `[0, T]` for
every `T > 0`. -/
theorem isLinearContObservable_iff_forall_pos {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearContObservable A H ↔
      ∀ T : ℝ, 0 < T → ∀ x₀ x₁ : Fin n → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) T, linearOutputMap A H x₀ t = linearOutputMap A H x₁ t) →
        x₁ = x₀ := by
  constructor
  · intro hcont T hT x₀ x₁ hEq
    have hobs : Matrix.IsObservable A H := (isLinearContObservable_iff_isObservable A H).mp hcont
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) T, H *ᵥ (NormedSpace.exp (t • A) *ᵥ (x₁ - x₀)) = 0 := by
      intro t ht
      have hsub := linearOutputMap_sub A H x₁ x₀ t
      rw [linearOutputMap_def] at hsub
      rw [hsub, hEq t (Set.Ioo_subset_Icc_self ht), sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_exp_smul_mulVec_eq_zero_on_Ioo hobs hT hdiff)
  · intro hall x₀
    exact ⟨1, zero_lt_one, hall 1 zero_lt_one x₀⟩

/-- Continuous-time linear observability is equivalent to injectivity of the restricted linear
output map `x₀ ↦ (t : Set.Icc 0 T) ↦ linearOutputMap A H x₀ t` for every `T > 0`. -/
theorem isLinearContObservable_iff_injective_outputMap {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearContObservable A H ↔
      ∀ T : ℝ, 0 < T →
        Function.Injective (fun (x₀ : Fin n → ℝ) (t : Set.Icc (0 : ℝ) T) ↦
          linearOutputMap A H x₀ t) := by
  rw [isLinearContObservable_iff_forall_pos]
  constructor
  · intro h T hT x₀ x₁ hEq
    exact (h T hT x₀ x₁ fun t ht ↦ congrFun hEq ⟨t, ht⟩).symm
  · intro hinj T hT x₀ x₁ hEq
    exact (hinj T hT (funext fun ⟨t, ht⟩ ↦ hEq t ht)).symm

/-- `IsLinearContObservable` is equivalent to `Matrix.IsTrajectoryObservable`. -/
theorem isLinearContObservable_iff_isTrajectoryObservable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearContObservable A H ↔ Matrix.IsTrajectoryObservable A H := by
  rw [isLinearContObservable_iff_isObservable]
  constructor
  · exact Matrix.IsObservable.isTrajectoryObservable
  · intro htraj
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
        (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
      intro t
      simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A v t
    have hout : ∀ t : ℝ, H *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = 0 :=
      exp_smul_mulVec_eq_zero_of_forall_pow hv
    have h0 := (Matrix.isTrajectoryObservable_iff.mp htraj)
      (fun s ↦ NormedSpace.exp (s • A) *ᵥ v) hderiv hout 0
    simpa using h0

/-- Discrete-time sampled linear observability `IsLinearDiscObservable` is equivalent to
canonical Kalman algebraic observability `Matrix.IsObservable`. -/
theorem isLinearDiscObservable_iff_isObservable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearDiscObservable A H ↔ Matrix.IsObservable A H := by
  constructor
  · intro hdisc
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    obtain ⟨Δ, T, _, _, k, _, huniq⟩ := hdisc 0
    refine huniq v fun j _ ↦ ?_
    rw [iterate_mulVec_eq_pow_mulVec, iterate_mulVec_eq_pow_mulVec, exp_smul_pow,
      Matrix.mulVec_zero, Matrix.mulVec_zero,
      exp_smul_mulVec_eq_zero_of_forall_pow hv ((j : ℝ) * Δ)]
  · intro hobs x₀
    have hobs_neg : Matrix.IsObservable (-A) H := (isObservable_neg_iff A H).mpr hobs
    obtain ⟨dA, hdA_pos, hdA⟩ := Matrix.exists_pos_forall_isObservable_exp_neg_smul hobs_neg
    refine ⟨dA / 2, ((n + 1 : ℕ) : ℝ) * (dA / 2), by positivity, by positivity,
      n + 1, rfl, fun x₁ hEq ↦ ?_⟩
    have hM_obs : Matrix.IsObservable (NormedSpace.exp ((dA / 2) • A)) H := by
      have h := hdA (dA / 2) (by positivity) (by linarith)
      simpa [neg_smul, smul_neg, neg_neg] using h
    have hfin : ∀ j : Fin n,
        (H * (NormedSpace.exp ((dA / 2) • A)) ^ (j : ℕ)) *ᵥ (x₁ - x₀) = 0 := by
      intro j
      have hj : (j : ℕ) ≤ n + 1 := Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt)
      have hstep := (hEq j hj).symm
      rw [iterate_mulVec_eq_pow_mulVec, iterate_mulVec_eq_pow_mulVec] at hstep
      rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep, sub_self]
    have hv0 : x₁ - x₀ = 0 :=
      Matrix.isObservable_iff_forall_fin.mp hM_obs (x₁ - x₀) fun k ↦ by
        simpa using hfin (Fin.cast (Fintype.card_fin n) k)
    exact sub_eq_zero.mp hv0

/-- The Kalman observability matrix `Matrix.observabilityMatrix A H` has full rank `n` if and only
if `(A, H)` satisfies `Matrix.IsObservable A H`. -/
theorem observabilityMatrix_rank_eq_iff_isObservable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.observabilityMatrix A H).rank = n ↔ Matrix.IsObservable A H := by
  have h := Matrix.observabilityRank_eq_card_iff_isObservable A H
  rw [Matrix.observabilityRank_eq_rank] at h
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  exact ⟨fun h1 ↦ h.mp (h1.trans hcard.symm), fun h2 ↦ (h.mpr h2).trans hcard⟩

/-- A nonzero real eigenvector of `A` in `ker H` refutes `IsLinearContObservable`. -/
theorem not_isLinearContObservable_of_real_eigenvector {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {v : Fin n → ℝ} (hv : v ≠ 0)
    (hAv : A *ᵥ v = lam • v) (hHv : H *ᵥ v = 0) :
    ¬ IsLinearContObservable A H := by
  intro hcont
  have hobs : Matrix.IsObservable A H := (isLinearContObservable_iff_isObservable A H).mp hcont
  let vℂ : Fin n → ℂ := fun i ↦ (v i : ℂ)
  have hvℂ : vℂ ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact Complex.ofReal_injective (congrFun h0 i)
  have hAvℂ : (A.map (algebraMap ℝ ℂ)) *ᵥ vℂ = (lam : ℂ) • vℂ := by
    ext i
    have hi := congrFun hAv i
    simpa [vℂ, Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) hi
  have hHvℂ : (H.map (algebraMap ℝ ℂ)) *ᵥ vℂ = 0 := by
    ext j
    have hj := congrFun hHv j
    simpa [vℂ, Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) hj
  exact Matrix.isObservable_real_iff_pbh.mp hobs (lam : ℂ) vℂ hvℂ hAvℂ hHvℂ

end ObservabilityBridges

/-! ### Real-Eigenvector Counterexample and Repaired Linear Observability Equivalence -/

section LinearObservabilityTheorem

/-- Counterexample showing that testing only real eigenvectors `v : Fin 2 → ℝ` fails to
characterize linear observability for real matrices: the planar rotation generator `A` with zero
output matrix `H = 0` has no real eigenvectors (so the real eigenvector condition holds vacuously),
yet `(Matrix.observabilityMatrix A H).rank = 0 ≠ 2` and `¬ IsLinearContObservable A H`. -/
theorem exists_real_eigenvector_test_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 1) (Fin 2) ℝ),
      (∀ (lam : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → A *ᵥ v = lam • v → H *ᵥ v ≠ 0) ∧
      (Matrix.observabilityMatrix A H).rank = 0 ∧
      (Matrix.observabilityMatrix A H).rank ≠ 2 ∧
      ¬ IsLinearContObservable A H := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
  let H : Matrix (Fin 1) (Fin 2) ℝ := 0
  have hreal : ∀ (lam : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → A *ᵥ v = lam • v → H *ᵥ v ≠ 0 := by
    intro lam v hv hAv _
    have h0 := congrFun hAv 0
    have h1 := congrFun hAv 1
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul] at h0 h1
    norm_num at h0 h1
    have hsq : (lam ^ 2 + 1) * v 1 = 0 := by
      calc
        (lam ^ 2 + 1) * v 1 = lam * (lam * v 1) + v 1 := by ring
        _ = lam * v 0 + v 1 := by rw [h1]
        _ = 0 := by linarith [h0]
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hsq).resolve_left (by positivity)
    have hv0 : v 0 = 0 := by
      rw [hv1, mul_zero] at h1
      exact h1
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hobsMat0 : Matrix.observabilityMatrix A H = 0 := by
    ext p j
    simp [H, Matrix.observabilityMatrix_apply]
  have hrank0 : (Matrix.observabilityMatrix A H).rank = 0 := by
    rw [hobsMat0, Matrix.rank_zero]
  have hrank2 : (Matrix.observabilityMatrix A H).rank ≠ 2 := by
    rw [hrank0]
    decide
  have hncont : ¬ IsLinearContObservable A H := by
    intro hcont
    have hobs : Matrix.IsObservable A H := (isLinearContObservable_iff_isObservable A H).mp hcont
    have hrank_eq : (Matrix.observabilityMatrix A H).rank = 2 :=
      (observabilityMatrix_rank_eq_iff_isObservable A H).mpr hobs
    exact hrank2 hrank_eq
  exact ⟨A, H, hreal, hrank0, hrank2, hncont⟩

/-- Four-way equivalence characterizing linear observability of `(A, H)` over `ℝ`:
1. continuous-time linear observability `IsLinearContObservable A H`;
2. discrete-time sampled linear observability `IsLinearDiscObservable A H`;
3. full Kalman observability matrix rank `(Matrix.observabilityMatrix A H).rank = n`;
4. the complexified Popov–Belevitch–Hautus eigenvector test over `ℂ`. -/
theorem linearObservability_tfae {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    List.TFAE
      [ IsLinearContObservable A H
      , IsLinearDiscObservable A H
      , (Matrix.observabilityMatrix A H).rank = n
      , ∀ (lam : ℂ) (v : Fin n → ℂ),
          v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
            (H.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 ] := by
  have h1 : IsLinearContObservable A H ↔ Matrix.IsObservable A H :=
    isLinearContObservable_iff_isObservable A H
  have h2 : IsLinearDiscObservable A H ↔ Matrix.IsObservable A H :=
    isLinearDiscObservable_iff_isObservable A H
  have h3 : (Matrix.observabilityMatrix A H).rank = n ↔ Matrix.IsObservable A H :=
    observabilityMatrix_rank_eq_iff_isObservable A H
  have h4 : (∀ (lam : ℂ) (v : Fin n → ℂ),
      v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (H.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0) ↔
      Matrix.IsObservable A H :=
    Matrix.isObservable_real_iff_pbh.symm
  tfae_have 1 ↔ 2 := h1.trans h2.symm
  tfae_have 2 ↔ 3 := h2.trans h3.symm
  tfae_have 3 ↔ 4 := h3.trans h4.symm
  tfae_finish

end LinearObservabilityTheorem

/-! ### Output Map, Observability Gramian, and Reconstruction Formulas -/

section ObservabilityGramianAndReconstruction

/-- Continuous-time observability Gramian on `[0, T]`, defined by duality with
`Matrix.weightedControllabilityGramian`:
$Q(T) = W_c^1(-A^\top, H^\top; 0, T) = \int_0^T (e^{s A})^\top H^\top H e^{s A}\,ds$. -/
noncomputable def observabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.weightedControllabilityGramian (-Aᵀ) Hᵀ (fun _ ↦ 1) 0 T

/-- Definitional unfolding of `observabilityGramian`. -/
theorem observabilityGramian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    observabilityGramian A H T =
      Matrix.weightedControllabilityGramian (-Aᵀ) Hᵀ (fun _ ↦ 1) 0 T := by
  rfl

/-- At horizon `T = 0`, `observabilityGramian` vanishes. -/
@[simp, grind =]
theorem observabilityGramian_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    observabilityGramian A H 0 = 0 := by
  simp [observabilityGramian_def]

/-- Transposing `observabilityGramian` leaves it unchanged. -/
@[simp]
theorem transpose_observabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    (observabilityGramian A H T)ᵀ = observabilityGramian A H T := by
  simp [observabilityGramian_def]

/-- `observabilityGramian` is symmetric. -/
theorem isSymm_observabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    (observabilityGramian A H T).IsSymm :=
  transpose_observabilityGramian A H T

/-- Integral representation of `observabilityGramian`:
`observabilityGramian A H T` equals
`∫ s in 0..T, (NormedSpace.exp (s • A))ᵀ * Hᵀ * H * NormedSpace.exp (s • A)`. -/
theorem observabilityGramian_eq_integral {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    observabilityGramian A H T =
      ∫ s in (0 : ℝ)..T, (NormedSpace.exp (s • A))ᵀ * Hᵀ * H * NormedSpace.exp (s • A) := by
  rw [observabilityGramian_def, Matrix.weightedControllabilityGramian_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [one_smul, Matrix.transpose_neg, Matrix.transpose_transpose, smul_neg, neg_smul,
    neg_neg, ← Matrix.transpose_smul, Matrix.exp_transpose]

/-- Quadratic form identity for `observabilityGramian`: for `0 ≤ T`,
$x \cdot (Q(T) x) = \int_0^T \|H e^{s A} x\|_2^2\,ds$. -/
theorem dotProduct_observabilityGramian_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) (x : Fin n → ℝ) :
    x ⬝ᵥ (observabilityGramian A H T *ᵥ x) =
      ∫ s in (0 : ℝ)..T, linearOutputMap A H x s ⬝ᵥ linearOutputMap A H x s := by
  rw [observabilityGramian_def,
    Matrix.dotProduct_weightedControllabilityGramian_mulVec (-Aᵀ) Hᵀ hT continuousOn_const x]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [one_mul, Matrix.transpose_transpose, Matrix.transpose_neg, smul_neg, neg_smul,
    neg_neg, linearOutputMap_def]

/-- For `0 ≤ T`, `observabilityGramian A H T` is positive semidefinite. -/
theorem posSemidef_observabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (observabilityGramian A H T).PosSemidef :=
  Matrix.posSemidef_weightedControllabilityGramian (-Aᵀ) Hᵀ hT continuousOn_const
    (fun _ _ ↦ zero_le_one)

private lemma isControllable_neg_transpose_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.IsControllable (-Aᵀ) Hᵀ ↔ Matrix.IsObservable A H := by
  rw [← Matrix.transpose_neg, ← Matrix.isObservable_iff_isControllable_transpose_field,
    isObservable_neg_iff]

/-- Under Kalman observability `Matrix.IsObservable A H`, the observability Gramian
`observabilityGramian A H T` is positive definite for every `T > 0`. -/
theorem posDef_observabilityGramian_of_isObservable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ} (hobs : Matrix.IsObservable A H) (hT : 0 < T) :
    (observabilityGramian A H T).PosDef := by
  rw [observabilityGramian_def]
  exact Matrix.posDef_weightedControllabilityGramian_of_isControllable
    ((isControllable_neg_transpose_iff A H).mpr hobs) hT continuousOn_const
    (fun _ _ ↦ zero_le_one) ⟨T / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩

/-- Conversely, positive definiteness of `observabilityGramian A H T` for `0 ≤ T`
implies `Matrix.IsObservable A H`. -/
theorem isObservable_of_posDef_observabilityGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ : (observabilityGramian A H T).PosDef) :
    Matrix.IsObservable A H := by
  rw [observabilityGramian_def] at hQ
  exact (isControllable_neg_transpose_iff A H).mp
    (Matrix.isControllable_of_posDef_weightedControllabilityGramian hT continuousOn_const hQ)

/-- For `T > 0`, `Matrix.IsObservable A H` holds if and only if
`observabilityGramian A H T` is positive definite. -/
theorem isObservable_iff_posDef_observabilityGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ} (hT : 0 < T) :
    Matrix.IsObservable A H ↔ (observabilityGramian A H T).PosDef :=
  ⟨fun h ↦ posDef_observabilityGramian_of_isObservable h hT,
    isObservable_of_posDef_observabilityGramian hT.le⟩

/-- Under Kalman observability `Matrix.IsObservable A H`, the observability Gramian
`observabilityGramian A H T` is invertible (`IsUnit`) for every `T > 0`. -/
theorem isUnit_observabilityGramian_of_isObservable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ} (hobs : Matrix.IsObservable A H) (hT : 0 < T) :
    IsUnit (observabilityGramian A H T) :=
  (posDef_observabilityGramian_of_isObservable hobs hT).isUnit

/-- Explicit Gramian inverse of the linear output map on `[0, T]`:
$H^{-1} y := Q(T)^{-1} \int_0^T e^{A^\top t} H^\top y(t)\,dt$. -/
noncomputable def linearInverseOutput {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) (y : ℝ → Fin m → ℝ) : Fin n → ℝ :=
  (observabilityGramian A H T)⁻¹ *ᵥ
    ∫ t in (0 : ℝ)..T, (NormedSpace.exp (t • A))ᵀ *ᵥ (Hᵀ *ᵥ y t)

/-- Definitional unfolding of `linearInverseOutput`. -/
theorem linearInverseOutput_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) (y : ℝ → Fin m → ℝ) :
    linearInverseOutput A H T y =
      (observabilityGramian A H T)⁻¹ *ᵥ
        ∫ t in (0 : ℝ)..T, (NormedSpace.exp (t • A))ᵀ *ᵥ (Hᵀ *ᵥ y t) := by
  rfl

/-- Explicit continuous-time linear state reconstruction map:
$(G y)(s) := e^{s A} Q(T)^{-1} \int_0^T e^{A^\top t} H^\top y(t)\,dt$. -/
noncomputable def linearContReconstruction {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) (y : ℝ → Fin m → ℝ) (s : ℝ) : Fin n → ℝ :=
  NormedSpace.exp (s • A) *ᵥ linearInverseOutput A H T y

/-- Definitional unfolding of `linearContReconstruction`. -/
theorem linearContReconstruction_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) (y : ℝ → Fin m → ℝ) (s : ℝ) :
    linearContReconstruction A H T y s =
      NormedSpace.exp (s • A) *ᵥ linearInverseOutput A H T y := by
  rfl

/-- Every reconstructed curve `linearContReconstruction A H T y` solves the linear
homogeneous ODE `x'(s) = A *ᵥ x(s)`. -/
theorem hasDerivAt_linearContReconstruction {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) (y : ℝ → Fin m → ℝ) (s : ℝ) :
    HasDerivAt (linearContReconstruction A H T y)
      (A *ᵥ linearContReconstruction A H T y s) s := by
  have hfun : linearContReconstruction A H T y =
      fun r ↦ NormedSpace.exp (r • A) *ᵥ linearInverseOutput A H T y :=
    funext fun r ↦ linearContReconstruction_def A H T y r
  rw [hfun]
  simpa [linearContReconstruction_def, Matrix.mulVec_mulVec] using
    Matrix.hasDerivAt_exp_smul_mulVec A (linearInverseOutput A H T y) s

private noncomputable def evalMulVecCLM {n : ℕ} (x₀ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  ({ toFun := fun M ↦ M *ᵥ x₀
     map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ x₀
     map_smul' := fun r M ↦ Matrix.smul_mulVec r M x₀ } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearMap

private lemma continuous_matrix_mul {p q r : ℕ}
    {f : ℝ → Matrix (Fin p) (Fin q) ℝ} {g : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t ↦ f t * g t := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfi : ∀ k, Continuous fun t ↦ f t i k :=
    fun k ↦ (continuous_apply k).comp ((continuous_apply i).comp hf)
  have hgj : ∀ k, Continuous fun t ↦ g t k j :=
    fun k ↦ (continuous_apply j).comp ((continuous_apply k).comp hg)
  simp only [Matrix.mul_apply]
  fun_prop

/-- Exact left-inverse identity for the linear output map: when `(A, H)` is observable and `0 < T`,
`linearInverseOutput A H T` recovers the initial state `x₀` from
`linearOutputMap A H x₀`. -/
theorem linearInverseOutput_linearOutputMap_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ} (hobs : Matrix.IsObservable A H) (hT : 0 < T)
    (x₀ : Fin n → ℝ) :
    linearInverseOutput A H T (linearOutputMap A H x₀) = x₀ := by
  have hint_gram : IntervalIntegrable
      (fun t : ℝ ↦ (NormedSpace.exp (t • A))ᵀ * Hᵀ * H * NormedSpace.exp (t • A)) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt
    have hexpT : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • A))ᵀ :=
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearMap.continuous.comp hexp
    exact continuous_matrix_mul
      (continuous_matrix_mul (continuous_matrix_mul hexpT continuous_const) continuous_const)
      hexp
  have hcomm :
      (∫ t in (0 : ℝ)..T,
        ((NormedSpace.exp (t • A))ᵀ * Hᵀ * H * NormedSpace.exp (t • A)) *ᵥ x₀) =
        (∫ t in (0 : ℝ)..T,
          (NormedSpace.exp (t • A))ᵀ * Hᵀ * H * NormedSpace.exp (t • A)) *ᵥ x₀ :=
    (evalMulVecCLM x₀).intervalIntegral_comp_comm hint_gram
  have hvec :
      (∫ t in (0 : ℝ)..T,
        (NormedSpace.exp (t • A))ᵀ *ᵥ (Hᵀ *ᵥ linearOutputMap A H x₀ t)) =
        observabilityGramian A H T *ᵥ x₀ := by
    rw [observabilityGramian_eq_integral, ← hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [linearOutputMap_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hunit : IsUnit (observabilityGramian A H T) :=
    isUnit_observabilityGramian_of_isObservable hobs hT
  have hdet : IsUnit (observabilityGramian A H T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [linearInverseOutput_def, hvec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact trajectory reconstruction identity: when `(A, H)` is observable and `0 < T`,
`linearContReconstruction A H T (linearOutputMap A H x₀) s` recovers the
full state `NormedSpace.exp (s • A) *ᵥ x₀` for every time `s : ℝ`. -/
theorem linearContReconstruction_linearOutputMap_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ} (hobs : Matrix.IsObservable A H) (hT : 0 < T)
    (x₀ : Fin n → ℝ) (s : ℝ) :
    linearContReconstruction A H T (linearOutputMap A H x₀) s = NormedSpace.exp (s • A) *ᵥ x₀ := by
  rw [linearContReconstruction_def, linearInverseOutput_linearOutputMap_eq hobs hT x₀]

/-- Form of `linearInverseOutput_linearOutputMap_eq` assuming
`IsLinearContObservable`. -/
theorem linearInverseOutput_linearOutputMap_eq_of_isLinearContObservable {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ}
    (hobs : IsLinearContObservable A H) (hT : 0 < T) (x₀ : Fin n → ℝ) :
    linearInverseOutput A H T (linearOutputMap A H x₀) = x₀ :=
  linearInverseOutput_linearOutputMap_eq ((isLinearContObservable_iff_isObservable A H).mp hobs)
    hT x₀

/-- Form of `linearContReconstruction_linearOutputMap_eq` assuming
`IsLinearContObservable`. -/
theorem linearContReconstruction_linearOutputMap_eq_of_isLinearContObservable {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {H : Matrix (Fin m) (Fin n) ℝ} {T : ℝ}
    (hobs : IsLinearContObservable A H) (hT : 0 < T) (x₀ : Fin n → ℝ) (s : ℝ) :
    linearContReconstruction A H T (linearOutputMap A H x₀) s = NormedSpace.exp (s • A) *ᵥ x₀ :=
  linearContReconstruction_linearOutputMap_eq
    ((isLinearContObservable_iff_isObservable A H).mp hobs) hT x₀ s

end ObservabilityGramianAndReconstruction

/-! ### Nontrivial `Fin 2` Observable and Unobservable Witnesses -/

section Witnesses

/-- Nontrivial concrete `Fin 2` observable witness: the planar rotation generator paired with
first-coordinate measurement satisfies all four equivalent observability conditions and has a
positive definite observability Gramian on `[0, 1]`. -/
theorem exists_fin_two_observable_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 1) (Fin 2) ℝ),
      IsLinearContObservable A H ∧
      IsLinearDiscObservable A H ∧
      (Matrix.observabilityMatrix A H).rank = 2 ∧
      (∀ (lam : ℂ) (v : Fin 2 → ℂ),
        v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (H.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0) ∧
      (observabilityGramian A H 1).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
  let H : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hobs : Matrix.IsObservable A H := by
    rw [Matrix.isObservable_iff_forall_fin]
    intro v hv
    have h0 := congrFun (hv 0) 0
    have h1 := congrFun (hv 1) 0
    have hv0 : v 0 = 0 := by
      simpa [A, H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hv1 : v 1 = 0 := by
      simpa [A, H, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have htfae := linearObservability_tfae A H
  have hcont : IsLinearContObservable A H := (isLinearContObservable_iff_isObservable A H).mpr hobs
  have hdisc : IsLinearDiscObservable A H := htfae.out 1 2 |>.mp hcont
  have hrank : (Matrix.observabilityMatrix A H).rank = 2 := htfae.out 1 3 |>.mp hcont
  have hpbh : ∀ (lam : ℂ) (v : Fin 2 → ℂ),
      v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (H.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 :=
    htfae.out 1 4 |>.mp hcont
  have hgram : (observabilityGramian A H 1).PosDef :=
    posDef_observabilityGramian_of_isObservable hobs zero_lt_one
  exact ⟨A, H, hcont, hdisc, hrank, hpbh, hgram⟩

/-- Nontrivial concrete `Fin 2` partially unobservable witness with `A ≠ 0` and `H ≠ 0`:
diagonal matrix `diag(1, 2)` with first-coordinate measurement fails all four observability
conditions, has observability rank `1 ≠ 2`, and has a singular observability Gramian. -/
theorem exists_fin_two_unobservable_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 1) (Fin 2) ℝ),
      A ≠ 0 ∧ H ≠ 0 ∧
      ¬ IsLinearContObservable A H ∧
      ¬ IsLinearDiscObservable A H ∧
      (Matrix.observabilityMatrix A H).rank = 1 ∧
      (Matrix.observabilityMatrix A H).rank ≠ 2 ∧
      ¬ (observabilityGramian A H 1).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (i : ℝ) + 1 else 0
  let H : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hA_ne : A ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hH_ne : H ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [H] at h00
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [e₁] at h1
  have hmem_iff (v : Fin 2 → ℝ) : v ∈ Matrix.unobservableSubmodule A H ↔ v 0 = 0 := by
    rw [← Matrix.unobservableSubmoduleUpTo_card A H, Matrix.mem_unobservableSubmoduleUpTo_iff]
    constructor
    · intro h
      have h0 := congrFun (h 0 (by decide)) 0
      simpa [A, H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · intro hv0 t ht
      have ht2 : t < 2 := by simpa using ht
      have hcases : t = 0 ∨ t = 1 := by omega
      rcases hcases with rfl | rfl
      · ext l
        fin_cases l
        simpa [A, H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0
      · ext l
        fin_cases l
        simpa [A, H, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0
  have hspan : Matrix.unobservableSubmodule A H = Submodule.span ℝ ({e₁} : Set (Fin 2 → ℝ)) := by
    ext v
    rw [hmem_iff, Submodule.mem_span_singleton]
    constructor
    · intro hv0
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i
      · simpa [e₁] using hv0.symm
      · simp [e₁]
    · rintro ⟨a, rfl⟩
      simp [e₁]
  have hdim : Module.finrank ℝ (Matrix.unobservableSubmodule A H) = 1 := by
    rw [hspan, finrank_span_singleton he₁_ne]
  have hrank : (Matrix.observabilityMatrix A H).rank = 1 := by
    have hsum := Matrix.finrank_unobservableSubmodule_add_observabilityRank A H
    rw [hdim, Matrix.observabilityRank_eq_rank] at hsum
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    omega
  have hrank_ne : (Matrix.observabilityMatrix A H).rank ≠ 2 := by omega
  have htfae := linearObservability_tfae A H
  have hncont : ¬ IsLinearContObservable A H := fun h ↦ hrank_ne (htfae.out 1 3 |>.mp h)
  have hndisc : ¬ IsLinearDiscObservable A H := fun h ↦ hrank_ne (htfae.out 2 3 |>.mp h)
  have hngram : ¬ (observabilityGramian A H 1).PosDef := by
    intro hgram
    have hobs := isObservable_of_posDef_observabilityGramian zero_le_one hgram
    exact hrank_ne ((observabilityMatrix_rank_eq_iff_isObservable A H).mpr hobs)
  exact ⟨A, H, hA_ne, hH_ne, hncont, hndisc, hrank, hrank_ne, hngram⟩

end Witnesses

end Papers.arxiv_2507_04898
