module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heike Faßbender, Serkan Gugercin, and Till Peters, "Bilinear quadratic output systems and
balanced truncation", arXiv:2507.03684 (v1), https://arxiv.org/abs/2507.03684. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun


/-!
# Reachability and Observability Energy Functionals for BQO Systems

Formalization of the nonlinear reachability and observability energy functionals and nullspace
implications (Section 6,
and `\label{thm:nullPQ}` Theorem 6.1) of Heike Faßbender, Serkan Gugercin, and Till Peters,
*Bilinear quadratic output systems and balanced truncation* (`arXiv:2507.03684v1`).

## Main declarations

- **Functionals**:
  `Papers.arxiv_2507_03684.bqoOutput`, `Papers.arxiv_2507_03684.bqoStateRHS`,
  `Papers.arxiv_2507_03684.IsBQOReachTrajectory`,
  `Papers.arxiv_2507_03684.reachEnergyFunctional`, `Papers.arxiv_2507_03684.IsUnreachable`,
  `Papers.arxiv_2507_03684.IsBQOHomTrajectory`,
  `Papers.arxiv_2507_03684.homObsEnergyFunctional`, `Papers.arxiv_2507_03684.IsUnobservableHom`,
  `Papers.arxiv_2507_03684.IsBQOObsTrajectory`, `Papers.arxiv_2507_03684.obsEnergyFunctional`,
  `Papers.arxiv_2507_03684.zeroInputObsEnergyFunctional`.
- **Nullspace theorems (`\label{thm:nullPQ}`, Theorem 6.1) & witnesses**:
  `Papers.arxiv_2507_03684.isUnreachable_of_lyapunov`,
  `Papers.arxiv_2507_03684.not_isUnreachable_zero_witness_fin_two`,
  `Papers.arxiv_2507_03684.not_isUnreachable_unstable_witness_fin_one`,
  `Papers.arxiv_2507_03684.homObsEnergyFunctional_eq_zero_of_lyapunov`,
  `Papers.arxiv_2507_03684.zeroInputObsEnergyFunctional_eq_zero_of_lyapunov_standard`,
  `Papers.arxiv_2507_03684.obsEnergyFunctional_zero_eq_zero_of_lyapunov_standard`,
  `Papers.arxiv_2507_03684.zeroInputObsEnergyFunctional_eq_zero_of_lyapunov_alt`,
  `Papers.arxiv_2507_03684.obsEnergyFunctional_zero_eq_zero_of_lyapunov_alt`,
  `Papers.arxiv_2507_03684.altGramian_homObs_counterexample_fin_two`.

## Source correspondence

Section 6 of `bqo_bt.tex` (`arXiv:2507.03684v1`): `\label{eq:contr_funct}`, `\label{thm:nullPQ}`
(Theorem 6.1), and lines
1002–1007.

## Formalization Notes

- `\label{thm:nullPQ}`(a) (`bqo_bt.tex` line 971) requires `x₀ ≠ 0` and Hurwitz stability of `A`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix
namespace Papers.arxiv_2507_03684
/-! ### 1. BQO Trajectories, Quadratic Output, and Energy Functionals -/
section EnergyFunctionals
variable {n m p : Type*} [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
  (N : m → Matrix n n ℝ) (M : p → Matrix n n ℝ)
/-- Quadratic output map `y(x) = C x + [xᵀ Mⱼ x]ⱼ` of a BQO system. -/
def bqoOutput (x : n → ℝ) : p → ℝ := fun j ↦ (C *ᵥ x) j + dotProduct x (M j *ᵥ x)
/-- Definitional expansion of `Papers.arxiv_2507_03684.bqoOutput`. -/
theorem bqoOutput_def (x : n → ℝ) :
    bqoOutput C M x = fun j ↦ (C *ᵥ x) j + dotProduct x (M j *ᵥ x) := rfl
@[simp, grind =]
theorem bqoOutput_apply (x : n → ℝ) (j : p) :
    bqoOutput C M x j = (C *ᵥ x) j + dotProduct x (M j *ᵥ x) := rfl
variable [Fintype m]
/-- Right-hand side `A x + ∑ k, u_k N_k x + B u` of the BQO state ODE. -/
def bqoStateRHS (u : m → ℝ) (x : n → ℝ) : n → ℝ := A *ᵥ x + (∑ k : m, u k • (N k *ᵥ x)) + B *ᵥ u
/-- Definitional expansion of `Papers.arxiv_2507_03684.bqoStateRHS`. -/
theorem bqoStateRHS_def (u : m → ℝ) (x : n → ℝ) :
    bqoStateRHS A B N u x = A *ᵥ x + (∑ k : m, u k • (N k *ᵥ x)) + B *ᵥ u := rfl
@[simp, grind =]
theorem bqoStateRHS_zero_input (x : n → ℝ) : bqoStateRHS A B N 0 x = A *ᵥ x := by
  simp [bqoStateRHS_def]
/-- Admissible Carathéodory trajectory on `(-∞, 0]` from `x(-∞) = 0` to `x(0) = x₀`. -/
def IsBQOReachTrajectory (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (x₀ : n → ℝ) : Prop :=
  MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict (Set.Iic (0 : ℝ))) ∧
    ContinuousOn x (Set.Iic (0 : ℝ)) ∧ (∀ a b : ℝ, a ≤ b → b ≤ 0 →
      x b = x a + ∫ s in a..b, bqoStateRHS A B N (u s) (x s)) ∧ Tendsto x atBot (𝓝 0) ∧ x 0 = x₀
/-- Reachability energy functional `L_c(x₀)` in `ℝ≥0∞`. -/
def reachEnergyFunctional (x₀ : n → ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℝ → m → ℝ) (_ : ∃ x : ℝ → n → ℝ, IsBQOReachTrajectory A B N u x x₀),
    (2 : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (u t ⬝ᵥ u t)
/-- Definitional expansion of `Papers.arxiv_2507_03684.reachEnergyFunctional`. -/
theorem reachEnergyFunctional_def (x₀ : n → ℝ) : reachEnergyFunctional A B N x₀ =
    ⨅ (u : ℝ → m → ℝ) (_ : ∃ x, IsBQOReachTrajectory A B N u x x₀),
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (u t ⬝ᵥ u t) := rfl
/-- A state `x₀` is unreachable if `reachEnergyFunctional A B N x₀ = ⊤`. -/
def IsUnreachable (x₀ : n → ℝ) : Prop := reachEnergyFunctional A B N x₀ = ⊤
/-- Definitional expansion of `Papers.arxiv_2507_03684.IsUnreachable`. -/
theorem isUnreachable_def (x₀ : n → ℝ) :
    IsUnreachable A B N x₀ = (reachEnergyFunctional A B N x₀ = ⊤) := rfl
/-- Admissible Carathéodory trajectory on `[0, ∞)` of the homogeneous BQO system. -/
def IsBQOHomTrajectory (α : ℝ) (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (x₀ : n → ℝ) : Prop :=
  eLpNorm (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict (Set.Ici (0 : ℝ))) ≤
      ENNReal.ofReal α ∧ ContinuousOn x (Set.Ici (0 : ℝ)) ∧ (∀ a b : ℝ, 0 ≤ a → a ≤ b →
      x b = x a + ∫ s in a..b, bqoStateRHS A (0 : Matrix n m ℝ) N (u s) (x s)) ∧
    x 0 = x₀ ∧ Tendsto x atTop (𝓝 0)
/-- Admissible Carathéodory trajectory on `[0, ∞)` of the full BQO system. -/
def IsBQOObsTrajectory (α : ℝ) (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (x₀ : n → ℝ) : Prop :=
  eLpNorm (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict (Set.Ici (0 : ℝ))) ≤
      ENNReal.ofReal α ∧ ContinuousOn x (Set.Ici (0 : ℝ)) ∧ (∀ a b : ℝ, 0 ≤ a → a ≤ b →
      x b = x a + ∫ s in a..b, bqoStateRHS A B N (u s) (x s)) ∧ x 0 = x₀ ∧ Tendsto x atTop (𝓝 0)
variable [Fintype p]
/-- Observability energy functional `L_o(x₀)` in `ℝ≥0∞` for the homogeneous BQO system. -/
def homObsEnergyFunctional (α : ℝ) (x₀ : n → ℝ) : ℝ≥0∞ :=
  ⨆ (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (_ : IsBQOHomTrajectory A N α u x x₀), (2 : ℝ≥0∞)⁻¹ *
    ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t))
/-- Definitional expansion of `Papers.arxiv_2507_03684.homObsEnergyFunctional`. -/
theorem homObsEnergyFunctional_def (α : ℝ) (x₀ : n → ℝ) : homObsEnergyFunctional A C N M α x₀ =
    ⨆ (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (_ : IsBQOHomTrajectory A N α u x x₀), (2 : ℝ≥0∞)⁻¹ *
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t)) := rfl
/-- Unobservability for the homogeneous BQO system: `homObsEnergyFunctional A C N M α x₀ = 0`. -/
def IsUnobservableHom (α : ℝ) (x₀ : n → ℝ) : Prop := homObsEnergyFunctional A C N M α x₀ = 0
/-- Observability energy functional `L_o(x₀)` in `ℝ≥0∞` for the full BQO system. -/
def obsEnergyFunctional (α : ℝ) (x₀ : n → ℝ) : ℝ≥0∞ :=
  ⨆ (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (_ : IsBQOObsTrajectory A B N α u x x₀), (2 : ℝ≥0∞)⁻¹ *
    ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t))
/-- Definitional expansion of `Papers.arxiv_2507_03684.obsEnergyFunctional`. -/
theorem obsEnergyFunctional_def (α : ℝ) (x₀ : n → ℝ) : obsEnergyFunctional A B C N M α x₀ =
    ⨆ (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (_ : IsBQOObsTrajectory A B N α u x x₀), (2 : ℝ≥0∞)⁻¹ *
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t)) := rfl
/-- Zero-input (`u ≡ 0`) observability energy functional on the full BQO system. -/
def zeroInputObsEnergyFunctional (x₀ : n → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ → n → ℝ) (_ : IsBQOObsTrajectory A B N 0 0 x x₀), (2 : ℝ≥0∞)⁻¹ *
    ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t))
/-- Definitional expansion of `Papers.arxiv_2507_03684.zeroInputObsEnergyFunctional`. -/
theorem zeroInputObsEnergyFunctional_def (x₀ : n → ℝ) : zeroInputObsEnergyFunctional A B C N M x₀ =
    ⨆ (x : ℝ → n → ℝ) (_ : IsBQOObsTrajectory A B N 0 0 x x₀), (2 : ℝ≥0∞)⁻¹ *
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t)) := rfl
end EnergyFunctionals
/-! ### 2. Helper Lemmas -/
section TrajectoryHelpers
variable {ι n m p : Type*} [Fintype ι] [Fintype n] [Fintype m] [Fintype p]
private lemma dotProduct_self_nonneg' (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
private lemma dotProduct_self_eq_zero' {v : ι → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (v j)).mp h i (Finset.mem_univ i)), fun h ↦ by simp [h]⟩
private lemma dotProduct_mulVec_transpose' (u : m → ℝ) (M : Matrix m n ℝ) (v : n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
private lemma mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {P : Matrix n n ℝ}
    (hP : P.PosSemidef) {v : n → ℝ} (hv : v ⬝ᵥ (P *ᵥ v) = 0) : P *ᵥ v = 0 := by
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hP
  have hRT : P = Rᵀ * R := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR
  have hdot : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 0 := by
    rw [dotProduct_mulVec_transpose' (R *ᵥ v) R v, dotProduct_comm, Matrix.mulVec_mulVec, ← hRT]
    exact hv
  rw [hRT, ← Matrix.mulVec_mulVec, dotProduct_self_eq_zero'.mp hdot, Matrix.mulVec_zero]
private lemma reach_nullspace_invariance {A P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : m → Matrix n n ℝ} (hP : P.PosSemidef)
    (hLyap : A * P + P * Aᵀ + (∑ k : m, N k * P * (N k)ᵀ) + B * Bᵀ = 0)
    {v : n → ℝ} (hv : P *ᵥ v = 0) :
    Bᵀ *ᵥ v = 0 ∧ (∀ k : m, P *ᵥ ((N k)ᵀ *ᵥ v) = 0) ∧ P *ᵥ (Aᵀ *ᵥ v) = 0 := by
  have hPT : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hq := congrArg (fun M' : Matrix n n ℝ ↦ v ⬝ᵥ (M' *ᵥ v)) hLyap
  simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.add_mulVec, dotProduct_add] at hq
  rw [show v ⬝ᵥ ((A * P) *ᵥ v) = 0 by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, dotProduct_zero],
    show v ⬝ᵥ ((P * Aᵀ) *ᵥ v) = 0 by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose', hPT, hv, zero_dotProduct],
    show v ⬝ᵥ ((∑ k : m, N k * P * (N k)ᵀ) *ᵥ v) =
        ∑ k : m, ((N k)ᵀ *ᵥ v) ⬝ᵥ (P *ᵥ ((N k)ᵀ *ᵥ v)) by
      rw [Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_transpose'],
    show v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose'], zero_add, zero_add] at hq
  have hnn : ∀ k : m, 0 ≤ ((N k)ᵀ *ᵥ v) ⬝ᵥ (P *ᵥ ((N k)ᵀ *ᵥ v)) := fun k ↦ by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _
  have hsnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hnn k
  have hB0 : Bᵀ *ᵥ v = 0 :=
    dotProduct_self_eq_zero'.mp (by linarith [dotProduct_self_nonneg' (Bᵀ *ᵥ v)])
  have hNk0 : ∀ k : m, P *ᵥ ((N k)ᵀ *ᵥ v) = 0 := fun k ↦
    mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hP
      ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnn r).mp
        (by linarith [dotProduct_self_nonneg' (Bᵀ *ᵥ v)]) k (Finset.mem_univ k))
  have hcol := congrArg (· *ᵥ v) hLyap
  rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec,
    Matrix.sum_mulVec, Finset.sum_eq_zero (fun k _ ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hNk0 k,
        Matrix.mulVec_zero]), add_zero, ← Matrix.mulVec_mulVec, hB0, Matrix.mulVec_zero,
    add_zero] at hcol
  exact ⟨hB0, hNk0, hcol⟩
private lemma mulVec_exp_smul_eq_zero_of_invariant [DecidableEq n] {A P : Matrix n n ℝ}
    (hinv : ∀ v : n → ℝ, P *ᵥ v = 0 → P *ᵥ (A *ᵥ v) = 0) (s : ℝ) {v : n → ℝ} (hv : P *ᵥ v = 0) :
    P *ᵥ (NormedSpace.exp (s • A) *ᵥ v) = 0 := by
  have hpow : ∀ j : ℕ, P *ᵥ (((s • A) ^ j) *ᵥ v) = 0 := fun j ↦ by
    induction j with
    | zero => simpa [pow_zero, Matrix.one_mulVec] using hv
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      simpa only [Matrix.mulVec_smul, smul_zero] using congrArg (s • ·) (hinv _ ih)
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    { toFun := fun M ↦ P *ᵥ (M *ᵥ v)
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, RingHom.id_apply]
      cont := (LinearMap.toContinuousLinearMap P.mulVecLin).continuous.comp
        ((continuous_id : Continuous fun M : Matrix n n ℝ ↦ M).matrix_mulVec continuous_const) }
  open scoped Matrix.Norms.L2Operator in
  have hsumL := (show HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • A) ^ k))
      (NormedSpace.exp (s • A)) by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (s • A)).map L.toAddMonoidHom L.continuous
  rw [show (L.toAddMonoidHom ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • A) ^ k)) = 0 by
    funext k; change P *ᵥ (((k.factorial⁻¹ : ℚ) • ((s • A) ^ k)) *ᵥ v) = 0
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, hpow k, smul_zero]] at hsumL
  exact hsumL.unique hasSum_zero
private lemma norm_toLp_eq_sqrt_dotProduct (a : ι → ℝ) :
    ‖WithLp.toLp 2 a‖ = Real.sqrt (a ⬝ᵥ a) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
private lemma integrableOn_sq_of_memLp_two {u : ℝ → m → ℝ} {S : Set ℝ}
    (hu : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict S)) :
    IntegrableOn (fun t ↦ u t ⬝ᵥ u t) S := by
  have hint : IntegrableOn (fun t ↦ ‖WithLp.toLp 2 (u t)‖ ^ 2) S :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  exact hint.congr (Eventually.of_forall fun t ↦ by
    dsimp only; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq])
private lemma integrableOn_toLp_Icc_of_memLp_two {u : ℝ → m → ℝ} {S : Set ℝ}
    (hu : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict S)) {a b : ℝ}
    (hsub : Icc a b ⊆ S) : IntegrableOn (fun t ↦ WithLp.toLp 2 (u t)) (Icc a b) := by
  have hsqS : IntegrableOn (fun t ↦ ‖WithLp.toLp 2 (u t)‖ ^ 2) S :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b)).add (hsqS.mono_set hsub)).mono'
    (hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))
    (Eventually.of_forall fun t ↦ by
      change ‖WithLp.toLp 2 (u t)‖ ≤ 1 + ‖WithLp.toLp 2 (u t)‖ ^ 2
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (u t)‖ - 1)])
private lemma integrableOn_sqrt_dotProduct_Icc {u : ℝ → m → ℝ} {S : Set ℝ}
    (hu : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict S)) {a b : ℝ}
    (hsub : Icc a b ⊆ S) : IntegrableOn (fun s ↦ Real.sqrt (u s ⬝ᵥ u s)) (Icc a b) :=
  (integrableOn_toLp_Icc_of_memLp_two hu hsub).norm.congr
    (Eventually.of_forall fun s ↦ norm_toLp_eq_sqrt_dotProduct (u s))
private lemma intervalIntegrable_continuousOn_mul {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    IntervalIntegrable (fun s ↦ f s * g s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.norm.mul_const (max M 0)).mono'
    ((hf.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg (g s))
private lemma intervalIntegrable_exp_mul_sqrt_mul {u : ℝ → m → ℝ} {S : Set ℝ}
    (hu : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict S)) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (α₀ T C : ℝ) :
    IntervalIntegrable (fun s ↦ C * (Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * f s))
      volume a b := by
  have hc : ContinuousOn (fun s ↦ C * Real.exp (-α₀ * (T - s)) * f s) (Icc a b) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ C) (Icc a b)).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul hf
  rw [show (fun s ↦ C * (Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * f s)) =
      fun s ↦ (C * Real.exp (-α₀ * (T - s)) * f s) * Real.sqrt (u s ⬝ᵥ u s) from
    funext fun _ ↦ by ring]
  exact intervalIntegrable_continuousOn_mul hab hc (integrableOn_sqrt_dotProduct_Icc hu hsub)
private lemma integrableOn_bqoStateRHS_Icc (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : m → Matrix n n ℝ) {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {S : Set ℝ}
    (hu : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict S))
    (hx : ContinuousOn x S) {a b : ℝ} (hsub : Icc a b ⊆ S) :
    IntegrableOn (fun s ↦ bqoStateRHS A B N (u s) (x s)) (Icc a b) := by
  have hu_pi : IntegrableOn u (Icc a b) :=
    ((WithLp.linearEquiv 2 ℝ (m → ℝ)).toLinearMap.toContinuousLinearMap).integrable_comp
      (integrableOn_toLp_Icc_of_memLp_two hu hsub)
  have hAx : IntegrableOn (fun s ↦ A *ᵥ x s) (Icc a b) :=
    ((LinearMap.toContinuousLinearMap A.mulVecLin).continuous.comp_continuousOn
      (hx.mono hsub)).integrableOn_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.mono hsub)
  refine (hAx.add (integrable_finsetSum _ fun k _ ↦ ?_)).add
    ((LinearMap.toContinuousLinearMap B.mulVecLin).integrable_comp hu_pi)
  let clm := LinearMap.toContinuousLinearMap (N k).mulVecLin
  have huk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).integrable_comp hu_pi
  refine (huk.norm.mul_const (‖clm‖ * max M 0)).mono' (huk.aestronglyMeasurable.smul
    ((clm.continuous.comp_continuousOn (hx.mono hsub)).aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((clm.le_opNorm (x s)).trans
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))) (norm_nonneg _)
private lemma hasDerivAt_dotProduct {f g : ℝ → ι → ℝ} {f' g' : ι → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have hc : ∀ i : ι, HasDerivAt (fun s ↦ f s i * g s i) (f' i * g t i + f t i * g' i) t :=
    fun i ↦ ((hasDerivAt_pi.1 hf) i).mul ((hasDerivAt_pi.1 hg) i)
  simpa only [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i _ ↦ hc i
private lemma contDiff_dotProduct_prod :
    ContDiff ℝ 1 (fun q : (n → ℝ) × (n → ℝ) ↦ q.1 ⬝ᵥ q.2) :=
  ContDiff.sum fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (n → ℝ) (n → ℝ))).contDiff).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ))).contDiff)
private lemma dotProduct_vec_le_sqrt_mul (a b : ι → ℝ) :
    |a ⬝ᵥ b| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  rw [show ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm],
    norm_toLp_eq_sqrt_dotProduct a, norm_toLp_eq_sqrt_dotProduct b] at hcs
  exact hcs
private lemma toLp_norm_mulVec_le [DecidableEq n] (M : Matrix n n ℝ) (v : n → ℝ) :
    open scoped Matrix.Norms.L2Operator in
    Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ ‖M‖ * Real.sqrt (v ⬝ᵥ v) := by
  open scoped Matrix.Norms.L2Operator in
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  rw [show ‖(EuclideanSpace.equiv n ℝ).symm (M *ᵥ (WithLp.toLp 2 v).ofLp)‖ =
      Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) from norm_toLp_eq_sqrt_dotProduct (M *ᵥ v),
    norm_toLp_eq_sqrt_dotProduct v] at h
  exact h
private lemma tendsto_setIntegral_Iic_atBot_zero {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Iic 0)) :
    Tendsto (fun T : ℝ ↦ ∫ t in Set.Iic T, g t) atBot (𝓝 0) := by
  have h_eq : (fun T : ℝ ↦ ∫ t in Set.Iic (0 : ℝ), (Set.Iic T).indicator g t) =ᶠ[atBot]
      (fun T : ℝ ↦ ∫ t in Set.Iic T, g t) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with T hT
    rw [setIntegral_indicator measurableSet_Iic,
      Set.inter_eq_self_of_subset_right (Set.Iic_subset_Iic.mpr hT)]
  refine Tendsto.congr' h_eq ?_
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
    (Eventually.of_forall fun T ↦ hg.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun T ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self g t)
    hg.norm (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_lt_atBot t] with T hT
      rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr hT)]))
  rwa [integral_zero] at hlim
private lemma hasDerivAt_exp_sub_mulVec [DecidableEq n] (M : Matrix n n ℝ) (v : n → ℝ) (T s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((T - r) • M) *ᵥ v)
      (-(M *ᵥ (NormedSpace.exp ((T - s) • M) *ᵥ v))) s := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let ev : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    (LinearMap.mk₂ ℝ (fun (A : Matrix n n ℝ) (w : n → ℝ) ↦ A *ᵥ w)
      (fun _ _ _ ↦ Matrix.add_mulVec _ _ _) (fun _ _ _ ↦ Matrix.smul_mulVec _ _ _)
      (fun _ _ _ ↦ Matrix.mulVec_add _ _ _) (fun _ _ _ ↦ Matrix.mulVec_smul _ _ _)).flip
      v |>.toContinuousLinearMap
  have hcomp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((T - r) • M))
      (-(M * NormedSpace.exp ((T - s) • M))) s := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (hasDerivAt_exp_smul_const' M (T - s)).scomp s ((hasDerivAt_id s).const_sub T)
  refine (ev.hasFDerivAt.comp_hasDerivAt s hcomp).congr_deriv ?_
  change (-(M * NormedSpace.exp ((T - s) • M))) *ᵥ v = _
  rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
private lemma starProjection_dotProduct_eq {K : Submodule ℝ (EuclideanSpace ℝ n)}
    [K.HasOrthogonalProjection] {w : n → ℝ} (hw : WithLp.toLp 2 w ∈ K) (x : n → ℝ) :
    w ⬝ᵥ x = w ⬝ᵥ (K.starProjection (WithLp.toLp 2 x)).ofLp := by
  have hperp := K.starProjection_inner_eq_zero (WithLp.toLp 2 x) (WithLp.toLp 2 w) hw
  rw [real_inner_comm] at hperp
  have hsub : w ⬝ᵥ x - w ⬝ᵥ (K.starProjection (WithLp.toLp 2 x)).ofLp = 0 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub,
      Pi.sub_apply, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm] using hperp
  linarith
private lemma isHurwitzStable_neg_one_fin_two :
    (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  rw [show (-1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = -1 by
    ext a b; fin_cases a <;> fin_cases b <;> simp, Matrix.neg_mulVec, Matrix.one_mulVec] at hmv
  have hci : -v i = z * v i := congrFun hmv i
  simp [mul_right_cancel₀ hi (by linear_combination -hci : z * v i = -1 * v i)]
private lemma lintegral_bqoOutput_eq_zero {C : Matrix p n ℝ} {M : p → Matrix n n ℝ}
    {x : ℝ → n → ℝ} (hy : ∀ t ≥ 0, bqoOutput C M (x t) = 0) :
    (2 : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (0 : ℝ),
      ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t)) = 0 := by
  simp [setLIntegral_congr_fun (μ := volume) (s := Set.Ici (0 : ℝ)) measurableSet_Ici
    (f := fun t ↦ ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t)))
    (g := fun _ ↦ (0 : ℝ≥0∞)) (fun t ht ↦ by simp [hy t ht])]
end TrajectoryHelpers
/-! ### 3. Theorem 6.1: Nullspaces of the Gramians, Counterexamples, and Remark 1002–1007 -/
section Theorem61
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
private lemma reachable_proj_decay_ineq [DecidableEq n] {A P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : m → Matrix n n ℝ} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {x₀ : n → ℝ}
    (hA : A.IsHurwitzStable) (hP : P.PosSemidef)
    (hLyap : A * P + P * Aᵀ + (∑ k : m, N k * P * (N k)ᵀ) + B * Bᵀ = 0)
    (hx : IsBQOReachTrajectory A B N u x x₀) :
    ∃ K₀ α₀ C_N : ℝ, 0 < K₀ ∧ 0 < α₀ ∧ 0 ≤ C_N ∧
      let K : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker P.toEuclideanLin
      let z : ℝ → n → ℝ := fun t ↦ (K.starProjection (WithLp.toLp 2 (x t))).ofLp
      ContinuousOn z (Set.Iic 0) ∧ Tendsto z atBot (𝓝 0) ∧
        ∀ a T : ℝ, a ≤ T → T ≤ 0 →
          Real.sqrt (z T ⬝ᵥ z T) ≤ K₀ * Real.exp (-α₀ * (T - a)) * Real.sqrt (z a ⬝ᵥ z a) +
            K₀ * C_N * ∫ s in a..T,
              Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * Real.sqrt (z s ⬝ᵥ z s) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨K₀, α₀, hK₀, hα₀, hdecay⟩ := hA.transpose.exists_l2_opNorm_exp_smul_le
  let C_N : ℝ := Real.sqrt (∑ k : m, ‖N k‖ ^ 2)
  let K : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker P.toEuclideanLin
  let z : ℝ → n → ℝ := fun t ↦ (K.starProjection (WithLp.toLp 2 (x t))).ofLp
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (z t ⬝ᵥ z t)
  let nu : ℝ → ℝ := fun s ↦ Real.sqrt (u s ⬝ᵥ u s)
  have hK_mem : ∀ w : EuclideanSpace ℝ n, w ∈ K ↔ P *ᵥ w.ofLp = 0 := fun w ↦ by
    change P.toEuclideanLin w = 0 ↔ _
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ext_iff]
  have hproj_c : Continuous (fun v : n → ℝ ↦ (K.starProjection (WithLp.toLp 2 v)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp ((K.starProjection.continuous).comp (PiLp.continuous_toLp 2 _))
  refine ⟨K₀, α₀, C_N, hK₀, hα₀, Real.sqrt_nonneg _, hproj_c.comp_continuousOn hx.2.1, ?_,
    fun a T haT hT0 ↦ ?_⟩
  · have h0 : (K.starProjection (WithLp.toLp 2 (0 : n → ℝ))).ofLp = (0 : n → ℝ) := by simp
    rw [← h0]; exact hproj_c.continuousAt.tendsto.comp hx.2.2.2.1
  let e : ℝ → ℝ := fun s ↦ Real.exp (-α₀ * (T - s))
  change r T ≤ K₀ * e a * r a + K₀ * C_N * ∫ s in a..T, e s * nu s * r s
  by_cases hT0_eq : r T = 0
  · rw [hT0_eq]; have : 0 ≤ ∫ s in a..T, e s * nu s * r s :=
      intervalIntegral.integral_nonneg haT fun _ _ ↦ by positivity
    positivity
  have hrT_pos : 0 < r T := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hT0_eq)
  have hv_ker : P *ᵥ z T = 0 := (hK_mem _).mp (K.starProjection_apply_mem _)
  let w : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((T - s) • Aᵀ) *ᵥ z T
  have hw_ker : ∀ s, P *ᵥ w s = 0 := fun s ↦ mulVec_exp_smul_eq_zero_of_invariant
    (fun w hw ↦ (reach_nullspace_invariance hP hLyap hw).2.2) (T - s) hv_ker
  have hw_dot_x : ∀ s, w s ⬝ᵥ x s = w s ⬝ᵥ z s :=
    fun s ↦ starProjection_dotProduct_eq ((hK_mem _).mpr (hw_ker s)) (x s)
  have hw_d : ∀ s, HasDerivAt w (-(Aᵀ *ᵥ w s)) s := fun s ↦ hasDerivAt_exp_sub_mulVec Aᵀ (z T) T s
  have hsub : Icc a T ⊆ Set.Iic 0 := fun _ ht ↦ ht.2.trans hT0
  have hx_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    haT (integrableOn_bqoStateRHS_Icc A B N hx.1 hx.2.1 hsub)).mpr fun t ht ↦
      hx.2.2.1 a t ht.1 (ht.2.trans hT0)
  have hw_dint : IntegrableOn (fun s ↦ -(Aᵀ *ᵥ w s)) (Icc a T) := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact ((LinearMap.toContinuousLinearMap Aᵀ.mulVecLin).continuous.comp
      ((NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul
        continuous_const)).matrix_mulVec continuous_const)).neg.continuousOn.integrableOn_Icc
  have hw_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    haT hw_dint).mpr fun t ht ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_d s)
        (((intervalIntegrable_iff_integrableOn_Icc_of_le haT).mpr hw_dint).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le haT ▸ ht)))]; abel
  let φ : ℝ → ℝ := fun s ↦ w s ⬝ᵥ x s
  let g : ℝ → ℝ := fun s ↦ ∑ k : m, u s k * (w s ⬝ᵥ (N k *ᵥ z s))
  have hφ_ac : AbsolutelyContinuousOnInterval φ a T :=
    (hw_ac.1.prodMk hx_ac.1).comp_of_contDiffAt fun _ _ ↦ contDiff_dotProduct_prod.contDiffAt
  have hφ_deriv : ∀ᵐ s, s ∈ uIoc a T → HasDerivAt φ (g s) s := by
    rw [uIoc_of_le haT]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_ac.2] with s hxs hs
    refine (hasDerivAt_dotProduct (hw_d s) (hxs (Ioc_subset_Icc_self hs))).congr_deriv ?_
    have hinv_s := reach_nullspace_invariance hP hLyap (hw_ker s)
    have hA0 : -(Aᵀ *ᵥ w s) ⬝ᵥ x s + w s ⬝ᵥ (A *ᵥ x s) = 0 := by
      rw [dotProduct_mulVec_transpose' (w s) A (x s), neg_dotProduct, neg_add_cancel]
    have hB0 : w s ⬝ᵥ (B *ᵥ u s) = 0 := by
      rw [dotProduct_mulVec_transpose', hinv_s.1, zero_dotProduct]
    have hN_eq : w s ⬝ᵥ (∑ k : m, u s k • (N k *ᵥ x s)) = g s := by
      rw [dotProduct_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec_transpose']
      exact congrArg (u s k * ·) ((starProjection_dotProduct_eq ((hK_mem _).mpr (hinv_s.2.1 k))
        (x s)).trans (dotProduct_mulVec_transpose' (w s) (N k) (z s)).symm)
    simp only [bqoStateRHS_def, dotProduct_add, hB0, add_zero, hN_eq]; linarith
  have hw_b : ∀ s ≤ T, Real.sqrt (w s ⬝ᵥ w s) ≤ K₀ * e s * r T := fun s hsT ↦
    (toLp_norm_mulVec_le (NormedSpace.exp ((T - s) • Aᵀ)) (z T)).trans
      (mul_le_mul_of_nonneg_right (hdecay (T - s) (sub_nonneg.mpr hsT)) (Real.sqrt_nonneg _))
  let bound : ℝ → ℝ := fun s ↦ r T * (K₀ * C_N) * (e s * nu s * r s)
  have hg_b : ∀ s ∈ Icc a T, |g s| ≤ bound s := fun s hs ↦ by
    have hsum : |g s| ≤ Real.sqrt (w s ⬝ᵥ w s) * r s * ∑ k : m, |u s k| * ‖N k‖ := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      calc |u s k| * |w s ⬝ᵥ N k *ᵥ z s|
          ≤ |u s k| * (Real.sqrt (w s ⬝ᵥ w s) * (‖N k‖ * r s)) := mul_le_mul_of_nonneg_left
            ((dotProduct_vec_le_sqrt_mul _ _).trans
              (mul_le_mul_of_nonneg_left (toLp_norm_mulVec_le (N k) (z s)) (Real.sqrt_nonneg _)))
            (abs_nonneg _)
        _ = Real.sqrt (w s ⬝ᵥ w s) * r s * (|u s k| * ‖N k‖) := by ring
    have hcs : (∑ k : m, |u s k| * ‖N k‖) ≤ nu s * C_N := by
      have hsq := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : m ↦ |u s k|) (fun k : m ↦ ‖N k‖))
      rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at hsq
      have hu_eq : ∑ k : m, |u s k| ^ 2 = u s ⬝ᵥ u s := by simp [dotProduct, sq]
      simpa only [hu_eq, C_N, nu] using hsq
    calc |g s| ≤ Real.sqrt (w s ⬝ᵥ w s) * r s * ∑ k : m, |u s k| * ‖N k‖ := hsum
      _ ≤ (K₀ * e s * r T) * r s * (nu s * C_N) := mul_le_mul
          (mul_le_mul_of_nonneg_right (hw_b s hs.2) (Real.sqrt_nonneg _)) hcs
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
      _ = bound s := by dsimp [bound]; ring
  have hz_aT := hproj_c.comp_continuousOn (hx.2.1.mono hsub)
  have h_int : |∫ s in a..T, g s| ≤ ∫ s in a..T, bound s :=
    calc |∫ s in a..T, g s| = ‖∫ s in a..T, g s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in a..T, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm haT
      _ ≤ ∫ s in a..T, bound s := intervalIntegral.integral_mono_on haT
          (hφ_ac.intervalIntegrable_of_ae_hasDerivAt hφ_deriv).norm
          (intervalIntegrable_exp_mul_sqrt_mul hx.1 haT hsub
            (contDiff_dotProduct_prod.continuous.comp_continuousOn (hz_aT.prodMk hz_aT)).sqrt
            α₀ T (r T * (K₀ * C_N))) fun s hs ↦ by simpa only [Real.norm_eq_abs] using hg_b s hs
  have hφa : |φ a| ≤ K₀ * e a * r T * r a := by
    change |w a ⬝ᵥ x a| ≤ _; rw [hw_dot_x a]
    exact (dotProduct_vec_le_sqrt_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hw_b a haT) (Real.sqrt_nonneg _))
  have hφT : φ T = r T * r T := by
    change w T ⬝ᵥ x T = _; rw [hw_dot_x T]
    simp only [w, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    exact (Real.mul_self_sqrt (dotProduct_self_nonneg' _)).symm
  refine le_of_mul_le_mul_left ?_ hrT_pos
  have h1 : r T * r T = φ a + ∫ s in a..T, g s := by
    rw [← hφT, ← (hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_deriv).symm]; ring
  have h2 : ∫ s in a..T, bound s = r T * (K₀ * C_N * ∫ s in a..T, e s * nu s * r s) := by
    dsimp [bound]; rw [intervalIntegral.integral_const_mul, mul_assoc]
  rw [h1, mul_add, ← h2]
  calc φ a + ∫ s in a..T, g s ≤ |φ a| + |∫ s in a..T, g s| :=
        add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ K₀ * e a * r T * r a + ∫ s in a..T, bound s := add_le_add hφa h_int
    _ = _ := by ring

private lemma exists_tail_amgm_bound {u : ℝ → m → ℝ}
    (hu : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict (Set.Iic (0 : ℝ))))
    {K₀ α₀ C_N : ℝ} (hK₀ : 0 < K₀) (hα₀ : 0 < α₀) (hC_N : 0 ≤ C_N) :
    ∃ T₀ ≤ (0 : ℝ), ∀ a T : ℝ, a ≤ T → T ≤ T₀ →
      K₀ * C_N * ∫ s in a..T, Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) ≤ 1 / 2 := by
  by_cases hCN0 : C_N = 0
  · exact ⟨0, le_rfl, fun a T _ _ ↦ by simp [hCN0]⟩
  have hCN_pos : 0 < C_N := lt_of_le_of_ne hC_N (Ne.symm hCN0)
  let δ : ℝ := α₀ / (K₀ * C_N); have hδ : 0 < δ := by positivity
  have hu_sq := integrableOn_sq_of_memLp_two hu
  obtain ⟨T₀, hT₀_int, hT₀_le⟩ := (((tendsto_setIntegral_Iic_atBot_zero hu_sq).eventually
    (ge_mem_nhds (by positivity : 0 < δ / (2 * K₀ * C_N)))).and
      (eventually_le_atBot (0 : ℝ))).exists
  refine ⟨T₀, hT₀_le, fun a T haT hTT₀ ↦ ?_⟩
  let e : ℝ → ℝ := fun s ↦ Real.exp (-α₀ * (T - s))
  let e2 : ℝ → ℝ := fun s ↦ Real.exp (-2 * α₀ * (T - s))
  have hexp_int : ∫ s in a..T, e2 s ≤ 1 / (2 * α₀) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (2 * α₀)⁻¹ * e2 r) (e2 s) s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -2 * α₀ * (T - r)) (2 * α₀) s :=
        (((hasDerivAt_id s).const_sub T).const_mul (-2 * α₀)).congr_deriv (by ring)
      exact ((h1.exp).const_mul (2 * α₀)⁻¹).congr_deriv (by dsimp only [e2]; field_simp [hα₀.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable a T)]
    simp only [e2, sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith [one_div (2 * α₀), show 0 ≤ (2 * α₀)⁻¹ * Real.exp (-2 * α₀ * (T - a)) by positivity]
  have hsub : Icc a T ⊆ Set.Iic 0 := fun _ hs ↦ hs.2.trans (hTT₀.trans hT₀_le)
  have he2_i : IntervalIntegrable (fun s ↦ (δ / 2) * e2 s) volume a T :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).const_mul (δ / 2)).intervalIntegrable a T
  have hu_i : IntervalIntegrable (fun s ↦ (1 / (2 * δ)) * (u s ⬝ᵥ u s)) volume a T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le haT).mpr (hu_sq.mono_set hsub)).const_mul _
  have hpt : ∀ s, e s * Real.sqrt (u s ⬝ᵥ u s) ≤ (δ / 2) * e2 s + (1 / (2 * δ)) * (u s ⬝ᵥ u s) :=
    fun s ↦ by
      have hsq := sq_nonneg (δ * e s - Real.sqrt (u s ⬝ᵥ u s))
      have he2 : e s ^ 2 = e2 s := by dsimp [e, e2]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hrt : Real.sqrt (u s ⬝ᵥ u s) ^ 2 = u s ⬝ᵥ u s := Real.sq_sqrt (dotProduct_self_nonneg' _)
      have h1 : 2 * (e s * Real.sqrt (u s ⬝ᵥ u s)) ≤ δ * e2 s + δ⁻¹ * (u s ⬝ᵥ u s) :=
        calc 2 * (e s * Real.sqrt (u s ⬝ᵥ u s)) =
              δ⁻¹ * (2 * (δ * e s * Real.sqrt (u s ⬝ᵥ u s))) := by field_simp [hδ.ne']
          _ ≤ δ⁻¹ * (δ ^ 2 * e2 s + u s ⬝ᵥ u s) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = δ * e2 s + δ⁻¹ * (u s ⬝ᵥ u s) := by field_simp [hδ.ne']
      rw [show 1 / (2 * δ) = δ⁻¹ / 2 by ring]; linarith
  have hmono : ∫ s in a..T, e s * Real.sqrt (u s ⬝ᵥ u s) ≤
      ∫ s in a..T, ((δ / 2) * e2 s + (1 / (2 * δ)) * (u s ⬝ᵥ u s)) := by
    simpa only [Function.comp_def, Pi.mul_apply, Pi.sub_apply, id_eq] using
      intervalIntegral.integral_mono_on haT (intervalIntegrable_continuousOn_mul haT
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
        (integrableOn_sqrt_dotProduct_Icc hu hsub)) (he2_i.add hu_i) fun s _ ↦ hpt s
  have h_add := intervalIntegral.integral_add he2_i hu_i
  have hu_sub : ∫ s in a..T, u s ⬝ᵥ u s ≤ ∫ s in Set.Iic T₀, u s ⬝ᵥ u s := by
    rw [intervalIntegral.integral_of_le haT]
    exact setIntegral_mono_set (hu_sq.mono_set (Iic_subset_Iic.mpr hT₀_le))
      (ae_of_all _ fun _ ↦ dotProduct_self_nonneg' _)
      (Eventually.of_forall fun _ hs ↦ hs.2.trans hTT₀)
  have h_iu : (∫ s in a..T, (1 / (2 * δ)) * (u s ⬝ᵥ u s)) ≤
      (1 / (2 * δ)) * (δ / (2 * K₀ * C_N)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hu_sub.trans hT₀_int) (by positivity)
  have h_ie : (∫ s in a..T, (δ / 2) * e2 s) ≤ (δ / 2) * (1 / (2 * α₀)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hexp_int (by positivity)
  calc K₀ * C_N * ∫ s in a..T, e s * Real.sqrt (u s ⬝ᵥ u s)
      ≤ K₀ * C_N * ((δ / 2) * (1 / (2 * α₀)) + (1 / (2 * δ)) * (δ / (2 * K₀ * C_N))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / 2 := by dsimp [δ]; field_simp [hK₀.ne', hα₀.ne', hCN_pos.ne']; ring

/-- If `A` is Hurwitz stable, `P ≥ 0` solves `A P + P Aᵀ + ∑ k, N_k P N_kᵀ + B Bᵀ = 0`,
`x₀ ∈ ker(P)`, and `x₀ ≠ 0`, then `x₀` is unreachable (`L_c(x₀) = ∞`). -/
theorem isUnreachable_of_lyapunov [DecidableEq n] {A P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : m → Matrix n n ℝ} {x₀ : n → ℝ} (hA : A.IsHurwitzStable) (hP : P.PosSemidef)
    (hLyap : A * P + P * Aᵀ + (∑ k : m, N k * P * (N k)ᵀ) + B * Bᵀ = 0)
    (hx₀ : P *ᵥ x₀ = 0) (hne : x₀ ≠ 0) : IsUnreachable A B N x₀ := by
  classical
  by_contra hnot; rw [isUnreachable_def, reachEnergyFunctional_def] at hnot
  obtain ⟨u, x, hx⟩ : ∃ u x, IsBQOReachTrajectory A B N u x x₀ := by
    by_contra hno; push Not at hno; apply hnot
    exact iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun hx ↦ let ⟨x, hx'⟩ := hx; absurd hx' (hno u x)
  let K : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker P.toEuclideanLin
  let z : ℝ → n → ℝ := fun t ↦ (K.starProjection (WithLp.toLp 2 (x t))).ofLp
  obtain ⟨K₀, α₀, C_N, hK₀, hα₀, hC_N, hz_cont, hz_tend, hineq⟩ :=
    reachable_proj_decay_ineq hA hP hLyap hx
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (z t ⬝ᵥ z t)
  have hr_cont : ContinuousOn r (Set.Iic 0) :=
    (contDiff_dotProduct_prod.continuous.comp_continuousOn (hz_cont.prodMk hz_cont)).sqrt
  have hr_tend : Tendsto r atBot (𝓝 0) := by
    have h0 : Real.sqrt ((0 : n → ℝ) ⬝ᵥ 0) = 0 := by simp
    rw [← h0]; exact ((contDiff_dotProduct_prod.continuous.comp
      (continuous_id.prodMk continuous_id)).sqrt).continuousAt.tendsto.comp hz_tend
  obtain ⟨T₀, hT₀_le, hT₀_bound⟩ := exists_tail_amgm_bound hx.1 hK₀ hα₀ hC_N
  have hr_zero : ∀ t ≤ T₀, r t = 0 := fun t ht ↦ by
    by_contra hne_rt
    have hrt_pos : 0 < r t := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne_rt)
    obtain ⟨a₀, ha₀⟩ := Filter.eventually_atBot.mp
      ((hr_tend.eventually (gt_mem_nhds hrt_pos)).and (eventually_lt_atBot t))
    obtain ⟨T, hT_mem, hT_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t, (ha₀ a₀ le_rfl).2.le, ht⟩
      (hr_cont.mono fun _ hs ↦ hs.2.trans hT₀_le)
    have hr_le_M : ∀ s ≤ T₀, r s ≤ r T := fun s hs ↦ by
      by_cases hsa₀ : a₀ ≤ s
      · exact hT_max ⟨hsa₀, hs⟩
      · exact ((ha₀ s (not_le.mp hsa₀).le).1.le).trans (hT_max ⟨(ha₀ a₀ le_rfl).2.le, ht⟩)
    have hM_pos : 0 < r T := hrt_pos.trans_le (hT_max ⟨(ha₀ a₀ le_rfl).2.le, ht⟩)
    obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp
      ((hr_tend.eventually (gt_mem_nhds (by positivity : 0 < r T / (2 * K₀)))).and
        (eventually_le_atBot a₀))
    have haT : a ≤ T := (ha a le_rfl).2.trans hT_mem.1
    have hstep : r T ≤ K₀ * Real.exp (-α₀ * (T - a)) * r a +
        K₀ * C_N * ∫ s in a..T, Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * r s :=
      hineq a T haT (hT_mem.2.trans hT₀_le)
    have hterm1 : K₀ * Real.exp (-α₀ * (T - a)) * r a < r T / 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr haT])) hK₀.le)
        (Real.sqrt_nonneg _)).trans_lt (by
          calc K₀ * 1 * r a = K₀ * r a := by ring
            _ < K₀ * (r T / (2 * K₀)) := mul_lt_mul_of_pos_left (ha a le_rfl).1 hK₀
            _ = r T / 2 := by field_simp [hK₀.ne'])
    have hsub : Icc a T ⊆ Set.Iic 0 := fun _ hs ↦ hs.2.trans (hT_mem.2.trans hT₀_le)
    have h_int_M : ∫ s in a..T, Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * r s ≤
        r T * ∫ s in a..T, Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on haT (by
        simpa only [one_mul] using
          intervalIntegrable_exp_mul_sqrt_mul hx.1 haT hsub (hr_cont.mono hsub) α₀ T 1)
        ((intervalIntegrable_continuousOn_mul haT (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
          (integrableOn_sqrt_dotProduct_Icc hx.1 hsub)).const_mul (r T)) fun s hs ↦ ?_
      rw [mul_comm (r T)]
      exact mul_le_mul_of_nonneg_left (hr_le_M s (hs.2.trans hT_mem.2)) (by positivity)
    have hterm2 : K₀ * C_N * ∫ s in a..T,
        Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * r s ≤ r T / 2 :=
      calc K₀ * C_N * ∫ s in a..T, Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * r s
          ≤ r T * (K₀ * C_N * ∫ s in a..T, Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s)) := by
            linarith [mul_le_mul_of_nonneg_left h_int_M (by positivity : 0 ≤ K₀ * C_N)]
        _ ≤ r T * (1 / 2) := mul_le_mul_of_nonneg_left (hT₀_bound a T haT hT_mem.2) hM_pos.le
        _ = r T / 2 := by ring
    linarith
  have hr_gron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0)
    (hr_cont.mono fun _ hs ↦ hs.2)
    ((integrableOn_sqrt_dotProduct_Icc hx.1 fun _ hs ↦ hs.2).const_mul (K₀ * C_N))
    (Eventually.of_forall fun _ ↦ by positivity)
    (fun T hT ↦ by
      have hstep : r T ≤ K₀ * Real.exp (-α₀ * (T - T₀)) * r T₀ +
          K₀ * C_N * ∫ s in T₀..T, Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * r s :=
        hineq T₀ T hT.1 hT.2
      rw [hr_zero T₀ le_rfl, mul_zero, zero_add] at hstep
      have hsub : Icc T₀ T ⊆ Set.Iic 0 := fun _ hs ↦ hs.2.trans hT.2
      rw [zero_add]; rw [← intervalIntegral.integral_const_mul] at hstep
      refine hstep.trans (intervalIntegral.integral_mono_on hT.1
        (intervalIntegrable_exp_mul_sqrt_mul hx.1 hT.1 hsub (hr_cont.mono hsub) α₀ T (K₀ * C_N))
        (by
          rw [show (fun s ↦ K₀ * C_N * Real.sqrt (u s ⬝ᵥ u s) * r s) =
            fun s ↦ (K₀ * C_N * r s) * Real.sqrt (u s ⬝ᵥ u s) from funext fun _ ↦ by ring]
          exact intervalIntegrable_continuousOn_mul hT.1
            (continuousOn_const.mul (hr_cont.mono hsub))
            (integrableOn_sqrt_dotProduct_Icc hx.1 hsub)) fun s hs ↦ ?_)
      calc K₀ * C_N * (Real.exp (-α₀ * (T - s)) * Real.sqrt (u s ⬝ᵥ u s) * r s)
          = K₀ * C_N * Real.sqrt (u s ⬝ᵥ u s) * r s * Real.exp (-α₀ * (T - s)) := by ring
        _ ≤ K₀ * C_N * Real.sqrt (u s ⬝ᵥ u s) * r s * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hs.2])) (by positivity)
        _ = K₀ * C_N * Real.sqrt (u s ⬝ᵥ u s) * r s := mul_one _) 0 ⟨hT₀_le, le_rfl⟩
  rw [zero_mul] at hr_gron
  have hz0_dot : z 0 ⬝ᵥ z 0 = 0 := by
    by_contra hne_dot
    exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (dotProduct_self_nonneg' _) (Ne.symm hne_dot))).ne'
      (le_antisymm hr_gron (Real.sqrt_nonneg _))
  have hz0_eq : z 0 = x₀ := by
    dsimp [z]; rw [hx.2.2.2.2, Submodule.starProjection_eq_self_iff.mpr (by
      change P.toEuclideanLin (WithLp.toLp 2 x₀) = 0
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hx₀])]
  exact hne (hz0_eq.symm.trans (dotProduct_self_eq_zero'.mp hz0_dot))

/-- Sharpness witness for `isUnreachable_of_lyapunov` without `x₀ ≠ 0`: even with Hurwitz-stable
`A = -I₂` and nontrivial `B, N`, `x₀ = 0 ∈ ker(P)` is reachable via `x ≡ 0, u ≡ 0` (`L_c(0) = 0`).
-/
theorem not_isUnreachable_zero_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let N : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    A.IsHurwitzStable ∧ P.PosSemidef ∧
      A * P + P * Aᵀ + (∑ k : Fin 1, N k * P * (N k)ᵀ) + B * Bᵀ = 0 ∧
      B ≠ 0 ∧ N 0 ≠ 0 ∧ P *ᵥ (0 : Fin 2 → ℝ) = 0 ∧
      reachEnergyFunctional A B N 0 = 0 ∧ ¬ IsUnreachable A B N 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  let N : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hL0 : reachEnergyFunctional A B N 0 = 0 := le_antisymm (by
    rw [reachEnergyFunctional_def]
    exact (iInf_le _ 0).trans (iInf_le_of_le ⟨0, ⟨MemLp.zero, continuousOn_const,
      fun a b _ _ ↦ by simp, tendsto_const_nhds, rfl⟩⟩ (by simp))) bot_le
  exact ⟨isHurwitzStable_neg_one_fin_two,
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    fun h ↦ by simpa [B] using congrFun (congrFun h 1) 0,
    fun h ↦ by simpa [N] using congrFun (congrFun h 1) 1, Matrix.mulVec_zero P, hL0,
    by rw [isUnreachable_def, hL0]; exact ENNReal.zero_ne_top⟩
/-- Sharpness witness for `isUnreachable_of_lyapunov` without Hurwitz stability: for
`n = 1, A = 1, B = 0, N = 0`, `P = 0` solves the Lyapunov equation and `x₀ = 1 ∈ ker(P)` is
nonzero yet reachable via `x(t) = e^t, u ≡ 0` with `L_c(1) = 0`. -/
theorem not_isUnreachable_unstable_witness_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let N : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : Matrix (Fin 1) (Fin 1) ℝ := 0
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    ¬ A.IsHurwitzStable ∧ P.PosSemidef ∧
      A * P + P * Aᵀ + (∑ k : Fin 1, N k * P * (N k)ᵀ) + B * Bᵀ = 0 ∧
      P *ᵥ x₀ = 0 ∧ x₀ ≠ 0 ∧ reachEnergyFunctional A B N x₀ = 0 ∧ ¬ IsUnreachable A B N x₀ := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let N : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := 0; let P : Matrix (Fin 1) (Fin 1) ℝ := 0
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  have htraj : IsBQOReachTrajectory A B N 0 (fun t _ ↦ Real.exp t) x₀ := by
    refine ⟨MemLp.zero, (continuous_pi fun _ ↦ Real.continuous_exp).continuousOn,
      fun a b _ _ ↦ ?_, tendsto_pi_nhds.2 fun _ ↦ Real.tendsto_exp_atBot, by ext; simp [x₀]⟩
    have hd : ∀ s : ℝ, HasDerivAt (fun (r : ℝ) (_ : Fin 1) ↦ Real.exp r)
        (A *ᵥ fun _ ↦ Real.exp s) s :=
      fun s ↦ by rw [hasDerivAt_pi]; intro _; simpa [A] using Real.hasDerivAt_exp s
    simp only [Pi.zero_apply, bqoStateRHS_zero_input]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (((LinearMap.toContinuousLinearMap A.mulVecLin).continuous.comp
        (continuous_pi fun (_ : Fin 1) ↦ Real.continuous_exp)).intervalIntegrable a b)]; abel
  have hL0 : reachEnergyFunctional A B N x₀ = 0 := le_antisymm (by
    rw [reachEnergyFunctional_def]
    exact (iInf_le _ 0).trans (iInf_le_of_le ⟨fun t _ ↦ Real.exp t, htraj⟩ (by simp))) bot_le
  exact ⟨fun hA ↦ by
      rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hA
      have hre := hA 1 (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0)) (by ext i; simp)
      norm_num at hre,
    Matrix.PosSemidef.zero, by simp, Matrix.zero_mulVec _,
    fun h ↦ one_ne_zero (congrFun h 0), hL0,
    by rw [isUnreachable_def, hL0]; exact ENNReal.zero_ne_top⟩

private lemma lyapunov_dissipation_ineq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ} {P Q R : Matrix n n ℝ}
    (hP : P.PosDef) (hM : ∀ j, (M j).IsSymm) (hRT : Q = Rᵀ * R) (hQT : Qᵀ = Q)
    (hLyap : Aᵀ * Q + Q * A + (∑ k : m, (N k)ᵀ * Q * N k) + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (u : m → ℝ) (x : n → ℝ) (hBu : B *ᵥ u = 0) :
    2 * (x ⬝ᵥ (Q *ᵥ bqoStateRHS A B N u x)) ≤ (u ⬝ᵥ u) * (x ⬝ᵥ (Q *ᵥ x)) := by
  let rx := R *ᵥ x; let rNx : m → n → ℝ := fun k ↦ R *ᵥ (N k *ᵥ x)
  have hquad := congrArg (fun M' : Matrix n n ℝ ↦ x ⬝ᵥ (M' *ᵥ x)) hLyap
  simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.add_mulVec, dotProduct_add,
    Matrix.sum_mulVec, dotProduct_sum] at hquad
  have hAQ : 2 * (x ⬝ᵥ (Q *ᵥ (A *ᵥ x))) = x ⬝ᵥ ((Aᵀ * Q) *ᵥ x) + x ⬝ᵥ ((Q * A) *ᵥ x) := by
    rw [show x ⬝ᵥ ((Aᵀ * Q) *ᵥ x) = x ⬝ᵥ (Q *ᵥ (A *ᵥ x)) by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose', Matrix.transpose_transpose,
        dotProduct_mulVec_transpose', hQT, dotProduct_comm], ← Matrix.mulVec_mulVec]; ring
  have hV_eq : x ⬝ᵥ (Q *ᵥ x) = rx ⬝ᵥ rx := by
    rw [hRT, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose', Matrix.transpose_transpose]
  have hsum_N : 2 * (x ⬝ᵥ (Q *ᵥ ∑ k : m, u k • (N k *ᵥ x))) ≤
      (u ⬝ᵥ u) * (x ⬝ᵥ (Q *ᵥ x)) + ∑ k : m, x ⬝ᵥ (((N k)ᵀ * Q * N k) *ᵥ x) := by
    rw [Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum,
      show ∑ k : m, 2 * (x ⬝ᵥ (Q *ᵥ (u k • (N k *ᵥ x)))) =
        ∑ k : m, 2 * (u k * (x ⬝ᵥ (Q *ᵥ (N k *ᵥ x)))) from
      Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]]
    refine (Finset.sum_le_sum
      (g := fun k ↦ u k ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) + x ⬝ᵥ (((N k)ᵀ * Q * N k) *ᵥ x))
      fun k _ ↦ ?_).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp only [dotProduct, sq])
    rw [hV_eq, show x ⬝ᵥ (((N k)ᵀ * Q * N k) *ᵥ x) = rNx k ⬝ᵥ rNx k by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose',
          Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hRT, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_transpose', Matrix.transpose_transpose],
      show x ⬝ᵥ (Q *ᵥ (N k *ᵥ x)) = rx ⬝ᵥ rNx k by
        rw [hRT, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose',
          Matrix.transpose_transpose], sq]
    have hdiff : 0 ≤ (u k • rx - rNx k) ⬝ᵥ (u k • rx - rNx k) := dotProduct_self_nonneg' _
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      mul_sub] at hdiff
    rw [dotProduct_comm (rNx k) rx] at hdiff
    linarith [show u k * (u k * (rx ⬝ᵥ rx)) = u k * u k * (rx ⬝ᵥ rx) by ring]
  have hP_nn : 0 ≤ ∑ j : p, x ⬝ᵥ ((M j * P * M j) *ᵥ x) := Finset.sum_nonneg fun j _ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_transpose', (hM j).eq]
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (M j *ᵥ x)
  have hC_nn : 0 ≤ x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose', Matrix.transpose_transpose]
    exact dotProduct_self_nonneg' _
  have hRHS : 2 * (x ⬝ᵥ (Q *ᵥ bqoStateRHS A B N u x)) =
      2 * (x ⬝ᵥ (Q *ᵥ (A *ᵥ x))) + 2 * (x ⬝ᵥ (Q *ᵥ ∑ k : m, u k • (N k *ᵥ x))) := by
    simp only [bqoStateRHS_def, hBu, add_zero, Matrix.mulVec_add, dotProduct_add, mul_add]
  linarith
private lemma bqoOutput_eq_zero_of_ker {A Q : Matrix n n ℝ} {C : Matrix p n ℝ}
    {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ} {P : Matrix n n ℝ} (hP : P.PosDef)
    (hQ : Q.PosSemidef) (hM : ∀ j, (M j).IsSymm) (hQT : Qᵀ = Q)
    (hLyap : Aᵀ * Q + Q * A + (∑ k : m, (N k)ᵀ * Q * N k) + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    {x : n → ℝ} (hx : Q *ᵥ x = 0) : bqoOutput C M x = 0 := by
  have hq := congrArg (fun M' : Matrix n n ℝ ↦ x ⬝ᵥ (M' *ᵥ x)) hLyap
  simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.add_mulVec, dotProduct_add,
    Matrix.sum_mulVec, dotProduct_sum] at hq
  have hN_nn : 0 ≤ ∑ k : m, x ⬝ᵥ (((N k)ᵀ * Q * N k) *ᵥ x) := Finset.sum_nonneg fun k _ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_transpose', Matrix.transpose_transpose]
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (N k *ᵥ x)
  have hP_nn : ∀ j : p, 0 ≤ (M j *ᵥ x) ⬝ᵥ (P *ᵥ (M j *ᵥ x)) := fun j ↦ by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (M j *ᵥ x)
  have hP_eq : ∀ j : p, x ⬝ᵥ ((M j * P * M j) *ᵥ x) = (M j *ᵥ x) ⬝ᵥ (P *ᵥ (M j *ᵥ x)) :=
    fun j ↦ by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_transpose', (hM j).eq]
  rw [show x ⬝ᵥ ((Aᵀ * Q) *ᵥ x) = 0 by
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero],
    show x ⬝ᵥ ((Q * A) *ᵥ x) = 0 by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose', hQT, hx, zero_dotProduct],
    show x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose', Matrix.transpose_transpose],
    zero_add, zero_add] at hq
  simp only [hP_eq] at hq
  have hPs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hP_nn j
  have hCx : C *ᵥ x = 0 :=
    dotProduct_self_eq_zero'.mp (by linarith [dotProduct_self_nonneg' (C *ᵥ x)])
  have hMx : ∀ j : p, M j *ᵥ x = 0 := fun j ↦ by
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hP_nn r).mp
      (by linarith [dotProduct_self_nonneg' (C *ᵥ x)]) j (Finset.mem_univ j)
    by_contra hne_M; have hpos := hP.dotProduct_mulVec_pos hne_M
    simp only [star_trivial] at hpos; linarith
  ext j; simp [hCx, hMx j]
private lemma bqoOutput_eq_zero_of_lyapunov_traj {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ} {P Q : Matrix n n ℝ}
    {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {x₀ : n → ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef)
    (hM : ∀ j, (M j).IsSymm)
    (hLyap : Aᵀ * Q + Q * A + (∑ k : m, (N k)ᵀ * Q * N k) + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (hx₀ : Q *ᵥ x₀ = 0)
    (hu_mem : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 (volume.restrict (Set.Ici 0)))
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → x b = x a + ∫ s in a..b, bqoStateRHS A B N (u s) (x s))
    (hx0 : x 0 = x₀) (hBu : ∀ᵐ s ∂volume.restrict (Set.Ici 0), B *ᵥ u s = 0) :
    ∀ t ≥ 0, bqoOutput C M (x t) = 0 := by
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hQ
  have hRT : Q = Rᵀ * R := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR
  have hQT : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hw_int := integrableOn_sq_of_memLp_two hu_mem
  let qMap := LinearMap.toContinuousLinearMap Q.mulVecLin
  let rhs : ℝ → n → ℝ := fun s ↦ bqoStateRHS A B N (u s) (x s)
  intro T hT; have hsub : Icc 0 T ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hx_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (integrableOn_bqoStateRHS_Icc A B N hu_mem hx_cont hsub)).mpr
      fun t ht ↦ hx_int 0 t le_rfl ht.1
  let V : ℝ → ℝ := fun t ↦ x t ⬝ᵥ (Q *ᵥ x t)
  have hV_cont : ContinuousOn V (Icc 0 T) := contDiff_dotProduct_prod.continuous.comp_continuousOn
    ((hx_cont.mono hsub).prodMk (qMap.continuous.comp_continuousOn (hx_cont.mono hsub)))
  have hV_ac : AbsolutelyContinuousOnInterval V 0 T := hx_ac.1.comp_of_contDiffAt fun _ _ ↦
    (contDiff_dotProduct_prod.comp (contDiff_id.prodMk qMap.contDiff)).contDiffAt
  have hV_d : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt V (2 * (x t ⬝ᵥ (Q *ᵥ rhs t))) t := by
    filter_upwards [hx_ac.2] with t hxt
    refine (hasDerivAt_dotProduct hxt (qMap.hasFDerivAt.comp_hasDerivAt t hxt)).congr_deriv ?_
    change rhs t ⬝ᵥ (Q *ᵥ x t) + x t ⬝ᵥ (Q *ᵥ rhs t) = _
    rw [dotProduct_mulVec_transpose', hQT, dotProduct_comm]; ring
  have hV_gron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0) hV_cont
    (hw_int.mono_set hsub) (Eventually.of_forall fun _ ↦ dotProduct_self_nonneg' _)
    (fun r hr ↦ by
      have hVr := hV_ac.mono (by
        rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hr.2)
      have hVd_r : ∀ᵐ s, s ∈ uIoc 0 r → HasDerivAt V (2 * (x s ⬝ᵥ (Q *ᵥ rhs s))) s := by
        rw [uIoc_of_le hr.1]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hV_d] with s hs hmem
        exact hs ⟨hmem.1.le, hmem.2.trans hr.2⟩
      have hmono : ∫ s in (0 : ℝ)..r, 2 * (x s ⬝ᵥ (Q *ᵥ rhs s)) ≤
          ∫ s in (0 : ℝ)..r, (u s ⬝ᵥ u s) * V s := by
        refine intervalIntegral.integral_mono_ae_restrict hr.1
          (hVr.intervalIntegrable_of_ae_hasDerivAt hVd_r) (by
            rw [show (fun s ↦ (u s ⬝ᵥ u s) * V s) = fun s ↦ V s * (u s ⬝ᵥ u s) from
              funext fun _ ↦ mul_comm _ _]
            exact intervalIntegrable_continuousOn_mul hr.1
              (hV_cont.mono (Icc_subset_Icc_right hr.2)) (hw_int.mono_set Icc_subset_Ici_self)) ?_
        filter_upwards [ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hBu] with s hB0
        exact lyapunov_dissipation_ineq hP hM hRT hQT hLyap (u s) (x s) hB0
      rw [hVr.integral_eq_sub_of_ae_hasDerivAt hVd_r, show V 0 = 0 by simp [V, hx0, hx₀],
        sub_zero] at hmono
      simpa only [zero_add] using hmono)
    T ⟨hT, le_rfl⟩
  rw [zero_mul] at hV_gron
  exact bqoOutput_eq_zero_of_ker hP hQ hM hQT hLyap
    (mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hQ (le_antisymm hV_gron (by
      simpa only [V, star_trivial] using hQ.dotProduct_mulVec_nonneg (x T))))
/-- For the homogeneous BQO system, if `P > 0`, `Q ≥ 0`, all `Mⱼ` are symmetric, `Q` solves the
standard observability Lyapunov equation, `Q x₀ = 0`, and `0 ≤ α`, then
`homObsEnergyFunctional A C N M α x₀ = 0`. -/
theorem homObsEnergyFunctional_eq_zero_of_lyapunov {A P Q : Matrix n n ℝ} {C : Matrix p n ℝ}
    {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ} {α : ℝ} {x₀ : n → ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (hM : ∀ j, (M j).IsSymm)
    (hLyap : Aᵀ * Q + Q * A + (∑ k : m, (N k)ᵀ * Q * N k) + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (hx₀ : Q *ᵥ x₀ = 0) (_hα : 0 ≤ α) : homObsEnergyFunctional A C N M α x₀ = 0 := by
  refine le_antisymm ?_ bot_le; rw [homObsEnergyFunctional_def]
  exact iSup_le fun u ↦ iSup_le fun x ↦ iSup_le fun hx ↦ (lintegral_bqoOutput_eq_zero
    (bqoOutput_eq_zero_of_lyapunov_traj hP hQ hM hLyap hx₀
      (lt_of_le_of_lt hx.1 ENNReal.ofReal_lt_top) hx.2.1 hx.2.2.1 hx.2.2.2.1
      (ae_of_all _ fun s ↦ by simp))).le
/-- Zero-input (`u ≡ 0`) unobservability of `x₀ ∈ ker(Q)` under the standard observability
Lyapunov equation when `P > 0`, `Q ≥ 0`, and all `Mⱼ` are symmetric. -/
theorem zeroInputObsEnergyFunctional_eq_zero_of_lyapunov_standard {A P Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ}
    {x₀ : n → ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef) (hM : ∀ j, (M j).IsSymm)
    (hLyap : Aᵀ * Q + Q * A + (∑ k : m, (N k)ᵀ * Q * N k) + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (hx₀ : Q *ᵥ x₀ = 0) : zeroInputObsEnergyFunctional A B C N M x₀ = 0 := by
  refine le_antisymm ?_ bot_le; rw [zeroInputObsEnergyFunctional_def]
  exact iSup_le fun x ↦ iSup_le fun hx ↦ (lintegral_bqoOutput_eq_zero
    (bqoOutput_eq_zero_of_lyapunov_traj hP hQ hM hLyap hx₀
      (lt_of_le_of_lt hx.1 ENNReal.ofReal_lt_top) hx.2.1 hx.2.2.1 hx.2.2.2.1
      (ae_of_all _ fun s ↦ by simp))).le
private lemma obsEnergyFunctional_zero_eq_zeroInput (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : m → Matrix n n ℝ) (M : p → Matrix n n ℝ) (x₀ : n → ℝ) :
    obsEnergyFunctional A B C N M 0 x₀ = zeroInputObsEnergyFunctional A B C N M x₀ := by
  refine le_antisymm ?_ ?_
  · rw [obsEnergyFunctional_def, zeroInputObsEnergyFunctional_def]
    refine iSup_le fun u ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    have hu0 : (fun t ↦ WithLp.toLp 2 (u t)) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp
        (le_antisymm (by simpa only [ENNReal.ofReal_zero] using hx.1) bot_le)
    have hx' : IsBQOObsTrajectory A B N 0 0 x x₀ := by
      refine ⟨by simp, hx.2.1, fun a b ha hab ↦ ?_, hx.2.2.2.1, hx.2.2.2.2⟩
      rw [hx.2.2.1 a b ha hab]; congr 1; refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        (ae_mono (Measure.restrict_mono (fun _ (h : _ ∈ Ioc a b) ↦ ha.trans h.1.le) le_rfl) hu0)]
        with s hs hmem
      have hus : u s = 0 := funext fun k ↦ by
        simpa only [WithLp.ofLp_zero, Pi.zero_apply] using
          congrFun (congrArg WithLp.ofLp (hs hmem)) k
      simp [bqoStateRHS_def, hus]
    exact le_iSup_of_le x (le_iSup_of_le hx' le_rfl)
  · rw [obsEnergyFunctional_def, zeroInputObsEnergyFunctional_def]
    exact iSup_le fun x ↦ iSup_le fun hx ↦
      le_iSup_of_le 0 (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
/-- Unobservability at `α = 0` of `x₀ ∈ ker(Q)` under the standard observability Lyapunov equation
when `P > 0`, `Q ≥ 0`, and all `Mⱼ` are symmetric. -/
theorem obsEnergyFunctional_zero_eq_zero_of_lyapunov_standard {A P Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ}
    {x₀ : n → ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef) (hM : ∀ j, (M j).IsSymm)
    (hLyap : Aᵀ * Q + Q * A + (∑ k : m, (N k)ᵀ * Q * N k) + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (hx₀ : Q *ᵥ x₀ = 0) : obsEnergyFunctional A B C N M 0 x₀ = 0 := by
  rw [obsEnergyFunctional_zero_eq_zeroInput]
  exact zeroInputObsEnergyFunctional_eq_zero_of_lyapunov_standard hP hQ hM hLyap hx₀
/-- Zero-input (`u ≡ 0`) unobservability of `x₀ ∈ ker(Q)` under the alternative observability
Lyapunov equation when `P > 0`, `Q ≥ 0`, and all `Mⱼ` are symmetric. -/
theorem zeroInputObsEnergyFunctional_eq_zero_of_lyapunov_alt {A P Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ}
    {x₀ : n → ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef) (hM : ∀ j, (M j).IsSymm)
    (hLyap : Aᵀ * Q + Q * A + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (hx₀ : Q *ᵥ x₀ = 0) : zeroInputObsEnergyFunctional A B C N M x₀ = 0 := by
  have hcongr : ∀ x : ℝ → n → ℝ,
      IsBQOObsTrajectory A B N 0 0 x x₀ ↔ IsBQOObsTrajectory A B (fun _ ↦ 0) 0 0 x x₀ :=
    fun x ↦ by simp [IsBQOObsTrajectory, bqoStateRHS_zero_input]
  simpa only [zeroInputObsEnergyFunctional_def, hcongr] using
    zeroInputObsEnergyFunctional_eq_zero_of_lyapunov_standard (B := B) (N := fun _ : m ↦ 0)
      hP hQ hM (by simpa using hLyap) hx₀
/-- Unobservability at `α = 0` of `x₀ ∈ ker(Q)` under the alternative observability Lyapunov
equation when `P > 0`, `Q ≥ 0`, and all `Mⱼ` are symmetric. -/
theorem obsEnergyFunctional_zero_eq_zero_of_lyapunov_alt {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ} {x₀ : n → ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (hM : ∀ j, (M j).IsSymm)
    (hLyap : Aᵀ * Q + Q * A + (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (hx₀ : Q *ᵥ x₀ = 0) : obsEnergyFunctional A B C N M 0 x₀ = 0 := by
  rw [obsEnergyFunctional_zero_eq_zeroInput]
  exact zeroInputObsEnergyFunctional_eq_zero_of_lyapunov_alt hP hQ hM hLyap hx₀

/-- Concrete `Fin 2` witness showing that for the alternative observability Gramian `Q^A` with
`α > 0`, `N_k(ker Q^A) ⊄ ker Q^A` and there exists `x₀ ∈ ker(Q^A)` with strictly positive
homogeneous observability energy. -/
theorem altGramian_homObs_counterexample_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 2
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let N : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    A.IsHurwitzStable ∧ P.PosDef ∧ Q.PosSemidef ∧ (∀ j, (M j).IsSymm) ∧
      A * P + P * Aᵀ + (∑ k : Fin 1, N k * P * (N k)ᵀ) + B * Bᵀ = 0 ∧
      Aᵀ * Q + Q * A + (∑ j : Fin 1, M j * P * M j) + Cᵀ * C = 0 ∧
      Q *ᵥ x₀ = 0 ∧ Q *ᵥ (N 0 *ᵥ x₀) ≠ 0 ∧
      ∀ α : ℝ, 0 < α → 0 < homObsEnergyFunctional A C N M α x₀ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 2
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let N : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  refine ⟨isHurwitzStable_neg_one_fin_two,
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    fun j ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun h ↦ by have h0 := congrFun h 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0,
    fun α hα ↦ ?_⟩
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ α * Real.exp (-t)
  let x : ℝ → Fin 2 → ℝ :=
    fun t i ↦ if i = 0 then α * (Real.exp (-t) - Real.exp (-2 * t)) else Real.exp (-t)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have hu_c : Continuous u := continuous_pi fun _ ↦
    continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have hx_c : Continuous x := continuous_pi fun i ↦ by fin_cases i <;> dsimp [x] <;> fun_prop
  have hu_lp : eLpNorm (fun t ↦ WithLp.toLp 2 (u t)) 2 μ ≤ ENNReal.ofReal α := by
    have hsq : ∀ t, ‖WithLp.toLp 2 (u t)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (α ^ 2 * Real.exp (-2 * t)) :=
      fun t ↦ by
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, EuclideanSpace.real_norm_sq_eq]
        simp only [u, Fin.sum_univ_one]; congr 1; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hint_exp : ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (α ^ 2 * Real.exp (-2 * t)) ≤
        ENNReal.ofReal (α ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul (α ^ 2)))
          (ae_of_all _ fun _ ↦ by positivity),
        integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]
      exact ENNReal.ofReal_le_ofReal (by norm_num; nlinarith [sq_nonneg α])
    have hp2 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (by norm_num)
      (Continuous.aestronglyMeasurable ((PiLp.continuous_toLp 2 _).comp hu_c))
    refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp ?_
    change eLpNorm (WithLp.toLp 2 ∘ u) ((2 : NNReal) : ℝ≥0∞) μ ^ ((2 : NNReal) : ℝ) ≤ _
    rw [hp2, lintegral_congr fun t ↦ by
      simpa only [Function.comp_def, NNReal.coe_ofNat] using hsq t]
    exact hint_exp.trans_eq (by rw [ENNReal.ofReal_rpow_of_nonneg hα.le zero_le_two, Real.rpow_two])
  have hx_deriv : ∀ s, HasDerivAt x
      (bqoStateRHS A (0 : Matrix (Fin 2) (Fin 1) ℝ) N (u s) (x s)) s := fun s ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s :=
        (hasDerivAt_id s).neg.exp.congr_deriv (by simp)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * s)) s :=
        (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).congr_deriv (by simp [mul_comm])
      refine (((hd1.sub hd2).const_mul α).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [x])).congr_deriv ?_
      have h00 : (bqoStateRHS A (0 : Matrix (Fin 2) (Fin 1) ℝ) N (u s) (x s)) 0 =
          -(α * (Real.exp (-s) - Real.exp (-2 * s))) + α * Real.exp (-s) * Real.exp (-s) := by
        simp [bqoStateRHS_def, A, N, u, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change _ = bqoStateRHS A (0 : Matrix (Fin 2) (Fin 1) ℝ) N (u s) (x s) 0
      rw [h00, mul_assoc α (Real.exp (-s)), show Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s)
        by rw [← Real.exp_add]; congr 1; ring]; ring
    · refine ((hasDerivAt_id s).neg.exp.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [x])).congr_deriv ?_
      simp [bqoStateRHS_def, A, N, u, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      x b = x a + ∫ s in a..b, bqoStateRHS A (0 : Matrix (Fin 2) (Fin 1) ℝ) N (u s) (x s) := by
    intro a b _ _
    have hrhs_c : Continuous fun s ↦
        bqoStateRHS A (0 : Matrix (Fin 2) (Fin 1) ℝ) N (u s) (x s) := by
      change Continuous fun s ↦ A *ᵥ x s + (∑ k : Fin 1, u s k • (N k *ᵥ x s)) +
        (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ u s
      simp only [Fin.sum_univ_one]
      exact (((LinearMap.toContinuousLinearMap A.mulVecLin).continuous.comp hx_c).add
        (((continuous_apply 0).comp hu_c).smul
          ((LinearMap.toContinuousLinearMap (N 0).mulVecLin).continuous.comp hx_c))).add
        ((LinearMap.toContinuousLinearMap
          (0 : Matrix (Fin 2) (Fin 1) ℝ).mulVecLin).continuous.comp hu_c)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx_deriv s)
      (hrhs_c.intervalIntegrable a b)]; abel
  have htraj : IsBQOHomTrajectory A N α u x x₀ :=
    ⟨hu_lp, hx_c.continuousOn, hx_int, by ext i; fin_cases i <;> simp [x, x₀],
      tendsto_pi_nhds.2 fun i ↦ by
        have h1 := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have h2 := Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
        fin_cases i
        · simpa [x, Function.comp_def] using (h1.sub h2).const_mul α
        · simpa [x, Function.comp_def] using h1⟩
  let c : ℝ := α * (Real.exp (-2) * (1 - Real.exp (-1)))
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc_pos : 0 < c := mul_pos hα (mul_pos (Real.exp_pos _) (sub_pos.mpr hexp_lt))
  have hy_low : ∀ t ∈ Icc (1 : ℝ) 2, c ^ 2 ≤ bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t) := by
    intro t ht
    have ht1 : Real.exp (-2 : ℝ) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have ht2 : Real.exp (-t) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith [ht.1])
    have hdiff : Real.exp (-2) * (1 - Real.exp (-1)) ≤ Real.exp (-t) - Real.exp (-2 * t) := by
      rw [show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by
            rw [← Real.exp_add]; congr 1; ring,
          show Real.exp (-t) - Real.exp (-t) * Real.exp (-t) = Real.exp (-t) * (1 - Real.exp (-t))
            by ring]
      exact mul_le_mul ht1 (by linarith) (by linarith) (Real.exp_pos _).le
    have hx0_ge : c ≤ x t 0 := by
      rw [show x t 0 = α * (Real.exp (-t) - Real.exp (-2 * t)) by simp [x]]
      exact mul_le_mul_of_nonneg_left hdiff hα.le
    have hy0_eq : bqoOutput C M (x t) 0 = x t 0 + x t 0 ^ 2 := by
      simp [bqoOutput_apply, C, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]
    rw [show bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t) = (bqoOutput C M (x t) 0) ^ 2 by
      simp [dotProduct, sq]]
    exact pow_le_pow_left₀ hc_pos.le
      (hx0_ge.trans (le_add_of_nonneg_right (sq_nonneg _)) |>.trans_eq hy0_eq.symm) 2
  have h_mono : ∫⁻ t in Icc (1 : ℝ) 2, ENNReal.ofReal (c ^ 2) ≤
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (bqoOutput C M (x t) ⬝ᵥ bqoOutput C M (x t)) :=
    (setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal (hy_low t ht)).trans
      (lintegral_mono_set fun _ ht ↦ le_trans zero_le_one ht.1)
  rw [setLIntegral_const, Real.volume_Icc,
    show ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (2 - 1) =
      ENNReal.ofReal (c ^ 2) by norm_num] at h_mono
  rw [homObsEnergyFunctional_def]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num)
    ((ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_pos)).trans_le h_mono).ne')
    (le_iSup_of_le u (le_iSup_of_le x (le_iSup_of_le htraj le_rfl)))

end Theorem61

end Papers.arxiv_2507_03684
