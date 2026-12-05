module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import PaperLib.Optimization.Control.LoopTransferRecovery.TransferRecovery
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import Papers.arxiv_2502_10889.FeedbackLinearizationDynamics
public import Papers.arxiv_2502_10889.HighFidelityModel

import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import PaperLib.Optimization.FeedbackLinearization.NormalForm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Nonlinear Feedback Linearization Control (NFLC/INFLC), Stability, and Physical Field Voltage

Formalization of Steps 3–6 of the NFLC and integral NFLC (INFLC) controller designs for the
fifth-order SMIB Control-Design Model (CDM), Section VI benchmark stability and trajectory
convergence analysis, and physical field-voltage realization in Lean with standard Lean axioms.

## Main declarations

- **Integral-augmented subsystems & LQR CAREs**: `inflcGenA`, `inflcGenB`, `inflcTurbA`,
  `inflcTurbB`, reindexing links to `Matrix.integralAugmentA` / `Matrix.integralAugmentB`,
  `inflcGen_isControllable`, `inflcTurb_isControllable`, `nflc_existsUnique_lqrCARE`,
  `nflc_existsUnique_lqrCARE_of_posDef`, `inflc_existsUnique_lqrCARE`,
  `inflc_existsUnique_lqrCARE_of_posDef`, `inflc_integral_stageCost_eq`.
- **Closed-loop matrices & Routh–Hurwitz criteria**: `nflcGenClosedLoop`, `nflcTurbClosedLoop`,
  `inflcGenClosedLoop`, `inflcTurbClosedLoop`, `inflcGenClosedLoop_charpoly`,
  `inflcTurbClosedLoop_charpoly`, `isHurwitzStable_nflcGenClosedLoop_iff`,
  `isHurwitzStable_nflcTurbClosedLoop_iff`, `isHurwitzStable_inflcGenClosedLoop_iff`,
  `isHurwitzStable_inflcGenClosedLoop_of_routhHurwitz`, `isHurwitzStable_inflcTurbClosedLoop_iff`.
- **Closed-loop feedback laws & original-coordinate convergence**: `nflcClosedLoopVirtual`,
  `nflcClosedLoopInput`, `inflcGenAugState`, `inflcTurbAugState`, `inflcClosedLoopVirtual`,
  `inflcClosedLoopInput`, `nflc_tendsto_cdm_of_isHurwitzStable`,
  `hasDerivAt_inflcClosedLoop_error`, `inflc_tendsto_cdm_of_isHurwitzStable`.
- **Section VI benchmark NFLC/INFLC controllers & Operating Points I/II**: `benchmarkNFLC_KG`,
  `benchmarkNFLC_KT`, `benchmarkINFLC_KG`, `benchmarkINFLC_KT`, Hurwitz stability of all four
  closed-loop matrices, exact CDM equilibrium builders (`cdmExactEqState`, `opPointIExactState`,
  `opPointIIExactState`), and benchmark trajectory convergence at OP I and OP II.
- **Physical field-voltage realization**: `nflcFieldVoltageFromFieldAndAngle`,
  `nflcFieldVoltageSensorless`, exact equivalence theorems with `e15 * nflcInput`, and
  `benchmarkParams_fieldVoltage_nondegenerate`.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`:
  - Section IV, Steps 3–5: integral-augmented error dynamics, LQR CARE synthesis, Routh–Hurwitz
    closed-loop stability, and original-coordinate convergence $\lim_{t \to \infty} \|x(t) - x_d\|
    = 0$.
  - Section IV, Step 6: reconstruction of $E'_q$ from $(I_F, \delta)$ and $(I_F, I_d)$ in $V_F$.
  - Section VI: benchmark NFLC/INFLC gains and Operating Points I and II validation.

## Formalization Notes

- None. (Exact CDM equilibria `opPointIExactState` and `opPointIIExactState` share
  $(E'_{q0}, \omega_0 = 1, \delta_0)$ and `nflcNegBranchDomain` membership with the rounded
  Table 2 entries `benchmarkOpPointI` and `benchmarkOpPointII`.)
-/

public section

namespace Papers.arxiv_2502_10889

open Filter Matrix Polynomial
open scoped Topology

/-! ### 1. Integral-Augmented Subsystems, Controllability, and LQR CAREs -/

/-- Integral-augmented `4 × 4` generator subsystem state matrix `\tilde{A}_G`. -/
def inflcGenA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]]

/-- Definitional equation for `inflcGenA`. -/
theorem inflcGenA_def :
    inflcGenA = Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]] := by rfl

@[simp, grind =]
theorem inflcGenA_apply (i j : Fin 4) :
    inflcGenA i j = ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]] i j := by rfl

/-- Integral-augmented `4 × 1` generator subsystem input matrix `\tilde{B}_G`. -/
def inflcGenB : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![0], ![0], ![1], ![0]]

/-- Definitional equation for `inflcGenB`. -/
theorem inflcGenB_def : inflcGenB = Matrix.of ![![0], ![0], ![1], ![0]] := by rfl

@[simp, grind =]
theorem inflcGenB_apply (i : Fin 4) (j : Fin 1) :
    inflcGenB i j = ![![0], ![0], ![1], ![0]] i j := by rfl

/-- Integral-augmented `3 × 3` turbine-governor subsystem state matrix `\tilde{A}_T`. -/
def inflcTurbA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 0], ![1, 0, 0]]

/-- Definitional equation for `inflcTurbA`. -/
theorem inflcTurbA_def :
    inflcTurbA = Matrix.of ![![0, 1, 0], ![0, 0, 0], ![1, 0, 0]] := by rfl

@[simp, grind =]
theorem inflcTurbA_apply (i j : Fin 3) :
    inflcTurbA i j = ![![0, 1, 0], ![0, 0, 0], ![1, 0, 0]] i j := by rfl

/-- Integral-augmented `3 × 1` turbine-governor subsystem input matrix `\tilde{B}_T`. -/
def inflcTurbB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1], ![0]]

/-- Definitional equation for `inflcTurbB`. -/
theorem inflcTurbB_def : inflcTurbB = Matrix.of ![![0], ![1], ![0]] := by rfl

@[simp, grind =]
theorem inflcTurbB_apply (i : Fin 3) (j : Fin 1) :
    inflcTurbB i j = ![![0], ![1], ![0]] i j := by rfl

/-- Block-sum reindexing identifying `inflcGenA` with `Matrix.integralAugmentA` of `(3, 1)`. -/
theorem inflcGenA_eq_reindex :
    inflcGenA =
      Matrix.reindex (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4) finSumFinEquiv
        (Matrix.integralAugmentA (Matrix.brunovskyA 3) (Matrix.brunovskyCRow 3)) := by
  have h : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm inflcGenA =
      Matrix.integralAugmentA (Matrix.brunovskyA 3) (Matrix.brunovskyCRow 3) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.integralAugmentA_apply];
        norm_num [Fin.ext_iff])
  rw [← h]; ext i j; simp [Matrix.reindex_apply]

/-- Block-sum reindexing identifying `inflcGenB` with `Matrix.integralAugmentB` of `(3, 1)`. -/
theorem inflcGenB_eq_reindex :
    inflcGenB =
      Matrix.reindex (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4) (Equiv.refl (Fin 1))
        (Matrix.integralAugmentB (Matrix.brunovskyBCol 3) (Fin 1)) := by
  have h : Matrix.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) inflcGenB =
      Matrix.integralAugmentB (Matrix.brunovskyBCol 3) (Fin 1) := by
    ext i j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.integralAugmentB_apply];
        norm_num [Fin.ext_iff])
  rw [← h]; ext i j; simp [Matrix.reindex_apply]

/-- Block-sum reindexing identifying `inflcTurbA` with `Matrix.integralAugmentA` of `(2, 1)`. -/
theorem inflcTurbA_eq_reindex :
    inflcTurbA =
      Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) finSumFinEquiv
        (Matrix.integralAugmentA (Matrix.brunovskyA 2) (Matrix.brunovskyCRow 2)) := by
  have h : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm inflcTurbA =
      Matrix.integralAugmentA (Matrix.brunovskyA 2) (Matrix.brunovskyCRow 2) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.integralAugmentA_apply];
        norm_num [Fin.ext_iff])
  rw [← h]; ext i j; simp [Matrix.reindex_apply]

/-- Block-sum reindexing identifying `inflcTurbB` with `Matrix.integralAugmentB` of `(2, 1)`. -/
theorem inflcTurbB_eq_reindex :
    inflcTurbB =
      Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) (Equiv.refl (Fin 1))
        (Matrix.integralAugmentB (Matrix.brunovskyBCol 2) (Fin 1)) := by
  have h : Matrix.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) inflcTurbB =
      Matrix.integralAugmentB (Matrix.brunovskyBCol 2) (Fin 1) := by
    ext i j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.integralAugmentB_apply];
        norm_num [Fin.ext_iff])
  rw [← h]; ext i j; simp [Matrix.reindex_apply]

private lemma isControllable_reindex {ι κ α β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β]
    (e : ι ≃ κ) (f : α ≃ β) {A : Matrix ι ι ℝ} {B : Matrix ι α ℝ}
    (h : Matrix.IsControllable A B) :
    Matrix.IsControllable (Matrix.reindex e e A) (Matrix.reindex e f B) := by
  rw [Matrix.isControllable_real_iff_pbh] at h ⊢
  intro lam v hv hAv h0
  let u : ι → ℂ := v ∘ e
  have hu : u ≠ 0 := fun hu0 ↦ hv (funext fun k ↦ by simpa [u] using congrFun hu0 (e.symm k))
  have hAu : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ u = lam • u := by
    ext i
    have hi := congrFun hAv (e i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, u, Function.comp_apply, Equiv.symm_apply_apply] at hi ⊢
    rw [← e.sum_comp] at hi
    simpa [Equiv.symm_apply_apply] using hi
  refine h lam u hu hAu (funext fun j ↦ ?_)
  have hj := congrFun h0 (f j)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Complex.coe_algebraMap, Pi.zero_apply,
    u, Function.comp_apply, Equiv.symm_apply_apply] at hj ⊢
  rw [← e.sum_comp] at hj
  simpa [Equiv.symm_apply_apply] using hj

/-- Kalman controllability of the integral-augmented generator pair `(inflcGenA, inflcGenB)`. -/
theorem inflcGen_isControllable : Matrix.IsControllable inflcGenA inflcGenB := by
  rw [inflcGenA_eq_reindex, inflcGenB_eq_reindex]
  exact isControllable_reindex finSumFinEquiv (Equiv.refl (Fin 1))
    (Matrix.isControllable_integralAugment_brunovsky 3 (by norm_num))

/-- Kalman controllability of `(inflcTurbA, inflcTurbB)`. -/
theorem inflcTurb_isControllable : Matrix.IsControllable inflcTurbA inflcTurbB := by
  rw [inflcTurbA_eq_reindex, inflcTurbB_eq_reindex]
  exact isControllable_reindex finSumFinEquiv (Equiv.refl (Fin 1))
    (Matrix.isControllable_integralAugment_brunovsky 2 (by norm_num))

private lemma existsUnique_lqrCARE_of_isControllable {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hctrl : Matrix.IsControllable A B) (hQ : Q.PosSemidef)
    (hobsQ : Matrix.IsObservable A Q) (hR : R.PosDef) :
    (∃! P : Matrix n n ℝ, P.PosSemidef ∧ Matrix.IsContinuousARE A B R Q P) ∧
    ∀ P : Matrix n n ℝ, P.PosSemidef → Matrix.IsContinuousARE A B R Q P →
      P.PosDef ∧ Matrix.IsStabilizingCARE A B R Q P := by
  open scoped MatrixOrder in
  let S : Matrix n n ℝ := CFC.sqrt Q
  have hSS : S * Sᵀ = Q := hQ.sqrt_mul_transpose_sqrt
  have hCQ_mul : Sᵀᵀ * Sᵀ = Q := by simpa only [Matrix.transpose_transpose] using hSS
  have hCQ_obs : Matrix.IsObservable A Sᵀ := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    refine fun v hv ↦ (Matrix.isObservable_iff_forall_eq_zero.mp hobsQ) v fun k ↦ ?_
    calc (Q * A ^ k) *ᵥ v = ((S * Sᵀ) * A ^ k) *ᵥ v := by rw [hSS]
      _ = S *ᵥ ((Sᵀ * A ^ k) *ᵥ v) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv k, Matrix.mulVec_zero]
  obtain ⟨⟨Pstar, ⟨hPstar_pos, hPstar_care⟩, huniq⟩, hall_stab⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable hR
      hctrl.isContinuousStabilizable hCQ_obs
  rw [hCQ_mul] at hPstar_care
  have hall : ∀ P : Matrix n n ℝ, P.PosSemidef → Matrix.IsContinuousARE A B R Q P →
      P.PosDef ∧ Matrix.IsStabilizingCARE A B R Q P := by
    intro P hP_psd hP_care
    have hP_res : (-(Matrix.careResidual A B R⁻¹ (Sᵀᵀ * Sᵀ) P)).PosSemidef := by
      rw [hCQ_mul, hP_care.2, neg_zero]
      exact Matrix.PosSemidef.zero
    have hP_cl := Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos
      hR hP_psd hP_res hCQ_obs.isContinuousDetectable
    have hP_stab : Matrix.IsStabilizingCARE A B R Q P := ⟨hP_care, hP_cl⟩
    have hPstar_stab : Matrix.IsStabilizingCARE A B R Q Pstar := by
      simpa only [hCQ_mul] using hall_stab Pstar hPstar_pos (by rwa [hCQ_mul])
    exact ⟨(Matrix.eq_of_isStabilizingCARE hR.isHermitian.isSymm hP_stab hPstar_stab) ▸
      hPstar_pos, hP_stab⟩
  exact ⟨⟨Pstar, ⟨hPstar_pos.posSemidef, hPstar_care⟩, fun P ⟨h1, h2⟩ ↦
    huniq P ⟨(hall P h1 h2).1, by rwa [hCQ_mul]⟩⟩, hall⟩

private lemma isObservable_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} (hQ : Q.PosDef) : Matrix.IsObservable A Q := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  exact fun v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit).ne_zero (by simpa using hv 0)

/-- Existence, uniqueness, strict positive definiteness, and stabilization of the NFLC LQR CARE
solution on any order-`r` Brunovsky subsystem (`r = 3` generator or `r = 2` turbine-governor). -/
theorem nflc_existsUnique_lqrCARE (r : ℕ)
    {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    (hQ : Q.PosSemidef) (hobsQ : Matrix.IsObservable (Matrix.brunovskyA r) Q) (hR : R.PosDef) :
    (∃! P : Matrix (Fin r) (Fin r) ℝ, P.PosSemidef ∧
      Matrix.IsContinuousARE (Matrix.brunovskyA r) (Matrix.brunovskyBCol r) R Q P) ∧
    ∀ P : Matrix (Fin r) (Fin r) ℝ, P.PosSemidef →
      Matrix.IsContinuousARE (Matrix.brunovskyA r) (Matrix.brunovskyBCol r) R Q P →
      P.PosDef ∧
        Matrix.IsStabilizingCARE (Matrix.brunovskyA r) (Matrix.brunovskyBCol r) R Q P :=
  existsUnique_lqrCARE_of_isControllable (Matrix.isControllable_brunovsky r) hQ hobsQ hR

/-- Specialization of `nflc_existsUnique_lqrCARE` for strictly positive definite `Q.PosDef`. -/
theorem nflc_existsUnique_lqrCARE_of_posDef (r : ℕ)
    {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃! P : Matrix (Fin r) (Fin r) ℝ, P.PosSemidef ∧
      Matrix.IsContinuousARE (Matrix.brunovskyA r) (Matrix.brunovskyBCol r) R Q P) ∧
    ∀ P : Matrix (Fin r) (Fin r) ℝ, P.PosSemidef →
      Matrix.IsContinuousARE (Matrix.brunovskyA r) (Matrix.brunovskyBCol r) R Q P →
      P.PosDef ∧
        Matrix.IsStabilizingCARE (Matrix.brunovskyA r) (Matrix.brunovskyBCol r) R Q P :=
  nflc_existsUnique_lqrCARE r hQ.posSemidef (isObservable_of_posDef hQ) hR

/-- Existence, uniqueness, strict positive definiteness, and stabilization of the INFLC LQR CARE
solutions for both the integral-augmented generator and turbine-governor subsystems. -/
theorem inflc_existsUnique_lqrCARE
    {QG : Matrix (Fin 4) (Fin 4) ℝ} {RG : Matrix (Fin 1) (Fin 1) ℝ}
    {QT : Matrix (Fin 3) (Fin 3) ℝ} {RT : Matrix (Fin 1) (Fin 1) ℝ}
    (hQG : QG.PosSemidef) (hobsG : Matrix.IsObservable inflcGenA QG) (hRG : RG.PosDef)
    (hQT : QT.PosSemidef) (hobsT : Matrix.IsObservable inflcTurbA QT) (hRT : RT.PosDef) :
    ((∃! PG : Matrix (Fin 4) (Fin 4) ℝ, PG.PosSemidef ∧
        Matrix.IsContinuousARE inflcGenA inflcGenB RG QG PG) ∧
      ∀ PG : Matrix (Fin 4) (Fin 4) ℝ, PG.PosSemidef →
        Matrix.IsContinuousARE inflcGenA inflcGenB RG QG PG →
        PG.PosDef ∧ Matrix.IsStabilizingCARE inflcGenA inflcGenB RG QG PG) ∧
    ((∃! PT : Matrix (Fin 3) (Fin 3) ℝ, PT.PosSemidef ∧
        Matrix.IsContinuousARE inflcTurbA inflcTurbB RT QT PT) ∧
      ∀ PT : Matrix (Fin 3) (Fin 3) ℝ, PT.PosSemidef →
        Matrix.IsContinuousARE inflcTurbA inflcTurbB RT QT PT →
        PT.PosDef ∧ Matrix.IsStabilizingCARE inflcTurbA inflcTurbB RT QT PT) :=
  ⟨existsUnique_lqrCARE_of_isControllable inflcGen_isControllable hQG hobsG hRG,
   existsUnique_lqrCARE_of_isControllable inflcTurb_isControllable hQT hobsT hRT⟩

private lemma posDef_reindex_iff {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (Matrix.reindex e e M).PosDef ↔ M.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e.symm.injective⟩
  have h' := h.submatrix e.injective
  rwa [show (Matrix.reindex e e M).submatrix e e = M by
    ext i j; simp [Matrix.reindex_apply]] at h'

private lemma isContinuousARE_reindex_iff {ι κ m : Type*}
    [Fintype ι] [Fintype κ] [Fintype m] [DecidableEq m]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) (B : Matrix ι m ℝ) (R : Matrix m m ℝ) (Q P : Matrix ι ι ℝ) :
    Matrix.IsContinuousARE (Matrix.reindex e e A) (Matrix.reindex e (Equiv.refl m) B)
        R (Matrix.reindex e e Q) (Matrix.reindex e e P) ↔ Matrix.IsContinuousARE A B R Q P := by
  have hsymm : (Matrix.reindex e e P).IsSymm ↔ P.IsSymm := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i j
      simpa [Matrix.reindex_apply] using congrFun (congrFun h (e i)) (e j)
    · ext i j
      simpa [Matrix.reindex_apply] using congrFun (congrFun h (e.symm i)) (e.symm j)
  have hres :
      Matrix.careResidual (Matrix.reindex e e A) (Matrix.reindex e (Equiv.refl m) B) R⁻¹
          (Matrix.reindex e e Q) (Matrix.reindex e e P) =
        Matrix.reindex e e (Matrix.careResidual A B R⁻¹ Q P) := by
    rw [Matrix.careResidual_def, Matrix.careResidual_def]
    have hR : R⁻¹ = R⁻¹.submatrix (Equiv.refl m) (Equiv.refl m) := by ext i j; rfl
    simp only [Matrix.reindex_apply, Equiv.refl_symm]
    conv_lhs => rw [hR]
    simp only [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_add,
      Matrix.submatrix_sub, Pi.add_apply, Pi.sub_apply]
  have hinj : ∀ M : Matrix ι ι ℝ, Matrix.reindex e e M = 0 ↔ M = 0 := fun M ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    ext i j
    simpa [Matrix.reindex_apply] using congrFun (congrFun h (e i)) (e j)
  simp only [Matrix.isContinuousARE_iff, hsymm, hres, hinj]

private lemma isStabilizingCARE_reindex_iff {ι κ m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) (B : Matrix ι m ℝ) (R : Matrix m m ℝ) (Q P : Matrix ι ι ℝ) :
    Matrix.IsStabilizingCARE (Matrix.reindex e e A) (Matrix.reindex e (Equiv.refl m) B)
        R (Matrix.reindex e e Q) (Matrix.reindex e e P) ↔ Matrix.IsStabilizingCARE A B R Q P := by
  have hcl :
      Matrix.careClosedLoop (Matrix.reindex e e A) (Matrix.reindex e (Equiv.refl m) B) R
          (Matrix.reindex e e P) = Matrix.reindex e e (Matrix.careClosedLoop A B R P) := by
    rw [Matrix.careClosedLoop_def, Matrix.careClosedLoop_def, Matrix.careGain_def,
      Matrix.careGain_def]
    have hR : R⁻¹ = R⁻¹.submatrix (Equiv.refl m) (Equiv.refl m) := by ext i j; rfl
    simp only [Matrix.reindex_apply, Equiv.refl_symm]
    conv_lhs => rw [hR]
    simp only [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_sub,
      Pi.sub_apply]
  rw [Matrix.isStabilizingCARE_iff, Matrix.isStabilizingCARE_iff,
    isContinuousARE_reindex_iff, hcl, Matrix.isHurwitzStable_reindex_iff]

private lemma existsUnique_posDef_care_reindex {r : ℕ} (hr : 0 < r)
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} {B : Matrix (Fin (r + 1)) (Fin 1) ℝ}
    {Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A = Matrix.reindex (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)) finSumFinEquiv
      (Matrix.integralAugmentA (Matrix.brunovskyA r) (Matrix.brunovskyCRow r)))
    (hB : B = Matrix.reindex (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)) (Equiv.refl (Fin 1))
      (Matrix.integralAugmentB (Matrix.brunovskyBCol r) (Fin 1)))
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃! P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, P.PosDef ∧ Matrix.IsContinuousARE A B R Q P) ∧
      ∀ P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, P.PosDef →
        Matrix.IsContinuousARE A B R Q P → Matrix.IsStabilizingCARE A B R Q P := by
  let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  let Q₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ := Matrix.reindex e.symm e.symm Q
  have hQ_eq : Q = Matrix.reindex e e Q₀ := by
    ext i j; simp [Q₀, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hQ₀ : Q₀.PosDef := (posDef_reindex_iff e Q₀).mp (hQ_eq ▸ hQ)
  obtain ⟨⟨P₀, ⟨hP₀_pos, hP₀_care⟩, hP₀_uniq⟩, hP₀_stab⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_integralAugment_brunovsky r hr hQ₀ hR
  rw [hA, hB, hQ_eq]
  refine ⟨⟨Matrix.reindex e e P₀,
      ⟨(posDef_reindex_iff e P₀).mpr hP₀_pos,
        (isContinuousARE_reindex_iff e _ _ R Q₀ P₀).mpr hP₀_care⟩,
      fun P ⟨hP_pos, hP_care⟩ ↦ ?_⟩,
    fun P hP_pos hP_care ↦ ?_⟩
  · have hP_eq : P = Matrix.reindex e e (Matrix.reindex e.symm e.symm P) := by
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hP_eq] at hP_pos hP_care ⊢
    rw [hP₀_uniq _ ⟨(posDef_reindex_iff e _).mp hP_pos,
      (isContinuousARE_reindex_iff e _ _ R Q₀ _).mp hP_care⟩]
  · have hP_eq : P = Matrix.reindex e e (Matrix.reindex e.symm e.symm P) := by
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hP_eq] at hP_pos hP_care ⊢
    exact (isStabilizingCARE_reindex_iff e _ _ R Q₀ _).mpr
      (hP₀_stab _ ((posDef_reindex_iff e _).mp hP_pos)
        ((isContinuousARE_reindex_iff e _ _ R Q₀ _).mp hP_care))

/-- Existence, uniqueness, and stabilization of positive definite INFLC LQR CARE solutions for
positive definite weights `(QG, RG)` and `(QT, RT)` directly via
`Matrix.existsUnique_posDef_isContinuousARE_integralAugment_brunovsky`. -/
theorem inflc_existsUnique_lqrCARE_of_posDef
    {QG : Matrix (Fin 4) (Fin 4) ℝ} {RG : Matrix (Fin 1) (Fin 1) ℝ}
    {QT : Matrix (Fin 3) (Fin 3) ℝ} {RT : Matrix (Fin 1) (Fin 1) ℝ}
    (hQG : QG.PosDef) (hRG : RG.PosDef) (hQT : QT.PosDef) (hRT : RT.PosDef) :
    ((∃! PG : Matrix (Fin 4) (Fin 4) ℝ, PG.PosDef ∧
        Matrix.IsContinuousARE inflcGenA inflcGenB RG QG PG) ∧
      ∀ PG : Matrix (Fin 4) (Fin 4) ℝ, PG.PosDef →
        Matrix.IsContinuousARE inflcGenA inflcGenB RG QG PG →
        Matrix.IsStabilizingCARE inflcGenA inflcGenB RG QG PG) ∧
    ((∃! PT : Matrix (Fin 3) (Fin 3) ℝ, PT.PosDef ∧
        Matrix.IsContinuousARE inflcTurbA inflcTurbB RT QT PT) ∧
      ∀ PT : Matrix (Fin 3) (Fin 3) ℝ, PT.PosDef →
        Matrix.IsContinuousARE inflcTurbA inflcTurbB RT QT PT →
        Matrix.IsStabilizingCARE inflcTurbA inflcTurbB RT QT PT) :=
  ⟨existsUnique_posDef_care_reindex (r := 3) (by norm_num)
      inflcGenA_eq_reindex inflcGenB_eq_reindex hQG hRG,
   existsUnique_posDef_care_reindex (r := 2) (by norm_num)
      inflcTurbA_eq_reindex inflcTurbB_eq_reindex hQT hRT⟩

/-- Finite-horizon `[0, T]` integral completion-of-squares stage-cost identity for the INFLC
generator and turbine-governor LQR problems. -/
theorem inflc_integral_stageCost_eq
    {QG PG : Matrix (Fin 4) (Fin 4) ℝ} {RG : Matrix (Fin 1) (Fin 1) ℝ}
    {QT PT : Matrix (Fin 3) (Fin 3) ℝ} {RT : Matrix (Fin 1) (Fin 1) ℝ}
    (hcareG : Matrix.IsContinuousARE inflcGenA inflcGenB RG QG PG) (hRG : RG.PosDef)
    (hcareT : Matrix.IsContinuousARE inflcTurbA inflcTurbB RT QT PT) (hRT : RT.PosDef)
    {eG : ℝ → Fin 4 → ℝ} {w1 : ℝ → Fin 1 → ℝ} {eT : ℝ → Fin 3 → ℝ} {w2 : ℝ → Fin 1 → ℝ} {T : ℝ}
    (heG : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt eG (inflcGenA *ᵥ eG t + inflcGenB *ᵥ w1 t) t)
    (heT : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt eT (inflcTurbA *ᵥ eT t + inflcTurbB *ᵥ w2 t) t)
    (hintG_stage : IntervalIntegrable
      (fun t ↦ eG t ⬝ᵥ (QG *ᵥ eG t) + w1 t ⬝ᵥ (RG *ᵥ w1 t)) MeasureTheory.volume 0 T)
    (hintG_res : IntervalIntegrable
      (fun t ↦ (w1 t + Matrix.careGain inflcGenB RG PG *ᵥ eG t) ⬝ᵥ
        (RG *ᵥ (w1 t + Matrix.careGain inflcGenB RG PG *ᵥ eG t))) MeasureTheory.volume 0 T)
    (hintT_stage : IntervalIntegrable
      (fun t ↦ eT t ⬝ᵥ (QT *ᵥ eT t) + w2 t ⬝ᵥ (RT *ᵥ w2 t)) MeasureTheory.volume 0 T)
    (hintT_res : IntervalIntegrable
      (fun t ↦ (w2 t + Matrix.careGain inflcTurbB RT PT *ᵥ eT t) ⬝ᵥ
        (RT *ᵥ (w2 t + Matrix.careGain inflcTurbB RT PT *ᵥ eT t))) MeasureTheory.volume 0 T) :
    ((∫ t in (0 : ℝ)..T, (eG t ⬝ᵥ (QG *ᵥ eG t) + w1 t ⬝ᵥ (RG *ᵥ w1 t))) =
      eG 0 ⬝ᵥ (PG *ᵥ eG 0) - eG T ⬝ᵥ (PG *ᵥ eG T) +
        ∫ t in (0 : ℝ)..T, (w1 t + Matrix.careGain inflcGenB RG PG *ᵥ eG t) ⬝ᵥ
          (RG *ᵥ (w1 t + Matrix.careGain inflcGenB RG PG *ᵥ eG t))) ∧
    ((∫ t in (0 : ℝ)..T, (eT t ⬝ᵥ (QT *ᵥ eT t) + w2 t ⬝ᵥ (RT *ᵥ w2 t))) =
      eT 0 ⬝ᵥ (PT *ᵥ eT 0) - eT T ⬝ᵥ (PT *ᵥ eT T) +
        ∫ t in (0 : ℝ)..T, (w2 t + Matrix.careGain inflcTurbB RT PT *ᵥ eT t) ⬝ᵥ
          (RT *ᵥ (w2 t + Matrix.careGain inflcTurbB RT PT *ᵥ eT t))) :=
  ⟨Matrix.integral_stageCost_eq_of_isContinuousARE hcareG hRG heG hintG_stage hintG_res,
   Matrix.integral_stageCost_eq_of_isContinuousARE hcareT hRT heT hintT_stage hintT_res⟩

/-! ### 2. Closed-Loop Matrices and Routh–Hurwitz Stability Criteria -/

/-- Closed-loop `3 × 3` NFLC generator state matrix `brunovskyStateFeedbackMatrix 3 KG`. -/
def nflcGenClosedLoop (KG : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.brunovskyStateFeedbackMatrix 3 KG

/-- Definitional equation for `nflcGenClosedLoop`. -/
theorem nflcGenClosedLoop_def (KG : Fin 3 → ℝ) :
    nflcGenClosedLoop KG = Matrix.brunovskyStateFeedbackMatrix 3 KG := by rfl

@[simp, grind =]
theorem nflcGenClosedLoop_apply (KG : Fin 3 → ℝ) (i j : Fin 3) :
    nflcGenClosedLoop KG i j = Matrix.brunovskyStateFeedbackMatrix 3 KG i j := by rfl

/-- Matrix-product form `brunovskyA 3 - brunovskyBCol 3 * replicateRow (Fin 1) KG`. -/
theorem nflcGenClosedLoop_eq_sub (KG : Fin 3 → ℝ) :
    nflcGenClosedLoop KG =
      Matrix.brunovskyA 3 - Matrix.brunovskyBCol 3 * Matrix.replicateRow (Fin 1) KG := by
  ext i j
  simp [nflcGenClosedLoop_apply, Matrix.brunovskyStateFeedbackMatrix_apply,
    Matrix.mul_apply, Matrix.brunovskyBCol_apply, Matrix.replicateRow_apply]

/-- Closed-loop `2 × 2` NFLC turbine-governor state matrix `brunovskyStateFeedbackMatrix 2 KT`. -/
def nflcTurbClosedLoop (KT : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.brunovskyStateFeedbackMatrix 2 KT

/-- Definitional equation for `nflcTurbClosedLoop`. -/
theorem nflcTurbClosedLoop_def (KT : Fin 2 → ℝ) :
    nflcTurbClosedLoop KT = Matrix.brunovskyStateFeedbackMatrix 2 KT := by rfl

@[simp, grind =]
theorem nflcTurbClosedLoop_apply (KT : Fin 2 → ℝ) (i j : Fin 2) :
    nflcTurbClosedLoop KT i j = Matrix.brunovskyStateFeedbackMatrix 2 KT i j := by rfl

/-- Matrix-product form `brunovskyA 2 - brunovskyBCol 2 * replicateRow (Fin 1) KT`. -/
theorem nflcTurbClosedLoop_eq_sub (KT : Fin 2 → ℝ) :
    nflcTurbClosedLoop KT =
      Matrix.brunovskyA 2 - Matrix.brunovskyBCol 2 * Matrix.replicateRow (Fin 1) KT := by
  ext i j
  simp [nflcTurbClosedLoop_apply, Matrix.brunovskyStateFeedbackMatrix_apply,
    Matrix.mul_apply, Matrix.brunovskyBCol_apply, Matrix.replicateRow_apply]

/-- Closed-loop `4 × 4` INFLC generator state matrix `\tilde{A}_G - \tilde{B}_G \tilde{K}_G`. -/
def inflcGenClosedLoop (KG : Matrix (Fin 1) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  inflcGenA - inflcGenB * KG

/-- Definitional equation for `inflcGenClosedLoop`. -/
theorem inflcGenClosedLoop_def (KG : Matrix (Fin 1) (Fin 4) ℝ) :
    inflcGenClosedLoop KG = inflcGenA - inflcGenB * KG := by rfl

@[simp, grind =]
theorem inflcGenClosedLoop_apply (KG : Matrix (Fin 1) (Fin 4) ℝ) (i j : Fin 4) :
    inflcGenClosedLoop KG i j = (inflcGenA - inflcGenB * KG) i j := by rfl

/-- Closed-loop `3 × 3` INFLC turbine-governor matrix `\tilde{A}_T - \tilde{B}_T \tilde{K}_T`. -/
def inflcTurbClosedLoop (KT : Matrix (Fin 1) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  inflcTurbA - inflcTurbB * KT

/-- Definitional equation for `inflcTurbClosedLoop`. -/
theorem inflcTurbClosedLoop_def (KT : Matrix (Fin 1) (Fin 3) ℝ) :
    inflcTurbClosedLoop KT = inflcTurbA - inflcTurbB * KT := by rfl

@[simp, grind =]
theorem inflcTurbClosedLoop_apply (KT : Matrix (Fin 1) (Fin 3) ℝ) (i j : Fin 3) :
    inflcTurbClosedLoop KT i j = (inflcTurbA - inflcTurbB * KT) i j := by rfl

/-- Cyclic permutation `[e_{iG}, e_1, e_2, e_3]` on `Fin 4`. -/
def inflcGenReindexEquiv : Fin 4 ≃ Fin 4 where
  toFun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  invFun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional equation for `inflcGenReindexEquiv`. -/
theorem inflcGenReindexEquiv_def :
    inflcGenReindexEquiv =
      ⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0,
       fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2,
       fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ := by rfl

/-- Cyclic permutation `[e_{iT}, e_4, e_5]` on `Fin 3`. -/
def inflcTurbReindexEquiv : Fin 3 ≃ Fin 3 where
  toFun | 0 => 1 | 1 => 2 | 2 => 0
  invFun | 0 => 2 | 1 => 0 | 2 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional equation for `inflcTurbReindexEquiv`. -/
theorem inflcTurbReindexEquiv_def :
    inflcTurbReindexEquiv =
      ⟨fun | 0 => 1 | 1 => 2 | 2 => 0,
       fun | 0 => 2 | 1 => 0 | 2 => 1,
       fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ := by rfl

/-- Cyclic basis permutation `[e_{iG}, e_1, e_2, e_3]` sends `inflcGenClosedLoop KG` to the
order-4 Brunovsky companion matrix. -/
theorem reindex_inflcGenClosedLoop_eq (KG : Matrix (Fin 1) (Fin 4) ℝ) :
    Matrix.reindex inflcGenReindexEquiv inflcGenReindexEquiv (inflcGenClosedLoop KG) =
      Matrix.brunovskyStateFeedbackMatrix 4 ![KG 0 3, KG 0 0, KG 0 1, KG 0 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp [Equiv.symm, inflcGenReindexEquiv]
     simp [inflcGenClosedLoop_apply, inflcGenA_apply, inflcGenB_apply, Matrix.mul_apply])

/-- Cyclic basis permutation `[e_{iT}, e_4, e_5]` sends `inflcTurbClosedLoop KT` to the
order-3 Brunovsky companion matrix. -/
theorem reindex_inflcTurbClosedLoop_eq (KT : Matrix (Fin 1) (Fin 3) ℝ) :
    Matrix.reindex inflcTurbReindexEquiv inflcTurbReindexEquiv (inflcTurbClosedLoop KT) =
      Matrix.brunovskyStateFeedbackMatrix 3 ![KT 0 2, KT 0 0, KT 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp [Equiv.symm, inflcTurbReindexEquiv]
     simp [inflcTurbClosedLoop_apply, inflcTurbA_apply, inflcTurbB_apply, Matrix.mul_apply])

/-- Exact quartic characteristic polynomial of `inflcGenClosedLoop KG`. -/
theorem inflcGenClosedLoop_charpoly (KG : Matrix (Fin 1) (Fin 4) ℝ) :
    (inflcGenClosedLoop KG).charpoly =
      X ^ 4 + C (KG 0 2) * X ^ 3 + C (KG 0 1) * X ^ 2 + C (KG 0 0) * X + C (KG 0 3) := by
  rw [← Matrix.charpoly_reindex inflcGenReindexEquiv, reindex_inflcGenClosedLoop_eq,
    Matrix.charpoly_brunovskyStateFeedbackMatrix, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change X ^ 4 + (C (KG 0 3) + C (KG 0 0) * X + C (KG 0 1) * X ^ 2 + C (KG 0 2) * X ^ 3) = _
  ring

/-- Exact cubic characteristic polynomial of `inflcTurbClosedLoop KT`. -/
theorem inflcTurbClosedLoop_charpoly (KT : Matrix (Fin 1) (Fin 3) ℝ) :
    (inflcTurbClosedLoop KT).charpoly =
      X ^ 3 + C (KT 0 1) * X ^ 2 + C (KT 0 0) * X + C (KT 0 2) := by
  rw [← Matrix.charpoly_reindex inflcTurbReindexEquiv, reindex_inflcTurbClosedLoop_eq,
    Matrix.charpoly_brunovskyStateFeedbackMatrix, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Exact cubic Routh–Hurwitz criterion for the `3 × 3` NFLC generator closed-loop matrix. -/
theorem isHurwitzStable_nflcGenClosedLoop_iff (KG : Fin 3 → ℝ) :
    (nflcGenClosedLoop KG).IsHurwitzStable ↔
      0 < KG 2 ∧ 0 < KG 1 ∧ 0 < KG 0 ∧ KG 0 < KG 2 * KG 1 :=
  Matrix.isHurwitzStable_brunovskyStateFeedback_fin_three_iff KG

/-- Exact `2 × 2` Routh–Hurwitz criterion for the NFLC turbine-governor closed-loop matrix. -/
theorem isHurwitzStable_nflcTurbClosedLoop_iff (KT : Fin 2 → ℝ) :
    (nflcTurbClosedLoop KT).IsHurwitzStable ↔ 0 < KT 1 ∧ 0 < KT 0 := by
  rw [nflcTurbClosedLoop_def, Matrix.isHurwitzStable_fin_two_iff]
  have htr : (Matrix.brunovskyStateFeedbackMatrix 2 KT).trace = -KT 1 := by
    simp [Matrix.trace_fin_two, Matrix.brunovskyStateFeedbackMatrix_apply]
  have hdet : (Matrix.brunovskyStateFeedbackMatrix 2 KT).det = KT 0 := by
    simp [Matrix.det_fin_two, Matrix.brunovskyStateFeedbackMatrix_apply]
  rw [htr, hdet]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Exact quartic Routh–Hurwitz criterion for the `4 × 4` INFLC generator closed-loop matrix. -/
theorem isHurwitzStable_inflcGenClosedLoop_iff (KG : Matrix (Fin 1) (Fin 4) ℝ) :
    (inflcGenClosedLoop KG).IsHurwitzStable ↔
      0 < KG 0 2 ∧ 0 < KG 0 1 ∧ 0 < KG 0 0 ∧ 0 < KG 0 3 ∧
        KG 0 0 < KG 0 2 * KG 0 1 ∧
        KG 0 0 ^ 2 + KG 0 2 ^ 2 * KG 0 3 < KG 0 2 * KG 0 1 * KG 0 0 :=
  Matrix.isHurwitzStable_fin_four_iff_of_charpoly (inflcGenClosedLoop_charpoly KG)

/-- Minimal four-inequality quartic Routh–Hurwitz sufficiency criterion for
`inflcGenClosedLoop`. -/
theorem isHurwitzStable_inflcGenClosedLoop_of_routhHurwitz {KG : Matrix (Fin 1) (Fin 4) ℝ}
    (hk2 : 0 < KG 0 2) (hk0 : 0 < KG 0 0) (hki : 0 < KG 0 3)
    (hH3 : KG 0 0 ^ 2 + KG 0 2 ^ 2 * KG 0 3 < KG 0 2 * KG 0 1 * KG 0 0) :
    (inflcGenClosedLoop KG).IsHurwitzStable :=
  Matrix.isHurwitzStable_fin_four_of_routhHurwitz (inflcGenClosedLoop_charpoly KG) hk2 hk0 hki hH3

/-- Exact cubic Routh–Hurwitz criterion for the `3 × 3` INFLC turbine-governor matrix. -/
theorem isHurwitzStable_inflcTurbClosedLoop_iff (KT : Matrix (Fin 1) (Fin 3) ℝ) :
    (inflcTurbClosedLoop KT).IsHurwitzStable ↔
      0 < KT 0 1 ∧ 0 < KT 0 0 ∧ 0 < KT 0 2 ∧ KT 0 2 < KT 0 1 * KT 0 0 := by
  rw [← Matrix.isHurwitzStable_reindex_iff inflcTurbReindexEquiv, reindex_inflcTurbClosedLoop_eq,
    Matrix.isHurwitzStable_brunovskyStateFeedback_fin_three_iff]
  rfl

/-! ### 3. Closed-Loop Feedback Laws and Original-Coordinate Convergence -/

/-- NFLC virtual control law `w = [-K_G e_G, -K_T e_T]ᵀ` in `Fin 2 → ℝ`. -/
noncomputable def nflcClosedLoopVirtual
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Fin 3 → ℝ) (KT : Fin 2 → ℝ)
    (x : Fin 5 → ℝ) : Fin 2 → ℝ :=
  let e := nflcTransform c x - nflcTransform c xd
  ![-(KG ⬝ᵥ nflcGenSub e), -(KT ⬝ᵥ nflcTurbSub e)]

/-- Definitional equation for `nflcClosedLoopVirtual`. -/
theorem nflcClosedLoopVirtual_def
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Fin 3 → ℝ) (KT : Fin 2 → ℝ) (x : Fin 5 → ℝ) :
    nflcClosedLoopVirtual c xd KG KT x =
      ![-(KG ⬝ᵥ nflcGenSub (nflcTransform c x - nflcTransform c xd)),
        -(KT ⬝ᵥ nflcTurbSub (nflcTransform c x - nflcTransform c xd))] := by rfl

/-- Physical NFLC feedback-linearizing CDM control law `u = \gamma^{-1}(x)(w - \sigma(x))`. -/
noncomputable def nflcClosedLoopInput
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Fin 3 → ℝ) (KT : Fin 2 → ℝ)
    (x : Fin 5 → ℝ) : Fin 2 → ℝ :=
  nflcInput c x (nflcClosedLoopVirtual c xd KG KT x)

/-- Definitional equation for `nflcClosedLoopInput`. -/
theorem nflcClosedLoopInput_def
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Fin 3 → ℝ) (KT : Fin 2 → ℝ) (x : Fin 5 → ℝ) :
    nflcClosedLoopInput c xd KG KT x = nflcInput c x (nflcClosedLoopVirtual c xd KG KT x) := by
  rfl

/-- Integral-augmented generator error vector `\tilde{e}_G = [e_1, e_2, e_3, e_{iG}]ᵀ`. -/
noncomputable def inflcGenAugState (c : CDMParams) (xd x : Fin 5 → ℝ) (eiG : ℝ) : Fin 4 → ℝ :=
  let e := nflcTransform c x - nflcTransform c xd
  ![e 0, e 1, e 2, eiG]

/-- Definitional equation for `inflcGenAugState`. -/
theorem inflcGenAugState_def (c : CDMParams) (xd x : Fin 5 → ℝ) (eiG : ℝ) :
    inflcGenAugState c xd x eiG =
      ![(nflcTransform c x - nflcTransform c xd) 0,
        (nflcTransform c x - nflcTransform c xd) 1,
        (nflcTransform c x - nflcTransform c xd) 2, eiG] := by rfl

@[simp, grind =]
theorem inflcGenAugState_apply (c : CDMParams) (xd x : Fin 5 → ℝ) (eiG : ℝ) (i : Fin 4) :
    inflcGenAugState c xd x eiG i =
      ![(nflcTransform c x - nflcTransform c xd) 0,
        (nflcTransform c x - nflcTransform c xd) 1,
        (nflcTransform c x - nflcTransform c xd) 2, eiG] i := by rfl

/-- Integral-augmented turbine-governor error vector `\tilde{e}_T = [e_4, e_5, e_{iT}]ᵀ`. -/
noncomputable def inflcTurbAugState (c : CDMParams) (xd x : Fin 5 → ℝ) (eiT : ℝ) : Fin 3 → ℝ :=
  let e := nflcTransform c x - nflcTransform c xd
  ![e 3, e 4, eiT]

/-- Definitional equation for `inflcTurbAugState`. -/
theorem inflcTurbAugState_def (c : CDMParams) (xd x : Fin 5 → ℝ) (eiT : ℝ) :
    inflcTurbAugState c xd x eiT =
      ![(nflcTransform c x - nflcTransform c xd) 3,
        (nflcTransform c x - nflcTransform c xd) 4, eiT] := by rfl

@[simp, grind =]
theorem inflcTurbAugState_apply (c : CDMParams) (xd x : Fin 5 → ℝ) (eiT : ℝ) (i : Fin 3) :
    inflcTurbAugState c xd x eiT i =
      ![(nflcTransform c x - nflcTransform c xd) 3,
        (nflcTransform c x - nflcTransform c xd) 4, eiT] i := by rfl

/-- INFLC virtual control law `w = [-\tilde{K}_G \tilde{e}_G, -\tilde{K}_T \tilde{e}_T]ᵀ`. -/
noncomputable def inflcClosedLoopVirtual
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Matrix (Fin 1) (Fin 4) ℝ)
    (KT : Matrix (Fin 1) (Fin 3) ℝ) (x : Fin 5 → ℝ) (eiG eiT : ℝ) : Fin 2 → ℝ :=
  ![-(KG *ᵥ inflcGenAugState c xd x eiG) 0, -(KT *ᵥ inflcTurbAugState c xd x eiT) 0]

/-- Definitional equation for `inflcClosedLoopVirtual`. -/
theorem inflcClosedLoopVirtual_def
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Matrix (Fin 1) (Fin 4) ℝ)
    (KT : Matrix (Fin 1) (Fin 3) ℝ) (x : Fin 5 → ℝ) (eiG eiT : ℝ) :
    inflcClosedLoopVirtual c xd KG KT x eiG eiT =
      ![-(KG *ᵥ inflcGenAugState c xd x eiG) 0,
        -(KT *ᵥ inflcTurbAugState c xd x eiT) 0] := by rfl

/-- Physical INFLC feedback-linearizing CDM control law `u = \gamma^{-1}(x)(w - \sigma(x))`. -/
noncomputable def inflcClosedLoopInput
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Matrix (Fin 1) (Fin 4) ℝ)
    (KT : Matrix (Fin 1) (Fin 3) ℝ) (x : Fin 5 → ℝ) (eiG eiT : ℝ) : Fin 2 → ℝ :=
  nflcInput c x (inflcClosedLoopVirtual c xd KG KT x eiG eiT)

/-- Definitional equation for `inflcClosedLoopInput`. -/
theorem inflcClosedLoopInput_def
    (c : CDMParams) (xd : Fin 5 → ℝ) (KG : Matrix (Fin 1) (Fin 4) ℝ)
    (KT : Matrix (Fin 1) (Fin 3) ℝ) (x : Fin 5 → ℝ) (eiG eiT : ℝ) :
    inflcClosedLoopInput c xd KG KT x eiG eiT =
      nflcInput c x (inflcClosedLoopVirtual c xd KG KT x eiG eiT) := by rfl

private lemma tendsto_cdm_of_error_tendsto_zero
    {c : CDMParams} {xd : Fin 5 → ℝ} {x : ℝ → Fin 5 → ℝ}
    (hxdD : xd ∈ nflcNegBranchDomain c) (hxD : ∀ t, x t ∈ nflcNegBranchDomain c)
    (he_lim : Tendsto (fun t ↦ nflcTransform c (x t) - nflcTransform c xd) atTop (𝓝 0)) :
    Tendsto (fun t ↦ nflcTransform c (x t)) atTop (𝓝 (nflcTransform c xd)) ∧
      Tendsto x atTop (𝓝 xd) ∧ Tendsto (fun t ↦ ‖x t - xd‖) atTop (𝓝 0) := by
  have hz : Tendsto (fun t ↦ nflcTransform c (x t)) atTop (𝓝 (nflcTransform c xd)) := by
    have hadd : (fun t ↦ (nflcTransform c (x t) - nflcTransform c xd) + nflcTransform c xd) =
        fun t ↦ nflcTransform c (x t) := funext fun t ↦ sub_add_cancel _ _
    simpa only [hadd, zero_add] using he_lim.add_const (nflcTransform c xd)
  have hφ : ∀ (y : Fin 5 → ℝ) (hy : y ∈ nflcNegBranchDomain c),
      (nflcNegBranchDiffeomorph c ⟨y, hy⟩).1 = nflcTransform c y := fun y hy ↦
    coe_nflcNegBranchDiffeomorph_apply c ⟨y, hy⟩
  have hψ : ∀ (z : Fin 5 → ℝ) (hzT : z ∈ nflcNegBranchTarget c),
      ((nflcNegBranchDiffeomorph c).symm ⟨z, hzT⟩).1 = nflcNegBranchInv c z := fun z hzT ↦
    coe_nflcNegBranchDiffeomorph_symm_apply c ⟨z, hzT⟩
  have hzdT : nflcTransform c xd ∈ nflcNegBranchTarget c := by
    rw [← hφ xd hxdD]; exact (nflcNegBranchDiffeomorph c ⟨xd, hxdD⟩).2
  have hinv_diff : DifferentiableAt ℝ (nflcNegBranchInv c) (nflcTransform c xd) :=
    Dynamics.differentiableAt_of_diffeomorph le_top (nflcNegBranchDiffeomorph c).symm hψ hzdT
  have hleft : ∀ (y : Fin 5 → ℝ) (hy : y ∈ nflcNegBranchDomain c),
      nflcNegBranchInv c (nflcTransform c y) = y := fun y hy ↦ by
    have hyT : nflcTransform c y ∈ nflcNegBranchTarget c := by
      rw [← hφ y hy]; exact (nflcNegBranchDiffeomorph c ⟨y, hy⟩).2
    rw [← hψ (nflcTransform c y) hyT]
    have hsub : (⟨nflcTransform c y, hyT⟩ : nflcNegBranchTarget c) =
        nflcNegBranchDiffeomorph c ⟨y, hy⟩ := Subtype.ext (hφ y hy).symm
    rw [hsub, (nflcNegBranchDiffeomorph c).symm_apply_apply]
  have hcomp : Tendsto (fun t ↦ nflcNegBranchInv c (nflcTransform c (x t))) atTop
      (𝓝 (nflcNegBranchInv c (nflcTransform c xd))) := hinv_diff.continuousAt.tendsto.comp hz
  have hx_eq : (fun t ↦ nflcNegBranchInv c (nflcTransform c (x t))) = x :=
    funext fun t ↦ hleft (x t) (hxD t)
  rw [hx_eq, hleft xd hxdD] at hcomp
  exact ⟨hz, hcomp, tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hcomp.sub_const xd)⟩

/-- **NFLC original-coordinate convergence**: when `(xd, ud)` is a CDM equilibrium inside
`nflcNegBranchDomain c`, `c.g11 ≠ 0`, `c.g55 ≠ 0`, both `nflcGenClosedLoop KG` and
`nflcTurbClosedLoop KT` are Hurwitz stable, and `x` solves the closed-loop CDM inside
`nflcNegBranchDomain c`, then `nflcTransform c (x t) → nflcTransform c xd`, `x t → xd`, and
`‖x t - xd‖ → 0` as `t → +∞`. -/
theorem nflc_tendsto_cdm_of_isHurwitzStable
    {c : CDMParams} {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium c xd ud) (hxdD : xd ∈ nflcNegBranchDomain c)
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0)
    {KG : Fin 3 → ℝ} {KT : Fin 2 → ℝ}
    (hKG : (nflcGenClosedLoop KG).IsHurwitzStable)
    (hKT : (nflcTurbClosedLoop KT).IsHurwitzStable)
    {x : ℝ → Fin 5 → ℝ} (hxD : ∀ t, x t ∈ nflcNegBranchDomain c)
    (hx : ∀ t, HasDerivAt x (cdmRhs c (x t) (nflcClosedLoopInput c xd KG KT (x t))) t) :
    Tendsto (fun t ↦ nflcTransform c (x t)) atTop (𝓝 (nflcTransform c xd)) ∧
      Tendsto x atTop (𝓝 xd) ∧ Tendsto (fun t ↦ ‖x t - xd‖) atTop (𝓝 0) := by
  let w : ℝ → Fin 2 → ℝ := fun t ↦ nflcClosedLoopVirtual c xd KG KT (x t)
  let e : ℝ → Fin 5 → ℝ := fun t ↦ nflcTransform c (x t) - nflcTransform c xd
  have hlin : Matrix.IsControlledLinearTrajectory nflcLinearA nflcLinearB w e :=
    Matrix.isControlledLinearTrajectory_iff.mpr fun t ↦
      hasDerivAt_nflcTrackingError_of_equilibrium heq
        (hasDerivAt_nflcTransform_feedbackLinearizing
          (nflcGamma1_ne_zero_of_mem_nflcNegBranchDomain (hxD t) hg11)
          (nflcGamma2_ne_zero_of_mem_nflcNegBranchDomain (hxD t) hg55) (hx t))
  obtain ⟨heG, heT⟩ := isControlledLinearTrajectory_nflcLinear_iff_decoupled.mp hlin
  have hlimG : Tendsto (fun t ↦ nflcGenSub (e t)) atTop (𝓝 0) :=
    (Matrix.tendsto_brunovskyTrackingError hKG (by simp) heG fun s ↦ by
      ext _; simp [w, e, nflcClosedLoopVirtual_def, dotProduct_neg]).2.1
  have hlimT : Tendsto (fun t ↦ nflcTurbSub (e t)) atTop (𝓝 0) :=
    (Matrix.tendsto_brunovskyTrackingError hKT (by simp) heT fun s ↦ by
      ext _; simp [w, e, nflcClosedLoopVirtual_def, dotProduct_neg]).2.1
  have he_lim : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have h := (tendsto_pi_nhds.1 hlimG) 0
      simp only [nflcGenSub_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimG) 1
      simp only [nflcGenSub_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimG) 2
      simp only [nflcGenSub_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimT) 0
      simp only [nflcTurbSub_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimT) 1
      simp only [nflcTurbSub_apply, Pi.zero_apply] at h; exact h
  exact tendsto_cdm_of_error_tendsto_zero hxdD hxD he_lim

private lemma nflcLinear_mulVec_add (v : Fin 5 → ℝ) (w : Fin 2 → ℝ) :
    nflcLinearA *ᵥ v + nflcLinearB *ᵥ w = ![v 1, v 2, w 0, v 4, w 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
      nflcLinearA_apply, nflcLinearB_apply]

private lemma inflcGenClosedLoop_mulVec (KG : Matrix (Fin 1) (Fin 4) ℝ) (z : Fin 4 → ℝ) :
    inflcGenClosedLoop KG *ᵥ z = ![z 1, z 2, -(KG *ᵥ z) 0, z 0] := by
  ext i
  fin_cases i <;>
    simp [inflcGenClosedLoop_apply, inflcGenA_apply, inflcGenB_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.mul_apply]
  ring

private lemma inflcTurbClosedLoop_mulVec (KT : Matrix (Fin 1) (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    inflcTurbClosedLoop KT *ᵥ z = ![z 1, -(KT *ᵥ z) 0, z 0] := by
  ext i
  fin_cases i <;>
    simp [inflcTurbClosedLoop_apply, inflcTurbA_apply, inflcTurbB_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.mul_apply]
  ring

/-- Exact closed-loop augmented tracking-error ODEs for INFLC. -/
theorem hasDerivAt_inflcClosedLoop_error
    {c : CDMParams} {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium c xd ud) (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0)
    (KG : Matrix (Fin 1) (Fin 4) ℝ) (KT : Matrix (Fin 1) (Fin 3) ℝ)
    {x : ℝ → Fin 5 → ℝ} {eiG eiT : ℝ → ℝ} (hxD : ∀ t, x t ∈ nflcNegBranchDomain c)
    (hx : ∀ t, HasDerivAt x
      (cdmRhs c (x t) (inflcClosedLoopInput c xd KG KT (x t) (eiG t) (eiT t))) t)
    (heiG : ∀ t, HasDerivAt eiG (nflcTransform c (x t) 0 - nflcTransform c xd 0) t)
    (heiT : ∀ t, HasDerivAt eiT (nflcTransform c (x t) 3 - nflcTransform c xd 3) t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ inflcGenAugState c xd (x s) (eiG s))
        (inflcGenClosedLoop KG *ᵥ inflcGenAugState c xd (x t) (eiG t)) t ∧
      HasDerivAt (fun s ↦ inflcTurbAugState c xd (x s) (eiT s))
        (inflcTurbClosedLoop KT *ᵥ inflcTurbAugState c xd (x t) (eiT t)) t := by
  let w : ℝ → Fin 2 → ℝ := fun s ↦ inflcClosedLoopVirtual c xd KG KT (x s) (eiG s) (eiT s)
  let e : ℝ → Fin 5 → ℝ := fun s ↦ nflcTransform c (x s) - nflcTransform c xd
  have he : HasDerivAt e (nflcLinearA *ᵥ e t + nflcLinearB *ᵥ w t) t :=
    hasDerivAt_nflcTrackingError_of_equilibrium heq
      (hasDerivAt_nflcTransform_feedbackLinearizing
        (nflcGamma1_ne_zero_of_mem_nflcNegBranchDomain (hxD t) hg11)
        (nflcGamma2_ne_zero_of_mem_nflcNegBranchDomain (hxD t) hg55) (hx t))
  have he_pi := hasDerivAt_pi.1 he
  have hrhs := nflcLinear_mulVec_add (e t) (w t)
  have hGrhs := inflcGenClosedLoop_mulVec KG (inflcGenAugState c xd (x t) (eiG t))
  have hTrhs := inflcTurbClosedLoop_mulVec KT (inflcTurbAugState c xd (x t) (eiT t))
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · fin_cases i
    · exact (he_pi 0).congr_deriv (by rw [hrhs, hGrhs]; rfl)
    · exact (he_pi 1).congr_deriv (by rw [hrhs, hGrhs]; rfl)
    · exact (he_pi 2).congr_deriv (by rw [hrhs, hGrhs]; rfl)
    · exact (heiG t).congr_deriv (by rw [hGrhs]; rfl)
  · fin_cases i
    · exact (he_pi 3).congr_deriv (by rw [hrhs, hTrhs]; rfl)
    · exact (he_pi 4).congr_deriv (by rw [hrhs, hTrhs]; rfl)
    · exact (heiT t).congr_deriv (by rw [hTrhs]; rfl)

/-- **INFLC original-coordinate convergence**: when `(xd, ud)` is a CDM equilibrium inside
`nflcNegBranchDomain c`, `c.g11 ≠ 0`, `c.g55 ≠ 0`, both `inflcGenClosedLoop KG` and
`inflcTurbClosedLoop KT` are Hurwitz stable, and `(x, eiG, eiT)` solves the closed-loop CDM with
integrators inside `nflcNegBranchDomain c`, then `nflcTransform c (x t) → nflcTransform c xd`,
`x t → xd`, and `‖x t - xd‖ → 0` as `t → +∞`. -/
theorem inflc_tendsto_cdm_of_isHurwitzStable
    {c : CDMParams} {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium c xd ud) (hxdD : xd ∈ nflcNegBranchDomain c)
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0)
    {KG : Matrix (Fin 1) (Fin 4) ℝ} {KT : Matrix (Fin 1) (Fin 3) ℝ}
    (hKG : (inflcGenClosedLoop KG).IsHurwitzStable)
    (hKT : (inflcTurbClosedLoop KT).IsHurwitzStable)
    {x : ℝ → Fin 5 → ℝ} {eiG eiT : ℝ → ℝ} (hxD : ∀ t, x t ∈ nflcNegBranchDomain c)
    (hx : ∀ t, HasDerivAt x
      (cdmRhs c (x t) (inflcClosedLoopInput c xd KG KT (x t) (eiG t) (eiT t))) t)
    (heiG : ∀ t, HasDerivAt eiG (nflcTransform c (x t) 0 - nflcTransform c xd 0) t)
    (heiT : ∀ t, HasDerivAt eiT (nflcTransform c (x t) 3 - nflcTransform c xd 3) t) :
    Tendsto (fun t ↦ nflcTransform c (x t)) atTop (𝓝 (nflcTransform c xd)) ∧
      Tendsto x atTop (𝓝 xd) ∧ Tendsto (fun t ↦ ‖x t - xd‖) atTop (𝓝 0) := by
  have hlimG : Tendsto (fun t ↦ inflcGenAugState c xd (x t) (eiG t)) atTop (𝓝 0) :=
    hKG.tendsto_atTop_zero fun t ↦
      (hasDerivAt_inflcClosedLoop_error heq hg11 hg55 KG KT hxD hx heiG heiT t).1
  have hlimT : Tendsto (fun t ↦ inflcTurbAugState c xd (x t) (eiT t)) atTop (𝓝 0) :=
    hKT.tendsto_atTop_zero fun t ↦
      (hasDerivAt_inflcClosedLoop_error heq hg11 hg55 KG KT hxD hx heiG heiT t).2
  let e : ℝ → Fin 5 → ℝ := fun t ↦ nflcTransform c (x t) - nflcTransform c xd
  have he_lim : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have h := (tendsto_pi_nhds.1 hlimG) 0
      simp only [inflcGenAugState_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimG) 1
      simp only [inflcGenAugState_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimG) 2
      simp only [inflcGenAugState_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimT) 0
      simp only [inflcTurbAugState_apply, Pi.zero_apply] at h; exact h
    · have h := (tendsto_pi_nhds.1 hlimT) 1
      simp only [inflcTurbAugState_apply, Pi.zero_apply] at h; exact h
  exact tendsto_cdm_of_error_tendsto_zero hxdD hxD he_lim

/-! ### 4. Section VI Benchmark Gains, Stability, and Operating Points I / II -/

/-- Section VI benchmark NFLC generator gain `K_G = [0.09129, 0.42015, 0.92121]`. -/
def benchmarkNFLC_KG : Fin 3 → ℝ := ![0.09129, 0.42015, 0.92121]

/-- Definitional equation for `benchmarkNFLC_KG`. -/
theorem benchmarkNFLC_KG_def : benchmarkNFLC_KG = ![0.09129, 0.42015, 0.92121] := by rfl

@[simp, grind =]
theorem benchmarkNFLC_KG_apply (i : Fin 3) :
    benchmarkNFLC_KG i = ![0.09129, 0.42015, 0.92121] i := by rfl

/-- Section VI benchmark NFLC turbine-governor gain `K_T = [0.09129, 0.43693]`. -/
def benchmarkNFLC_KT : Fin 2 → ℝ := ![0.09129, 0.43693]

/-- Definitional equation for `benchmarkNFLC_KT`. -/
theorem benchmarkNFLC_KT_def : benchmarkNFLC_KT = ![0.09129, 0.43693] := by rfl

@[simp, grind =]
theorem benchmarkNFLC_KT_apply (i : Fin 2) :
    benchmarkNFLC_KT i = ![0.09129, 0.43693] i := by rfl

/-- Section VI benchmark INFLC generator gain
`\tilde{K}_G = [0.00733, 0.06795, 0.36864, 0.00039]`. -/
def benchmarkINFLC_KG : Matrix (Fin 1) (Fin 4) ℝ := !![0.00733, 0.06795, 0.36864, 0.00039]

/-- Definitional equation for `benchmarkINFLC_KG`. -/
theorem benchmarkINFLC_KG_def :
    benchmarkINFLC_KG = !![0.00733, 0.06795, 0.36864, 0.00039] := by rfl

@[simp, grind =]
theorem benchmarkINFLC_KG_apply (i : Fin 1) (j : Fin 4) :
    benchmarkINFLC_KG i j = !![0.00733, 0.06795, 0.36864, 0.00039] i j := by rfl

/-- Section VI benchmark INFLC turbine-governor gain `[0.01077, 0.14674, 0.00039]`. -/
def benchmarkINFLC_KT : Matrix (Fin 1) (Fin 3) ℝ := !![0.01077, 0.14674, 0.00039]

/-- Definitional equation for `benchmarkINFLC_KT`. -/
theorem benchmarkINFLC_KT_def :
    benchmarkINFLC_KT = !![0.01077, 0.14674, 0.00039] := by rfl

@[simp, grind =]
theorem benchmarkINFLC_KT_apply (i : Fin 1) (j : Fin 3) :
    benchmarkINFLC_KT i j = !![0.01077, 0.14674, 0.00039] i j := by rfl

/-- The Section VI benchmark NFLC generator closed-loop matrix is Hurwitz stable. -/
theorem benchmarkNFLC_gen_isHurwitzStable :
    (nflcGenClosedLoop benchmarkNFLC_KG).IsHurwitzStable := by
  rw [isHurwitzStable_nflcGenClosedLoop_iff]; norm_num [benchmarkNFLC_KG_apply]

/-- The Section VI benchmark NFLC turbine-governor closed-loop matrix is Hurwitz stable. -/
theorem benchmarkNFLC_turb_isHurwitzStable :
    (nflcTurbClosedLoop benchmarkNFLC_KT).IsHurwitzStable := by
  rw [isHurwitzStable_nflcTurbClosedLoop_iff]; norm_num [benchmarkNFLC_KT_apply]

/-- The Section VI benchmark INFLC generator closed-loop matrix is Hurwitz stable. -/
theorem benchmarkINFLC_gen_isHurwitzStable :
    (inflcGenClosedLoop benchmarkINFLC_KG).IsHurwitzStable := by
  rw [isHurwitzStable_inflcGenClosedLoop_iff]; norm_num [benchmarkINFLC_KG_apply]

/-- The Section VI benchmark INFLC turbine-governor closed-loop matrix is Hurwitz stable. -/
theorem benchmarkINFLC_turb_isHurwitzStable :
    (inflcTurbClosedLoop benchmarkINFLC_KT).IsHurwitzStable := by
  rw [isHurwitzStable_inflcTurbClosedLoop_iff]; norm_num [benchmarkINFLC_KT_apply]

/-- Combined Hurwitz stability of all four Section VI benchmark NFLC/INFLC closed-loop
matrices. -/
theorem benchmark_controllers_isHurwitzStable :
    (nflcGenClosedLoop benchmarkNFLC_KG).IsHurwitzStable ∧
      (nflcTurbClosedLoop benchmarkNFLC_KT).IsHurwitzStable ∧
      (inflcGenClosedLoop benchmarkINFLC_KG).IsHurwitzStable ∧
      (inflcTurbClosedLoop benchmarkINFLC_KT).IsHurwitzStable :=
  ⟨benchmarkNFLC_gen_isHurwitzStable, benchmarkNFLC_turb_isHurwitzStable,
   benchmarkINFLC_gen_isHurwitzStable, benchmarkINFLC_turb_isHurwitzStable⟩

/-- Exact steady-state CDM equilibrium state sharing `(E'_q0, 1, delta0)`. -/
noncomputable def cdmExactEqState (c : CDMParams) (EqPrime delta : ℝ) : Fin 5 → ℝ :=
  let tm := -(cdmDrift c ![EqPrime, 1, delta, 0, 0] 1) / c.f28
  ![EqPrime, 1, delta, tm, -(c.f41 / c.f42) * tm]

/-- Definitional equation for `cdmExactEqState`. -/
theorem cdmExactEqState_def (c : CDMParams) (EqPrime delta : ℝ) :
    cdmExactEqState c EqPrime delta =
      ![EqPrime, 1, delta, -(cdmDrift c ![EqPrime, 1, delta, 0, 0] 1) / c.f28,
        -(c.f41 / c.f42) * (-(cdmDrift c ![EqPrime, 1, delta, 0, 0] 1) / c.f28)] := by rfl

/-- Exact steady-state CDM equilibrium control input associated with `cdmExactEqState`. -/
noncomputable def cdmExactEqInput (c : CDMParams) (EqPrime delta : ℝ) : Fin 2 → ℝ :=
  let x := cdmExactEqState c EqPrime delta
  ![-(cdmDrift c x 0) / c.g11, -(c.f51 * 1 + c.f52 * x 4) / c.g55]

/-- Definitional equation for `cdmExactEqInput`. -/
theorem cdmExactEqInput_def (c : CDMParams) (EqPrime delta : ℝ) :
    cdmExactEqInput c EqPrime delta =
      ![-(cdmDrift c (cdmExactEqState c EqPrime delta) 0) / c.g11,
        -(c.f51 * 1 + c.f52 * cdmExactEqState c EqPrime delta 4) / c.g55] := by rfl

/-- Exact equilibrium verification for `(cdmExactEqState, cdmExactEqInput)`. -/
theorem cdmIsEquilibrium_cdmExactEq (c : CDMParams) (EqPrime delta : ℝ)
    (hg11 : c.g11 ≠ 0) (hf28 : c.f28 ≠ 0) (hf42 : c.f42 ≠ 0) (hg55 : c.g55 ≠ 0) :
    cdmIsEquilibrium c (cdmExactEqState c EqPrime delta) (cdmExactEqInput c EqPrime delta) := by
  set x := cdmExactEqState c EqPrime delta
  set u := cdmExactEqInput c EqPrime delta
  have hx0 : x 0 = EqPrime := rfl
  have hx1 : x 1 = 1 := rfl
  have hx2 : x 2 = delta := rfl
  have hx3 : x 3 = -(cdmDrift c ![EqPrime, 1, delta, 0, 0] 1) / c.f28 := rfl
  have hx4 : x 4 = -(c.f41 / c.f42) * x 3 := rfl
  have hu0 : u 0 = -(cdmDrift c x 0) / c.g11 := rfl
  have hu1 : u 1 = -(c.f51 * 1 + c.f52 * x 4) / c.g55 := rfl
  have hy0 : (![EqPrime, 1, delta, 0, 0] : Fin 5 → ℝ) 0 = EqPrime := rfl
  have hy1 : (![EqPrime, 1, delta, 0, 0] : Fin 5 → ℝ) 1 = 1 := rfl
  have hy2 : (![EqPrime, 1, delta, 0, 0] : Fin 5 → ℝ) 2 = delta := rfl
  have hy3 : (![EqPrime, 1, delta, 0, 0] : Fin 5 → ℝ) 3 = 0 := rfl
  rw [cdmIsEquilibrium_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hu0]; field_simp [hg11]; ring
  · rw [cdmDrift_one]
    rw [cdmDrift_one] at hx3
    rw [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
    field_simp [hf28]; ring
  · rw [hx1]; ring
  · rw [hx4]; field_simp [hf42]; ring
  · rw [hx1, hu1]; field_simp [hg55]; ring

/-- Exact Operating Point I CDM equilibrium state matching `(E'_q0, ω₀, δ₀)` of
`benchmarkOpPointI`. -/
noncomputable def opPointIExactState : Fin 5 → ℝ :=
  cdmExactEqState benchmarkCDMParams (benchmarkOpPointI 0) (benchmarkOpPointI 2)

/-- Definitional equation for `opPointIExactState`. -/
theorem opPointIExactState_def :
    opPointIExactState =
      cdmExactEqState benchmarkCDMParams (benchmarkOpPointI 0) (benchmarkOpPointI 2) := by rfl

/-- Exact Operating Point I CDM equilibrium control input. -/
noncomputable def opPointIExactInput : Fin 2 → ℝ :=
  cdmExactEqInput benchmarkCDMParams (benchmarkOpPointI 0) (benchmarkOpPointI 2)

/-- Definitional equation for `opPointIExactInput`. -/
theorem opPointIExactInput_def :
    opPointIExactInput =
      cdmExactEqInput benchmarkCDMParams (benchmarkOpPointI 0) (benchmarkOpPointI 2) := by rfl

/-- Exact Operating Point II CDM equilibrium state matching `(E'_q0, ω₀, δ₀)` of
`benchmarkOpPointII`. -/
noncomputable def opPointIIExactState : Fin 5 → ℝ :=
  cdmExactEqState benchmarkCDMParams (benchmarkOpPointII 0) (benchmarkOpPointII 2)

/-- Definitional equation for `opPointIIExactState`. -/
theorem opPointIIExactState_def :
    opPointIIExactState =
      cdmExactEqState benchmarkCDMParams (benchmarkOpPointII 0) (benchmarkOpPointII 2) := by rfl

/-- Exact Operating Point II CDM equilibrium control input. -/
noncomputable def opPointIIExactInput : Fin 2 → ℝ :=
  cdmExactEqInput benchmarkCDMParams (benchmarkOpPointII 0) (benchmarkOpPointII 2)

/-- Definitional equation for `opPointIIExactInput`. -/
theorem opPointIIExactInput_def :
    opPointIIExactInput =
      cdmExactEqInput benchmarkCDMParams (benchmarkOpPointII 0) (benchmarkOpPointII 2) := by rfl

/-- `(opPointIExactState, opPointIExactInput)` is an exact equilibrium of `benchmarkCDMParams`. -/
theorem opPointIExact_isEquilibrium :
    cdmIsEquilibrium benchmarkCDMParams opPointIExactState opPointIExactInput :=
  cdmIsEquilibrium_cdmExactEq benchmarkCDMParams (benchmarkOpPointI 0) (benchmarkOpPointI 2)
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])

/-- `(opPointIIExactState, opPointIIExactInput)` is an exact equilibrium of `benchmarkCDMParams`.
-/
theorem opPointIIExact_isEquilibrium :
    cdmIsEquilibrium benchmarkCDMParams opPointIIExactState opPointIIExactInput :=
  cdmIsEquilibrium_cdmExactEq benchmarkCDMParams (benchmarkOpPointII 0) (benchmarkOpPointII 2)
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])

/-- `opPointIExactState` lies inside `nflcNegBranchDomain benchmarkCDMParams`. -/
theorem opPointIExact_mem_nflcNegBranchDomain :
    opPointIExactState ∈ nflcNegBranchDomain benchmarkCDMParams := by
  have hmem := benchmarkOpPointI_mem_nflcNegBranchDomain
  rw [mem_nflcNegBranchDomain_iff] at hmem ⊢
  simpa [opPointIExactState_def, cdmExactEqState_def] using hmem

/-- `opPointIIExactState` lies inside `nflcNegBranchDomain benchmarkCDMParams`. -/
theorem opPointIIExact_mem_nflcNegBranchDomain :
    opPointIIExactState ∈ nflcNegBranchDomain benchmarkCDMParams := by
  have hmem := benchmarkOpPointII_mem_nflcNegBranchDomain
  rw [mem_nflcNegBranchDomain_iff] at hmem ⊢
  simpa [opPointIIExactState_def, cdmExactEqState_def] using hmem

/-- Section VI benchmark NFLC original-coordinate convergence at any exact equilibrium inside
`nflcNegBranchDomain benchmarkCDMParams`. -/
theorem benchmark_nflc_tendsto_cdm
    {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium benchmarkCDMParams xd ud)
    (hxdD : xd ∈ nflcNegBranchDomain benchmarkCDMParams)
    {x : ℝ → Fin 5 → ℝ} (hxD : ∀ t, x t ∈ nflcNegBranchDomain benchmarkCDMParams)
    (hx : ∀ t, HasDerivAt x (cdmRhs benchmarkCDMParams (x t)
      (nflcClosedLoopInput benchmarkCDMParams xd benchmarkNFLC_KG benchmarkNFLC_KT (x t))) t) :
    Tendsto (fun t ↦ nflcTransform benchmarkCDMParams (x t)) atTop
        (𝓝 (nflcTransform benchmarkCDMParams xd)) ∧
      Tendsto x atTop (𝓝 xd) ∧ Tendsto (fun t ↦ ‖x t - xd‖) atTop (𝓝 0) :=
  nflc_tendsto_cdm_of_isHurwitzStable heq hxdD
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    benchmarkNFLC_gen_isHurwitzStable benchmarkNFLC_turb_isHurwitzStable hxD hx

/-- Section VI benchmark INFLC original-coordinate convergence at any exact equilibrium inside
`nflcNegBranchDomain benchmarkCDMParams`. -/
theorem benchmark_inflc_tendsto_cdm
    {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium benchmarkCDMParams xd ud)
    (hxdD : xd ∈ nflcNegBranchDomain benchmarkCDMParams)
    {x : ℝ → Fin 5 → ℝ} {eiG eiT : ℝ → ℝ}
    (hxD : ∀ t, x t ∈ nflcNegBranchDomain benchmarkCDMParams)
    (hx : ∀ t, HasDerivAt x (cdmRhs benchmarkCDMParams (x t) (inflcClosedLoopInput
      benchmarkCDMParams xd benchmarkINFLC_KG benchmarkINFLC_KT (x t) (eiG t) (eiT t))) t)
    (heiG : ∀ t, HasDerivAt eiG
      (nflcTransform benchmarkCDMParams (x t) 0 - nflcTransform benchmarkCDMParams xd 0) t)
    (heiT : ∀ t, HasDerivAt eiT
      (nflcTransform benchmarkCDMParams (x t) 3 - nflcTransform benchmarkCDMParams xd 3) t) :
    Tendsto (fun t ↦ nflcTransform benchmarkCDMParams (x t)) atTop
        (𝓝 (nflcTransform benchmarkCDMParams xd)) ∧
      Tendsto x atTop (𝓝 xd) ∧ Tendsto (fun t ↦ ‖x t - xd‖) atTop (𝓝 0) :=
  inflc_tendsto_cdm_of_isHurwitzStable heq hxdD
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    benchmarkINFLC_gen_isHurwitzStable benchmarkINFLC_turb_isHurwitzStable hxD hx heiG heiT

/-- Section VI benchmark NFLC convergence instantiated at Operating Point I. -/
theorem benchmark_nflc_tendsto_opPointI
    {x : ℝ → Fin 5 → ℝ} (hxD : ∀ t, x t ∈ nflcNegBranchDomain benchmarkCDMParams)
    (hx : ∀ t, HasDerivAt x (cdmRhs benchmarkCDMParams (x t) (nflcClosedLoopInput
      benchmarkCDMParams opPointIExactState benchmarkNFLC_KG benchmarkNFLC_KT (x t))) t) :
    Tendsto (fun t ↦ nflcTransform benchmarkCDMParams (x t)) atTop
        (𝓝 (nflcTransform benchmarkCDMParams opPointIExactState)) ∧
      Tendsto x atTop (𝓝 opPointIExactState) ∧
      Tendsto (fun t ↦ ‖x t - opPointIExactState‖) atTop (𝓝 0) :=
  benchmark_nflc_tendsto_cdm opPointIExact_isEquilibrium
    opPointIExact_mem_nflcNegBranchDomain hxD hx

/-- Section VI benchmark NFLC convergence instantiated at Operating Point II. -/
theorem benchmark_nflc_tendsto_opPointII
    {x : ℝ → Fin 5 → ℝ} (hxD : ∀ t, x t ∈ nflcNegBranchDomain benchmarkCDMParams)
    (hx : ∀ t, HasDerivAt x (cdmRhs benchmarkCDMParams (x t) (nflcClosedLoopInput
      benchmarkCDMParams opPointIIExactState benchmarkNFLC_KG benchmarkNFLC_KT (x t))) t) :
    Tendsto (fun t ↦ nflcTransform benchmarkCDMParams (x t)) atTop
        (𝓝 (nflcTransform benchmarkCDMParams opPointIIExactState)) ∧
      Tendsto x atTop (𝓝 opPointIIExactState) ∧
      Tendsto (fun t ↦ ‖x t - opPointIIExactState‖) atTop (𝓝 0) :=
  benchmark_nflc_tendsto_cdm opPointIIExact_isEquilibrium
    opPointIIExact_mem_nflcNegBranchDomain hxD hx

/-- Section VI benchmark INFLC convergence instantiated at Operating Point I. -/
theorem benchmark_inflc_tendsto_opPointI
    {x : ℝ → Fin 5 → ℝ} {eiG eiT : ℝ → ℝ}
    (hxD : ∀ t, x t ∈ nflcNegBranchDomain benchmarkCDMParams)
    (hx : ∀ t, HasDerivAt x (cdmRhs benchmarkCDMParams (x t) (inflcClosedLoopInput
      benchmarkCDMParams opPointIExactState
      benchmarkINFLC_KG benchmarkINFLC_KT (x t) (eiG t) (eiT t))) t)
    (heiG : ∀ t, HasDerivAt eiG (nflcTransform benchmarkCDMParams (x t) 0 -
      nflcTransform benchmarkCDMParams opPointIExactState 0) t)
    (heiT : ∀ t, HasDerivAt eiT (nflcTransform benchmarkCDMParams (x t) 3 -
      nflcTransform benchmarkCDMParams opPointIExactState 3) t) :
    Tendsto (fun t ↦ nflcTransform benchmarkCDMParams (x t)) atTop
        (𝓝 (nflcTransform benchmarkCDMParams opPointIExactState)) ∧
      Tendsto x atTop (𝓝 opPointIExactState) ∧
      Tendsto (fun t ↦ ‖x t - opPointIExactState‖) atTop (𝓝 0) :=
  benchmark_inflc_tendsto_cdm opPointIExact_isEquilibrium
    opPointIExact_mem_nflcNegBranchDomain hxD hx heiG heiT

/-- Section VI benchmark INFLC convergence instantiated at Operating Point II. -/
theorem benchmark_inflc_tendsto_opPointII
    {x : ℝ → Fin 5 → ℝ} {eiG eiT : ℝ → ℝ}
    (hxD : ∀ t, x t ∈ nflcNegBranchDomain benchmarkCDMParams)
    (hx : ∀ t, HasDerivAt x (cdmRhs benchmarkCDMParams (x t) (inflcClosedLoopInput
      benchmarkCDMParams opPointIIExactState
      benchmarkINFLC_KG benchmarkINFLC_KT (x t) (eiG t) (eiT t))) t)
    (heiG : ∀ t, HasDerivAt eiG (nflcTransform benchmarkCDMParams (x t) 0 -
      nflcTransform benchmarkCDMParams opPointIIExactState 0) t)
    (heiT : ∀ t, HasDerivAt eiT (nflcTransform benchmarkCDMParams (x t) 3 -
      nflcTransform benchmarkCDMParams opPointIIExactState 3) t) :
    Tendsto (fun t ↦ nflcTransform benchmarkCDMParams (x t)) atTop
        (𝓝 (nflcTransform benchmarkCDMParams opPointIIExactState)) ∧
      Tendsto x atTop (𝓝 opPointIIExactState) ∧
      Tendsto (fun t ↦ ‖x t - opPointIIExactState‖) atTop (𝓝 0) :=
  benchmark_inflc_tendsto_cdm opPointIIExact_isEquilibrium
    opPointIIExact_mem_nflcNegBranchDomain hxD hx heiG heiT

/-- Non-vacuity witness showing `opPointIExactState` and `opPointIIExactState` jointly satisfy
all domain, equilibrium, and closed-loop ODE hypotheses of the benchmark convergence theorems. -/
theorem benchmark_nflc_inflc_nonvacuity :
    (opPointIExactState ∈ nflcNegBranchDomain benchmarkCDMParams ∧
      cdmIsEquilibrium benchmarkCDMParams opPointIExactState opPointIExactInput ∧
      (∀ t, HasDerivAt (fun _ : ℝ ↦ opPointIExactState) (cdmRhs benchmarkCDMParams
        opPointIExactState (nflcClosedLoopInput benchmarkCDMParams opPointIExactState
          benchmarkNFLC_KG benchmarkNFLC_KT opPointIExactState)) t)) ∧
    (opPointIIExactState ∈ nflcNegBranchDomain benchmarkCDMParams ∧
      cdmIsEquilibrium benchmarkCDMParams opPointIIExactState opPointIIExactInput ∧
      (∀ t, HasDerivAt (fun _ : ℝ ↦ opPointIIExactState) (cdmRhs benchmarkCDMParams
        opPointIIExactState (inflcClosedLoopInput benchmarkCDMParams opPointIIExactState
          benchmarkINFLC_KG benchmarkINFLC_KT opPointIIExactState 0 0)) t)) := by
  have hg11 : benchmarkCDMParams.g11 ≠ 0 := by norm_num [benchmarkCDMParams_def]
  have hg55 : benchmarkCDMParams.g55 ≠ 0 := by norm_num [benchmarkCDMParams_def]
  have hnflc1 : cdmRhs benchmarkCDMParams opPointIExactState (nflcClosedLoopInput
      benchmarkCDMParams opPointIExactState benchmarkNFLC_KG benchmarkNFLC_KT
      opPointIExactState) = 0 := by
    have hv : nflcClosedLoopVirtual benchmarkCDMParams opPointIExactState
        benchmarkNFLC_KG benchmarkNFLC_KT opPointIExactState = 0 := by
      ext j; fin_cases j <;>
        simp [nflcClosedLoopVirtual_def, nflcGenSub_def, nflcTurbSub_def]
    rw [nflcClosedLoopInput_def, hv]
    have heq := (nflcTransform_cdmIsEquilibrium opPointIExact_isEquilibrium
      (nflcGamma1_ne_zero_of_mem_nflcNegBranchDomain opPointIExact_mem_nflcNegBranchDomain hg11)
      (nflcGamma2_ne_zero_of_mem_nflcNegBranchDomain
        opPointIExact_mem_nflcNegBranchDomain hg55)).2.2.2.2.2.2
    rw [heq]
    exact (cdmIsEquilibrium_def _ _ _).mp opPointIExact_isEquilibrium
  have hinflc2 : cdmRhs benchmarkCDMParams opPointIIExactState (inflcClosedLoopInput
      benchmarkCDMParams opPointIIExactState benchmarkINFLC_KG benchmarkINFLC_KT
      opPointIIExactState 0 0) = 0 := by
    have hv : inflcClosedLoopVirtual benchmarkCDMParams opPointIIExactState
        benchmarkINFLC_KG benchmarkINFLC_KT opPointIIExactState 0 0 = 0 := by
      ext j; fin_cases j <;>
        simp [inflcClosedLoopVirtual_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_three]
    rw [inflcClosedLoopInput_def, hv]
    have heq := (nflcTransform_cdmIsEquilibrium opPointIIExact_isEquilibrium
      (nflcGamma1_ne_zero_of_mem_nflcNegBranchDomain opPointIIExact_mem_nflcNegBranchDomain hg11)
      (nflcGamma2_ne_zero_of_mem_nflcNegBranchDomain
        opPointIIExact_mem_nflcNegBranchDomain hg55)).2.2.2.2.2.2
    rw [heq]
    exact (cdmIsEquilibrium_def _ _ _).mp opPointIIExact_isEquilibrium
  exact ⟨⟨opPointIExact_mem_nflcNegBranchDomain, opPointIExact_isEquilibrium,
      fun t ↦ hnflc1 ▸ hasDerivAt_const t opPointIExactState⟩,
    ⟨opPointIIExact_mem_nflcNegBranchDomain, opPointIIExact_isEquilibrium,
      fun t ↦ hinflc2 ▸ hasDerivAt_const t opPointIIExactState⟩⟩

/-! ### 5. Physical Field-Voltage Realization and $E'_q$ Reconstruction -/

/-- Physical excitation field voltage `V_F` computed from measurable `(I_F, delta)` by
reconstructing `E'_q` via `\eqref{EFD_VF_5}` and applying `\eqref{EFD_VF_2}`. -/
noncomputable def nflcFieldVoltageFromFieldAndAngle
    (c : CDMParams)
    (Ld LdPrime Lq r rF Re Le omegaR k MF VInf alpha IF omega delta Tm GV w1 : ℝ) : ℝ :=
  let EqPrime :=
    (e14 omegaR k MF / e11 Ld LdPrime Lq r Re Le) * IF +
      (e12 Ld LdPrime Lq r Re Le VInf / e11 Ld LdPrime Lq r Re Le) * Real.cos (delta - alpha) +
      (e13 Ld LdPrime Lq r Re Le VInf / e11 Ld LdPrime Lq r Re Le) * Real.sin (delta - alpha)
  e15 rF omegaR k MF * nflcInput c ![EqPrime, omega, delta, Tm, GV] ![w1, 0] 0

/-- Definitional equation for `nflcFieldVoltageFromFieldAndAngle`. -/
theorem nflcFieldVoltageFromFieldAndAngle_def
    (c : CDMParams)
    (Ld LdPrime Lq r rF Re Le omegaR k MF VInf alpha IF omega delta Tm GV w1 : ℝ) :
    nflcFieldVoltageFromFieldAndAngle c
        Ld LdPrime Lq r rF Re Le omegaR k MF VInf alpha IF omega delta Tm GV w1 =
      e15 rF omegaR k MF *
        nflcInput c
          ![(e14 omegaR k MF / e11 Ld LdPrime Lq r Re Le) * IF +
              (e12 Ld LdPrime Lq r Re Le VInf / e11 Ld LdPrime Lq r Re Le) *
                Real.cos (delta - alpha) +
              (e13 Ld LdPrime Lq r Re Le VInf / e11 Ld LdPrime Lq r Re Le) *
                Real.sin (delta - alpha),
            omega, delta, Tm, GV] ![w1, 0] 0 := by rfl

/-- Sensorless physical excitation field voltage `V_F` computed from measurable `(I_F, I_d)`
without rotor angle measurement by reconstructing `E'_q` via `\eqref{EFD_VF_6}`. -/
noncomputable def nflcFieldVoltageSensorless
    (c : CDMParams) (Ld LdPrime rF omegaR k MF IF Id omega delta Tm GV w1 : ℝ) : ℝ :=
  e15 rF omegaR k MF *
    nflcInput c ![e14 omegaR k MF * IF + (Ld - LdPrime) * Id, omega, delta, Tm, GV] ![w1, 0] 0

/-- Definitional equation for `nflcFieldVoltageSensorless`. -/
theorem nflcFieldVoltageSensorless_def
    (c : CDMParams) (Ld LdPrime rF omegaR k MF IF Id omega delta Tm GV w1 : ℝ) :
    nflcFieldVoltageSensorless c Ld LdPrime rF omegaR k MF IF Id omega delta Tm GV w1 =
      e15 rF omegaR k MF *
        nflcInput c ![e14 omegaR k MF * IF + (Ld - LdPrime) * Id, omega, delta, Tm, GV]
          ![w1, 0] 0 := by rfl

/-- Equivalence between `nflcFieldVoltageFromFieldAndAngle` and the theoretical CDM field-voltage
law `e15 * nflcInput ... 0` when `M1 ≠ 0`, `e11 ≠ 0`, and the air-gap voltage relation holds. -/
theorem nflcFieldVoltageFromFieldAndAngle_eq
    (c : CDMParams)
    (Ld LdPrime Lq r rF Re Le omegaR k MF VInf alpha EqPrime IF omega delta Tm GV w1 w2 : ℝ)
    (hM1 : (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) ≠ 0)
    (he11 : e11 Ld LdPrime Lq r Re Le ≠ 0)
    (hAirGap :
      cdmAirGapE Ld LdPrime EqPrime (cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta) =
        e14 omegaR k MF * IF) :
    nflcFieldVoltageFromFieldAndAngle c
        Ld LdPrime Lq r rF Re Le omegaR k MF VInf alpha IF omega delta Tm GV w1 =
      e15 rF omegaR k MF * nflcInput c ![EqPrime, omega, delta, Tm, GV] ![w1, w2] 0 := by
  rw [nflcFieldVoltageFromFieldAndAngle_def,
    ← eqPrime_reconstruction_from_fieldAndAngle_of_physical Ld LdPrime Lq r Re Le omegaR k MF
      VInf alpha EqPrime delta IF hM1 he11 hAirGap]
  simp only [nflcInput_zero, Matrix.cons_val_zero]

/-- Equivalence between `nflcFieldVoltageSensorless` and the theoretical CDM field-voltage law
`e15 * nflcInput ... 0` whenever `cdmAirGapE Ld LdPrime EqPrime Id = e14 * I_F`. -/
theorem nflcFieldVoltageSensorless_eq
    (c : CDMParams)
    (Ld LdPrime rF omegaR k MF IF Id EqPrime omega delta Tm GV w1 w2 : ℝ)
    (hAirGap : cdmAirGapE Ld LdPrime EqPrime Id = e14 omegaR k MF * IF) :
    nflcFieldVoltageSensorless c Ld LdPrime rF omegaR k MF IF Id omega delta Tm GV w1 =
      e15 rF omegaR k MF * nflcInput c ![EqPrime, omega, delta, Tm, GV] ![w1, w2] 0 := by
  rw [nflcFieldVoltageSensorless_def,
    ← eqPrime_reconstruction_sensorless_of_physical Ld LdPrime omegaR k MF IF Id EqPrime hAirGap]
  simp only [nflcInput_zero, Matrix.cons_val_zero]

/-- Field-voltage non-degeneracy of `benchmarkParams` at `L'_d = 0.245`: `M_1 > 0`, `e11 > 0`,
and `e15 = 0.000742 / 1.55 > 0`. -/
theorem benchmarkParams_fieldVoltage_nondegenerate :
    let p := benchmarkParams
    let LdPrime : ℝ := 0.245
    0 < (p.r + p.Re) ^ 2 + (LdPrime + p.Le) * (p.Lq + p.Le) ∧
      (p.r + p.Re) ^ 2 + (LdPrime + p.Le) * (p.Lq + p.Le) ≠ 0 ∧
      0 < e11 p.Ld LdPrime p.Lq p.r p.Re p.Le ∧
      e11 p.Ld LdPrime p.Lq p.r p.Re p.Le ≠ 0 ∧
      e15 p.rF p.omegaR p.k p.MF = 0.000742 / 1.55 ∧
      0 < e15 p.rF p.omegaR p.k p.MF ∧
      e15 p.rF p.omegaR p.k p.MF ≠ 0 := by
  intro p LdPrime
  have hM1 : 0 < (p.r + p.Re) ^ 2 + (LdPrime + p.Le) * (p.Lq + p.Le) :=
    cdmImpedanceSqM1_pos LdPrime p.Lq p.r p.Re p.Le
      (by norm_num [p, benchmarkParams_def, LdPrime]) (by norm_num [p, benchmarkParams_def])
  have he11 : 0 < e11 p.Ld LdPrime p.Lq p.r p.Re p.Le :=
    e11_pos p.Ld LdPrime p.Lq p.r p.Re p.Le
      (by norm_num [p, benchmarkParams_def, LdPrime])
      (by norm_num [p, benchmarkParams_def, LdPrime]) (by norm_num [p, benchmarkParams_def])
  have hk : Real.sqrt (3 / 2) ≠ 0 := by positivity
  have he15_eq : e15 p.rF p.omegaR p.k p.MF = 0.000742 / 1.55 := by
    dsimp only [p]
    rw [e15_def, benchmarkParams_def]; dsimp only; rw [one_mul, mul_div_cancel₀ _ hk]
  have he15_pos : 0 < e15 p.rF p.omegaR p.k p.MF := by rw [he15_eq]; norm_num
  exact ⟨hM1, hM1.ne', he11, he11.ne', he15_eq, he15_pos, he15_pos.ne'⟩

end Papers.arxiv_2502_10889

end
