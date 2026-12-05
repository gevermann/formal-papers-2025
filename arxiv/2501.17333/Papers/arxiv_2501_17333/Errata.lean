module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear
   Systems", arXiv:2501.17333, https://arxiv.org/abs/2501.17333. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17333.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Mathematical Counterexamples

Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 2)` and `Matrix (Fin 2) (Fin 2) ℝ`
demonstrating six discrepancies in `arXiv:2501.17333` under the paper's standing assumptions:

1. `erratum_theorem21_initial_time`: `\eqref{eq:TrackingPerformance1}` (Theorem 2.1) fails at
   `t = 0` when `x(0) ≠ xBar` and `δ = 0`.
2. `erratum_line539_timeVaryingP`: Line 539 (Theorem 4.2, `\label{theorem:NNControl}`) treats
   time-varying optimal Lyapunov matrices `P*(t)` and `P*(t+1)` as a single fixed matrix when
   applying `\eqref{eq:Constraint3}`, which can fail even on a controllable 2D linear system
   (`δ = 0`).
3. `erratum_indefinite_triangle_inequality`: Line 526 (`\eqref{eq:DVNN2}`) applies the vector
   triangle inequality `‖z₁ + z₂‖_Q ≤ ‖z₁‖_Q + ‖z₂‖_Q` for `‖z‖_Q = √|zᵀ Q z|` (defined for
   arbitrary `Q ∈ ℝ^{n × n}` at line 104) to `Q = P*(t+1) + ΔP(t+1)` without assuming `Q ⪰ 0`,
   which fails when `Q` is indefinite (`Q = diag(1, -1)`).
4. `erratum_theorem42_ball_not_invariant`: Theorem 4.2 (`\label{theorem:NNControl}`) claims
   the Euclidean ball `Φ = {x | ‖x - xBar‖ ≤ σ}` is positively invariant, whereas only Lyapunov
   sublevel sets are invariant (`‖x(t+1)‖` can exceed `σ` in one step even when `Δu = ΔP = 0`).
5. `erratum_remark43_sigma_lower_bound`: Remark 4.3 (lines 579–581, distinct from Remark 4.4 at
   lines 583–585) claims `σ` in `\eqref{eq:sigma}` can be made arbitrarily small by increasing `θ`,
   whereas feasibility of `\eqref{eq:Constraint3}` at any `x ≠ xBar` forces `θ ≤ √(λ_max(P))`,
   giving `3 δ ≤ 3 √(λ̄_P) δ / θ`.
6. `erratum_open_posDef_argmin_unattained`: Minimizing `J(x, r, u, P)` over the open cone
   `P ≻ 0` in `\eqref{eq:OptimizationProblemMain}` need not attain its infimum (`inf J = 7.24`
   approached as `P₂₂ → 0⁺`, never attained).

## Main declarations

* `erratum_theorem21_initial_time`
* `erratum_line539_timeVaryingP`
* `erratum_indefinite_triangle_inequality`
* `erratum_theorem42_ball_not_invariant`
* `erratum_remark43_sigma_lower_bound`
* `erratum_open_posDef_argmin_unattained`

## Source correspondence

* `paper.tex`:
  - Section 1 (`Notation`, line 104) & Section 4 (`\eqref{eq:DVNN2}`, line 526):
    `erratum_indefinite_triangle_inequality`.
  - Section 2 (`\eqref{eq:OptimizationProblemMain}`, `\eqref{eq:TrackingPerformance1}`, lines
    149–221): `erratum_theorem21_initial_time`, `erratum_open_posDef_argmin_unattained`.
  - Section 4 (Theorem 4.2 / `\label{theorem:NNControl}`, line 539, Remark 4.3 at lines 579–581):
    `erratum_line539_timeVaryingP`, `erratum_theorem42_ball_not_invariant`,
    `erratum_remark43_sigma_lower_bound`.

## Formalization notes

* All six items are documented with mathematical explanations and repairs in
  `Papers/arxiv_2501_17333/README.md#formalization-notes`.
-/

public section

open Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_17333

/-! ### Private Euclidean and Matrix Helpers -/

section Helpers

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private noncomputable def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![a]

@[simp]
private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

@[simp]
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

@[simp]
private lemma vec1_zero (a : ℝ) : vec1 a 0 = a := rfl

private lemma eq_vec2 (x : EuclideanSpace ℝ (Fin 2)) : x = vec2 (x 0) (x 1) := by
  ext i
  fin_cases i <;> rfl

private lemma eq_vec1 (u : EuclideanSpace ℝ (Fin 1)) : u = vec1 (u 0) := by
  ext i
  fin_cases i
  rfl

private lemma norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_vec2_eq_sqrt (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 a b)), norm_vec2_sq]

private lemma toEuclideanLin_vec2 (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    M.toEuclideanLin (vec2 a b) =
      vec2 (M 0 0 * a + M 0 1 * b) (M 1 0 * a + M 1 1 * b) := by
  ext i
  fin_cases i <;>
    simp [vec2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

private lemma toEuclideanLin_fin21 (B : Matrix (Fin 2) (Fin 1) ℝ) (u : ℝ) :
    B.toEuclideanLin (vec1 u) = vec2 (B 0 0 * u) (B 1 0 * u) := by
  ext i
  fin_cases i <;>
    simp [vec1, vec2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_vec2_toEuclideanLin (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    ⟪vec2 a b, M.toEuclideanLin (vec2 a b)⟫_ℝ =
      a * (M 0 0 * a + M 0 1 * b) + b * (M 1 0 * a + M 1 1 * b) := by
  rw [toEuclideanLin_vec2, PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2, mul_comm]

private lemma absWeightedNorm_vec2 (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    absWeightedNorm M (vec2 a b) =
      Real.sqrt |a * (M 0 0 * a + M 0 1 * b) + b * (M 1 0 * a + M 1 1 * b)| := by
  rw [absWeightedNorm_def, inner_vec2_toEuclideanLin]

private lemma absWeightedNorm_diagonal2 (d₀ d₁ a b : ℝ) :
    absWeightedNorm (Matrix.diagonal ![d₀, d₁]) (vec2 a b) =
      Real.sqrt |d₀ * a ^ 2 + d₁ * b ^ 2| := by
  rw [absWeightedNorm_vec2]
  congr 1
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one,
    Matrix.diagonal_apply_ne (![d₀, d₁] : Fin 2 → ℝ) (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne (![d₀, d₁] : Fin 2 → ℝ) (by decide : (1 : Fin 2) ≠ 0)]
  ring

private lemma absWeightedNorm_vec1 (Q : Matrix (Fin 1) (Fin 1) ℝ) (u : ℝ) :
    absWeightedNorm Q (vec1 u) = Real.sqrt |u * (Q 0 0 * u)| := by
  rw [absWeightedNorm_def, PiLp.inner_apply, Fin.sum_univ_one]
  simp [vec1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma posDef_diagonal2 {d₀ d₁ : ℝ} (h₀ : 0 < d₀) (h₁ : 0 < d₁) :
    (Matrix.diagonal ![d₀, d₁]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp [h₀, h₁]

private lemma le_diagonal2_of_posDef {c d₀ d₁ : ℝ} (hd₀ : c ≤ d₀) (hd₁ : c ≤ d₁) :
    c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Matrix.diagonal ![d₀, d₁] := by
  rw [Matrix.le_iff]
  have hdiag :
      Matrix.diagonal ![d₀, d₁] - c • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![d₀ - c, d₁ - c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [sub_nonneg.mpr hd₀, sub_nonneg.mpr hd₁]

private lemma posDef_of_smul_one_le {n : ℕ} {c : ℝ} (hc : 0 < c) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P) : P.PosDef := by
  have hc1 : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hc1 (Matrix.le_iff.mp hP)

private lemma linearizedA_const_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedA (fun z ↦ A.toEuclideanLin z + c) x = A := by
  have hfun : (fun z ↦ A.toEuclideanLin z + c) =
      (fun z ↦ c + (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) z) := by
    funext z
    rw [add_comm]
    rfl
  have hfd : fderiv ℝ (fun z ↦ c + (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) z) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A := by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  rw [linearizedA_def, hfun, hfd, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

private lemma linearizedA_linear {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearizedA (fun z ↦ A.toEuclideanLin z) x = A := by
  have h := linearizedA_const_mul A 0 x
  simpa only [add_zero] using h

private lemma isStabilizable_fin2_of_sq_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ)
    (hsq : (A - B * K) ^ 2 = 0) : Matrix.IsStabilizable A B := by
  rw [Matrix.isStabilizable_iff]
  refine ⟨K, IsNilpotent.isSchurStable ⟨2, hsq⟩⟩

end Helpers

/-! ### Counterexample 1: Theorem 2.1 Fails at Initial Time `t = 0` -/

/-- **Counterexample 1 (`\eqref{eq:TrackingPerformance1}`, Theorem 2.1)**:
Even on a controllable 2D linear system with zero linearization error (`δ = 0`) and exact
steady-state reference `xBar = 0`, at `t = 0` we have `x(0) = x₀`, so for `x₀ = (1, 0)` and
`θ = 1` the bound `‖x(0) - xBar‖ ≤ 3 √(λ̄_P) δ / θ = 0` fails (`1 > 0`). -/
theorem erratum_theorem21_initial_time :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ B
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    let θ : ℝ := 1
    let δ : ℝ := 0
    (∀ x, Matrix.IsStabilizable (linearizedA f x) (g x)) ∧
    (∀ x, f x - (linearizedA f x).toEuclideanLin x = 0) ∧
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin 1)) (lamMax : ℝ),
      3 * Real.sqrt lamMax * δ / θ < ‖closedLoopTraj f g x₀ u 0 - xBar‖ := by
  dsimp only
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun u lamMax ↦ ?_⟩
  · rw [linearizedA_linear]
    exact (Matrix.isSchurStable_smul_one (by norm_num : |(1 / 2 : ℝ)| < 1)).isStabilizable _
  · rw [linearizedA_linear, sub_self]
  · rw [closedLoopTraj_zero, sub_zero]
    change 3 * Real.sqrt lamMax * 0 / 1 < ‖vec2 1 0‖
    have hnorm : ‖vec2 1 0‖ = 1 := by
      rw [norm_vec2_eq_sqrt, show (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hnorm]
    norm_num

/-! ### Counterexample 2: Time-Varying `P*(t)` vs. `P*(t+1)` in Line 539 -/

/-- **Counterexample 2 (Section 4, Proof of Theorem 4.2, line 539)**:
In `\eqref{eq:Constraint3}`, the contraction inequality at time `t` uses a single matrix `P*(t)`:
`‖x⁺ - xBar‖_{P*(t)} - ‖x(t) - xBar‖_{P*(t)} ≤ -θ ‖x(t) - xBar‖`.
Line 539 instead substitutes `P*(t+1)` into the first term (`‖x⁺ - xBar‖_{P*(t+1)} -
‖x(t) - xBar‖_{P*(t)} ≤ 3 √(λ̄_P) δ - θ ‖x(t) - xBar‖`). Even on a controllable 2D linear
system (`δ = 0`, `Δu = ΔP = 0`) restricted to the closed PSD cone `PSet = {P | (1/100) • 1 ≤ P}`,
successive optimal matrices `P₀*` and `P₁*` can rescale between steps so that
`‖x(1)‖_{P₁*} - ‖x(0)‖_{P₀*} > 90 > -2 = 3 √(λ̄_P) δ - θ ‖x(0)‖`. -/
theorem erratum_line539_timeVaryingP :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1000], ![9 / 10, 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ B
    let Qx : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Qu : Matrix (Fin 1) (Fin 1) ℝ := (10 ^ 8 : ℝ) • 1
    let θ : ℝ := 1
    let PSet : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      {P : Matrix (Fin 2) (Fin 2) ℝ | (1 / 100 : ℝ) • 1 ≤ P}
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    (∀ x, Matrix.IsStabilizable (linearizedA f x) (g x)) ∧
    (∀ x, f x - (linearizedA f x).toEuclideanLin x = 0) ∧
    ∀ u₀ P₀ u₁ P₁ lamMax,
      IsOneStepOptimalOn f g Qx Qu θ PSet x₀ 0 0 u₀ P₀ →
      let x₁ := closedLoopStep f g x₀ u₀
      IsOneStepOptimalOn f g Qx Qu θ PSet x₁ 0 0 u₁ P₁ →
      3 * Real.sqrt lamMax * 0 - θ * ‖x₀ - 0‖ <
        absWeightedNorm P₁ (x₁ - 0) - absWeightedNorm P₀ (x₀ - 0) := by
  dsimp only
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun u₀ P₀ u₁ P₁ lamMax hopt₀ hopt₁ ↦ ?_⟩
  · rw [linearizedA_linear]
    refine isStabilizable_fin2_of_sq_eq_zero _ _ (Matrix.of ![![0, 1000]]) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [linearizedA_linear, sub_self]
  · set x₁ : EuclideanSpace ℝ (Fin 2) := closedLoopStep
      (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
      (fun _ ↦ Matrix.of ![![1], ![0]]) (vec2 2 0) u₀
    change IsOneStepOptimalOn _ _ _ _ _ _ (vec2 2 0) 0 0 u₀ P₀ at hopt₀
    change IsOneStepOptimalOn _ _ _ _ _ _ x₁ 0 0 u₁ P₁ at hopt₁
    have hx₀_norm : ‖vec2 2 0 - 0‖ = 2 := by
      rw [sub_zero, norm_vec2_eq_sqrt, show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hstep_eval : ∀ (a b u : ℝ),
        oneStepState (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
          (fun _ ↦ Matrix.of ![![1], ![0]]) (vec2 a b) (vec1 u) =
          vec2 (1000 * b + u) ((9 / 10 : ℝ) * a) := by
      intro a b u
      rw [oneStepState_def, linearizedA_linear, toEuclideanLin_vec2, toEuclideanLin_fin21]
      ext i
      fin_cases i <;> simp [vec2]
    have hx₁_eq : x₁ = vec2 (u₀ 0) (9 / 5 : ℝ) := by
      dsimp only [x₁]
      rw [eq_vec1 u₀, closedLoopStep_def, toEuclideanLin_vec2, toEuclideanLin_fin21]
      ext i
      fin_cases i
      · simp [vec2]
      · simp [vec2]; ring
    -- Step 1: Candidate `(0, diag(2, 1/100))` at `x₀` bounds `V(x₀, 0, P₀) ≤ 4` and `|u₀ 0| < 1`.
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 100]
    have hQ₀_mem : Q₀ ∈ {P : Matrix (Fin 2) (Fin 2) ℝ | (1 / 100 : ℝ) • 1 ≤ P} :=
      le_diagonal2_of_posDef (by norm_num) (by norm_num)
    have hQ₀_feas : IsOneStepFeasible
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 (vec2 2 0) 0 0 Q₀ := by
      refine ⟨posDef_diagonal2 (by norm_num) (by norm_num), ?_⟩
      have hzero1 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := eq_vec1 0
      rw [hzero1, hstep_eval, hx₀_norm, lyapunovV_def, lyapunovV_def, sub_zero, sub_zero]
      dsimp only [Q₀]
      rw [absWeightedNorm_diagonal2, absWeightedNorm_diagonal2]
      have h1 : Real.sqrt |(2 : ℝ) * (1000 * 0 + 0) ^ 2 +
          (1 / 100 : ℝ) * ((9 / 10 : ℝ) * 2) ^ 2| = 9 / 50 := by
        rw [abs_of_nonneg (by norm_num),
          show (2 : ℝ) * (1000 * 0 + 0) ^ 2 + (1 / 100 : ℝ) * ((9 / 10 : ℝ) * 2) ^ 2 =
            (9 / 50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2_eq : Real.sqrt |(2 : ℝ) * 2 ^ 2 + (1 / 100 : ℝ) * 0 ^ 2| = Real.sqrt 8 := by
        congr 1; norm_num
      have h2_ge : (5 / 2 : ℝ) ≤ Real.sqrt 8 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [h1, h2_eq]
      linarith
    have hcost₀_le : oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 ((10 ^ 8 : ℝ) • 1) (vec2 2 0) 0 0 u₀ P₀ ≤
        oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 ((10 ^ 8 : ℝ) • 1) (vec2 2 0) 0 0 0 Q₀ :=
      hopt₀.2.2 0 Q₀ hQ₀_mem hQ₀_feas
    have hcost₀_cand : oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 ((10 ^ 8 : ℝ) • 1) (vec2 2 0) 0 0 0 Q₀ =
        281 / 25 := by
      have hzero1 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := eq_vec1 0
      rw [oneStepCost_def, hzero1, hstep_eval, sub_zero, sub_self, absWeightedNorm_one,
        norm_vec2_sq, absWeightedNorm_zero, lyapunovV_def, sub_zero]
      dsimp only [Q₀]
      rw [absWeightedNorm_diagonal2, abs_of_nonneg (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hV₀_sq : lyapunovV (vec2 2 0) 0 P₀ ^ 2 ≤ 281 / 25 := by
      have h := hcost₀_le
      rw [oneStepCost_def, hcost₀_cand] at h
      generalize absWeightedNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (oneStepState (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
            (fun _ ↦ Matrix.of ![![1], ![0]]) (vec2 2 0) u₀ - 0) = t1 at h
      generalize absWeightedNorm _ (u₀ - 0) = t2 at h
      have h1 : 0 ≤ t1 ^ 2 := sq_nonneg t1
      have h2 : 0 ≤ t2 ^ 2 := sq_nonneg t2
      linarith
    have hV₀_le : absWeightedNorm P₀ (vec2 2 0 - 0) ≤ 4 := by
      rw [← lyapunovV_def]
      nlinarith [lyapunovV_nonneg (vec2 2 0) 0 P₀]
    have hu₀_sq : 10 ^ 8 * u₀ 0 ^ 2 ≤ 281 / 25 := by
      have h := hcost₀_le
      rw [oneStepCost_def, hcost₀_cand, eq_vec1 u₀] at h
      simp only [sub_zero] at h
      rw [absWeightedNorm_vec1] at h
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
      have habs : |u₀ 0 * (10 ^ 8 * u₀ 0)| = 10 ^ 8 * u₀ 0 ^ 2 := by
        rw [show u₀ 0 * (10 ^ 8 * u₀ 0) = 10 ^ 8 * u₀ 0 ^ 2 by ring,
          abs_of_nonneg (by positivity)]
      rw [habs, Real.sq_sqrt (by positivity)] at h
      have h1 : 0 ≤ absWeightedNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (oneStepState (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
            (fun _ ↦ Matrix.of ![![1], ![0]]) (vec2 2 0) (vec1 (u₀ 0))) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ lyapunovV (vec2 2 0) 0 P₀ ^ 2 := sq_nonneg _
      linarith
    have hu₀_abs : |u₀ 0| < 1 := by
      have hsq : u₀ 0 ^ 2 < 1 := by linarith
      nlinarith [sq_abs (u₀ 0), abs_nonneg (u₀ 0)]
    -- Step 2: Candidate `(0, diag(1/100, 14400))` at `x₁` forces `lyapunovV x₁ 0 P₁ > 100`.
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 100, 14400]
    have hQ₁_mem : Q₁ ∈ {P : Matrix (Fin 2) (Fin 2) ℝ | (1 / 100 : ℝ) • 1 ≤ P} :=
      le_diagonal2_of_posDef (by norm_num) (by norm_num)
    have hQ₁_feas : IsOneStepFeasible
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 x₁ 0 0 Q₁ := by
      refine ⟨posDef_diagonal2 (by norm_num) (by norm_num), ?_⟩
      have hzero1 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := eq_vec1 0
      rw [hx₁_eq, hzero1, hstep_eval, lyapunovV_def, lyapunovV_def,
        sub_zero, sub_zero, norm_vec2_eq_sqrt]
      dsimp only [Q₁]
      rw [absWeightedNorm_diagonal2, absWeightedNorm_diagonal2]
      have hu₀_sq1 : u₀ 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (u₀ 0)]
      have hlhs : Real.sqrt |(1 / 100 : ℝ) * (1000 * (9 / 5) + 0) ^ 2 +
          14400 * ((9 / 10 : ℝ) * u₀ 0) ^ 2| ≤ 212 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 212)]
        apply Real.sqrt_le_sqrt
        rw [abs_of_nonneg (by positivity)]
        linarith
      have hrhs : 216 ≤ Real.sqrt |(1 / 100 : ℝ) * u₀ 0 ^ 2 + 14400 * (9 / 5 : ℝ) ^ 2| := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 216)]
        apply Real.sqrt_le_sqrt
        rw [abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (u₀ 0)]
      have hnorm_le : Real.sqrt (u₀ 0 ^ 2 + (9 / 5 : ℝ) ^ 2) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
    have hcost₁_le : oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 ((10 ^ 8 : ℝ) • 1) x₁ 0 0 u₁ P₁ ≤
        oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 ((10 ^ 8 : ℝ) • 1) x₁ 0 0 0 Q₁ :=
      hopt₁.2.2 0 Q₁ hQ₁_mem hQ₁_feas
    have hcost₁_cand : oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 ((10 ^ 8 : ℝ) • 1) x₁ 0 0 0 Q₁ ≤
        3300000 := by
      have hzero1 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := eq_vec1 0
      rw [oneStepCost_def, hx₁_eq, hzero1, hstep_eval, sub_zero, sub_self, absWeightedNorm_one,
        norm_vec2_sq, absWeightedNorm_zero, lyapunovV_def, sub_zero]
      dsimp only [Q₁]
      rw [absWeightedNorm_diagonal2, abs_of_nonneg (by positivity), Real.sq_sqrt (by positivity)]
      have hu₀_sq1 : u₀ 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (u₀ 0)]
      linarith
    have hu₁_sq : 10 ^ 8 * u₁ 0 ^ 2 ≤ 3300000 := by
      have h := hcost₁_le.trans hcost₁_cand
      rw [oneStepCost_def, eq_vec1 u₁] at h
      simp only [sub_zero] at h
      rw [absWeightedNorm_vec1] at h
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
      have habs : |u₁ 0 * (10 ^ 8 * u₁ 0)| = 10 ^ 8 * u₁ 0 ^ 2 := by
        rw [show u₁ 0 * (10 ^ 8 * u₁ 0) = 10 ^ 8 * u₁ 0 ^ 2 by ring,
          abs_of_nonneg (by positivity)]
      rw [habs, Real.sq_sqrt (by positivity)] at h
      have h1 : 0 ≤ absWeightedNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (oneStepState (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
            (fun _ ↦ Matrix.of ![![1], ![0]]) x₁ (vec1 (u₁ 0))) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ lyapunovV x₁ 0 P₁ ^ 2 := sq_nonneg _
      linarith
    have hu₁_abs : |u₁ 0| < 1 := by
      have hsq : u₁ 0 ^ 2 < 1 := by linarith
      nlinarith [sq_abs (u₁ 0), abs_nonneg (u₁ 0)]
    have hP₁_pos : P₁.PosDef := posDef_of_smul_one_le (by norm_num) hopt₁.1
    have hstep₁_norm_sq : 1000000 < ‖oneStepState
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) x₁ u₁‖ ^ 2 := by
      rw [hx₁_eq, eq_vec1 u₁, hstep_eval, norm_vec2_sq]
      have habs : |u₁ 0| < 1 := hu₁_abs
      rw [abs_lt] at habs
      nlinarith [sq_nonneg ((9 / 10 : ℝ) * u₀ 0)]
    have hV₁_next_sq : 10000 < lyapunovV (oneStepState
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) x₁ u₁) 0 P₁ ^ 2 := by
      rw [lyapunovV_def, sub_zero,
        absWeightedNorm_eq_weightedNorm_of_posSemidef hP₁_pos.posSemidef]
      have hlo := (Matrix.smul_one_le_iff_forall_le_weightedNorm_sq hP₁_pos.posSemidef).mp
        hopt₁.1 (oneStepState
          (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
          (fun _ ↦ Matrix.of ![![1], ![0]]) x₁ u₁)
      linarith
    have hV₁_next_gt : 100 < lyapunovV (oneStepState
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) x₁ u₁) 0 P₁ := by
      nlinarith [lyapunovV_nonneg (oneStepState
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) x₁ u₁) 0 P₁]
    have hV₁_gt : 100 < absWeightedNorm P₁ (x₁ - 0) := by
      rw [← lyapunovV_def]
      have hfeas₁ := hopt₁.2.1.2
      have hnorm₁_nn : 0 ≤ ‖x₁ - 0‖ := norm_nonneg _
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt lamMax := Real.sqrt_nonneg lamMax
    change 3 * Real.sqrt lamMax * 0 - 1 * ‖vec2 2 0 - 0‖ <
      absWeightedNorm P₁ (x₁ - 0) - absWeightedNorm P₀ (vec2 2 0 - 0)
    linarith

/-! ### Counterexample 3: Unconstrained Vector Triangle Inequality in `\eqref{eq:DVNN2}` -/

/-- **Counterexample 3 (Section 4, line 526 / `\eqref{eq:DVNN2}`; Section 1, line 104)**:
Line 526 applies the vector triangle inequality `‖z₁ + z₂‖_Q ≤ ‖z₁‖_Q + ‖z₂‖_Q` for
`‖z‖_Q = √|zᵀ Q z|` (defined for arbitrary `Q ∈ ℝ^{n × n}` at line 104) to
`Q = P*(t+1) + ΔP(t+1)` without assuming `Q ⪰ 0`. For the indefinite matrix `Q = diag(1, -1)`
and `z₁ = (1, 1)`, `z₂ = (1, -1)`, we have `‖z₁‖_Q = ‖z₂‖_Q = 0` while
`‖z₁ + z₂‖_Q = ‖(2, 0)‖_Q = 2`. -/
theorem erratum_indefinite_triangle_inequality :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    absWeightedNorm Q z₁ + absWeightedNorm Q z₂ < absWeightedNorm Q (z₁ + z₂) := by
  dsimp only
  change absWeightedNorm (Matrix.diagonal ![1, -1]) (vec2 1 1) +
      absWeightedNorm (Matrix.diagonal ![1, -1]) (vec2 1 (-1)) <
    absWeightedNorm (Matrix.diagonal ![1, -1]) (vec2 1 1 + vec2 1 (-1))
  have hsum : vec2 1 1 + vec2 1 (-1) = vec2 2 0 := by
    ext i
    fin_cases i
    · simp [vec2]; norm_num
    · simp [vec2]
  rw [hsum, absWeightedNorm_diagonal2, absWeightedNorm_diagonal2, absWeightedNorm_diagonal2]
  have h1 : |(1 : ℝ) * 1 ^ 2 + (-1) * 1 ^ 2| = 0 := by norm_num
  have h2 : |(1 : ℝ) * 1 ^ 2 + (-1) * (-1) ^ 2| = 0 := by norm_num
  have h3 : |(1 : ℝ) * 2 ^ 2 + (-1) * 0 ^ 2| = 4 := by norm_num
  rw [h1, h2, h3, Real.sqrt_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### Counterexample 4: Euclidean Ball `Φ` in Theorem 4.2 Is Not Positively Invariant -/

/-- **Counterexample 4 (Section 4, Theorem 4.2 / `\label{theorem:NNControl}`)**:
Theorem 4.2 claims that for sufficiently large `θ`, the Euclidean ball
`Φ = {x | ‖x - xBar‖ ≤ σ}` is positively invariant. On the controllable 2D nilpotent affine
system `f(x) = (5 x₂, δ₀)ᵀ`, `g(x) = (0, 1)ᵀ`, `xBar = 0`, `uBar = (-δ₀)` (`δ₀ > 0`), for
**every** `σ > 0`, **every** `θ > 0`, and **every** control `u`, the point `x₀ = (0, σ) ∈ Φ`
maps in one step to `f(x₀) + g(x₀) u = (5 σ, δ₀ + u₀)` of Euclidean norm `≥ 5 σ > σ`, even
though `P = diag(1, (5 + θ)^2)` certifies strict Lyapunov contraction at `x₀`. -/
theorem erratum_theorem42_ball_not_invariant {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![5 * x 1, δ₀]
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of ![![0], ![1]]
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun x _ ↦ x
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    let uBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-δ₀]
    IsSteadyStatePair f g h 0 xBar uBar ∧
    (∀ x, Matrix.IsStabilizable (linearizedA f x) (g x)) ∧
    (∀ x, ‖f x - (linearizedA f x).toEuclideanLin x‖ = δ₀) ∧
    ∀ {σ θ : ℝ}, 0 < σ → 0 < θ →
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, σ]
      let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (5 + θ) ^ 2]
      ‖x₀ - xBar‖ ≤ σ ∧
      IsOneStepFeasible f g θ x₀ xBar 0 P ∧
      ∀ u : EuclideanSpace ℝ (Fin 1), σ < ‖closedLoopStep f g x₀ u - xBar‖ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 5], ![0, 0]]
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![5 * x 1, δ₀] : EuclideanSpace ℝ (Fin 2))) =
      (fun x ↦ A.toEuclideanLin x + vec2 0 δ₀) := by
    funext x
    rw [eq_vec2 x, toEuclideanLin_vec2]
    ext i
    fin_cases i <;> simp [A, vec2]
  have hlin : ∀ x,
      linearizedA (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![5 * z 1, δ₀] : EuclideanSpace ℝ (Fin 2))) x = A := by
    intro x
    rw [hf_eq]
    exact linearizedA_const_mul A (vec2 0 δ₀) x
  refine ⟨⟨?_, rfl⟩, fun x ↦ ?_, fun x ↦ ?_, fun {σ θ} hσ hθ ↦ ?_⟩
  · change 0 = vec2 (5 * (0 : EuclideanSpace ℝ (Fin 2)) 1) δ₀ +
      (Matrix.of ![![0], ![1]]).toEuclideanLin (vec1 (-δ₀))
    rw [toEuclideanLin_fin21]
    ext i
    fin_cases i <;> simp [vec2]
  · rw [hlin x]
    refine isStabilizable_fin2_of_sq_eq_zero _ _ 0 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hlin x]
    have hfx : (WithLp.toLp 2 ![5 * x 1, δ₀] : EuclideanSpace ℝ (Fin 2)) =
        A.toEuclideanLin x + vec2 0 δ₀ := congrFun hf_eq x
    rw [hfx, add_sub_cancel_left, norm_vec2_eq_sqrt]
    have h0 : (0 : ℝ) ^ 2 + δ₀ ^ 2 = δ₀ ^ 2 := by ring
    rw [h0, Real.sqrt_sq hδ₀.le]
  · change ‖vec2 0 σ - 0‖ ≤ σ ∧
      IsOneStepFeasible _ _ θ (vec2 0 σ) 0 0 (Matrix.diagonal ![1, (5 + θ) ^ 2]) ∧
      ∀ u : EuclideanSpace ℝ (Fin 1), σ < ‖closedLoopStep _ _ (vec2 0 σ) u - 0‖
    refine ⟨?_, ?_, fun u ↦ ?_⟩
    · rw [sub_zero, norm_vec2_eq_sqrt]
      have h0 : (0 : ℝ) ^ 2 + σ ^ 2 = σ ^ 2 := by ring
      rw [h0, Real.sqrt_sq hσ.le]
    · refine ⟨posDef_diagonal2 zero_lt_one (by positivity), ?_⟩
      have hzero1 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := eq_vec1 0
      rw [oneStepState_def, hlin (vec2 0 σ), hzero1, toEuclideanLin_vec2, toEuclideanLin_fin21,
        lyapunovV_def, lyapunovV_def, sub_zero, sub_zero, norm_vec2_eq_sqrt]
      have hvec : vec2 (A 0 0 * 0 + A 0 1 * σ) (A 1 0 * 0 + A 1 1 * σ) +
          vec2 (Matrix.of ![![0], ![1]] 0 0 * 0) (Matrix.of ![![0], ![1]] 1 0 * 0) =
          vec2 (5 * σ) 0 := by
        ext i
        fin_cases i <;> simp [A, vec2]
      rw [hvec, absWeightedNorm_diagonal2, absWeightedNorm_diagonal2]
      have h1 : Real.sqrt |(1 : ℝ) * (5 * σ) ^ 2 + (5 + θ) ^ 2 * 0 ^ 2| = 5 * σ := by
        rw [abs_of_nonneg (by positivity),
          show (1 : ℝ) * (5 * σ) ^ 2 + (5 + θ) ^ 2 * 0 ^ 2 = (5 * σ) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      have h2 : Real.sqrt |(1 : ℝ) * 0 ^ 2 + (5 + θ) ^ 2 * σ ^ 2| = (5 + θ) * σ := by
        rw [abs_of_nonneg (by positivity),
          show (1 : ℝ) * 0 ^ 2 + (5 + θ) ^ 2 * σ ^ 2 = ((5 + θ) * σ) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      have h3 : Real.sqrt (0 ^ 2 + σ ^ 2) = σ := by
        rw [show (0 : ℝ) ^ 2 + σ ^ 2 = σ ^ 2 by ring, Real.sqrt_sq hσ.le]
      rw [h1, h2, h3]
      linarith
    · rw [sub_zero, closedLoopStep_def, eq_vec1 u, toEuclideanLin_fin21]
      have hstep : (WithLp.toLp 2 ![5 * (vec2 0 σ) 1, δ₀] : EuclideanSpace ℝ (Fin 2)) +
          vec2 (Matrix.of ![![0], ![1]] 0 0 * u 0) (Matrix.of ![![0], ![1]] 1 0 * u 0) =
          vec2 (5 * σ) (δ₀ + u 0) := by
        ext i
        fin_cases i <;> simp [vec2]
      rw [hstep, norm_vec2_eq_sqrt]
      have h5 : 5 * σ ≤ Real.sqrt ((5 * σ) ^ 2 + (δ₀ + u 0) ^ 2) := by
        calc 5 * σ = Real.sqrt ((5 * σ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((5 * σ) ^ 2 + (δ₀ + u 0) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ₀ + u 0)])
      linarith

/-! ### Counterexample 5: Feasibility Forces `θ ≤ √(λ_max(P))` in Remark 4.3 -/

/-- **Counterexample 5 (Section 4, Remark 4.3 at lines 579–581)**:
Remark 4.3 claims that `σ` in `\eqref{eq:sigma}` can be made arbitrarily small by increasing `θ`.
However, `\eqref{eq:Constraint3}` at any state `x ≠ xBar` implies
`θ ‖x - xBar‖ ≤ ‖x - xBar‖_P - ‖x⁺ - xBar‖_P ≤ ‖x - xBar‖_P ≤ √(λ_max(P)) ‖x - xBar‖`,
so `θ ≤ √(λ_max(P))` and therefore `3 δ ≤ 3 √(λ̄_P) δ / θ` whenever `0 ≤ δ` and
`λ_max(P) ≤ λ̄_P`. -/
theorem erratum_remark43_sigma_lower_bound {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {θ : ℝ} (hθ : 0 < θ) {x xBar : EuclideanSpace ℝ (Fin n)} (hx : x ≠ xBar)
    {u : EuclideanSpace ℝ (Fin q)} {P : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsOneStepFeasible f g θ x xBar u P) :
    θ ≤ Real.sqrt hfeas.1.isHermitian.maxEigenvalue ∧
      ∀ {lamMax δ : ℝ}, hfeas.1.isHermitian.maxEigenvalue ≤ lamMax → 0 ≤ δ →
        3 * δ ≤ 3 * Real.sqrt lamMax * δ / θ := by
  have hnorm_pos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hV_next : 0 ≤ lyapunovV (oneStepState f g x u) xBar P := lyapunovV_nonneg _ _ _
  have hV_le : lyapunovV x xBar P ≤ Real.sqrt hfeas.1.isHermitian.maxEigenvalue * ‖x - xBar‖ :=
    absWeightedNorm_le_sqrt_maxEigenvalue_mul_norm hfeas.1.posSemidef (x - xBar)
  have hmul : θ * ‖x - xBar‖ ≤ Real.sqrt hfeas.1.isHermitian.maxEigenvalue * ‖x - xBar‖ := by
    have hc := hfeas.2
    linarith
  have hθ_le : θ ≤ Real.sqrt hfeas.1.isHermitian.maxEigenvalue :=
    le_of_mul_le_mul_right hmul hnorm_pos
  refine ⟨hθ_le, fun {lamMax δ} hlam hδ ↦ ?_⟩
  have hθ_le_lam : θ ≤ Real.sqrt lamMax := hθ_le.trans (Real.sqrt_le_sqrt hlam)
  rw [le_div_iff₀ hθ]
  have hprod : 3 * δ * θ ≤ 3 * δ * Real.sqrt lamMax :=
    mul_le_mul_of_nonneg_left hθ_le_lam (by positivity)
  linarith

/-! ### Counterexample 6: Infimum over Open Cone `P ≻ 0` Need Not Be Attained -/

/-- **Counterexample 6 (Section 2, `\eqref{eq:OptimizationProblemMain}`)**:
Optimizing `J(x, r, u, P)` over the open cone `P ≻ 0` (`\eqref{eq:Constraint2}`) can have an
unattained infimum. On the controllable 2D linear system `A = !![0, 1000; 9/10, 0]`,
`B = !![1; 0]`, `Qx = 1`, `Qu = 1`, `θ = 1` at `x₀ = (2, 0)`, every feasible `(u, P)` has
`7.24 < J(x₀, 0, u, P)` (since `x⁺ = (u₀, 9/5) ≠ 0` and `P ≻ 0` force `V(x⁺, 0, P) > 0`, hence
`V(x₀, 0, P) > 2`), while `u = 0`, `P(ε) = diag((1 + (9/10) √ε)^2, ε)` (`ε → 0⁺`) approaches
`7.24` arbitrarily closely. Thus `IsOneStepOptimal` admits no minimizer at `x₀`. -/
theorem erratum_open_posDef_argmin_unattained :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1000], ![9 / 10, 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ B
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    (∀ u P, IsOneStepFeasible f g 1 x₀ 0 u P →
      (181 / 25 : ℝ) < oneStepCost f g 1 1 x₀ 0 0 u P) ∧
    (∀ {η : ℝ}, 0 < η → ∃ u P, IsOneStepFeasible f g 1 x₀ 0 u P ∧
      oneStepCost f g 1 1 x₀ 0 0 u P < (181 / 25 : ℝ) + η) ∧
    (∀ uStar PStar, ¬IsOneStepOptimal f g 1 1 1 x₀ 0 0 uStar PStar) := by
  dsimp only
  have hstep_eval : ∀ (u : ℝ),
      oneStepState (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) (vec2 2 0) (vec1 u) = vec2 u (9 / 5 : ℝ) := by
    intro u
    rw [oneStepState_def, linearizedA_linear, toEuclideanLin_vec2, toEuclideanLin_fin21]
    ext i
    fin_cases i
    · simp [vec2]
    · simp [vec2]; norm_num
  have hx₀_norm : ‖vec2 2 0 - 0‖ = 2 := by
    rw [sub_zero, norm_vec2_eq_sqrt, show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlower : ∀ u P, IsOneStepFeasible
      (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
      (fun _ ↦ Matrix.of ![![1], ![0]]) 1 (vec2 2 0) 0 u P →
      (181 / 25 : ℝ) < oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 1 (vec2 2 0) 0 0 u P := by
    intro u P ⟨hP, hcon⟩
    set y : EuclideanSpace ℝ (Fin 2) := oneStepState
      (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
      (fun _ ↦ Matrix.of ![![1], ![0]]) (vec2 2 0) u
    have hxplus_ne : y ≠ 0 := by
      dsimp only [y]
      rw [eq_vec1 u, hstep_eval]
      intro hzero
      have h1 : (vec2 (u 0) (9 / 5 : ℝ)) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        congrFun (congrArg WithLp.ofLp hzero) 1
      simp only [vec2_one, PiLp.zero_apply] at h1
      norm_num at h1
    have hVplus_pos : 0 < lyapunovV y 0 P := by
      rw [lyapunovV_def, sub_zero, absWeightedNorm_eq_weightedNorm_of_posSemidef hP.posSemidef,
        Matrix.weightedNorm_def]
      refine Real.sqrt_pos.mpr ?_
      have hne_lp : y.ofLp ≠ 0 := by
        intro h0
        apply hxplus_ne
        change WithLp.toLp 2 y.ofLp = 0
        rw [h0]
        rfl
      have hpos := hP.dotProduct_mulVec_pos hne_lp
      have hy_eq : y = vec2 (y 0) (y 1) := eq_vec2 y
      rw [hy_eq, inner_vec2_toEuclideanLin]
      simpa only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm] using hpos
    have hV₀_gt : 2 < lyapunovV (vec2 2 0) 0 P := by
      rw [hx₀_norm] at hcon
      linarith
    have hV₀_sq : 4 < lyapunovV (vec2 2 0) 0 P ^ 2 := by
      nlinarith [lyapunovV_nonneg (vec2 2 0) 0 P]
    have hstate_sq : (81 / 25 : ℝ) ≤ absWeightedNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (y - 0) ^ 2 := by
      dsimp only [y]
      rw [eq_vec1 u, hstep_eval, sub_zero, absWeightedNorm_one, norm_vec2_sq]
      nlinarith [sq_nonneg (u 0)]
    rw [oneStepCost_def]
    have hu_sq : 0 ≤ absWeightedNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (u - 0) ^ 2 := sq_nonneg _
    linarith
  have hupper : ∀ {η : ℝ}, 0 < η → ∃ u P, IsOneStepFeasible
      (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
      (fun _ ↦ Matrix.of ![![1], ![0]]) 1 (vec2 2 0) 0 u P ∧
      oneStepCost
        (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
        (fun _ ↦ Matrix.of ![![1], ![0]]) 1 1 (vec2 2 0) 0 0 u P < (181 / 25 : ℝ) + η := by
    intro η hη
    let ε : ℝ := min 1 ((η / 40) ^ 2)
    have hε_pos : 0 < ε := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hsqrt_ε_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    have hsqrt_ε_le : Real.sqrt ε ≤ η / 40 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ η / 40)]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    let a : ℝ := 1 + (9 / 10 : ℝ) * Real.sqrt ε
    have ha_pos : 0 < a := by positivity
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a ^ 2, ε]
    refine ⟨0, P, ⟨posDef_diagonal2 (sq_pos_of_pos ha_pos) hε_pos, ?_⟩, ?_⟩
    · have hzero1 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := eq_vec1 0
      rw [hzero1, hstep_eval, hx₀_norm, lyapunovV_def, lyapunovV_def, sub_zero, sub_zero]
      dsimp only [P]
      rw [absWeightedNorm_diagonal2, absWeightedNorm_diagonal2]
      have h1 : Real.sqrt |(a ^ 2) * 0 ^ 2 + ε * (9 / 5 : ℝ) ^ 2| =
          (9 / 5 : ℝ) * Real.sqrt ε := by
        rw [abs_of_nonneg (by positivity),
          show (a ^ 2) * 0 ^ 2 + ε * (9 / 5 : ℝ) ^ 2 = (9 / 5 : ℝ) ^ 2 * ε by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have h2 : Real.sqrt |(a ^ 2) * 2 ^ 2 + ε * 0 ^ 2| = 2 * a := by
        rw [abs_of_nonneg (by positivity),
          show (a ^ 2) * 2 ^ 2 + ε * 0 ^ 2 = (2 * a) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [h1, h2]
      dsimp only [a]
      linarith
    · have hzero1 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := eq_vec1 0
      rw [oneStepCost_def, hzero1, hstep_eval, sub_zero, sub_self, absWeightedNorm_one,
        norm_vec2_sq, absWeightedNorm_zero, lyapunovV_def, sub_zero]
      dsimp only [P]
      rw [absWeightedNorm_diagonal2]
      have h2 : Real.sqrt |(a ^ 2) * 2 ^ 2 + ε * 0 ^ 2| = 2 * a := by
        rw [abs_of_nonneg (by positivity),
          show (a ^ 2) * 2 ^ 2 + ε * 0 ^ 2 = (2 * a) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [h2]
      have ha_sq : a ^ 2 = 1 + (9 / 5 : ℝ) * Real.sqrt ε + (81 / 100 : ℝ) * ε := by
        dsimp only [a]
        rw [add_sq, mul_pow, Real.sq_sqrt hε_pos.le]
        ring
      have hε_le_sqrt : ε ≤ Real.sqrt ε := by
        have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
        have hle1 : Real.sqrt ε ≤ 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hε_le_one
        nlinarith
      have h4a : 4 * a ^ 2 < 4 + η := by
        rw [ha_sq]
        linarith
      linarith
  change (∀ u P, IsOneStepFeasible _ _ 1 (vec2 2 0) 0 u P → _) ∧
    (∀ {η : ℝ}, 0 < η → ∃ u P, IsOneStepFeasible _ _ 1 (vec2 2 0) 0 u P ∧ _) ∧
    (∀ uStar PStar, ¬IsOneStepOptimal _ _ 1 1 1 (vec2 2 0) 0 0 uStar PStar)
  refine ⟨hlower, hupper, fun uStar PStar hopt ↦ ?_⟩
  have hgt := hlower uStar PStar hopt.1
  have hdiff : 0 < oneStepCost
      (fun z ↦ (Matrix.of ![![0, 1000], ![9 / 10, 0]]).toEuclideanLin z)
      (fun _ ↦ Matrix.of ![![1], ![0]]) 1 1 (vec2 2 0) 0 0 uStar PStar - (181 / 25 : ℝ) :=
    sub_pos.mpr hgt
  obtain ⟨u', P', hfeas', hlt'⟩ := hupper hdiff
  have hle' := hopt.2 u' P' hfeas'
  linarith

end Papers.arxiv_2501_17333
