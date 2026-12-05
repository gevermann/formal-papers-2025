module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mohebujjaman, Mengying Xiao, Cheng
   Zhang, "A simple-to-implement nonlinear preconditioning of Newton's method for solving the
   steady Navier-Stokes equations", arXiv:2501.08855, https://arxiv.org/abs/2501.08855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08855.Preliminaries

/-!
# Depth-One Anderson-Accelerated Picard–Newton Method (`m = 1`)

Under standard Lean axioms, this module formalizes Section 3.1 of Muhammad Mohebujjaman,
Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of Newton's
method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855`):
1. Algorithm `alg:aapn1`, Step 2 convex/residual equivalence, PRTX comparison, Anderson gain
   `aapn1Gain`, and concrete steps on `solenoidalH10Submodule Ω` and Galerkin subspaces `Vh`.
2. Bounded depth-one weights (`ass:aapn1`), Oseen–Picard bounds (`lemma:pic`), iterate bounds
   (`ass:ukbd`), `\eqref{aaukbd}`, `\eqref{eqn:haterr}`, and global stability at $\beta = 1$.
3. Quadratic defect and norm equivalence (`lemma10`) and Newton successive difference bounds
   (`lemma20`); Theorem `thm:aapn11` and concrete PDE specializations continue in
   `Papers.«arxiv-2501.08855».DepthOneConvergence`.

## Source correspondence

- Source: `AAPicardNewton_7_30_25.tex`, Section 3.1 (lines 387–667).
- `alg:aapn1` & PRTX: `aapn1ResidualVec`, `aapn1ResidualComb`, `aapn1HatUpdate`,
  `IsAAPicardNewtonDepthOneStep`, `IsAAPicardNewtonDepthOneTrajectory`, `aapn1Gain`,
  `IsPRTXDepthOneStep`, `solenoidalAAPicardNewtonDepthOneStep`,
  `galerkinAAPicardNewtonDepthOneStep`.
- `ass:aapn1`, `lemma:pic`, `ass:ukbd`, `stab1`: `HasBoundedDepthOneWeights`,
  `formNorm_uTilde_le_of_aapn1`, `formNorm_uTilde_sub_le_of_aapn1`, `HasBoundedIterates`,
  `formNorm_uHat_le_of_aapn1`, `formNorm_uHat_sub_le_of_aapn1`,
  `hasBoundedIterates_of_aapn1_beta_one`.
- `lemma10`, `lemma20`: `formNorm_oseenPicard_sub_newton_le`, `stepEquivRatio`,
  `aapnEquivRatio`, `formNorm_u_succ_sub_le_of_aapn1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08855

open Bornology Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 3.1a: Depth-One Algorithm, Step-2 Equivalence, Gain, and PRTX Comparison -/

section DepthOneAlgorithm

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Stepwise depth-$1$ residual combination
$(1 - \alpha)(\tilde{u}_{\mathrm{curr}} - u_{\mathrm{curr}}) +
\alpha(\tilde{u}_{\mathrm{prev}} - u_{\mathrm{prev}})$. -/
def aapn1ResidualVec (uPrev uCurr uTildePrev uTildeCurr : Vh) (α : ℝ) : Vh :=
  (1 - α) • (uTildeCurr - uCurr) + α • (uTildePrev - uPrev)

/-- Explicit formula unfolding `aapn1ResidualVec`. -/
lemma aapn1ResidualVec_def (uPrev uCurr uTildePrev uTildeCurr : Vh) (α : ℝ) :
    aapn1ResidualVec uPrev uCurr uTildePrev uTildeCurr α =
      (1 - α) • (uTildeCurr - uCurr) + α • (uTildePrev - uPrev) := by rfl

/-- Indexed depth-$1$ Anderson residual combination at index $k$:
$(1 - \alpha_k)(\tilde{u}_k - u_{k-1}) + \alpha_k(\tilde{u}_{k-1} - u_{k-2})$. -/
def aapn1ResidualComb (u uTilde : ℕ → Vh) (α : ℕ → ℝ) (k : ℕ) : Vh :=
  aapn1ResidualVec (u (k - 2)) (u (k - 1)) (uTilde (k - 1)) (uTilde k) (α k)

/-- Explicit formula unfolding `aapn1ResidualComb`. -/
lemma aapn1ResidualComb_def (u uTilde : ℕ → Vh) (α : ℕ → ℝ) (k : ℕ) :
    aapn1ResidualComb u uTilde α k =
      (1 - α k) • (uTilde k - u (k - 1)) + α k • (uTilde (k - 1) - u (k - 2)) := by rfl

/-- At $k + 1$ ($k \ge 1$), `aapn1ResidualComb` equals `affineComb` of the two latest residuals. -/
@[simp, grind =]
lemma aapn1ResidualComb_succ_eq_affineComb (u uTilde : ℕ → Vh) (α : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    aapn1ResidualComb u uTilde α (k + 1) =
      affineComb ![uTilde (k + 1) - u k, uTilde k - u (k - 1)] ![1 - α (k + 1), α (k + 1)] := by
  rw [aapn1ResidualComb_def, show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega,
    affineComb_def, Fin.sum_univ_two]; simp

/-- Stepwise Step 2 update
$\beta ((1 - \alpha) \tilde{u}_{\mathrm{curr}} + \alpha \tilde{u}_{\mathrm{prev}}) +
(1 - \beta)((1 - \alpha) u_{\mathrm{curr}} + \alpha u_{\mathrm{prev}})$. -/
def aapn1HatUpdate (uPrev uCurr uTildePrev uTildeCurr : Vh) (α β : ℝ) : Vh :=
  β • ((1 - α) • uTildeCurr + α • uTildePrev) + (1 - β) • ((1 - α) • uCurr + α • uPrev)

/-- Explicit formula unfolding `aapn1HatUpdate`. -/
lemma aapn1HatUpdate_def (uPrev uCurr uTildePrev uTildeCurr : Vh) (α β : ℝ) :
    aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr α β =
      β • ((1 - α) • uTildeCurr + α • uTildePrev) +
        (1 - β) • ((1 - α) • uCurr + α • uPrev) := by rfl

/-- Residual-correction equivalence:
$\hat{u}_{\mathrm{next}} = (1 - \alpha)\tilde{u}_{\mathrm{curr}} + \alpha\tilde{u}_{\mathrm{prev}}
- (1 - \beta) w^\alpha$. -/
theorem aapn1HatUpdate_eq_sub_smul_residual (uPrev uCurr uTildePrev uTildeCurr : Vh) (α β : ℝ) :
    aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr α β =
      (1 - α) • uTildeCurr + α • uTildePrev -
        (1 - β) • aapn1ResidualVec uPrev uCurr uTildePrev uTildeCurr α := by
  rw [aapn1HatUpdate_def, aapn1ResidualVec_def]; module

/-- When $\tilde{u} = g(u)$, `aapn1HatUpdate` matches `andersonStep`. -/
theorem aapn1HatUpdate_eq_andersonStep (g : Vh → Vh) (uPrev uCurr : Vh) (α β : ℝ) :
    aapn1HatUpdate uPrev uCurr (g uPrev) (g uCurr) α β =
      andersonStep g ![uCurr, uPrev] ![1 - α, α] β := by
  rw [aapn1HatUpdate_def, andersonStep_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp

/-- Specialization of `aapn1HatUpdate` at $\alpha = 0$. -/
@[simp, grind =]
lemma aapn1HatUpdate_zero_alpha (uPrev uCurr uTildePrev uTildeCurr : Vh) (β : ℝ) :
    aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr 0 β = β • uTildeCurr + (1 - β) • uCurr := by
  simp [aapn1HatUpdate_def]

/-- Specialization of `aapn1HatUpdate` at $\beta = 1$. -/
@[simp, grind =]
lemma aapn1HatUpdate_one_beta (uPrev uCurr uTildePrev uTildeCurr : Vh) (α : ℝ) :
    aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr α 1 =
      (1 - α) • uTildeCurr + α • uTildePrev := by simp [aapn1HatUpdate_def]

/-- One iteration ($k \ge 1$) of depth-$1$ AAPicard–Newton. -/
def IsAAPicardNewtonDepthOneStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (uPrev uCurr uTildePrev uTildeCurr : Vh) (α β : ℝ) (uHatNext uNext : Vh) : Prop :=
  IsOseenPicardStep A bStar ν f uCurr uTildeCurr ∧ 0 < β ∧ β ≤ 1 ∧
    IsAndersonMinimizer A ![uTildeCurr - uCurr, uTildePrev - uPrev] ![1 - α, α] ∧
    uHatNext = aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr α β ∧
    IsNewtonNSStep A bStar ν f uHatNext uNext

/-- Unfolding equivalence for `IsAAPicardNewtonDepthOneStep`. -/
@[simp, grind =]
lemma isAAPicardNewtonDepthOneStep_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {uPrev uCurr uTildePrev uTildeCurr : Vh} {α β : ℝ} {uHatNext uNext : Vh} :
    IsAAPicardNewtonDepthOneStep A bStar ν f uPrev uCurr uTildePrev uTildeCurr α β uHatNext
        uNext ↔
      (IsOseenPicardStep A bStar ν f uCurr uTildeCurr ∧ 0 < β ∧ β ≤ 1 ∧
        IsAndersonMinimizer A ![uTildeCurr - uCurr, uTildePrev - uPrev] ![1 - α, α] ∧
        uHatNext = aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr α β ∧
        IsNewtonNSStep A bStar ν f uHatNext uNext) := by rfl

/-- Positive non-vacuity witness for `IsAAPicardNewtonDepthOneStep`. -/
lemma exists_isAAPicardNewtonDepthOneStep :
    ∃ uPrev uCurr uTildePrev uTildeCurr α β uHatNext uNext : ℝ,
      IsAAPicardNewtonDepthOneStep (LinearMap.mul ℝ ℝ) 0 1 LinearMap.id
        uPrev uCurr uTildePrev uTildeCurr α β uHatNext uNext :=
  ⟨1, 1, 1, 1, 0, 1, 1, 1, isOseenPicardStep_iff.mpr fun _ ↦ by simp, zero_lt_one, le_rfl,
    ⟨by simp [isAffineWeight_iff, Fin.sum_univ_two], fun _ _ ↦ by
      simp [affineComb_def, Fin.sum_univ_two]⟩, by simp, isNewtonNSStep_iff.mpr fun _ ↦ by simp⟩

/-- Negative non-tautology witness for `IsAAPicardNewtonDepthOneStep`. -/
lemma exists_not_isAAPicardNewtonDepthOneStep :
    ∃ uPrev uCurr uTildePrev uTildeCurr α β uHatNext uNext : ℝ,
      ¬ IsAAPicardNewtonDepthOneStep (LinearMap.mul ℝ ℝ) 0 1 LinearMap.id
        uPrev uCurr uTildePrev uTildeCurr α β uHatNext uNext :=
  ⟨0, 0, 0, 0, 0, 1, 0, 0, fun h ↦ by have h1 := isOseenPicardStep_iff.mp h.1 1; norm_num at h1⟩

/-- Full depth-$1$ AAPicard–Newton trajectory: depth-$0$ warm-start at $k = 0$ and depth-$1$ steps
for every $k \ge 1$. -/
def IsAAPicardNewtonDepthOneTrajectory (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (u uTilde uHat : ℕ → Vh) (α β : ℕ → ℝ) : Prop :=
  (IsOseenPicardStep A bStar ν f (u 0) (uTilde 1) ∧ 0 < β 1 ∧ β 1 ≤ 1 ∧
    uHat 1 = β 1 • uTilde 1 + (1 - β 1) • u 0 ∧ IsNewtonNSStep A bStar ν f (uHat 1) (u 1)) ∧
  ∀ k : ℕ, 1 ≤ k → IsAAPicardNewtonDepthOneStep A bStar ν f (u (k - 1)) (u k)
    (uTilde k) (uTilde (k + 1)) (α (k + 1)) (β (k + 1)) (uHat (k + 1)) (u (k + 1))

/-- Unfolding equivalence for `IsAAPicardNewtonDepthOneTrajectory`. -/
@[simp, grind =]
lemma isAAPicardNewtonDepthOneTrajectory_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ} :
    IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β ↔
      ((IsOseenPicardStep A bStar ν f (u 0) (uTilde 1) ∧ 0 < β 1 ∧ β 1 ≤ 1 ∧
        uHat 1 = β 1 • uTilde 1 + (1 - β 1) • u 0 ∧ IsNewtonNSStep A bStar ν f (uHat 1) (u 1)) ∧
      ∀ k : ℕ, 1 ≤ k → IsAAPicardNewtonDepthOneStep A bStar ν f (u (k - 1)) (u k)
        (uTilde k) (uTilde (k + 1)) (α (k + 1)) (β (k + 1)) (uHat (k + 1)) (u (k + 1))) := by rfl

/-- Positive non-vacuity witness for `IsAAPicardNewtonDepthOneTrajectory`. -/
lemma exists_isAAPicardNewtonDepthOneTrajectory :
    ∃ u uTilde uHat : ℕ → ℝ, ∃ α β : ℕ → ℝ,
      IsAAPicardNewtonDepthOneTrajectory (LinearMap.mul ℝ ℝ) 0 1 LinearMap.id
        u uTilde uHat α β :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1,
    ⟨isOseenPicardStep_iff.mpr fun _ ↦ by simp, zero_lt_one, le_rfl, by simp,
      isNewtonNSStep_iff.mpr fun _ ↦ by simp⟩,
    fun _ _ ↦ ⟨isOseenPicardStep_iff.mpr fun _ ↦ by simp, zero_lt_one, le_rfl,
      ⟨by simp [isAffineWeight_iff, Fin.sum_univ_two], fun _ _ ↦ by
        simp [affineComb_def, Fin.sum_univ_two]⟩, by simp, isNewtonNSStep_iff.mpr fun _ ↦ by simp⟩⟩

/-- Negative non-tautology witness for `IsAAPicardNewtonDepthOneTrajectory`. -/
lemma exists_not_isAAPicardNewtonDepthOneTrajectory :
    ∃ u uTilde uHat : ℕ → ℝ, ∃ α β : ℕ → ℝ,
      ¬ IsAAPicardNewtonDepthOneTrajectory (LinearMap.mul ℝ ℝ) 0 1 LinearMap.id
        u uTilde uHat α β :=
  ⟨0, 0, 0, 0, fun _ ↦ 1, fun h ↦ by have h1 := isOseenPicardStep_iff.mp h.1.1 1; norm_num at h1⟩

/-- Every $k \in \mathbb{N}$ along `IsAAPicardNewtonDepthOneTrajectory` satisfies Step 1,
damping bounds $0 < \beta_{k+1} \le 1$, and Step 3. -/
lemma isAAPicardNewtonDepthOneTrajectory_step_core {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β) (k : ℕ) :
    IsOseenPicardStep A bStar ν f (u k) (uTilde (k + 1)) ∧
      0 < β (k + 1) ∧ β (k + 1) ≤ 1 ∧ IsNewtonNSStep A bStar ν f (uHat (k + 1)) (u (k + 1)) := by
  cases k with
  | zero => exact ⟨htraj.1.1, htraj.1.2.1, htraj.1.2.2.1, htraj.1.2.2.2.2⟩
  | succ m => have hs := htraj.2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
              exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2⟩

/-- Reduction of depth-$1$ AAPicard–Newton at $\alpha = 0$ to relaxed Picard–Newton. -/
theorem aapn1Step_eq_relaxed_picardNewton_of_alpha_zero {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {uPrev uCurr uTildePrev uTildeCurr : Vh} {β : ℝ} {uHatNext uNext : Vh}
    (hstep : IsAAPicardNewtonDepthOneStep A bStar ν f uPrev uCurr uTildePrev uTildeCurr
      0 β uHatNext uNext) :
    IsOseenPicardStep A bStar ν f uCurr uTildeCurr ∧
      uHatNext = β • uTildeCurr + (1 - β) • uCurr ∧ IsNewtonNSStep A bStar ν f uHatNext uNext :=
  ⟨hstep.1, by simpa using hstep.2.2.2.2.1, hstep.2.2.2.2.2⟩

/-- Reduction of depth-$1$ AAPicard–Newton at $\alpha = 0, \beta = 1$ to `IsPicardNewtonStep`. -/
theorem aapn1Step_to_picardNewtonStep_of_alpha_zero_beta_one {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {uPrev uCurr uTildePrev uTildeCurr uHatNext uNext : Vh}
    (hstep : IsAAPicardNewtonDepthOneStep A bStar ν f uPrev uCurr uTildePrev uTildeCurr
      0 1 uHatNext uNext) :
    IsPicardNewtonStep A bStar ν f uCurr uTildeCurr uNext ∧ uHatNext = uTildeCurr := by
  have hu : uHatNext = uTildeCurr := by simpa using hstep.2.2.2.2.1
  exact ⟨isPicardNewtonStep_iff.mpr ⟨hstep.1, hu ▸ hstep.2.2.2.2.2⟩, hu⟩

/-- Depth-$1$ Anderson gain $\theta_k = \|w_k^\alpha\|_A / \|\tilde{u}_k - u_{k-1}\|_A$. -/
def aapn1Gain (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde : ℕ → Vh) (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  andersonGain A ![uTilde k - u (k - 1), uTilde (k - 1) - u (k - 2)] ![1 - α k, α k]

/-- Explicit formula unfolding `aapn1Gain`. -/
lemma aapn1Gain_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde : ℕ → Vh) (α : ℕ → ℝ) (k : ℕ) :
    aapn1Gain A u uTilde α k =
      andersonGain A ![uTilde k - u (k - 1), uTilde (k - 1) - u (k - 2)] ![1 - α k, α k] := by rfl

/-- At $k + 1$ ($k \ge 1$), `aapn1Gain` equals
$\|w_{k+1}^\alpha\|_A / \|\tilde{u}_{k+1} - u_k\|_A$. -/
@[simp, grind =]
lemma aapn1Gain_succ_apply (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde : ℕ → Vh) (α : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) : aapn1Gain A u uTilde α (k + 1) =
      formNorm A (aapn1ResidualComb u uTilde α (k + 1)) / formNorm A (uTilde (k + 1) - u k) := by
  rw [aapn1Gain_def, andersonGain_def, aapn1ResidualComb_succ_eq_affineComb u uTilde α hk,
    show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]; rfl

/-- Along a trajectory, $\|w_k^\alpha\|_A = \theta_k \|\tilde{u}_k - u_{k-1}\|_A$ for $k \ge 2$. -/
lemma formNorm_aapn1ResidualComb_eq_gain_mul {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 2 ≤ k) : formNorm A (aapn1ResidualComb u uTilde α k) =
      aapn1Gain A u uTilde α k * formNorm A (uTilde k - u (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [aapn1ResidualComb_succ_eq_affineComb u uTilde α (by omega), aapn1Gain_def,
    show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
  exact (htraj.2 m (by omega)).2.2.2.1.formNorm_affineComb_eq_andersonGain_mul

/-- Along a trajectory, $0 \le \theta_k \le 1$ for every $k \ge 2$. -/
theorem aapn1Gain_mem_Icc {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 2 ≤ k) : aapn1Gain A u uTilde α k ∈ Set.Icc 0 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [aapn1Gain_def, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
  exact andersonGain_mem_Icc_of_isAndersonMinimizer (htraj.2 m (by omega)).2.2.2.1

/-- Under an inner-product form $A$, whenever the current Picard residual is nonzero and consecutive
Picard residuals are distinct, $\theta_k = 1 \iff \alpha_k = 0$. -/
theorem aapn1Gain_eq_one_iff_of_ne {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 2 ≤ k) (hw₀ : uTilde k - u (k - 1) ≠ 0)
    (hdiff : uTilde k - u (k - 1) ≠ uTilde (k - 1) - u (k - 2)) :
    aapn1Gain A u uTilde α k = 1 ↔ α k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : m + 1 - 1 = m := by omega
  have hm2 : m + 1 - 2 = m - 1 := by omega
  rw [hm1] at hw₀; rw [hm1, hm2] at hdiff
  have hpyth := (htraj.2 m (by omega)).2.2.2.1.formNorm_add_sq_add_mul_sq_eq hA
  have hgain_mul :
      formNorm A ((1 - α (m + 1)) • (uTilde (m + 1) - u m) + α (m + 1) • (uTilde m - u (m - 1))) =
        aapn1Gain A u uTilde α (m + 1) * formNorm A (uTilde (m + 1) - u m) := by
    simpa [aapn1ResidualComb_def, hm1, hm2] using
      formNorm_aapn1ResidualComb_eq_gain_mul htraj (k := m + 1) hk
  rw [hgain_mul, mul_pow] at hpyth
  have hw₀_pos : 0 < formNorm A (uTilde (m + 1) - u m) := (formNorm_pos_iff hA).mpr hw₀
  have hd_pos : 0 < formNorm A (uTilde (m + 1) - u m - (uTilde m - u (m - 1))) :=
    (formNorm_pos_iff hA).mpr (sub_ne_zero.mpr hdiff)
  have hθ_nn : 0 ≤ aapn1Gain A u uTilde α (m + 1) := (aapn1Gain_mem_Icc htraj hk).1
  constructor
  · intro hθ1; rw [hθ1, one_pow, one_mul] at hpyth
    exact sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith)).resolve_right (sq_pos_of_pos hd_pos).ne')
  · intro hα0; rw [hα0, sq (0 : ℝ), zero_mul, zero_mul, add_zero] at hpyth
    have hsq : aapn1Gain A u uTilde α (m + 1) ^ 2 = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith)).resolve_right (sq_pos_of_pos hw₀_pos).ne')
    nlinarith

/-- Whenever $\alpha_k \ne 0$ and consecutive Picard residuals are distinct, $\theta_k < 1$. -/
theorem aapn1Gain_lt_one_of_ne {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 2 ≤ k) (hα : α k ≠ 0)
    (hdiff : uTilde k - u (k - 1) ≠ uTilde (k - 1) - u (k - 2)) :
    aapn1Gain A u uTilde α k < 1 := by
  by_cases hw₀ : uTilde k - u (k - 1) = 0
  · simp [aapn1Gain_def, hw₀, andersonGain_def]
  · exact lt_of_le_of_ne (aapn1Gain_mem_Icc htraj hk).2
      fun heq ↦ hα ((aapn1Gain_eq_one_iff_of_ne hA htraj hk hw₀ hdiff).mp heq)

/-- Whenever $\tilde{u}_k = u_{k-1}$, `aapn1Gain` equals $0 < 1$. -/
theorem aapn1Gain_lt_one_of_eq {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (u uTilde : ℕ → Vh) (α : ℕ → ℝ)
    {k : ℕ} (heq : uTilde k = u (k - 1)) : aapn1Gain A u uTilde α k < 1 := by
  simp [aapn1Gain_def, heq, andersonGain_def]

/-- Four-step PRTX comparison step at depth $m = 1$ without relaxation. -/
def IsPRTXDepthOneStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (uCurr uTilde1 uTilde2 : Vh) (α : ℝ) (uHatNext uNext : Vh) : Prop :=
  IsOseenPicardStep A bStar ν f uCurr uTilde1 ∧ IsOseenPicardStep A bStar ν f uTilde1 uTilde2 ∧
    IsAndersonMinimizer A ![uTilde2 - uTilde1, uTilde1 - uCurr] ![1 - α, α] ∧
    uHatNext = (1 - α) • uTilde2 + α • uTilde1 ∧ IsNewtonNSStep A bStar ν f uHatNext uNext

/-- Unfolding equivalence for `IsPRTXDepthOneStep`. -/
@[simp, grind =]
lemma isPRTXDepthOneStep_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde1 uTilde2 : Vh} {α : ℝ} {uHatNext uNext : Vh} :
    IsPRTXDepthOneStep A bStar ν f uCurr uTilde1 uTilde2 α uHatNext uNext ↔
      (IsOseenPicardStep A bStar ν f uCurr uTilde1 ∧
        IsOseenPicardStep A bStar ν f uTilde1 uTilde2 ∧
        IsAndersonMinimizer A ![uTilde2 - uTilde1, uTilde1 - uCurr] ![1 - α, α] ∧
        uHatNext = (1 - α) • uTilde2 + α • uTilde1 ∧
        IsNewtonNSStep A bStar ν f uHatNext uNext) := by rfl

/-- Positive non-vacuity witness for `IsPRTXDepthOneStep`. -/
lemma exists_isPRTXDepthOneStep :
    ∃ uCurr uTilde1 uTilde2 α uHatNext uNext : ℝ,
      IsPRTXDepthOneStep (LinearMap.mul ℝ ℝ) 0 1 LinearMap.id
        uCurr uTilde1 uTilde2 α uHatNext uNext :=
  ⟨1, 1, 1, 0, 1, 1, isOseenPicardStep_iff.mpr fun _ ↦ by simp,
    isOseenPicardStep_iff.mpr fun _ ↦ by simp,
    ⟨by simp [isAffineWeight_iff, Fin.sum_univ_two], fun _ _ ↦ by
      simp [affineComb_def, Fin.sum_univ_two]⟩, by simp, isNewtonNSStep_iff.mpr fun _ ↦ by simp⟩

/-- Negative non-tautology witness for `IsPRTXDepthOneStep`. -/
lemma exists_not_isPRTXDepthOneStep :
    ∃ uCurr uTilde1 uTilde2 α uHatNext uNext : ℝ,
      ¬ IsPRTXDepthOneStep (LinearMap.mul ℝ ℝ) 0 1 LinearMap.id
        uCurr uTilde1 uTilde2 α uHatNext uNext :=
  ⟨0, 0, 0, 0, 0, 0, fun h ↦ by have h1 := isOseenPicardStep_iff.mp h.1 1; norm_num at h1⟩

/-- Reduction of PRTX at $\alpha = 0$ to `IsPicardNewtonStep`. -/
theorem isPRTXDepthOneStep_to_picardNewton_of_alpha_zero {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde1 uTilde2 uHatNext uNext : Vh}
    (hstep : IsPRTXDepthOneStep A bStar ν f uCurr uTilde1 uTilde2 0 uHatNext uNext) :
    IsPicardNewtonStep A bStar ν f uTilde1 uTilde2 uNext ∧ uHatNext = uTilde2 := by
  have hu : uHatNext = uTilde2 := by simpa using hstep.2.2.2.1
  exact ⟨isPicardNewtonStep_iff.mpr ⟨hstep.2.1, hu ▸ hstep.2.2.2.2⟩, hu⟩

/-- Global energy stability of `IsPRTXDepthOneStep` when $|1 - \alpha| + |\alpha| \le C_A$ and
$\sigma C_A < 1$. -/
theorem formNorm_le_of_isPRTXDepthOneStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {uCurr uTilde1 uTilde2 : Vh} {α : ℝ} {uHatNext uNext : Vh}
    (hα : |1 - α| + |α| ≤ C_A) (hσC : oseenKappa M ν F * C_A < 1)
    (hstep : IsPRTXDepthOneStep A bStar ν f uCurr uTilde1 uTilde2 α uHatNext uNext) :
    formNorm A uHatNext ≤ C_A * (ν⁻¹ * F) ∧
      formNorm A uNext ≤
        (1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A) * (ν⁻¹ * F) := by
  have hu1 := formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew uCurr uTilde1) hstep.1
  have hu2 := formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew uTilde1 uTilde2) hstep.2.1
  have huHat : formNorm A uHatNext ≤ C_A * (ν⁻¹ * F) := by
    rw [hstep.2.2.2.1]; refine (formNorm_add_le hA _ _).trans ?_; rw [formNorm_smul, formNorm_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right hα (mul_nonneg (inv_nonneg.mpr hν.le) hF)).trans_eq' (by ring))
  exact ⟨huHat, formNorm_le_of_isNewtonNSStep_scaled hA hν hM hF hf
    (hskew uHatNext uNext) (hbBound _ _ _) (hbBound _ _ _) huHat hσC hstep.2.2.2.2⟩

end DepthOneAlgorithm

section ConcreteDepthOneSteps

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Local `NormedAddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedAddCommGroupSobolevH10Vec_d1 :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instInnerProductSpaceSobolevH10Vec_d1 :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedSpaceSobolevH10Vec_d1 :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instAddCommGroupSobolevH10Vec_d1 :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` instance on `SobolevH10Vec`. -/
local instance (priority := high) instModuleSobolevH10Vec_d1 :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

private lemma andersonMinimizer_fin_two_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (w₀ w₁ : E) :
    ![1 - andersonMinimizer hB ![w₀, w₁] 1, andersonMinimizer hB ![w₀, w₁] 1] =
      andersonMinimizer hB ![w₀, w₁] := by
  have hsum : andersonMinimizer hB ![w₀, w₁] 0 + andersonMinimizer hB ![w₀, w₁] 1 = 1 :=
    (andersonMinimizer_spec hB ![w₀, w₁]).add_eq_one_of_fin_two
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith
  · rfl

/-- Optimal depth-$1$ Anderson mixing scalar $\alpha$ associated to `B` and residual pair. -/
def aapn1StepAlpha {E : Type*} [AddCommGroup E] [Module ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (uPrev uCurr uTildePrev uTildeCurr : E) : ℝ :=
  andersonMinimizer hB ![uTildeCurr - uCurr, uTildePrev - uPrev] 1

/-- Explicit formula unfolding `aapn1StepAlpha`. -/
lemma aapn1StepAlpha_def {E : Type*} [AddCommGroup E] [Module ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (uPrev uCurr uTildePrev uTildeCurr : E) :
    aapn1StepAlpha hB uPrev uCurr uTildePrev uTildeCurr =
      andersonMinimizer hB ![uTildeCurr - uCurr, uTildePrev - uPrev] 1 := by rfl

private lemma aapn1StepAlpha_minimizer {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (uPrev uCurr uTildePrev uTildeCurr : E) :
    IsAndersonMinimizer B ![uTildeCurr - uCurr, uTildePrev - uPrev]
      ![1 - aapn1StepAlpha hB uPrev uCurr uTildePrev uTildeCurr,
        aapn1StepAlpha hB uPrev uCurr uTildePrev uTildeCurr] := by
  rw [aapn1StepAlpha_def, andersonMinimizer_fin_two_eq hB]
  exact andersonMinimizer_spec hB ![uTildeCurr - uCurr, uTildePrev - uPrev]

/-- Step 2 intermediate velocity $\hat{u}_{\mathrm{next}}$ on `solenoidalH10Submodule Ω`. -/
def solenoidalAAPicardNewtonUHat (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (uPrev uCurr uTildePrev : solenoidalH10Submodule Ω) (β : ℝ) : solenoidalH10Submodule Ω :=
  let uTildeCurr := solenoidalOseenPicardMap hb hd1 hd3 hν f uCurr
  let α := aapn1StepAlpha (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω))
    uPrev uCurr uTildePrev uTildeCurr
  aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr α β

/-- Executable depth-$1$ AAPicard–Newton step on `solenoidalH10Submodule Ω`. -/
def solenoidalAAPicardNewtonDepthOneStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (uPrev uCurr uTildePrev : solenoidalH10Submodule Ω) (β : ℝ) :
    solenoidalH10Submodule Ω × ℝ × solenoidalH10Submodule Ω × solenoidalH10Submodule Ω :=
  let uTildeCurr := solenoidalOseenPicardMap hb hd1 hd3 hν f uCurr
  let α := aapn1StepAlpha (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω))
    uPrev uCurr uTildePrev uTildeCurr
  let uHatNext := solenoidalAAPicardNewtonUHat hb hd1 hd3 hν f uPrev uCurr uTildePrev β
  (uTildeCurr, α, uHatNext, solenoidalNewtonNSMap hb hd1 hd3 ν f uHatNext)

/-- `solenoidalAAPicardNewtonDepthOneStep` satisfies `IsAAPicardNewtonDepthOneStep`. -/
theorem solenoidalAAPicardNewtonDepthOneStep_spec
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν) (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (uPrev uCurr uTildePrev : solenoidalH10Submodule Ω) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsmall : M * ν⁻¹ * formNorm (galerkinGradForm (solenoidalH10Submodule Ω))
      (solenoidalAAPicardNewtonUHat hb hd1 hd3 hν f uPrev uCurr uTildePrev β) < 1) :
    let res := solenoidalAAPicardNewtonDepthOneStep hb hd1 hd3 hν f uPrev uCurr uTildePrev β
    IsAAPicardNewtonDepthOneStep (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
      uPrev uCurr uTildePrev res.1 res.2.1 β res.2.2.1 res.2.2.2 :=
  ⟨solenoidalOseenPicardMap_spec hb hd1 hd3 hν f uCurr, hβ0, hβ1,
    aapn1StepAlpha_minimizer (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω))
      _ _ _ _, rfl, solenoidalNewtonNSMap_spec hb hd1 hd3 hν hbBound f hsmall⟩

/-- Step 2 intermediate velocity $\hat{u}_{h,\mathrm{next}}$ on Galerkin subspaces `Vh`. -/
def galerkinAAPicardNewtonUHat (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) (uPrev uCurr uTildePrev : Vh) (β : ℝ) : Vh :=
  let uTildeCurr := galerkinOseenPicardMap hb hd1 hd3 Vh hν f uCurr
  let α := aapn1StepAlpha (isInnerProductForm_galerkinGradForm hb Vh)
    uPrev uCurr uTildePrev uTildeCurr
  aapn1HatUpdate uPrev uCurr uTildePrev uTildeCurr α β

/-- Executable depth-$1$ AAPicard–Newton step on finite-dimensional Galerkin subspaces `Vh`. -/
def galerkinAAPicardNewtonDepthOneStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) (uPrev uCurr uTildePrev : Vh) (β : ℝ) :
    Vh × ℝ × Vh × Vh :=
  let uTildeCurr := galerkinOseenPicardMap hb hd1 hd3 Vh hν f uCurr
  let α := aapn1StepAlpha (isInnerProductForm_galerkinGradForm hb Vh)
    uPrev uCurr uTildePrev uTildeCurr
  let uHatNext := galerkinAAPicardNewtonUHat hb hd1 hd3 Vh hν f uPrev uCurr uTildePrev β
  (uTildeCurr, α, uHatNext, galerkinNewtonNSMap hb hd1 hd3 Vh ν f uHatNext)

/-- `galerkinAAPicardNewtonDepthOneStep` satisfies `IsAAPicardNewtonDepthOneStep`. -/
theorem galerkinAAPicardNewtonDepthOneStep_spec
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] {ν M : ℝ} (hν : 0 < ν)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : Vh →ₗ[ℝ] ℝ) (uPrev uCurr uTildePrev : Vh) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsmall : M * ν⁻¹ * formNorm (galerkinGradForm Vh)
      (galerkinAAPicardNewtonUHat hb hd1 hd3 Vh hν f uPrev uCurr uTildePrev β) < 1) :
    let res := galerkinAAPicardNewtonDepthOneStep hb hd1 hd3 Vh hν f uPrev uCurr uTildePrev β
    IsAAPicardNewtonDepthOneStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f uPrev uCurr uTildePrev res.1 res.2.1 β res.2.2.1 res.2.2.2 :=
  ⟨galerkinOseenPicardMap_spec hb hd1 hd3 Vh hν f uCurr, hβ0, hβ1,
    aapn1StepAlpha_minimizer (isInnerProductForm_galerkinGradForm hb Vh) _ _ _ _, rfl,
    galerkinNewtonNSMap_spec hb hd1 hd3 Vh hν hbBound f hsmall⟩

end ConcreteDepthOneSteps

/-! ### Section 3.1b: Bounded Weights, Picard Bounds, Iterate Bounds, and Global Stability -/

section WeightsAndPicardBounds

/-- Uniform depth-$1$ Anderson weight bound: $C_A > 0$ and $|1 - \alpha_k| + |\alpha_k| \le C_A$. -/
def HasBoundedDepthOneWeights (α : ℕ → ℝ) (C_A : ℝ) : Prop :=
  0 < C_A ∧ ∀ k : ℕ, |1 - α k| + |α k| ≤ C_A

/-- Unfolding equivalence for `HasBoundedDepthOneWeights`. -/
@[simp, grind =]
lemma hasBoundedDepthOneWeights_iff {α : ℕ → ℝ} {C_A : ℝ} :
    HasBoundedDepthOneWeights α C_A ↔ 0 < C_A ∧ ∀ k : ℕ, |1 - α k| + |α k| ≤ C_A := by rfl

/-- Positive non-vacuity witness for `HasBoundedDepthOneWeights`. -/
lemma exists_hasBoundedDepthOneWeights :
    ∃ (α : ℕ → ℝ) (C_A : ℝ), HasBoundedDepthOneWeights α C_A :=
  ⟨fun _ ↦ 0, 1, zero_lt_one, fun _ ↦ by norm_num⟩

/-- Negative non-tautology witness for `HasBoundedDepthOneWeights`. -/
lemma exists_not_hasBoundedDepthOneWeights :
    ∃ (α : ℕ → ℝ) (C_A : ℝ), ¬ HasBoundedDepthOneWeights α C_A :=
  ⟨fun k ↦ k, 1, fun ⟨_, h⟩ ↦ by have h2 := h 2; norm_num at h2⟩

/-- Any weight bound $C_A$ in `HasBoundedDepthOneWeights` satisfies $1 \le C_A$. -/
lemma one_le_of_hasBoundedDepthOneWeights {α : ℕ → ℝ} {C_A : ℝ}
    (hCA : HasBoundedDepthOneWeights α C_A) : 1 ≤ C_A := by
  have h1 : (1 : ℝ) = |(1 - α 0) + α 0| := by norm_num
  linarith [h1, abs_add_le (1 - α 0) (α 0), hCA.2 0]

/-- Coordinatewise bound $|\alpha_k| \le C_A$ from `HasBoundedDepthOneWeights`. -/
lemma abs_le_of_hasBoundedDepthOneWeights {α : ℕ → ℝ} {C_A : ℝ}
    (hCA : HasBoundedDepthOneWeights α C_A) (k : ℕ) : |α k| ≤ C_A :=
  le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hCA.2 k)

/-- Complement bound $|1 - \alpha_k| \le C_A$ from `HasBoundedDepthOneWeights`. -/
lemma abs_one_sub_le_of_hasBoundedDepthOneWeights {α : ℕ → ℝ} {C_A : ℝ}
    (hCA : HasBoundedDepthOneWeights α C_A) (k : ℕ) : |1 - α k| ≤ C_A :=
  le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hCA.2 k)

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Uniform iterate boundedness: $L > 0$ and $\|u_k\|_A \le L \nu^{-1} F$ for all $k$. -/
def HasBoundedIterates (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν F : ℝ) (u : ℕ → Vh) (L : ℝ) : Prop :=
  0 < L ∧ ∀ k : ℕ, formNorm A (u k) ≤ L * (ν⁻¹ * F)

/-- Unfolding equivalence for `HasBoundedIterates`. -/
@[simp, grind =]
lemma hasBoundedIterates_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν F : ℝ} {u : ℕ → Vh} {L : ℝ} :
    HasBoundedIterates A ν F u L ↔ 0 < L ∧ ∀ k : ℕ, formNorm A (u k) ≤ L * (ν⁻¹ * F) := by rfl

/-- Positive non-vacuity witness for `HasBoundedIterates`. -/
lemma exists_hasBoundedIterates :
    ∃ (u : ℕ → ℝ) (L : ℝ), HasBoundedIterates (LinearMap.mul ℝ ℝ) 1 1 u L :=
  ⟨fun _ ↦ 1, 1, zero_lt_one, fun _ ↦ by simp [formNorm_def]⟩

/-- Negative non-tautology witness for `HasBoundedIterates`. -/
lemma exists_not_hasBoundedIterates :
    ∃ (u : ℕ → ℝ) (L : ℝ), ¬ HasBoundedIterates (LinearMap.mul ℝ ℝ) 1 1 u L :=
  ⟨fun k ↦ k, 1, fun ⟨_, h⟩ ↦ by
    have h2 := h 2; simp only [formNorm_def, LinearMap.mul_apply'] at h2; norm_num at h2⟩

private lemma formNorm_aff_two_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {x y : Vh} {a B C : ℝ} (hB : 0 ≤ B)
    (hx : formNorm A x ≤ B) (hy : formNorm A y ≤ B) (ha : |1 - a| + |a| ≤ C) :
    formNorm A ((1 - a) • x + a • y) ≤ C * B := by
  refine (formNorm_add_le hA _ _).trans ?_; rw [formNorm_smul, formNorm_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg (1 - a)))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg a))).trans
    ((mul_le_mul_of_nonneg_right ha hB).trans_eq' (by ring))

section TrajectoryBounds

variable {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ}
  {f : Vh →ₗ[ℝ] ℝ} {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}

/-- Uniform Oseen–Picard energy bound $\|\tilde{u}_{k+1}\|_A \le \nu^{-1} F$ along a trajectory. -/
theorem formNorm_uTilde_le_of_aapn1 (hA : IsInnerProductForm A) {F : ℝ} (hν : 0 < ν) (hF : 0 ≤ F)
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β) (k : ℕ) :
    formNorm A (uTilde (k + 1)) ≤ ν⁻¹ * F :=
  formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew (u k) (uTilde (k + 1)))
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj k).1

/-- Picard Lipschitz difference bound
$\|\tilde{u}_{k+1} - \tilde{u}_k\|_A \le \sigma \|u_k - u_{k-1}\|_A$ for $k \ge 1$. -/
theorem formNorm_uTilde_sub_le_of_aapn1 (hA : IsInnerProductForm A) {M F : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 1 ≤ k) :
    formNorm A (uTilde (k + 1) - uTilde k) ≤ oseenKappa M ν F * formNorm A (u k - u (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  exact formNorm_sub_le_of_isOseenPicardStep hA hν hM (hskew (u (m + 1))) hbBound
    (formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj m)
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (m + 1)).1
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj m).1

/-- Uniform intermediate velocity bound $\|\hat{u}_{k+1}\|_A \le \max\{1, L\} C_A \nu^{-1} F$. -/
theorem formNorm_uHat_le_of_aapn1 (hA : IsInnerProductForm A) {F C_A L : ℝ}
    (hν : 0 < ν) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L) (k : ℕ) :
    formNorm A (uHat (k + 1)) ≤ max 1 L * C_A * (ν⁻¹ * F) := by
  have hνF_nn : 0 ≤ ν⁻¹ * F := mul_nonneg (inv_nonneg.mpr hν.le) hF
  cases k with
  | zero =>
    obtain ⟨_, hβ0, hβ1, huHat1, _⟩ := htraj.1
    have h1mβ : 0 ≤ 1 - β 1 := sub_nonneg.mpr hβ1
    have hle : formNorm A (uHat 1) ≤ max 1 L * (ν⁻¹ * F) := by
      rw [huHat1]; refine (formNorm_add_le hA _ _).trans ?_
      rw [formNorm_smul, formNorm_smul, abs_of_pos hβ0, abs_of_nonneg h1mβ]
      have ht1 := (formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj 0).trans
        (le_mul_of_one_le_left hνF_nn (le_max_left 1 L))
      have hu0 := (hL.2 0).trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) hνF_nn)
      exact (add_le_add (mul_le_mul_of_nonneg_left ht1 hβ0.le)
        (mul_le_mul_of_nonneg_left hu0 h1mβ)).trans_eq (by ring)
    exact hle.trans (le_mul_of_one_le_right (mul_nonneg (le_trans zero_le_one (le_max_left 1 L))
      hνF_nn) (one_le_of_hasBoundedDepthOneWeights hCA) |>.trans_eq (by ring))
  | succ m =>
    have hs := htraj.2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hβ0 : 0 < β (m + 2) := hs.2.1; have h1mβ : 0 ≤ 1 - β (m + 2) := sub_nonneg.mpr hs.2.2.1
    have hc1 := (formNorm_aff_two_le hA hνF_nn
      (formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj (m + 1))
      (formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj m) (hCA.2 (m + 2))).trans
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCA.1.le (le_max_left 1 L))
        hνF_nn).trans_eq' (by ring))
    have hc2 := (formNorm_aff_two_le hA (mul_nonneg hL.1.le hνF_nn) (hL.2 (m + 1)) (hL.2 m)
      (hCA.2 (m + 2))).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 L) hCA.1.le) hνF_nn).trans_eq' (by ring))
    rw [hs.2.2.2.2.1, aapn1HatUpdate_def]; refine (formNorm_add_le hA _ _).trans ?_
    rw [formNorm_smul, formNorm_smul, abs_of_pos hβ0, abs_of_nonneg h1mβ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc1 hβ0.le)
      (mul_le_mul_of_nonneg_left hc2 h1mβ)).trans_eq (by ring)

/-- Successive difference bound for $\hat{u}_{k+1} - \hat{u}_k$ ($k \ge 1$):
$\|\hat{u}_{k+1} - \hat{u}_k\|_A \le \|\tilde{u}_{k+1} - \hat{u}_k\|_A +
\sigma C_A \|u_k - u_{k-1}\|_A + (1 - \beta_{k+1})\theta_{k+1}\|\tilde{u}_{k+1} - u_k\|_A$. -/
theorem formNorm_uHat_sub_le_of_aapn1 (hA : IsInnerProductForm A) {M F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) {k : ℕ} (hk : 1 ≤ k) :
    formNorm A (uHat (k + 1) - uHat k) ≤ formNorm A (uTilde (k + 1) - uHat k) +
      oseenKappa M ν F * C_A * formNorm A (u k - u (k - 1)) +
      (1 - β (k + 1)) * aapn1Gain A u uTilde α (k + 1) * formNorm A (uTilde (k + 1) - u k) := by
  have hs := htraj.2 k hk; have h1mβ : 0 ≤ 1 - β (k + 1) := sub_nonneg.mpr hs.2.2.1
  have hdiff : uHat (k + 1) - uHat k = (uTilde (k + 1) - uHat k) -
      α (k + 1) • (uTilde (k + 1) - uTilde k) -
      (1 - β (k + 1)) • aapn1ResidualComb u uTilde α (k + 1) := by
    rw [hs.2.2.2.2.1, aapn1HatUpdate_eq_sub_smul_residual, aapn1ResidualVec_def,
      aapn1ResidualComb_def, show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]; module
  have hw_eq : formNorm A (aapn1ResidualComb u uTilde α (k + 1)) =
      aapn1Gain A u uTilde α (k + 1) * formNorm A (uTilde (k + 1) - u k) := by
    simpa [show k + 1 - 1 = k by omega] using
      formNorm_aapn1ResidualComb_eq_gain_mul htraj (k := k + 1) (by omega)
  have hpic := formNorm_uTilde_sub_le_of_aapn1 hA hν hM hF hf hskew hbBound htraj hk
  rw [hdiff]
  have htri1 := formNorm_sub_le hA (uTilde (k + 1) - uHat k -
      α (k + 1) • (uTilde (k + 1) - uTilde k))
    0 ((1 - β (k + 1)) • aapn1ResidualComb u uTilde α (k + 1))
  have htri2 := formNorm_sub_le hA (uTilde (k + 1) - uHat k)
    0 (α (k + 1) • (uTilde (k + 1) - uTilde k))
  simp only [sub_zero, zero_sub, formNorm_neg, formNorm_smul, abs_of_nonneg h1mβ, hw_eq]
    at htri1 htri2
  have hterm1 : |α (k + 1)| * formNorm A (uTilde (k + 1) - uTilde k) ≤
      oseenKappa M ν F * C_A * formNorm A (u k - u (k - 1)) :=
    (mul_le_mul (abs_le_of_hasBoundedDepthOneWeights hCA (k + 1)) hpic
      (formNorm_nonneg A _) hCA.1.le).trans_eq (by ring)
  linarith

/-- Unconditional intermediate bound $\|\hat{u}_{k+1}\|_A \le C_A \nu^{-1} F$ at $\beta = 1$. -/
theorem formNorm_uHat_le_of_beta_one (hA : IsInnerProductForm A) {F C_A : ℝ}
    (hν : 0 < ν) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hβ : ∀ k : ℕ, β (k + 1) = 1) (k : ℕ) :
    formNorm A (uHat (k + 1)) ≤ C_A * (ν⁻¹ * F) := by
  have hνF_nn : 0 ≤ ν⁻¹ * F := mul_nonneg (inv_nonneg.mpr hν.le) hF
  cases k with
  | zero =>
    have hu1 : uHat 1 = uTilde 1 := by
      have h := htraj.1.2.2.2.1; rw [hβ 0] at h; simpa using h
    rw [hu1]; exact (formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj 0).trans
      (le_mul_of_one_le_left hνF_nn (one_le_of_hasBoundedDepthOneWeights hCA))
  | succ m =>
    rw [(htraj.2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).2.2.2.2.1, hβ (m + 1),
      aapn1HatUpdate_one_beta]
    exact formNorm_aff_two_le hA hνF_nn
      (formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj (m + 1))
      (formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj m) (hCA.2 (m + 2))

/-- Global stability at $\beta \equiv 1$ under $\sigma C_A < 1$. -/
theorem formNorm_uNext_le_of_beta_one (hA : IsInnerProductForm A) {M F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hβ : ∀ k : ℕ, β (k + 1) = 1)
    (hσC : oseenKappa M ν F * C_A < 1) (k : ℕ) : formNorm A (u (k + 1)) ≤
      (1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A) * (ν⁻¹ * F) :=
  formNorm_le_of_isNewtonNSStep_scaled hA hν hM hF hf
    (hskew (uHat (k + 1)) (u (k + 1))) (hbBound _ _ _) (hbBound _ _ _)
    (formNorm_uHat_le_of_beta_one hA hν hF hf hskew htraj hCA hβ k) hσC
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj k).2.2.2

/-- Automatic `HasBoundedIterates` when $\beta \equiv 1$ and $\sigma C_A < 1$. -/
theorem hasBoundedIterates_of_aapn1_beta_one (hA : IsInnerProductForm A) {M F C_A L₀ : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hβ : ∀ k : ℕ, β (k + 1) = 1)
    (hσC : oseenKappa M ν F * C_A < 1) (hu0 : formNorm A (u 0) ≤ L₀ * (ν⁻¹ * F)) :
    HasBoundedIterates A ν F u
      (max L₀ ((1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A))) := by
  have hσ_nn : 0 ≤ oseenKappa M ν F := oseenKappa_nonneg hM hF
  have hden : 0 < 1 - oseenKappa M ν F * C_A := sub_pos.mpr hσC
  have hfrac : 0 < (1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A) := by positivity
  refine ⟨lt_of_lt_of_le hfrac (le_max_right _ _), fun k ↦ ?_⟩
  cases k with
  | zero => exact hu0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (inv_nonneg.mpr hν.le) hF))
  | succ m =>
    exact (formNorm_uNext_le_of_beta_one hA hν hM hF hf hskew hbBound htraj hCA hβ hσC m).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr hν.le) hF))

end TrajectoryBounds

end WeightsAndPicardBounds

/-! ### Section 3.1c: Quadratic Defect and Norm Equivalence (`lemma10`) -/

section NormEquivalence

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Exact variational difference equation connecting Newton (`uHatCurr`, `uCurr`) and subsequent
Oseen–Picard (`uCurr`, `uTildeNext`). -/
theorem oseenPicard_newton_diff_eq {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {uHatCurr uCurr uTildeNext : Vh} (hnewt : IsNewtonNSStep A bStar ν f uHatCurr uCurr)
    (hpic : IsOseenPicardStep A bStar ν f uCurr uTildeNext) (v : Vh) :
    ν * A (uTildeNext - uCurr) v + bStar uCurr (uTildeNext - uCurr) v +
      bStar (uCurr - uHatCurr) (uCurr - uHatCurr) v = 0 := by
  have h1 := isOseenPicardStep_iff.mp hpic v; have h2 := isNewtonNSStep_iff.mp hnewt v
  have hrw : (ν * A uTildeNext v + bStar uCurr uTildeNext v) - (ν * A uCurr v +
      bStar uHatCurr uCurr v + bStar uCurr uHatCurr v - bStar uHatCurr uHatCurr v) =
      ν * A (uTildeNext - uCurr) v + bStar uCurr (uTildeNext - uCurr) v +
        bStar (uCurr - uHatCurr) (uCurr - uHatCurr) v := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  linarith

/-- Step-level quadratic defect bound
$\|\tilde{u}_{\mathrm{next}} - u_{\mathrm{curr}}\|_A \le
\nu^{-1} M \|u_{\mathrm{curr}} - \hat{u}_{\mathrm{curr}}\|_A^2$. -/
theorem formNorm_oseenPicard_sub_newton_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : Vh →ₗ[ℝ] ℝ} {uHatCurr uCurr uTildeNext : Vh}
    (hskew : bStar uCurr (uTildeNext - uCurr) (uTildeNext - uCurr) = 0)
    (hb : |bStar (uCurr - uHatCurr) (uCurr - uHatCurr) (uTildeNext - uCurr)| ≤
      M * formNorm A (uCurr - uHatCurr) * formNorm A (uCurr - uHatCurr) *
        formNorm A (uTildeNext - uCurr))
    (hnewt : IsNewtonNSStep A bStar ν f uHatCurr uCurr)
    (hpic : IsOseenPicardStep A bStar ν f uCurr uTildeNext) :
    formNorm A (uTildeNext - uCurr) ≤ ν⁻¹ * M * formNorm A (uCurr - uHatCurr) ^ 2 := by
  set d := uTildeNext - uCurr
  by_cases hd : formNorm A d = 0
  · rw [hd]; positivity
  · have hd_pos : 0 < formNorm A d := lt_of_le_of_ne (formNorm_nonneg A d) (Ne.symm hd)
    have heq := oseenPicard_newton_diff_eq hnewt hpic d
    rw [hskew, add_zero, ← formNorm_sq hA d] at heq
    have hle : (ν * formNorm A d) * formNorm A d ≤
        (M * formNorm A (uCurr - uHatCurr) ^ 2) * formNorm A d := by
      have hneg := neg_le_abs (bStar (uCurr - uHatCurr) (uCurr - uHatCurr) d)
      nlinarith [sq (formNorm A d), hb]
    exact ((le_div_iff₀' hν).mpr (le_of_mul_le_mul_right hle hd_pos)).trans_eq
      (by field_simp [hν.ne'])

/-- Step-level bound $\|u_{\mathrm{curr}} - \hat{u}_{\mathrm{curr}}\|_A^2 \le
(2 + 4 \sigma^2 L^2) \|\tilde{u}_{\mathrm{next}} - \hat{u}_{\mathrm{curr}}\|_A^2$. -/
theorem formNorm_newton_sub_uHat_sq_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F L : ℝ} (hν : 0 < ν)
    {f : Vh →ₗ[ℝ] ℝ} {uHatCurr uCurr uTildeNext : Vh}
    (hskew₁ : bStar uCurr (uCurr - uHatCurr) (uCurr - uHatCurr) = 0)
    (hskew₂ : bStar (uCurr - uHatCurr) (uCurr - uHatCurr) (uCurr - uHatCurr) = 0)
    (hb : |bStar uCurr (uTildeNext - uHatCurr) (uCurr - uHatCurr)| ≤
      M * formNorm A uCurr * formNorm A (uTildeNext - uHatCurr) * formNorm A (uCurr - uHatCurr))
    (huCurr : formNorm A uCurr ≤ L * (ν⁻¹ * F))
    (hnewt : IsNewtonNSStep A bStar ν f uHatCurr uCurr)
    (hpic : IsOseenPicardStep A bStar ν f uCurr uTildeNext) :
    formNorm A (uCurr - uHatCurr) ^ 2 ≤
      (2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2) * formNorm A (uTildeNext - uHatCurr) ^ 2 := by
  have heq := oseenPicard_newton_diff_eq hnewt hpic (uCurr - uHatCurr)
  have hb_eq : bStar uCurr (uTildeNext - uCurr) (uCurr - uHatCurr) =
      bStar uCurr (uTildeNext - uHatCurr) (uCurr - uHatCurr) := by
    rw [show uTildeNext - uCurr = (uTildeNext - uHatCurr) - (uCurr - uHatCurr) by abel,
      map_sub (bStar uCurr), LinearMap.sub_apply, hskew₁, sub_zero]
  have hAneg : A (uCurr - uTildeNext) (uCurr - uHatCurr) =
      -A (uTildeNext - uCurr) (uCurr - uHatCurr) := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [hb_eq, hskew₂, add_zero] at heq
  have hvar : ν * A (uCurr - uTildeNext) (uCurr - uHatCurr) =
      bStar uCurr (uTildeNext - uHatCurr) (uCurr - uHatCurr) := by rw [hAneg]; linarith
  have hpol : 2 * A (uCurr - uTildeNext) (uCurr - uHatCurr) =
      formNorm A (uCurr - uTildeNext) ^ 2 + formNorm A (uCurr - uHatCurr) ^ 2 -
        formNorm A (uTildeNext - uHatCurr) ^ 2 := by
    have h := two_mul_apply_eq_formNorm_sq_sub hA (uCurr - uTildeNext) (uCurr - uHatCurr)
    rwa [show (uCurr - uTildeNext) - (uCurr - uHatCurr) = -(uTildeNext - uHatCurr) by abel,
      formNorm_neg] at h
  have hy := mul_le_young (ε := ν / 2) (a := formNorm A (uCurr - uHatCurr))
    (b := M * formNorm A uCurr * formNorm A (uTildeNext - uHatCurr)) (half_pos hν)
  have hM_sq : M ^ 2 * formNorm A uCurr ^ 2 ≤ ν ^ 2 * oseenKappa M ν F ^ 2 * L ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (formNorm_nonneg A uCurr) huCurr 2)
      (sq_nonneg M)).trans_eq ?_; rw [oseenKappa_def]; field_simp [hν.ne']
  have hupper : bStar uCurr (uTildeNext - uHatCurr) (uCurr - uHatCurr) ≤
      (ν / 4) * formNorm A (uCurr - uHatCurr) ^ 2 +
        ν⁻¹ * (M ^ 2 * formNorm A uCurr ^ 2 * formNorm A (uTildeNext - uHatCurr) ^ 2) := by
    have h1 := (le_abs_self _).trans hb
    have h3 : (ν / 2) / 2 * formNorm A (uCurr - uHatCurr) ^ 2 +
        1 / (2 * (ν / 2)) * (M * formNorm A uCurr * formNorm A (uTildeNext - uHatCurr)) ^ 2 =
        (ν / 4) * formNorm A (uCurr - uHatCurr) ^ 2 +
          ν⁻¹ * (M ^ 2 * formNorm A uCurr ^ 2 * formNorm A (uTildeNext - uHatCurr) ^ 2) := by
      field_simp [hν.ne']; ring
    linarith [show M * formNorm A uCurr * formNorm A (uTildeNext - uHatCurr) *
      formNorm A (uCurr - uHatCurr) = formNorm A (uCurr - uHatCurr) *
        (M * formNorm A uCurr * formNorm A (uTildeNext - uHatCurr)) by ring]
  have hle1 : (ν / 2) * (formNorm A (uCurr - uTildeNext) ^ 2 + formNorm A (uCurr - uHatCurr) ^ 2 -
      formNorm A (uTildeNext - uHatCurr) ^ 2) =
      bStar uCurr (uTildeNext - uHatCurr) (uCurr - uHatCurr) := by rw [← hpol]; linarith
  have hle2 : ν⁻¹ * (M ^ 2 * formNorm A uCurr ^ 2) * formNorm A (uTildeNext - uHatCurr) ^ 2 ≤
      ν * oseenKappa M ν F ^ 2 * L ^ 2 * formNorm A (uTildeNext - uHatCurr) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_sq (inv_nonneg.mpr hν.le))
      (sq_nonneg (formNorm A (uTildeNext - uHatCurr)))).trans_eq ?_; field_simp [hν.ne']
  exact le_of_mul_le_mul_left (show ν * formNorm A (uCurr - uHatCurr) ^ 2 ≤
    ν * ((2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2) * formNorm A (uTildeNext - uHatCurr) ^ 2) by
    nlinarith [sq_nonneg (formNorm A (uCurr - uTildeNext))]) hν

/-- Step-level reverse bound
$(1 - K \sigma) \|\tilde{u}_{\mathrm{next}} - \hat{u}_{\mathrm{curr}}\|_A^2 \le
\|u_{\mathrm{curr}} - \hat{u}_{\mathrm{curr}}\|_A^2$. -/
theorem one_sub_mul_formNorm_picard_sub_uHat_sq_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F K : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) {f : Vh →ₗ[ℝ] ℝ} {uHatCurr uCurr uTildeNext : Vh}
    (hskew : bStar (uCurr - uHatCurr) (uTildeNext - uHatCurr) (uTildeNext - uHatCurr) = 0)
    (hb : |bStar uHatCurr (uTildeNext - uCurr) (uTildeNext - uHatCurr)| ≤
      M * formNorm A uHatCurr * formNorm A (uTildeNext - uCurr) *
        formNorm A (uTildeNext - uHatCurr))
    (huHat : formNorm A uHatCurr ≤ K * (ν⁻¹ * F)) (hKσ : K * oseenKappa M ν F ≤ 1)
    (hnewt : IsNewtonNSStep A bStar ν f uHatCurr uCurr)
    (hpic : IsOseenPicardStep A bStar ν f uCurr uTildeNext) :
    (1 - K * oseenKappa M ν F) * formNorm A (uTildeNext - uHatCurr) ^ 2 ≤
      formNorm A (uCurr - uHatCurr) ^ 2 := by
  have heq := oseenPicard_newton_diff_eq hnewt hpic (uTildeNext - uHatCurr)
  have h1 : bStar uCurr (uTildeNext - uCurr) (uTildeNext - uHatCurr) =
      bStar uHatCurr (uTildeNext - uCurr) (uTildeNext - uHatCurr) +
        bStar (uCurr - uHatCurr) (uTildeNext - uCurr) (uTildeNext - uHatCurr) := by
    have huc : bStar uCurr = bStar uHatCurr + bStar (uCurr - uHatCurr) := by
      rw [← map_add, add_sub_cancel]
    rw [huc, LinearMap.add_apply, LinearMap.add_apply]
  have h2 : bStar (uCurr - uHatCurr) (uTildeNext - uCurr) (uTildeNext - uHatCurr) +
      bStar (uCurr - uHatCurr) (uCurr - uHatCurr) (uTildeNext - uHatCurr) = 0 := by
    have hsum : (uTildeNext - uCurr) + (uCurr - uHatCurr) = uTildeNext - uHatCurr := by abel
    rw [← LinearMap.add_apply, ← map_add, hsum, hskew]
  have hvar : ν * A (uTildeNext - uCurr) (uTildeNext - uHatCurr) =
      -bStar uHatCurr (uTildeNext - uCurr) (uTildeNext - uHatCurr) := by linarith
  have hpol : 2 * A (uTildeNext - uCurr) (uTildeNext - uHatCurr) =
      formNorm A (uTildeNext - uCurr) ^ 2 + formNorm A (uTildeNext - uHatCurr) ^ 2 -
        formNorm A (uCurr - uHatCurr) ^ 2 := by
    have h := two_mul_apply_eq_formNorm_sq_sub hA (uTildeNext - uCurr) (uTildeNext - uHatCurr)
    rwa [show (uTildeNext - uCurr) - (uTildeNext - uHatCurr) = -(uCurr - uHatCurr) by abel,
      formNorm_neg] at h
  have hM_bd : M * formNorm A uHatCurr ≤ ν * (K * oseenKappa M ν F) := by
    refine (mul_le_mul_of_nonneg_left huHat hM).trans_eq ?_
    rw [oseenKappa_def]; field_simp [hν.ne']
  have hKσ_nn : 0 ≤ K * oseenKappa M ν F :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hM (formNorm_nonneg A _)).trans hM_bd) hν
  have hy : M * formNorm A uHatCurr * formNorm A (uTildeNext - uCurr) *
      formNorm A (uTildeNext - uHatCurr) ≤ (ν / 2) * (K * oseenKappa M ν F) *
        (formNorm A (uTildeNext - uCurr) ^ 2 + formNorm A (uTildeNext - uHatCurr) ^ 2) := by
    have hs1 : M * formNorm A uHatCurr * formNorm A (uTildeNext - uCurr) *
        formNorm A (uTildeNext - uHatCurr) ≤ (ν * (K * oseenKappa M ν F)) *
          (formNorm A (uTildeNext - uCurr) * formNorm A (uTildeNext - uHatCurr)) := by
      rw [mul_assoc (M * formNorm A uHatCurr)]
      exact mul_le_mul_of_nonneg_right hM_bd
        (mul_nonneg (formNorm_nonneg A _) (formNorm_nonneg A _))
    have hmid : (ν * (K * oseenKappa M ν F)) *
        (formNorm A (uTildeNext - uCurr) * formNorm A (uTildeNext - uHatCurr)) =
        (ν / 2) * (K * oseenKappa M ν F) *
          (2 * formNorm A (uTildeNext - uCurr) * formNorm A (uTildeNext - uHatCurr)) := by ring
    exact hs1.trans (hmid ▸ mul_le_mul_of_nonneg_left
      (two_mul_le_add_sq _ _) (mul_nonneg (half_pos hν).le hKσ_nn))
  have hnu2 : ν * A (uTildeNext - uCurr) (uTildeNext - uHatCurr) =
      (ν / 2) * (formNorm A (uTildeNext - uCurr) ^ 2 + formNorm A (uTildeNext - uHatCurr) ^ 2 -
        formNorm A (uCurr - uHatCurr) ^ 2) := by rw [← hpol]; ring
  have hneg := (neg_le_abs _).trans hb
  have hdiv := le_of_mul_le_mul_left (show (ν / 2) * ((1 - K * oseenKappa M ν F) *
      (formNorm A (uTildeNext - uCurr) ^ 2 + formNorm A (uTildeNext - uHatCurr) ^ 2)) ≤
      (ν / 2) * formNorm A (uCurr - uHatCurr) ^ 2 by linarith) (half_pos hν)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
    (sub_nonneg.mpr hKσ)).trans hdiv

/-- Step-level norm-equivalence ratio $C$. -/
def stepEquivRatio (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (L σ : ℝ) (uHatCurr uCurr uTildeNext : Vh) : ℝ :=
  if formNorm A (uCurr - uHatCurr) = 0 then (Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2))⁻¹
  else formNorm A (uTildeNext - uHatCurr) / formNorm A (uCurr - uHatCurr)

/-- Explicit formula unfolding `stepEquivRatio`. -/
lemma stepEquivRatio_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (L σ : ℝ)
    (uHatCurr uCurr uTildeNext : Vh) :
    stepEquivRatio A L σ uHatCurr uCurr uTildeNext =
      if formNorm A (uCurr - uHatCurr) = 0 then (Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2))⁻¹
      else formNorm A (uTildeNext - uHatCurr) / formNorm A (uCurr - uHatCurr) := by rfl

/-- Two-sided bounds and scaling identities for `stepEquivRatio`. -/
theorem stepEquivRatio_spec {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {L σ K : ℝ}
    (uHatCurr uCurr uTildeNext : Vh) (hKσ_nn : 0 ≤ K * σ) (hKσ : K * σ < 1)
    (h1 : formNorm A (uCurr - uHatCurr) ^ 2 ≤
      (2 + 4 * σ ^ 2 * L ^ 2) * formNorm A (uTildeNext - uHatCurr) ^ 2)
    (h2 : (1 - K * σ) * formNorm A (uTildeNext - uHatCurr) ^ 2 ≤
      formNorm A (uCurr - uHatCurr) ^ 2) :
    let C := stepEquivRatio A L σ uHatCurr uCurr uTildeNext
    0 < C ∧ (Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2))⁻¹ ≤ C ∧ C ≤ (Real.sqrt (1 - K * σ))⁻¹ ∧
      C⁻¹ ≤ Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2) ∧
      formNorm A (uTildeNext - uHatCurr) = C * formNorm A (uCurr - uHatCurr) ∧
      formNorm A (uCurr - uHatCurr) = C⁻¹ * formNorm A (uTildeNext - uHatCurr) := by
  set a := formNorm A (uCurr - uHatCurr); set b := formNorm A (uTildeNext - uHatCurr)
  set S := Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2); set T := Real.sqrt (1 - K * σ)
  have ha_nn : 0 ≤ a := formNorm_nonneg A _; have hb_nn : 0 ≤ b := formNorm_nonneg A _
  have hS_arg_pos : 0 < 2 + 4 * σ ^ 2 * L ^ 2 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hS_arg_pos
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (sub_pos.mpr hKσ)
  have hSinv_le_Tinv : S⁻¹ ≤ T⁻¹ :=
    (inv_le_inv₀ hS_pos hT_pos).mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg (σ * L)]))
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      rw [ha0, sq (0 : ℝ), zero_mul] at h2
      exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg b))
    rw [show stepEquivRatio A L σ uHatCurr uCurr uTildeNext = S⁻¹ by
      simp [stepEquivRatio_def, show formNorm A (uCurr - uHatCurr) = 0 from ha0, S]]
    refine ⟨inv_pos.mpr hS_pos, le_rfl, hSinv_le_Tinv, by rw [inv_inv],
      by rw [ha0, hb0, mul_zero], by rw [ha0, hb0, mul_zero]⟩
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nn fun hb0 ↦ by
      rw [← hb0, sq (0 : ℝ), zero_mul, mul_zero] at h1; nlinarith [sq_pos_of_pos ha_pos]
    rw [show stepEquivRatio A L σ uHatCurr uCurr uTildeNext = b / a by
      simp [stepEquivRatio_def, show formNorm A (uCurr - uHatCurr) ≠ 0 from ha0, b, a]]
    have hlo : S⁻¹ ≤ b / a := by
      rw [← inv_div, inv_le_inv₀ hS_pos (div_pos ha_pos hb_pos), div_le_iff₀ hb_pos]
      have hsq : a ^ 2 ≤ (S * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hS_arg_pos.le]; exact h1
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hS_pos.le hb_nn) (by simpa [sq] using hsq)
    have hhi : b / a ≤ T⁻¹ := by
      rw [div_le_iff₀ ha_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀' hT_pos]
      have hsq : (T * b) ^ 2 ≤ a ^ 2 := by rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hKσ).le]; exact h2
      exact nonneg_le_nonneg_of_sq_le_sq ha_nn (by simpa [sq] using hsq)
    refine ⟨div_pos hb_pos ha_pos, hlo, hhi,
      (by rw [← inv_inv S]; exact (inv_le_inv₀ (div_pos hb_pos ha_pos)
        (inv_pos.mpr hS_pos)).mpr hlo),
      by field_simp [ha_pos.ne'], by field_simp [ha_pos.ne', hb_pos.ne']⟩

/-- Indexed norm-equivalence ratio $C_k$ along a trajectory. -/
def aapnEquivRatio (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (L σ : ℝ) (u uHat uTilde : ℕ → Vh) (k : ℕ) : ℝ :=
  stepEquivRatio A L σ (uHat k) (u k) (uTilde (k + 1))

/-- Explicit formula unfolding `aapnEquivRatio`. -/
lemma aapnEquivRatio_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (L σ : ℝ) (u uHat uTilde : ℕ → Vh) (k : ℕ) :
    aapnEquivRatio A L σ u uHat uTilde k =
      stepEquivRatio A L σ (uHat k) (u k) (uTilde (k + 1)) := by rfl

section TrajectoryEquiv

variable {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ}
  {f : Vh →ₗ[ℝ] ℝ} {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}

/-- Trajectory-level quadratic defect
$\|\tilde{u}_{k+1} - u_k\|_A \le \nu^{-1} M \|u_k - \hat{u}_k\|_A^2$ for $k \ge 1$. -/
theorem formNorm_uTilde_sub_u_le_sq_of_aapn1 (hA : IsInnerProductForm A) {M : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 1 ≤ k) :
    formNorm A (uTilde (k + 1) - u k) ≤ ν⁻¹ * M * formNorm A (u k - uHat k) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact formNorm_oseenPicard_sub_newton_le hA hν hM (hskew _ _) (hbBound _ _ _)
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj m).2.2.2
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (m + 1)).1

/-- Trajectory-level bound $\|u_k - \hat{u}_k\|_A^2 \le (2 + 4 \sigma^2 L^2)
\|\tilde{u}_{k+1} - \hat{u}_k\|_A^2$ for $k \ge 1$. -/
theorem formNorm_u_sub_uHat_sq_le_of_aapn1 (hA : IsInnerProductForm A) {M F L : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hL : HasBoundedIterates A ν F u L) {k : ℕ} (hk : 1 ≤ k) :
    formNorm A (u k - uHat k) ^ 2 ≤
      (2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2) * formNorm A (uTilde (k + 1) - uHat k) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact formNorm_newton_sub_uHat_sq_le hA hν (hskew _ _) (hskew _ _) (hbBound _ _ _)
    (hL.2 (m + 1)) (isAAPicardNewtonDepthOneTrajectory_step_core htraj m).2.2.2
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (m + 1)).1

/-- Trajectory-level reverse equivalence bound for $k \ge 1$. -/
theorem one_sub_mul_formNorm_uTilde_sub_uHat_sq_le_of_aapn1 (hA : IsInnerProductForm A)
    {M F C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - max 1 L * C_A * oseenKappa M ν F) * formNorm A (uTilde (k + 1) - uHat k) ^ 2 ≤
      formNorm A (u k - uHat k) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact one_sub_mul_formNorm_picard_sub_uHat_sq_le hA hν hM (hskew _ _) (hbBound _ _ _)
    (formNorm_uHat_le_of_aapn1 hA hν hF hf hskew htraj hCA hL m) (by linarith)
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj m).2.2.2
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (m + 1)).1

/-- Complete norm-equivalence package for `aapnEquivRatio` at every $k \ge 1$. -/
theorem aapnEquivRatio_spec_of_aapn1 (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) {k : ℕ} (hk : 1 ≤ k) :
    let σ := oseenKappa M ν F; let C := aapnEquivRatio A L σ u uHat uTilde k
    0 < C ∧ (Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2))⁻¹ ≤ C ∧ C ≤ (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ ∧
      C⁻¹ ≤ Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2) ∧
      formNorm A (uTilde (k + 1) - uHat k) = C * formNorm A (u k - uHat k) ∧
      formNorm A (u k - uHat k) = C⁻¹ * formNorm A (uTilde (k + 1) - uHat k) := by
  have hKσ_nn : 0 ≤ max 1 L * C_A * oseenKappa M ν F :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left 1 L)) hCA.1.le)
      (oseenKappa_nonneg hM hF)
  exact stepEquivRatio_spec (uHat k) (u k) (uTilde (k + 1)) hKσ_nn (by linarith)
    (formNorm_u_sub_uHat_sq_le_of_aapn1 hA hν hskew hbBound htraj hL hk)
    (one_sub_mul_formNorm_uTilde_sub_uHat_sq_le_of_aapn1 hA hν hM hF hf hskew hbBound htraj
      hCA hL hσCL hk)

/-- Upper perturbation bound $C_k \le 1 + \nu^{-1} M \|u_k - \hat{u}_k\|_A$ for $k \ge 1$. -/
lemma aapnEquivRatio_le_one_add (hA : IsInnerProductForm A) {M F L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 1 ≤ k) :
    aapnEquivRatio A L (oseenKappa M ν F) u uHat uTilde k ≤
      1 + ν⁻¹ * M * formNorm A (u k - uHat k) := by
  rw [aapnEquivRatio_def, stepEquivRatio_def]; set a := formNorm A (u k - uHat k)
  split_ifs with ha
  · rw [ha, mul_zero, add_zero]
    have hS : (1 : ℝ) ≤ Real.sqrt (2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (oseenKappa M ν F * L)])
    exact inv_le_one_of_one_le₀ hS
  · have ha_pos : 0 < a := lt_of_le_of_ne (formNorm_nonneg A _) (Ne.symm ha)
    have htri := formNorm_sub_le hA (uTilde (k + 1)) (u k) (uHat k)
    have hq := formNorm_uTilde_sub_u_le_sq_of_aapn1 hA hν hM hskew hbBound htraj hk
    refine (div_le_iff₀ ha_pos).mpr ?_; nlinarith [htri, hq]

end TrajectoryEquiv

end NormEquivalence

/-! ### Section 3.1d: Newton Successive Difference Bounds (`lemma20`) -/

section NewtonDifferenceBounds

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Exact variational difference identity `\eqref{eqn:equi03}` between two consecutive Newton steps.
-/
theorem newton_pair_diff_eq {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {uHat0 u0 uHat1 u1 : Vh} (h0 : IsNewtonNSStep A bStar ν f uHat0 u0)
    (h1 : IsNewtonNSStep A bStar ν f uHat1 u1) (v : Vh) :
    ν * A (u1 - u0) v + bStar (u0 - uHat0) (uHat1 - uHat0) v +
      bStar (u1 - u0) uHat1 v - bStar (uHat1 - uHat0) (uHat1 - u0) v +
      bStar uHat1 (u1 - u0) v = 0 := by
  have h0v := isNewtonNSStep_iff.mp h0 v; have h1v := isNewtonNSStep_iff.mp h1 v
  have hid : (ν * A u1 v + bStar uHat1 u1 v + bStar u1 uHat1 v - bStar uHat1 uHat1 v) -
      (ν * A u0 v + bStar uHat0 u0 v + bStar u0 uHat0 v - bStar uHat0 uHat0 v) =
      ν * A (u1 - u0) v + bStar (u0 - uHat0) (uHat1 - uHat0) v +
        bStar (u1 - u0) uHat1 v - bStar (uHat1 - uHat0) (uHat1 - u0) v +
        bStar uHat1 (u1 - u0) v := by simp only [map_sub, LinearMap.sub_apply]; ring
  linarith

/-- Step-level Newton successive difference bound: whenever $\|\hat{u}_1\|_A \le K \nu^{-1} F$,
$\nu(1 - \sigma K)\|u_1 - u_0\|_A \le M\|u_0 - \hat{u}_0\|_A^2 +
2M\|\hat{u}_1 - \hat{u}_0\|_A^2$. -/
theorem mul_formNorm_newton_pair_sub_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F K : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : Vh →ₗ[ℝ] ℝ} {uHat0 u0 uHat1 u1 : Vh} (hskew : bStar uHat1 (u1 - u0) (u1 - u0) = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (huHat1 : formNorm A uHat1 ≤ K * (ν⁻¹ * F))
    (h0 : IsNewtonNSStep A bStar ν f uHat0 u0) (h1 : IsNewtonNSStep A bStar ν f uHat1 u1) :
    ν * (1 - oseenKappa M ν F * K) * formNorm A (u1 - u0) ≤
      M * formNorm A (u0 - uHat0) ^ 2 + 2 * M * formNorm A (uHat1 - uHat0) ^ 2 := by
  set d := u1 - u0
  by_cases hd0 : formNorm A d = 0
  · rw [hd0, mul_zero]; positivity
  · have hd_pos : 0 < formNorm A d := lt_of_le_of_ne (formNorm_nonneg A d) (Ne.symm hd0)
    have heq := newton_pair_diff_eq h0 h1 d
    rw [hskew, add_zero, ← formNorm_sq hA d] at heq
    change ν * formNorm A d ^ 2 + bStar (u0 - uHat0) (uHat1 - uHat0) d +
      bStar d uHat1 d - bStar (uHat1 - uHat0) (uHat1 - u0) d = 0 at heq
    have hM_bd : M * formNorm A uHat1 ≤ ν * (oseenKappa M ν F * K) := by
      refine (mul_le_mul_of_nonneg_left huHat1 hM).trans_eq ?_
      rw [oseenKappa_def]; field_simp [hν.ne']
    have htri : formNorm A (uHat1 - u0) ≤ formNorm A (uHat1 - uHat0) + formNorm A (u0 - uHat0) := by
      simpa [← formNorm_neg A (u0 - uHat0)] using formNorm_sub_le hA uHat1 uHat0 u0
    have hb1 := (abs_le.mp (hbBound d uHat1 d)).1
    have hb2 := (abs_le.mp (hbBound (u0 - uHat0) (uHat1 - uHat0) d)).1
    have hb3 := (abs_le.mp (hbBound (uHat1 - uHat0) (uHat1 - u0) d)).2
    have hbd1 : M * formNorm A d * formNorm A uHat1 * formNorm A d ≤
        ν * (oseenKappa M ν F * K) * formNorm A d ^ 2 := by
      nlinarith [sq_nonneg (formNorm A d), hM_bd]
    have hbd3 : M * formNorm A (uHat1 - uHat0) * formNorm A (uHat1 - u0) * formNorm A d ≤
        M * formNorm A (uHat1 - uHat0) *
          (formNorm A (uHat1 - uHat0) + formNorm A (u0 - uHat0)) * formNorm A d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htri (mul_nonneg hM (formNorm_nonneg A _))) (formNorm_nonneg A d)
    have hMab : 2 * M * formNorm A (u0 - uHat0) * formNorm A (uHat1 - uHat0) ≤
        M * (formNorm A (u0 - uHat0) ^ 2 + formNorm A (uHat1 - uHat0) ^ 2) := by
      nlinarith [hM, two_mul_le_add_sq (formNorm A (u0 - uHat0)) (formNorm A (uHat1 - uHat0))]
    exact le_of_mul_le_mul_right (by nlinarith [formNorm_nonneg A d, hMab]) hd_pos

/-- Lemma 3.8 (`lemma20`, `\eqref{eqn:newterr}`): successive Newton difference bound for $k \ge 1$.
-/
theorem formNorm_u_succ_sub_le_of_aapn1 {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) {k : ℕ} (hk : 1 ≤ k) :
    let σ := oseenKappa M ν F; let C := aapnEquivRatio A L σ u uHat uTilde k
    let θ := aapn1Gain A u uTilde α (k + 1)
    formNorm A (u (k + 1) - u k) ≤
      (6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / (1 - σ * C_A * max 1 L) *
        formNorm A (u k - u (k - 1)) ^ 2 +
      ((C⁻¹ ^ 2 + 6) * ν⁻¹ * M) / (1 - σ * C_A * max 1 L) *
        formNorm A (uTilde (k + 1) - uHat k) ^ 2 +
      (6 * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (k + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4) /
        (1 - σ * C_A * max 1 L) * formNorm A (uTilde (k + 1) - uHat k) ^ 4 := by
  dsimp only; set σ := oseenKappa M ν F; set C := aapnEquivRatio A L σ u uHat uTilde k
  set θ := aapn1Gain A u uTilde α (k + 1); set r := formNorm A (uTilde (k + 1) - uHat k)
  set d := formNorm A (u k - u (k - 1))
  have hC := aapnEquivRatio_spec_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL hk
  have hu_eq : formNorm A (u k - uHat k) ^ 2 = C⁻¹ ^ 2 * r ^ 2 := by rw [hC.2.2.2.2.2, mul_pow]
  have hθ_nn : 0 ≤ θ := (aapn1Gain_mem_Icc htraj (by omega)).1
  have h1mβ : 0 ≤ 1 - β (k + 1) :=
    sub_nonneg.mpr (isAAPicardNewtonDepthOneTrajectory_step_core htraj k).2.2.1
  have hq : formNorm A (uTilde (k + 1) - u k) ≤ ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2) := by
    rw [← hu_eq]; exact formNorm_uTilde_sub_u_le_sq_of_aapn1 hA hν hM hskew hbBound htraj hk
  have hhat : formNorm A (uHat (k + 1) - uHat k) ≤
      r + σ * C_A * d + (1 - β (k + 1)) * θ * (ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2)) := by
    linarith [formNorm_uHat_sub_le_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hk,
      mul_le_mul_of_nonneg_left hq (mul_nonneg h1mβ hθ_nn)]
  have hhat_sq : formNorm A (uHat (k + 1) - uHat k) ^ 2 ≤
      3 * (r ^ 2 + σ ^ 2 * C_A ^ 2 * d ^ 2 +
        (1 - β (k + 1)) ^ 2 * θ ^ 2 * ν⁻¹ ^ 2 * M ^ 2 * C⁻¹ ^ 4 * r ^ 4) := by
    have h3 : (r + σ * C_A * d + (1 - β (k + 1)) * θ * (ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2))) ^ 2 ≤
        3 * (r ^ 2 + (σ * C_A * d) ^ 2 +
          ((1 - β (k + 1)) * θ * (ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2))) ^ 2) := by
      nlinarith [sq_nonneg (r - σ * C_A * d),
        sq_nonneg (σ * C_A * d - (1 - β (k + 1)) * θ * (ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2))),
        sq_nonneg (r - (1 - β (k + 1)) * θ * (ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2)))]
    exact (pow_le_pow_left₀ (formNorm_nonneg A _) hhat 2).trans (h3.trans_eq (by ring))
  have hm := mul_formNorm_newton_pair_sub_le hA hν hM (K := max 1 L * C_A) (hskew _ _)
    (fun x y z ↦ hbBound x y z) (formNorm_uHat_le_of_aapn1 hA hν hF hf hskew htraj hCA hL k)
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 1)).2.2.2
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj k).2.2.2
  rw [show k - 1 + 1 = k by omega] at hm
  have hcomb : ν * (1 - σ * C_A * max 1 L) * formNorm A (u (k + 1) - u k) ≤
      6 * M * σ ^ 2 * C_A ^ 2 * d ^ 2 + (C⁻¹ ^ 2 + 6) * M * r ^ 2 +
        6 * ν⁻¹ ^ 2 * M ^ 3 * (1 - β (k + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4 * r ^ 4 := by
    have h1 : M * formNorm A (u k - uHat k) ^ 2 = M * (C⁻¹ ^ 2 * r ^ 2) := by rw [hu_eq]
    have h2 : 2 * M * formNorm A (uHat (k + 1) - uHat k) ^ 2 ≤
        2 * M * (3 * (r ^ 2 + σ ^ 2 * C_A ^ 2 * d ^ 2 +
          (1 - β (k + 1)) ^ 2 * θ ^ 2 * ν⁻¹ ^ 2 * M ^ 2 * C⁻¹ ^ 4 * r ^ 4)) :=
      mul_le_mul_of_nonneg_left hhat_sq (by linarith)
    nlinarith [hm, h1, h2]
  exact ((le_div_iff₀' (mul_pos hν (sub_pos.mpr hσCL))).mpr hcomb).trans_eq
    (by field_simp [hν.ne', (sub_pos.mpr hσCL).ne'])

end NewtonDifferenceBounds

end Papers.arxiv_2501_08855
