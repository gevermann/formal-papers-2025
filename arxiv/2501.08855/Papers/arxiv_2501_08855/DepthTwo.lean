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

public import Papers.arxiv_2501_08855.GeneralConvergence

/-!
# Depth-Two AAPicard–Newton (`m = 2`) and `\eqref{eqn:thetam}` Counterexample

Under standard Lean axioms, this module formalizes Section 3.2 (`m = 2`) of Muhammad
Mohebujjaman, Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of
Newton's method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855`) together with
a concrete disproof of the `\eqref{eqn:thetam}` denominator bound:
1. Algorithm `alg:aapn2` (`aapn2ResidualVec`, `aapn2ResidualComb`, `aapn2HatUpdate`,
   `IsAAPicardNewtonDepthTwoStep`, `IsAAPicardNewtonDepthTwoTrajectory`), depth-$2$ Anderson gain
   `aapn2Gain` (`\eqref{eqn:theta2}`), and uniform weight bound `HasBoundedDepthTwoWeights`
   (`ass:aapn2`, `\eqref{eqn:aa2}`).
2. Embedding `IsAAPicardNewtonDepthTwoTrajectory.toGeneralDepth` into general depth $m = 2$,
   deducing `\eqref{eqn:haterrm2}` (`formNorm_uHat_sub_le_of_aapn2`), Lemma `lemma20m2`
   (`formNorm_u_succ_sub_le_of_aapn2`), Theorem `thm:aapn21` (`aapn2_quadratic_convergence`,
   `\eqref{eqn:conv2}`), Remark `\eqref{eqn:conv2beta}` (`aapn2_quadratic_convergence_beta_one`),
   strict gain improvement $\theta_{k,2} < \theta_{k,1} \le 1$ (`aapn2Gain_lt_depthOne_of_ne`),
   and concrete PDE specializations on `solenoidalH10Submodule Ω` and Galerkin subspaces
   `Vh ≤ SobolevH10Vec Ω`.
3. Concrete compiling counterexample (`errata_thetam_denominator_exceeds_one`) showing that the
   literal denominator $\|\nabla(\tilde{u}_{k+1} - \hat{u}_k)\|$ printed in `\eqref{eqn:thetam}`
   yields a ratio strictly greater than $1$ on a planar system satisfying all standing hypotheses
   and Step-2 optimality.

## Main declarations

- `aapn2ResidualVec`, `aapn2ResidualComb`, `aapn2HatUpdate`, `aapn2HatUpdate_eq_sub_smul_residual`,
  `IsAAPicardNewtonDepthTwoStep`, `IsAAPicardNewtonDepthTwoTrajectory`, `aapn2Gain`,
  `HasBoundedDepthTwoWeights`, `depthTwoCoeffPack`,
  `IsAAPicardNewtonDepthTwoTrajectory.toGeneralDepth`.
- `formNorm_uHat_sub_le_of_aapn2`, `formNorm_u_succ_sub_le_of_aapn2`, `aapn2QuadraticRHS`,
  `aapn2_quadratic_convergence`, `aapn2_quadratic_convergence_beta_one`,
  `aapn2Gain_lt_depthOne_of_ne`, `solenoidal_aapn2_convergence`, `galerkin_aapn2_convergence`.
- `errata_thetam_denominator_exceeds_one`.

## Source correspondence

- Source: `AAPicardNewton_7_30_25.tex`, Section 3.2 (lines 867–1176)
  and Section 3.3 `\eqref{eqn:thetam}` (lines 1204–1208).
- Algorithm `alg:aapn2`, Assumption `ass:aapn2`, Lemma `lemma20m2`, Theorem `thm:aapn21`:
  `IsAAPicardNewtonDepthTwoTrajectory`, `HasBoundedDepthTwoWeights`,
  `formNorm_u_succ_sub_le_of_aapn2`, `aapn2_quadratic_convergence`,
  `aapn2_quadratic_convergence_beta_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08855

open Bornology Finset Set TopologicalSpace TauCeti.PDE
open scoped BigOperators InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 3.2: Depth-Two AAPicard–Newton (`m = 2`: `alg:aapn2`, `lemma20m2`, `thm:aapn21`) -/

section DepthTwo

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Stepwise depth-$2$ residual combination (`\eqref{eqn:min2}`):
$(1 - \alpha^1 - \alpha^2)(\tilde{u}_{\mathrm{curr}} - u_{\mathrm{curr}}) +
\alpha^1(\tilde{u}_{\mathrm{prev1}} - u_{\mathrm{prev1}}) +
\alpha^2(\tilde{u}_{\mathrm{prev2}} - u_{\mathrm{prev2}})$. -/
def aapn2ResidualVec (uPrev2 uPrev1 uCurr uTildePrev2 uTildePrev1 uTildeCurr : Vh)
    (α₁ α₂ : ℝ) : Vh :=
  (1 - α₁ - α₂) • (uTildeCurr - uCurr) + α₁ • (uTildePrev1 - uPrev1) +
    α₂ • (uTildePrev2 - uPrev2)

/-- Indexed depth-$2$ residual combination $w_{k,2}^\alpha$ at iterate index $k$. -/
def aapn2ResidualComb (u uTilde : ℕ → Vh) (α₁ α₂ : ℕ → ℝ) (k : ℕ) : Vh :=
  aapn2ResidualVec (u (k - 3)) (u (k - 2)) (u (k - 1))
    (uTilde (k - 2)) (uTilde (k - 1)) (uTilde k) (α₁ k) (α₂ k)

/-- Stepwise depth-$2$ Step-2 update (`\eqref{hatu_dfn2}`). -/
def aapn2HatUpdate (uPrev2 uPrev1 uCurr uTildePrev2 uTildePrev1 uTildeCurr : Vh)
    (α₁ α₂ β : ℝ) : Vh :=
  β • ((1 - α₁ - α₂) • uTildeCurr + α₁ • uTildePrev1 + α₂ • uTildePrev2) +
    (1 - β) • ((1 - α₁ - α₂) • uCurr + α₁ • uPrev1 + α₂ • uPrev2)

/-- Residual-correction equivalence `\eqref{hatu_dfn2}` for depth $m = 2$. -/
theorem aapn2HatUpdate_eq_sub_smul_residual
    (uPrev2 uPrev1 uCurr uTildePrev2 uTildePrev1 uTildeCurr : Vh) (α₁ α₂ β : ℝ) :
    aapn2HatUpdate uPrev2 uPrev1 uCurr uTildePrev2 uTildePrev1 uTildeCurr α₁ α₂ β =
      (1 - α₁ - α₂) • uTildeCurr + α₁ • uTildePrev1 + α₂ • uTildePrev2 -
        (1 - β) • aapn2ResidualVec uPrev2 uPrev1 uCurr
          uTildePrev2 uTildePrev1 uTildeCurr α₁ α₂ := by
  rw [aapn2HatUpdate, aapn2ResidualVec]; module

/-- Step $k + 1$ ($k \ge 2$) of Algorithm `alg:aapn2`. -/
def IsAAPicardNewtonDepthTwoStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (u uTilde uHat : ℕ → Vh) (α₁ α₂ β : ℕ → ℝ) (k : ℕ) : Prop :=
  IsOseenPicardStep A bStar ν f (u k) (uTilde (k + 1)) ∧
    0 < β (k + 1) ∧ β (k + 1) ≤ 1 ∧
    (∀ γ₁ γ₂ : ℝ, formNorm A (aapn2ResidualComb u uTilde α₁ α₂ (k + 1)) ≤
      formNorm A (aapn2ResidualVec (u (k - 2)) (u (k - 1)) (u k)
        (uTilde (k - 1)) (uTilde k) (uTilde (k + 1)) γ₁ γ₂)) ∧
    uHat (k + 1) = aapn2HatUpdate (u (k - 2)) (u (k - 1)) (u k)
      (uTilde (k - 1)) (uTilde k) (uTilde (k + 1)) (α₁ (k + 1)) (α₂ (k + 1)) (β (k + 1)) ∧
    IsNewtonNSStep A bStar ν f (uHat (k + 1)) (u (k + 1))

/-- Packaged depth-$2$ coefficient family `α₂d k j` for bridging to `IsAAPicardNewtonTrajectory`
at $m = 2$. -/
def depthTwoCoeffPack (α₁ α₂ : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if j = 1 then α₁ n else if j = 2 then α₂ n else 0

/-- Full trajectory predicate for Algorithm `alg:aapn2` ($m_k = \min\{k - 1, 2\}$: steps $k = 0, 1$
have $m_k = 0$, step $k = 2$ has $m_2 = 1$, and steps $k \ge 3$ use the full depth-$2$ stencil). -/
def IsAAPicardNewtonDepthTwoTrajectory (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (u uTilde uHat : ℕ → Vh) (α₁ α₂ β : ℕ → ℝ) : Prop :=
  IsAAPicardNewtonStep A bStar ν f u uTilde uHat (fun _ _ ↦ 0) β 2 0 ∧
    IsAAPicardNewtonStep A bStar ν f u uTilde uHat (fun _ _ ↦ 0) β 2 1 ∧
    IsAAPicardNewtonStep A bStar ν f u uTilde uHat (depthTwoCoeffPack α₁ α₂) β 2 2 ∧
    ∀ k : ℕ, 3 ≤ k → IsAAPicardNewtonDepthTwoStep A bStar ν f u uTilde uHat α₁ α₂ β k

/-- Depth-$2$ Anderson gain $\theta_{k,2} = \|w_{k,2}^\alpha\|_A / \|\tilde{u}_k - u_{k-1}\|_A$
(`\eqref{eqn:theta2}`). -/
def aapn2Gain (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde : ℕ → Vh) (α₁ α₂ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if formNorm A (uTilde k - u (k - 1)) = 0 then 0
  else formNorm A (aapn2ResidualComb u uTilde α₁ α₂ k) / formNorm A (uTilde k - u (k - 1))

/-- Assumption `ass:aapn2` (`\eqref{eqn:aa2}`): uniform $\ell^1$ bound
$|1 - \alpha_{k+1}^1 - \alpha_{k+1}^2| + |\alpha_{k+1}^1| + |\alpha_{k+1}^2| \le C_A$ together with
the depth-$1$ startup step bound $|1 - \alpha_3^1| + |\alpha_3^1| \le C_A$ at $k = 2$. -/
def HasBoundedDepthTwoWeights (α₁ α₂ : ℕ → ℝ) (C_A : ℝ) : Prop :=
  0 < C_A ∧ |1 - α₁ 3| + |α₁ 3| ≤ C_A ∧
    ∀ k : ℕ, |1 - α₁ (k + 1) - α₂ (k + 1)| + |α₁ (k + 1)| + |α₂ (k + 1)| ≤ C_A

lemma aapnmResidualComb_depthTwo_eq (u uTilde : ℕ → Vh) (α₁ α₂ : ℕ → ℝ) {k : ℕ} (hk : 3 ≤ k) :
    aapnmResidualComb u uTilde (depthTwoCoeffPack α₁ α₂) 2 k =
      aapn2ResidualComb u uTilde α₁ α₂ (k + 1) := by
  have hmk : aapnWindowDepth 2 k = 2 := aapnWindowDepth_eq_of_le hk
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [aapnmResidualComb_def, aapnmLeadingWeight_def, hmk, hIcc,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), depthTwoCoeffPack, ↓reduceIte,
    show (2 : ℕ) ≠ 1 by decide, aapn2ResidualComb, aapn2ResidualVec,
    show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega, show k + 1 - 3 = k - 2 by omega]
  module

lemma aapnmHatUpdate_depthTwo_eq (u uTilde : ℕ → Vh) (α₁ α₂ β : ℕ → ℝ) {k : ℕ} (hk : 3 ≤ k) :
    aapnmHatUpdate u uTilde (depthTwoCoeffPack α₁ α₂) β 2 k =
      aapn2HatUpdate (u (k - 2)) (u (k - 1)) (u k)
        (uTilde (k - 1)) (uTilde k) (uTilde (k + 1)) (α₁ (k + 1)) (α₂ (k + 1)) (β (k + 1)) := by
  have hmk : aapnWindowDepth 2 k = 2 := aapnWindowDepth_eq_of_le hk
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [aapnmHatUpdate_def, aapnmLeadingWeight_def, hmk, hIcc,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), depthTwoCoeffPack, ↓reduceIte,
    show (2 : ℕ) ≠ 1 by decide, aapn2HatUpdate,
    show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
  module

lemma aapn2Gain_eq_aapnmGain (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde : ℕ → Vh) (α₁ α₂ : ℕ → ℝ)
    {k : ℕ} (hk : 4 ≤ k) :
    aapn2Gain A u uTilde α₁ α₂ k =
      aapnmGain A u uTilde (depthTwoCoeffPack α₁ α₂) 2 (k - 1) := by
  rw [aapn2Gain, aapnmGain_def, aapnmResidualComb_depthTwo_eq u uTilde α₁ α₂ (by omega),
    show k - 1 + 1 = k by omega]

/-- Every `IsAAPicardNewtonDepthTwoTrajectory` embeds into `IsAAPicardNewtonTrajectory` at $m = 2$.
-/
theorem IsAAPicardNewtonDepthTwoTrajectory.toGeneralDepth
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ}
    {f : Vh →ₗ[ℝ] ℝ} {u uTilde uHat : ℕ → Vh} {α₁ α₂ β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthTwoTrajectory A bStar ν f u uTilde uHat α₁ α₂ β) :
    IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat (depthTwoCoeffPack α₁ α₂) β 2 := by
  rw [isAAPicardNewtonTrajectory_iff]
  intro k
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · obtain ⟨hp, hβ0, hβ1, hopt, huHat, hn⟩ :=
        (isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp htraj.1
      rw [isAAPicardNewtonStep_iff]
      refine ⟨hp, hβ0, hβ1, fun γ ↦ ?_, ?_, hn⟩
      · simp [aapnmResidualComb_zero]
      · simpa [aapnmHatUpdate_zero] using huHat
    · obtain ⟨hp, hβ0, hβ1, hopt, huHat, hn⟩ :=
        (isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp htraj.2.1
      rw [isAAPicardNewtonStep_iff]
      refine ⟨hp, hβ0, hβ1, fun γ ↦ ?_, ?_, hn⟩
      · simp [aapnmResidualComb_one]
      · simpa [aapnmHatUpdate_def] using huHat
    · exact htraj.2.2.1
  · obtain ⟨hp, hβ0, hβ1, hopt, huHat, hn⟩ := htraj.2.2.2 k hk3
    rw [isAAPicardNewtonStep_iff]
    refine ⟨hp, hβ0, hβ1, fun γ ↦ ?_, ?_, hn⟩
    · have hmk : aapnWindowDepth 2 k = 2 := aapnWindowDepth_eq_of_le hk3
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [aapnmResidualComb_depthTwo_eq u uTilde α₁ α₂ hk3]
      have hrw : aapnmResidualComb u uTilde
          (Function.update (depthTwoCoeffPack α₁ α₂) (k + 1) γ) 2 k =
          aapn2ResidualVec (u (k - 2)) (u (k - 1)) (u k)
            (uTilde (k - 1)) (uTilde k) (uTilde (k + 1)) (γ 1) (γ 2) := by
        simp only [aapnmResidualComb_def, aapnmLeadingWeight_def, hmk, hIcc,
          Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Function.update_self, aapn2ResidualVec,
          show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
        module
      rw [hrw]; exact hopt (γ 1) (γ 2)
    · rw [aapnmHatUpdate_depthTwo_eq u uTilde α₁ α₂ β hk3]; exact huHat

theorem HasBoundedDepthTwoWeights.toGeneralDepth {α₁ α₂ : ℕ → ℝ} {C_A : ℝ}
    (hCA : HasBoundedDepthTwoWeights α₁ α₂ C_A) :
    HasBoundedGeneralWeights (depthTwoCoeffPack α₁ α₂) 2 C_A := by
  rw [hasBoundedGeneralWeights_iff]
  refine ⟨hCA.1, fun k ↦ ?_⟩
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have h0 := hCA.2.2 0
    have hab1 := abs_add_le (1 - α₁ 1 - α₂ 1) (α₁ 1)
    have hab2 := abs_add_le (1 - α₂ 1) (α₂ 1)
    have hsub1 : 1 - α₁ 1 - α₂ 1 + α₁ 1 = 1 - α₂ 1 := by ring
    have hsub2 : 1 - α₂ 1 + α₂ 1 = (1 : ℝ) := by ring
    rw [hsub1] at hab1; rw [hsub2, abs_one] at hab2
    have h1 : (1 : ℝ) ≤ |1 - α₁ 1 - α₂ 1| + |α₁ 1| + |α₂ 1| := by linarith only [hab1, hab2]
    interval_cases k
    · simp only [aapnmLeadingWeight_zero, aapnWindowDepth_zero, Finset.Icc_eq_empty_of_lt
        (by decide : 0 < 1), Finset.sum_empty, add_zero, abs_one]
      linarith only [h0, h1]
    · simp only [aapnmLeadingWeight_one, aapnWindowDepth_one, Finset.Icc_eq_empty_of_lt
        (by decide : 0 < 1), Finset.sum_empty, add_zero, abs_one]
      linarith only [h0, h1]
    · have hmk2 : aapnWindowDepth 2 2 = 1 := by simp [aapnWindowDepth_def]
      simp only [aapnmLeadingWeight_def, hmk2, Finset.Icc_self, Finset.sum_singleton,
        depthTwoCoeffPack, ↓reduceIte]
      exact hCA.2.1
  · have hmk : aapnWindowDepth 2 k = 2 := aapnWindowDepth_eq_of_le hk3
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [aapnmLeadingWeight_def, hmk, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      depthTwoCoeffPack, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
    have h := hCA.2.2 k
    rwa [show 1 - (α₁ (k + 1) + α₂ (k + 1)) = 1 - α₁ (k + 1) - α₂ (k + 1) by ring, ← add_assoc]

/-- Equation `\eqref{eqn:haterrm2}`: successive $\hat{u}$ difference bound for $m = 2$
($k \ge 4$). -/
theorem formNorm_uHat_sub_le_of_aapn2 {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {u uTilde uHat : ℕ → Vh} {α₁ α₂ β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthTwoTrajectory A bStar ν f u uTilde uHat α₁ α₂ β)
    (hCA : HasBoundedDepthTwoWeights α₁ α₂ C_A) {k : ℕ} (hk : 4 ≤ k) :
    formNorm A (uHat k - uHat (k - 1)) ≤ formNorm A (uTilde k - uHat (k - 1)) +
      oseenKappa M ν F * C_A * formNorm A (u (k - 1) - u (k - 2)) +
      oseenKappa M ν F * C_A * formNorm A (u (k - 2) - u (k - 3)) +
      (1 - β k) * aapn2Gain A u uTilde α₁ α₂ k * formNorm A (uTilde k - u (k - 1)) := by
  have h := formNorm_uHat_sub_le_of_aapnm hA hν hM hF hf hskew hbBound htraj.toGeneralDepth
    hCA.toGeneralDepth (k := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, Finset.sum_range_succ, Finset.sum_range_one,
    ← aapn2Gain_eq_aapnmGain A u uTilde α₁ α₂ (by omega)] at h
  simp only [Nat.sub_zero, show k - 1 - 1 = k - 2 by omega,
    show k - 2 - 1 = k - 3 by omega] at h
  exact h.trans_eq (by ring)

/-- Lemma 3.13 (`lemma20m2`, `\eqref{eqn:newterrm2}`): successive Newton difference bound for
$m = 2$ ($k \ge 3$). -/
theorem formNorm_u_succ_sub_le_of_aapn2 {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {u uTilde uHat : ℕ → Vh} {α₁ α₂ β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthTwoTrajectory A bStar ν f u uTilde uHat α₁ α₂ β)
    (hCA : HasBoundedDepthTwoWeights α₁ α₂ C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) {k : ℕ} (hk : 3 ≤ k) :
    let σ := oseenKappa M ν F; let C := aapnEquivRatio A L σ u uHat uTilde k
    let θ := aapn2Gain A u uTilde α₁ α₂ (k + 1)
    formNorm A (u (k + 1) - u k) ≤
      (8 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / (1 - σ * C_A * max 1 L) *
        (formNorm A (u k - u (k - 1)) ^ 2 + formNorm A (u (k - 1) - u (k - 2)) ^ 2) +
      ((C⁻¹ ^ 2 + 8) * ν⁻¹ * M) / (1 - σ * C_A * max 1 L) *
        formNorm A (uTilde (k + 1) - uHat k) ^ 2 +
      (8 * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (k + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4) /
        (1 - σ * C_A * max 1 L) * formNorm A (uTilde (k + 1) - uHat k) ^ 4 := by
  have h := formNorm_u_succ_sub_le_of_aapnm hA hν hM hF hf hskew hbBound htraj.toGeneralDepth
    hCA.toGeneralDepth hL hσCL (k := k) (by omega)
  have hgain : aapnmGain A u uTilde (depthTwoCoeffPack α₁ α₂) 2 k =
      aapn2Gain A u uTilde α₁ α₂ (k + 1) := by
    have hg := aapn2Gain_eq_aapnmGain A u uTilde α₁ α₂ (k := k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at hg
    exact hg.symm
  dsimp only at h ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_one, hgain,
    show k - 1 - 1 = k - 2 by omega] at h
  simp only [Nat.sub_zero, Nat.cast_ofNat] at h
  refine h.trans_eq ?_; norm_num

/-- Right-hand side of Theorem `thm:aapn21` (`\eqref{eqn:conv2}`). -/
def aapn2QuadraticRHS (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (M ν F C_A L : ℝ)
    (u uTilde uHat : ℕ → Vh) (α₁ α₂ β : ℕ → ℝ) (k : ℕ) : ℝ :=
  aapnmQuadraticRHS A 2 M ν F C_A L u uTilde uHat (depthTwoCoeffPack α₁ α₂) β k

/-- Theorem 3.14 (`thm:aapn21`, `\eqref{eqn:conv2}`): quadratic convergence of depth-$2$
AAPicard–Newton for every $k \ge 4$. -/
theorem aapn2_quadratic_convergence {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {u uTilde uHat : ℕ → Vh} {α₁ α₂ β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthTwoTrajectory A bStar ν f u uTilde uHat α₁ α₂ β)
    (hCA : HasBoundedDepthTwoWeights α₁ α₂ C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : 4 ≤ k) :
    formNorm A (uTilde (k + 1) - uHat k) ≤
      aapn2QuadraticRHS A M ν F C_A L u uTilde uHat α₁ α₂ β k :=
  aapnm_quadratic_convergence hA hν hM hF hf hskew hbBound htraj.toGeneralDepth hCA.toGeneralDepth
    hL hσ hσCL hk

/-- Remark 3.15 (`\eqref{eqn:conv2beta}`): specialization of Theorem `thm:aapn21` to $\beta_k = 1$.
-/
theorem aapn2_quadratic_convergence_beta_one {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {u uTilde uHat : ℕ → Vh} {α₁ α₂ β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthTwoTrajectory A bStar ν f u uTilde uHat α₁ α₂ β)
    (hCA : HasBoundedDepthTwoWeights α₁ α₂ C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : 4 ≤ k) (hβ : β k = 1) :
    let σ := oseenKappa M ν F; let θ := aapn2Gain A u uTilde α₁ α₂ k
    let C := aapnEquivRatio A L σ u uHat uTilde k
    let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
    formNorm A (uTilde (k + 1) - uHat k) ≤
      (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * σ * θ *
        formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
      aapnmHigherOrderRemainder 2 M ν F C_A L 1 θ
        (fun j ↦ formNorm A (u (j + 1) - u j))
        (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k := by
  have h := aapnm_quadratic_convergence_beta_one hA hν hM hF hf hskew hbBound htraj.toGeneralDepth
    hCA.toGeneralDepth hL hσ hσCL hk hβ
  rwa [← aapn2Gain_eq_aapnmGain A u uTilde α₁ α₂ (by omega)] at h

/-- Remark 3.15 / line 906: strict gain improvement $\theta_{k,2} < \theta_{k,1} \le 1$ whenever
the optimal depth-$2$ residual combination $w_{k,2}^\alpha$ differs from the depth-$1$ combination
for $k \ge 4$. -/
theorem aapn2Gain_lt_depthOne_of_ne {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat₁ uHat₂ : ℕ → Vh} {α₀ α₁ α₂ β₁ β₂ : ℕ → ℝ} {k : ℕ} (hk : 4 ≤ k)
    (htraj₁ : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat₁ (fun n _ ↦ α₀ n) β₁ 1)
    (htraj₂ : IsAAPicardNewtonDepthTwoTrajectory A bStar ν f u uTilde uHat₂ α₁ α₂ β₂)
    (hne : aapn2ResidualComb u uTilde α₁ α₂ k ≠
      aapnmResidualComb u uTilde (fun n _ ↦ α₀ n) 1 (k - 1)) :
    aapn2Gain A u uTilde α₁ α₂ k < aapnmGain A u uTilde (fun n _ ↦ α₀ n) 1 (k - 1) := by
  rw [aapn2Gain_eq_aapnmGain A u uTilde α₁ α₂ hk]
  refine aapnmGain_lt_of_ne hA (by decide : 1 ≤ 2) htraj₁ htraj₂.toGeneralDepth ?_
  rwa [aapnmResidualComb_depthTwo_eq u uTilde α₁ α₂ (by omega), show k - 1 + 1 = k by omega]

section ConcreteDepthTwoConvergence

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma abs_apply_le_dualFormNorm_solenoidal_d2
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (v : solenoidalH10Submodule Ω) :
    |f.toLinearMap v| ≤
      dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap *
        formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) v :=
  (exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb).elim fun c ⟨hc_pos, hc_bd⟩ ↦
    abs_apply_le_dualFormNorm_mul (isInnerProductForm_galerkinGradForm hb _)
      ⟨‖f‖ * c⁻¹, fun w ↦ ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm w)).trans
        ((mul_le_mul_of_nonneg_left
          (by rw [formNorm_galerkinGradForm_eq, le_inv_mul_iff₀ hc_pos]; exact hc_bd w.1)
          (norm_nonneg f)).trans_eq (mul_assoc _ _ _).symm)⟩ v

/-- Concrete Theorem `thm:aapn21` on `solenoidalH10Submodule Ω`. -/
theorem solenoidal_aapn2_convergence (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    {u uTilde uHat : ℕ → solenoidalH10Submodule Ω} {α₁ α₂ β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthTwoTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
      u uTilde uHat α₁ α₂ β)
    (hCA : HasBoundedDepthTwoWeights α₁ α₂ C_A)
    (hL : HasBoundedIterates (galerkinGradForm (solenoidalH10Submodule Ω)) ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) u L)
    (hσ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    (hσCL : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) * C_A *
        max 1 L < 1) {k : ℕ} (hk : 4 ≤ k) :
    formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (uTilde (k + 1) - uHat k) ≤
      aapn2QuadraticRHS (galerkinGradForm (solenoidalH10Submodule Ω)) M ν
        (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)
        C_A L u uTilde uHat α₁ α₂ β k :=
  aapn2_quadratic_convergence (isInnerProductForm_galerkinGradForm hb _) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_solenoidal_d2 hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _) hbBound htraj hCA hL hσ hσCL hk

/-- Concrete Theorem `thm:aapn21` on Galerkin subspaces `Vh ≤ SobolevH10Vec Ω`. -/
theorem galerkin_aapn2_convergence (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : Vh →ₗ[ℝ] ℝ) {u uTilde uHat : ℕ → Vh} {α₁ α₂ β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthTwoTrajectory (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f u uTilde uHat α₁ α₂ β)
    (hCA : HasBoundedDepthTwoWeights α₁ α₂ C_A)
    (hL : HasBoundedIterates (galerkinGradForm Vh) ν (dualFormNorm (galerkinGradForm Vh) f) u L)
    (hσ : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) < 1)
    (hσCL : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) * C_A * max 1 L < 1)
    {k : ℕ} (hk : 4 ≤ k) :
    formNorm (galerkinGradForm Vh) (uTilde (k + 1) - uHat k) ≤
      aapn2QuadraticRHS (galerkinGradForm Vh) M ν (dualFormNorm (galerkinGradForm Vh) f)
        C_A L u uTilde uHat α₁ α₂ β k :=
  aapn2_quadratic_convergence (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_mul_of_finiteDimensional
      (isInnerProductForm_galerkinGradForm hb Vh) f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound htraj hCA hL hσ hσCL hk

end ConcreteDepthTwoConvergence

end DepthTwo

/-! ### Section 3.4: Compiling Counterexample for `\eqref{eqn:thetam}` Denominator Discrepancy -/

section ErrataCounterexample

/-- Concrete disproof of the `\eqref{eqn:thetam}` bound $\theta_{k+1,m} \le 1$ under the literal
printed denominator $\|\nabla(\tilde{u}_{k+1} - \hat{u}_k)\|$ (`aapnmGainPaperExpr`): on a planar
`Fin 2 → ℝ` system satisfying all standing hypotheses (`IsInnerProductForm A`, skew-symmetric
bounded trilinear form `bStar`, `0 < σ < 1`, and global optimality of `α` in Step 2), the literal
ratio `aapnmGainPaperExpr A u uTilde uHat α m 2` equals `2 > 1`, whereas the corrected gain
`aapnmGain A u uTilde α m 2` equals `1 ≤ 1`. -/
theorem errata_thetam_denominator_exceeds_one (m : ℕ) :
    ∃ (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (ν M F : ℝ) (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (u uTilde uHat : ℕ → (Fin 2 → ℝ)) (α : ℕ → ℕ → ℝ),
      IsInnerProductForm A ∧ 0 < ν ∧ 0 ≤ M ∧ 0 ≤ F ∧
      (∀ v, |f v| ≤ F * formNorm A v) ∧ (∀ w v, bStar w v v = 0) ∧
      (∀ x y z, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z) ∧
      0 < oseenKappa M ν F ∧ oseenKappa M ν F < 1 ∧
      (∀ γ : ℕ → ℝ, formNorm A (aapnmResidualComb u uTilde α m 2) ≤
        formNorm A (aapnmResidualComb u uTilde (Function.update α 3 γ) m 2)) ∧
      1 < aapnmGainPaperExpr A u uTilde uHat α m 2 ∧
      aapnmGain A u uTilde α m 2 ≤ 1 := by
  let A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + x 1 * y 1)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ LinearMap.mk₂ ℝ (fun y z ↦ x 1 * (y 0 * z 1 - y 1 * z 0))
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (1 / 4 : ℝ) * v 0
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let u : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 4, 0]
  let uTilde : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 0]
  let uHat : ℕ → Fin 2 → ℝ := fun _ ↦ ![3 / 8, 0]
  let α : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  have hA : IsInnerProductForm A := ⟨fun x y ↦ by simp [A]; ring, fun x hx ↦ by
    by_contra hle; push Not at hle; simp only [A, LinearMap.mk₂_apply] at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> [exact hx0; exact hx1])⟩
  have hA_nn : ∀ x : Fin 2 → ℝ, 0 ≤ A x x := fun x ↦ by
    simp [A]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hf : ∀ v, |f v| ≤ (1 / 4 : ℝ) * formNorm A v := fun v ↦ by
    have hsq : v 0 ^ 2 ≤ A v v := by simp [A]; nlinarith [sq_nonneg (v 1)]
    have hab : |v 0| ≤ formNorm A v := by
      rw [formNorm_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by simpa [sq] using hsq)
    calc |f v| = (1 / 4 : ℝ) * |v 0| := by simp [f, abs_mul]
      _ ≤ (1 / 4 : ℝ) * formNorm A v := by gcongr
  have hskew : ∀ w v, bStar w v v = 0 := fun w v ↦ by simp [bStar, mul_sub]; ring
  have hbBound : ∀ x y z, |bStar x y z| ≤ 1 * formNorm A x * formNorm A y * formNorm A z := by
    intro x y z
    have hx1 : |x 1| ≤ formNorm A x := by
      rw [formNorm_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by
        simp [A]; nlinarith [sq_nonneg (x 0)])
    have hyz : (y 0 * z 1 - y 1 * z 0) ^ 2 ≤ A y y * A z z := by
      simp [A]; nlinarith [sq_nonneg (y 0 * z 0 + y 1 * z 1)]
    have hyz_abs : |y 0 * z 1 - y 1 * z 0| ≤ formNorm A y * formNorm A z := by
      rw [formNorm_def, formNorm_def, ← Real.sqrt_mul (hA_nn y), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hyz
    calc |bStar x y z| = |x 1| * |y 0 * z 1 - y 1 * z 0| := by simp [bStar, abs_mul]
      _ ≤ formNorm A x * (formNorm A y * formNorm A z) :=
        mul_le_mul hx1 hyz_abs (abs_nonneg _) (formNorm_nonneg A _)
      _ = 1 * formNorm A x * formNorm A y * formNorm A z := by ring
  have hres_const : ∀ k : ℕ, uTilde (k + 1) - u k = ![1 / 4, 0] := by
    intro k; ext i; fin_cases i <;> simp [uTilde, u]; norm_num
  have hcomb_eq : ∀ γ : ℕ → ℝ,
      aapnmResidualComb u uTilde (Function.update α 3 γ) m 2 = ![1 / 4, 0] := by
    intro γ
    simp only [aapnmResidualComb_def, aapnmLeadingWeight_def]
    have h1 : ∀ j ∈ Finset.Icc 1 (aapnWindowDepth m 2),
        uTilde (2 + 1 - j) - u (2 - j) = ![1 / 4, 0] := by
      intro j hj
      have hj_le : j ≤ 2 := by
        have hj1 : j ≤ min (2 - 1) m := aapnWindowDepth_def m 2 ▸ (Finset.mem_Icc.mp hj).2
        have hj2 := hj1.trans (min_le_left _ _)
        omega
      have hidx : 2 + 1 - j = (2 - j) + 1 := by omega
      rw [hidx]; exact hres_const (2 - j)
    rw [hres_const 2]
    have hsum_vec : ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m 2),
        Function.update α 3 γ (2 + 1) j • (uTilde (2 + 1 - j) - u (2 - j)) =
        (∑ j ∈ Finset.Icc 1 (aapnWindowDepth m 2), Function.update α 3 γ (2 + 1) j) •
          (![1 / 4, 0] : Fin 2 → ℝ) := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj]
    rw [hsum_vec, ← add_smul, sub_add_cancel, one_smul]
  have hcomb_α : aapnmResidualComb u uTilde α m 2 = ![1 / 4, 0] := by
    have h := hcomb_eq (fun _ ↦ 0)
    have hupd : Function.update α 3 (fun _ ↦ 0) = α := by ext a b; simp [α]
    rwa [hupd] at h
  have hnorm_comb : formNorm A (aapnmResidualComb u uTilde α m 2) = 1 / 4 := by
    rw [hcomb_α, formNorm_def]; simp [A]
  have hnorm_u : formNorm A (uTilde 3 - u 2) = 1 / 4 := by
    rw [hres_const 2, formNorm_def]; simp [A]
  have hnorm_uHat : formNorm A (uTilde 3 - uHat 2) = 1 / 8 := by
    have hdiff : uTilde 3 - uHat 2 = ![1 / 8, 0] := by
      ext i; fin_cases i <;> simp [uTilde, uHat]; norm_num
    rw [hdiff, formNorm_def]; simp [A]
  refine ⟨A, bStar, 1, 1, 1 / 4, f, u, uTilde, uHat, α, hA, zero_lt_one, zero_le_one,
    by norm_num, hf, hskew, hbBound, by rw [oseenKappa_def]; norm_num,
    by rw [oseenKappa_def]; norm_num, fun γ ↦ ?_, ?_, ?_⟩
  · rw [hcomb_eq γ, hcomb_α]
  · rw [aapnmGainPaperExpr_def, hnorm_comb, hnorm_uHat]; norm_num
  · rw [aapnmGain_def, hnorm_u, hnorm_comb]; norm_num

end ErrataCounterexample

end Papers.arxiv_2501_08855
