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

public import Papers.arxiv_2501_08855.DepthOne

/-!
# General-Depth AAPicard–Newton Algorithm (`alg:aapnm`), Stability, and Difference Bounds

Under standard Lean axioms, this module formalizes the general-depth (`m ≥ 1`)
Anderson-accelerated Picard–Newton algorithm and estimates from Section 3.3 of Muhammad
Mohebujjaman, Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of
Newton's method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855`):
1. Windowed depth `aapnWindowDepth m k = min (k - 1) m`, affine residual combination
   `aapnmResidualComb`, Step-2 relaxation update `aapnmHatUpdate`, trajectory predicate
   `IsAAPicardNewtonTrajectory`, Anderson gain `aapnmGain` ($0 \le \theta_{k,m} \le 1$, depth
   monotonicity $\theta_{k,m} \le \theta_{k,l}$ for $l \le m$, and strict decrease under
   inner-product orthogonality / affine independence), plus concrete PDE steps on
   `solenoidalH10Submodule Ω` and Galerkin subspaces `Vh ≤ SobolevH10Vec Ω`.
2. Uniform weight bound `HasBoundedGeneralWeights` (`\eqref{eqn:aam}`), Oseen–Picard energy and
   Lipschitz bounds, iterate bounds, unconditional global stability at $\beta \equiv 1$ under
   $\sigma C_A < 1$, and norm-equivalence ratios `aapnEquivRatio`.
3. General-depth successive $\hat{u}$ bound (`formNorm_uHat_sub_le_of_aapnm`) and general-depth
   Newton successive difference bound (`formNorm_u_succ_sub_le_of_aapnm`, generalizing Lemma
   `lemma20` and Lemma `lemma20m2`).

## Main declarations

- `aapnWindowDepth`, `aapnmLeadingWeight`, `aapnmResidualComb`, `aapnmHatUpdate`,
  `aapnmHatUpdate_eq_sub_smul_residual`, `IsAAPicardNewtonStep`, `IsAAPicardNewtonTrajectory`,
  `aapnmGain`, `aapnmGainPaperExpr`, `aapnmGain_mem_Icc`, `aapnmGain_le_of_le`,
  `aapnmGain_lt_of_ne`, `solenoidalAAPicardNewtonStep`, `galerkinAAPicardNewtonStep`.
- `HasBoundedGeneralWeights`, `formNorm_uTilde_le_of_aapnm`, `formNorm_uTilde_sub_le_of_aapnm`,
  `formNorm_uHat_le_of_aapnm`, `formNorm_uHat_le_of_aapnm_beta_one`,
  `formNorm_uNext_le_of_aapnm_beta_one`, `hasBoundedIterates_of_aapnm_beta_one`,
  `aapnEquivRatio_spec_of_aapnm`, `aapnEquivRatio_le_one_add_of_aapnm`.
- `formNorm_uHat_sub_le_of_aapnm`, `formNorm_u_succ_sub_le_of_aapnm`.

## Source correspondence

- Source: `AAPicardNewton_7_30_25.tex`, Section 3.3
  (lines 1179–1246).
- Algorithm `alg:aapnm`, `\eqref{eqn:thetam}`, `\eqref{eqn:aam}`:
  `aapnWindowDepth`, `aapnmResidualComb`, `aapnmHatUpdate`, `IsAAPicardNewtonStep`,
  `IsAAPicardNewtonTrajectory`, `aapnmGain`, `HasBoundedGeneralWeights`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08855

open Bornology Finset Set TopologicalSpace TauCeti.PDE
open scoped BigOperators InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 3.3a: General-Depth Algorithm (`alg:aapnm`) and Anderson Gain -/

section GeneralDepthAlgorithm

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Effective Anderson window depth $m_k = \min\{k - 1, m\}$ at step $k + 1$ (`\label{alg:aapnm}`).
For $k \in \{0, 1\}$, `aapnWindowDepth m k = 0`. -/
def aapnWindowDepth (m k : ℕ) : ℕ :=
  min (k - 1) m

/-- Explicit formula unfolding `aapnWindowDepth`. -/
lemma aapnWindowDepth_def (m k : ℕ) : aapnWindowDepth m k = min (k - 1) m := by rfl

@[simp, grind =]
lemma aapnWindowDepth_zero (m : ℕ) : aapnWindowDepth m 0 = 0 := by simp [aapnWindowDepth]

@[simp, grind =]
lemma aapnWindowDepth_one (m : ℕ) : aapnWindowDepth m 1 = 0 := by simp [aapnWindowDepth]

lemma aapnWindowDepth_eq_of_le {m k : ℕ} (hk : m + 1 ≤ k) : aapnWindowDepth m k = m := by
  simp only [aapnWindowDepth]; omega

lemma aapnWindowDepth_mono {l m : ℕ} (hlm : l ≤ m) (k : ℕ) :
    aapnWindowDepth l k ≤ aapnWindowDepth m k :=
  min_le_min le_rfl hlm

/-- Leading affine weight $1 - \sum_{j=1}^{m_k} \alpha_{k+1}^j$ at step $k + 1$. -/
def aapnmLeadingWeight (α : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j

/-- Explicit formula unfolding `aapnmLeadingWeight`. -/
lemma aapnmLeadingWeight_def (α : ℕ → ℕ → ℝ) (m k : ℕ) :
    aapnmLeadingWeight α m k = 1 - ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j := by rfl

@[simp, grind =]
lemma aapnmLeadingWeight_zero (α : ℕ → ℕ → ℝ) (m : ℕ) : aapnmLeadingWeight α m 0 = 1 := by
  simp [aapnmLeadingWeight]

@[simp, grind =]
lemma aapnmLeadingWeight_one (α : ℕ → ℕ → ℝ) (m : ℕ) : aapnmLeadingWeight α m 1 = 1 := by
  simp [aapnmLeadingWeight]

/-- Affine sum identity:
$(1 - \sum_{j=1}^{m_k} \alpha_{k+1}^j) + \sum_{j=1}^{m_k} \alpha_{k+1}^j = 1$. -/
lemma aapnmLeadingWeight_add_sum (α : ℕ → ℕ → ℝ) (m k : ℕ) :
    aapnmLeadingWeight α m k + ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j = 1 := by
  simp [aapnmLeadingWeight]

/-- General-depth Anderson residual combination $w_{k+1,m}^\alpha$ at step $k + 1$
(`\label{alg:aapnm}`):
$(1 - \sum_{j=1}^{m_k}\alpha_{k+1}^j)(\tilde{u}_{k+1} - u_k) +
\sum_{j=1}^{m_k}\alpha_{k+1}^j(\tilde{u}_{k+1-j} - u_{k-j})$. -/
def aapnmResidualComb (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (m k : ℕ) : Vh :=
  aapnmLeadingWeight α m k • (uTilde (k + 1) - u k) +
    ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • (uTilde (k + 1 - j) - u (k - j))

/-- Explicit formula unfolding `aapnmResidualComb`. -/
lemma aapnmResidualComb_def (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (m k : ℕ) :
    aapnmResidualComb u uTilde α m k =
      aapnmLeadingWeight α m k • (uTilde (k + 1) - u k) +
        ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k),
          α (k + 1) j • (uTilde (k + 1 - j) - u (k - j)) := by rfl

@[simp, grind =]
lemma aapnmResidualComb_zero (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (m : ℕ) :
    aapnmResidualComb u uTilde α m 0 = uTilde 1 - u 0 := by
  simp [aapnmResidualComb]

@[simp, grind =]
lemma aapnmResidualComb_one (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (m : ℕ) :
    aapnmResidualComb u uTilde α m 1 = uTilde 2 - u 1 := by
  simp [aapnmResidualComb]

/-- General-depth Step-2 relaxation update $\hat{u}_{k+1}$ (`\label{alg:aapnm}`):
$\beta_{k+1}((1 - \sum_{j=1}^{m_k}\alpha_{k+1}^j)\tilde{u}_{k+1} +
\sum_{j=1}^{m_k}\alpha_{k+1}^j\tilde{u}_{k+1-j}) +
(1 - \beta_{k+1})((1 - \sum_{j=1}^{m_k}\alpha_{k+1}^j)u_k +
\sum_{j=1}^{m_k}\alpha_{k+1}^j u_{k-j})$. -/
def aapnmHatUpdate (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m k : ℕ) : Vh :=
  β (k + 1) • (aapnmLeadingWeight α m k • uTilde (k + 1) +
      ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • uTilde (k + 1 - j)) +
    (1 - β (k + 1)) • (aapnmLeadingWeight α m k • u k +
      ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • u (k - j))

/-- Explicit formula unfolding `aapnmHatUpdate`. -/
lemma aapnmHatUpdate_def (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m k : ℕ) :
    aapnmHatUpdate u uTilde α β m k =
      β (k + 1) • (aapnmLeadingWeight α m k • uTilde (k + 1) +
          ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • uTilde (k + 1 - j)) +
        (1 - β (k + 1)) • (aapnmLeadingWeight α m k • u k +
          ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • u (k - j)) := by rfl

@[simp, grind =]
lemma aapnmHatUpdate_zero (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m : ℕ) :
    aapnmHatUpdate u uTilde α β m 0 = β 1 • uTilde 1 + (1 - β 1) • u 0 := by
  simp [aapnmHatUpdate]

/-- Residual-correction identity in Step 2 of Algorithm `alg:aapnm`:
$\hat{u}_{k+1} = (1 - \sum_{j=1}^{m_k}\alpha_{k+1}^j)\tilde{u}_{k+1} +
\sum_{j=1}^{m_k}\alpha_{k+1}^j\tilde{u}_{k+1-j} - (1 - \beta_{k+1})w_{k+1,m}^\alpha$. -/
theorem aapnmHatUpdate_eq_sub_smul_residual (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ)
    (β : ℕ → ℝ) (m k : ℕ) :
    aapnmHatUpdate u uTilde α β m k =
      aapnmLeadingWeight α m k • uTilde (k + 1) +
        ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • uTilde (k + 1 - j) -
        (1 - β (k + 1)) • aapnmResidualComb u uTilde α m k := by
  rw [aapnmHatUpdate_def, aapnmResidualComb_def]
  set c₀ := aapnmLeadingWeight α m k
  set S_t := ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • uTilde (k + 1 - j)
  set S_u := ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • u (k - j)
  have hsum : ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k),
      α (k + 1) j • (uTilde (k + 1 - j) - u (k - j)) = S_t - S_u := by
    simp only [S_t, S_u, smul_sub, Finset.sum_sub_distrib]
  rw [hsum]; module

/-- At $\beta_{k+1} = 1$, `aapnmHatUpdate` reduces to the unrelaxed affine combination. -/
lemma aapnmHatUpdate_one_beta (u uTilde : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m k : ℕ)
    (hβ : β (k + 1) = 1) :
    aapnmHatUpdate u uTilde α β m k =
      aapnmLeadingWeight α m k • uTilde (k + 1) +
        ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • uTilde (k + 1 - j) := by
  rw [aapnmHatUpdate_eq_sub_smul_residual, hβ]; simp

/-- Step $k + 1$ of Algorithm `alg:aapnm` (general depth $m$). -/
def IsAAPicardNewtonStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (u uTilde uHat : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m k : ℕ) : Prop :=
  IsOseenPicardStep A bStar ν f (u k) (uTilde (k + 1)) ∧
    0 < β (k + 1) ∧ β (k + 1) ≤ 1 ∧
    (∀ γ : ℕ → ℝ, formNorm A (aapnmResidualComb u uTilde α m k) ≤
      formNorm A (aapnmResidualComb u uTilde (Function.update α (k + 1) γ) m k)) ∧
    uHat (k + 1) = aapnmHatUpdate u uTilde α β m k ∧
    IsNewtonNSStep A bStar ν f (uHat (k + 1)) (u (k + 1))

/-- Full trajectory predicate for Algorithm `alg:aapnm` across all $k \in \mathbb{N}$. -/
def IsAAPicardNewtonTrajectory (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (u uTilde uHat : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ k : ℕ, IsAAPicardNewtonStep A bStar ν f u uTilde uHat α β m k

/-- Explicit unfolding of `IsAAPicardNewtonStep`. -/
@[simp, grind =]
lemma isAAPicardNewtonStep_iff (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (u uTilde uHat : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m k : ℕ) :
    IsAAPicardNewtonStep A bStar ν f u uTilde uHat α β m k ↔
      IsOseenPicardStep A bStar ν f (u k) (uTilde (k + 1)) ∧
        0 < β (k + 1) ∧ β (k + 1) ≤ 1 ∧
        (∀ γ : ℕ → ℝ, formNorm A (aapnmResidualComb u uTilde α m k) ≤
          formNorm A (aapnmResidualComb u uTilde (Function.update α (k + 1) γ) m k)) ∧
        uHat (k + 1) = aapnmHatUpdate u uTilde α β m k ∧
        IsNewtonNSStep A bStar ν f (uHat (k + 1)) (u (k + 1)) := by
  rfl

/-- Explicit unfolding of `IsAAPicardNewtonTrajectory`. -/
@[simp, grind =]
lemma isAAPicardNewtonTrajectory_iff (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (u uTilde uHat : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (m : ℕ) :
    IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m ↔
      ∀ k : ℕ, IsAAPicardNewtonStep A bStar ν f u uTilde uHat α β m k := by
  rfl

/-- General-depth Anderson gain $\theta_{k+1,m} = \|w_{k+1,m}^\alpha\|_A /
\|\tilde{u}_{k+1} - u_k\|_A$ (returning `0` when $\tilde{u}_{k+1} = u_k$). -/
def aapnmGain (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde : ℕ → Vh)
    (α : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ :=
  if formNorm A (uTilde (k + 1) - u k) = 0 then 0
  else formNorm A (aapnmResidualComb u uTilde α m k) / formNorm A (uTilde (k + 1) - u k)

/-- Explicit formula unfolding `aapnmGain`. -/
lemma aapnmGain_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde : ℕ → Vh)
    (α : ℕ → ℕ → ℝ) (m k : ℕ) :
    aapnmGain A u uTilde α m k =
      if formNorm A (uTilde (k + 1) - u k) = 0 then 0
      else formNorm A (aapnmResidualComb u uTilde α m k) / formNorm A (uTilde (k + 1) - u k) := by
  rfl

/-- Literal ratio $\|\nabla w_{k+1,m}^\alpha\| / \|\nabla(\tilde{u}_{k+1} - \hat{u}_k)\|$
printed in `\eqref{eqn:thetam}` of `AAPicardNewton_7_30_25.tex`. -/
def aapnmGainPaperExpr (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde uHat : ℕ → Vh)
    (α : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ :=
  formNorm A (aapnmResidualComb u uTilde α m k) / formNorm A (uTilde (k + 1) - uHat k)

/-- Explicit formula unfolding `aapnmGainPaperExpr`. -/
lemma aapnmGainPaperExpr_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u uTilde uHat : ℕ → Vh)
    (α : ℕ → ℕ → ℝ) (m k : ℕ) :
    aapnmGainPaperExpr A u uTilde uHat α m k =
      formNorm A (aapnmResidualComb u uTilde α m k) / formNorm A (uTilde (k + 1) - uHat k) := by
  rfl

/-- Optimality at $\gamma = 0$ yields $\|w_{k+1,m}^\alpha\|_A \le \|\tilde{u}_{k+1} - u_k\|_A$. -/
theorem formNorm_aapnmResidualComb_le_base {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m k : ℕ}
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m) :
    formNorm A (aapnmResidualComb u uTilde α m k) ≤ formNorm A (uTilde (k + 1) - u k) := by
  have hopt := (htraj k).2.2.2.1 (fun _ ↦ 0)
  have h0 : aapnmResidualComb u uTilde (Function.update α (k + 1) (fun _ ↦ 0)) m k =
      uTilde (k + 1) - u k := by
    simp [aapnmResidualComb, aapnmLeadingWeight]
  rwa [h0] at hopt

/-- Exact scaling $\|w_{k+1,m}^\alpha\|_A = \theta_{k+1,m} \|\tilde{u}_{k+1} - u_k\|_A$. -/
theorem formNorm_aapnmResidualComb_eq_gain_mul {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m k : ℕ}
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m) :
    formNorm A (aapnmResidualComb u uTilde α m k) =
      aapnmGain A u uTilde α m k * formNorm A (uTilde (k + 1) - u k) := by
  rw [aapnmGain_def]; split_ifs with h0
  · rw [h0, mul_zero]; exact le_antisymm ((formNorm_aapnmResidualComb_le_base htraj).trans_eq h0)
      (formNorm_nonneg A _)
  · exact (div_mul_cancel₀ _ h0).symm

/-- Gain bounds $0 \le \theta_{k+1,m} \le 1$. -/
theorem aapnmGain_mem_Icc {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat : ℕ → Vh} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m k : ℕ}
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m) :
    0 ≤ aapnmGain A u uTilde α m k ∧ aapnmGain A u uTilde α m k ≤ 1 := by
  rw [aapnmGain_def]; split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < formNorm A (uTilde (k + 1) - u k) :=
      lt_of_le_of_ne (formNorm_nonneg A _) (Ne.symm h0)
    exact ⟨div_nonneg (formNorm_nonneg A _) hpos.le,
      (div_le_one hpos).mpr (formNorm_aapnmResidualComb_le_base htraj)⟩

/-- Depth monotonicity $\theta_{k+1,m} \le \theta_{k+1,l}$ for $l \le m$ on shared history. -/
theorem aapnmGain_le_of_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat₁ uHat₂ : ℕ → Vh} {α₁ α₂ : ℕ → ℕ → ℝ} {β₁ β₂ : ℕ → ℝ} {l m k : ℕ}
    (hlm : l ≤ m)
    (_htraj₁ : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat₁ α₁ β₁ l)
    (htraj₂ : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat₂ α₂ β₂ m) :
    aapnmGain A u uTilde α₂ m k ≤ aapnmGain A u uTilde α₁ l k := by
  let γ : ℕ → ℝ := fun j ↦ if j ≤ aapnWindowDepth l k then α₁ (k + 1) j else 0
  have hsub : Finset.Icc 1 (aapnWindowDepth l k) ⊆ Finset.Icc 1 (aapnWindowDepth m k) :=
    Finset.Icc_subset_Icc_right (aapnWindowDepth_mono hlm k)
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), γ j =
      ∑ j ∈ Finset.Icc 1 (aapnWindowDepth l k), α₁ (k + 1) j := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [γ, (Finset.mem_Icc.mp hj).2]
    · intro j _ hjn
      have hgt : ¬ j ≤ aapnWindowDepth l k := fun hle ↦
        hjn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹_›).1, hle⟩)
      simp [γ, hgt]
  have hvec_eq : aapnmResidualComb u uTilde (Function.update α₂ (k + 1) γ) m k =
      aapnmResidualComb u uTilde α₁ l k := by
    simp only [aapnmResidualComb, aapnmLeadingWeight, Function.update_self, hsum_eq]
    congr 1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [γ, (Finset.mem_Icc.mp hj).2]
    · intro j _ hjn
      have hgt : ¬ j ≤ aapnWindowDepth l k := fun hle ↦
        hjn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹_›).1, hle⟩)
      simp [γ, hgt]
  have hopt := (htraj₂ k).2.2.2.1 γ
  rw [hvec_eq] at hopt
  rw [aapnmGain_def, aapnmGain_def]; split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right hopt (formNorm_nonneg A _)

/-- Strict gain improvement $\theta_{k+1,m} < \theta_{k+1,l}$ whenever $l \le m$ and the optimal
depth-$m$ residual combination $w_{k+1,m}^\alpha$ differs from the depth-$l$ combination
$w_{k+1,l}^{\tilde{\alpha}}$ in an inner-product space (`Remark 3.15` / `Remark 3.18`). -/
theorem aapnmGain_lt_of_ne {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {u uTilde uHat₁ uHat₂ : ℕ → Vh} {α₁ α₂ : ℕ → ℕ → ℝ} {β₁ β₂ : ℕ → ℝ} {l m k : ℕ}
    (hlm : l ≤ m)
    (htraj₁ : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat₁ α₁ β₁ l)
    (htraj₂ : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat₂ α₂ β₂ m)
    (hne : aapnmResidualComb u uTilde α₂ m k ≠ aapnmResidualComb u uTilde α₁ l k) :
    aapnmGain A u uTilde α₂ m k < aapnmGain A u uTilde α₁ l k := by
  have hsub : Finset.Icc 1 (aapnWindowDepth l k) ⊆ Finset.Icc 1 (aapnWindowDepth m k) :=
    Finset.Icc_subset_Icc_right (aapnWindowDepth_mono hlm k)
  let γ₀ : ℕ → ℝ := fun j ↦ if j ≤ aapnWindowDepth l k then α₁ (k + 1) j else 0
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), γ₀ j =
      ∑ j ∈ Finset.Icc 1 (aapnWindowDepth l k), α₁ (k + 1) j := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [γ₀, (Finset.mem_Icc.mp hj).2]
    · intro j _ hjn
      have hgt : ¬ j ≤ aapnWindowDepth l k := fun hle ↦
        hjn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹_›).1, hle⟩)
      simp [γ₀, hgt]
  have hw_l : aapnmResidualComb u uTilde (Function.update α₂ (k + 1) γ₀) m k =
      aapnmResidualComb u uTilde α₁ l k := by
    simp only [aapnmResidualComb, aapnmLeadingWeight, Function.update_self, hsum_eq]
    congr 1
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [γ₀, (Finset.mem_Icc.mp hj).2]
    · intro j _ hjn
      have hgt : ¬ j ≤ aapnWindowDepth l k := fun hle ↦
        hjn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹_›).1, hle⟩)
      simp [γ₀, hgt]
  set w₂ := aapnmResidualComb u uTilde α₂ m k
  set w₁ := aapnmResidualComb u uTilde α₁ l k
  have hnorm_lt : formNorm A w₂ < formNorm A w₁ := by
    by_contra hle; push Not at hle
    have hnorm_eq : formNorm A w₂ = formNorm A w₁ :=
      le_antisymm (by rw [← hw_l]; exact (htraj₂ k).2.2.2.1 γ₀) hle
    have hmid : formNorm A ((1 / 2 : ℝ) • w₂ + (1 / 2 : ℝ) • w₁) ^ 2 < formNorm A w₂ ^ 2 := by
      have hdiff_ne : formNorm A (w₂ - w₁) ≠ 0 :=
        mt (formNorm_eq_zero_iff hA).mp (sub_ne_zero.mpr hne)
      have hdiff_pos : 0 < formNorm A (w₂ - w₁) ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (formNorm_nonneg A _) (Ne.symm hdiff_ne))
      have hpar : formNorm A (w₂ + w₁) ^ 2 + formNorm A (w₂ - w₁) ^ 2 =
          2 * formNorm A w₂ ^ 2 + 2 * formNorm A w₁ ^ 2 := by
        linarith [formNorm_add_sq hA w₂ w₁, formNorm_sub_sq hA w₂ w₁]
      have hhalf : (1 / 2 : ℝ) • w₂ + (1 / 2 : ℝ) • w₁ = (1 / 2 : ℝ) • (w₂ + w₁) := by module
      rw [hhalf, formNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [hnorm_eq] at hpar ⊢
      nlinarith
    let γ_mid : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * α₂ (k + 1) j + (1 / 2 : ℝ) * γ₀ j
    have hcomb_mid : aapnmResidualComb u uTilde (Function.update α₂ (k + 1) γ_mid) m k =
        (1 / 2 : ℝ) • w₂ + (1 / 2 : ℝ) • w₁ := by
      have h1 : (1 / 2 : ℝ) • w₂ + (1 / 2 : ℝ) •
          aapnmResidualComb u uTilde (Function.update α₂ (k + 1) γ₀) m k =
          aapnmResidualComb u uTilde (Function.update α₂ (k + 1) γ_mid) m k := by
        simp only [w₂, aapnmResidualComb_def, aapnmLeadingWeight_def, γ_mid, Function.update_self,
          Finset.sum_add_distrib, ← Finset.mul_sum, smul_add, Finset.smul_sum, smul_smul]
        rw [add_add_add_comm, ← add_smul, ← Finset.sum_add_distrib]
        congr 1
        · congr 1; ring
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul]
      rw [hw_l] at h1; exact h1.symm
    have hopt_mid := (htraj₂ k).2.2.2.1 γ_mid
    rw [hcomb_mid] at hopt_mid
    have hsq := pow_le_pow_left₀ (formNorm_nonneg A _) hopt_mid 2
    linarith
  have hbase_ne : formNorm A (uTilde (k + 1) - u k) ≠ 0 := by
    intro hb0
    have hw1_le := (formNorm_aapnmResidualComb_le_base htraj₁).trans_eq hb0
    linarith [formNorm_nonneg A w₂]
  have hbase_pos : 0 < formNorm A (uTilde (k + 1) - u k) :=
    lt_of_le_of_ne (formNorm_nonneg A _) (Ne.symm hbase_ne)
  simp only [aapnmGain_def, hbase_ne, ↓reduceIte]
  exact div_lt_div_of_pos_right hnorm_lt hbase_pos

section ConcreteGeneralSteps

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- General-depth AAPicard–Newton step on `solenoidalH10Submodule Ω`. -/
def solenoidalAAPicardNewtonStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (u uTilde uHat : ℕ → solenoidalH10Submodule Ω) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ)
    (m k : ℕ) : Prop :=
  IsAAPicardNewtonStep (galerkinGradForm (solenoidalH10Submodule Ω))
    (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
    u uTilde uHat α β m k

/-- General-depth AAPicard–Newton step on a finite-dimensional Galerkin subspace `Vh`. -/
def galerkinAAPicardNewtonStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ)
    (f : Vh →ₗ[ℝ] ℝ) (u uTilde uHat : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ)
    (m k : ℕ) : Prop :=
  IsAAPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
    u uTilde uHat α β m k

end ConcreteGeneralSteps

end GeneralDepthAlgorithm

/-! ### Section 3.3b: Uniform Weight Bounds (`\eqref{eqn:aam}`), Stability & Lemma `lemma20m` -/

section GeneralWeightsAndBounds

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Uniform $\ell^1$ boundedness `\eqref{eqn:aam}` of the general-depth Anderson coefficients:
$\exists C_A > 0$ such that $|1 - \sum_{j=1}^{m_k} \alpha_{k+1}^j| +
\sum_{j=1}^{m_k} |\alpha_{k+1}^j| \le C_A$ for all $k \in \mathbb{N}$. -/
def HasBoundedGeneralWeights (α : ℕ → ℕ → ℝ) (m : ℕ) (C_A : ℝ) : Prop :=
  0 < C_A ∧ ∀ k : ℕ,
    |aapnmLeadingWeight α m k| + ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), |α (k + 1) j| ≤ C_A

/-- Explicit unfolding of `HasBoundedGeneralWeights`. -/
@[simp, grind =]
lemma hasBoundedGeneralWeights_iff (α : ℕ → ℕ → ℝ) (m : ℕ) (C_A : ℝ) :
    HasBoundedGeneralWeights α m C_A ↔ 0 < C_A ∧ ∀ k : ℕ,
      |aapnmLeadingWeight α m k| +
        ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), |α (k + 1) j| ≤ C_A := by
  rfl

/-- Since the affine weights sum to $1$, `HasBoundedGeneralWeights` forces $1 \le C_A$. -/
lemma one_le_of_hasBoundedGeneralWeights {α : ℕ → ℕ → ℝ} {m : ℕ} {C_A : ℝ}
    (hCA : HasBoundedGeneralWeights α m C_A) : 1 ≤ C_A := by
  have h0 := hCA.2 0
  simp only [aapnmLeadingWeight_zero, abs_one, aapnWindowDepth_zero,
    Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, add_zero] at h0
  exact h0

/-- Each individual weight $|\alpha_{k+1}^j|$ ($1 \le j \le m_k$) is bounded by $C_A$. -/
lemma abs_weight_le_of_hasBoundedGeneralWeights {α : ℕ → ℕ → ℝ} {m : ℕ} {C_A : ℝ}
    (hCA : HasBoundedGeneralWeights α m C_A) (k : ℕ) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (aapnWindowDepth m k)) :
    |α (k + 1) j| ≤ C_A := by
  have hsingle : |α (k + 1) j| ≤ ∑ i ∈ Finset.Icc 1 (aapnWindowDepth m k), |α (k + 1) i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (α (k + 1) i)) hj
  linarith [abs_nonneg (aapnmLeadingWeight α m k), hCA.2 k]

private lemma formNorm_sum_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {ι : Type*} (s : Finset ι) (g : ι → Vh) :
    formNorm A (∑ j ∈ s, g j) ≤ ∑ j ∈ s, formNorm A (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (formNorm_add_le hA _ _).trans (by linarith)

/-- Norm bound for a general-depth affine combination bounded by uniform radius $R \ge 0$. -/
lemma formNorm_general_aff_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {C_A R : ℝ} (hR : 0 ≤ R) {α : ℕ → ℕ → ℝ} {m k : ℕ}
    (hCA : HasBoundedGeneralWeights α m C_A) (x : ℕ → Vh)
    (hx : ∀ j ∈ Finset.Icc 0 (aapnWindowDepth m k), formNorm A (x j) ≤ R) :
    formNorm A (aapnmLeadingWeight α m k • x 0 +
        ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • x j) ≤ C_A * R := by
  have htri1 := formNorm_add_le hA (aapnmLeadingWeight α m k • x 0)
    (∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), α (k + 1) j • x j)
  rw [formNorm_smul] at htri1
  have htri2 := formNorm_sum_le hA (Finset.Icc 1 (aapnWindowDepth m k))
    (fun j ↦ α (k + 1) j • x j)
  have hterm0 : |aapnmLeadingWeight α m k| * formNorm A (x 0) ≤ |aapnmLeadingWeight α m k| * R :=
    mul_le_mul_of_nonneg_left (hx 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)) (abs_nonneg _)
  have hsum_le : ∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), formNorm A (α (k + 1) j • x j) ≤
      (∑ j ∈ Finset.Icc 1 (aapnWindowDepth m k), |α (k + 1) j|) * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [formNorm_smul]
    have hj' : j ∈ Finset.Icc 0 (aapnWindowDepth m k) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2⟩
    exact mul_le_mul_of_nonneg_left (hx j hj') (abs_nonneg _)
  have hCA_k := mul_le_mul_of_nonneg_right (hCA.2 k) hR
  linarith

section GeneralTrajectoryBounds

variable {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ}
  {f : Vh →ₗ[ℝ] ℝ} {u uTilde uHat : ℕ → Vh} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m : ℕ}

/-- Uniform Oseen–Picard energy bound $\|\tilde{u}_{k+1}\|_A \le \nu^{-1} F$ for general $m$. -/
theorem formNorm_uTilde_le_of_aapnm (hA : IsInnerProductForm A) {F : ℝ} (hν : 0 < ν) (hF : 0 ≤ F)
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m) (k : ℕ) :
    formNorm A (uTilde (k + 1)) ≤ ν⁻¹ * F :=
  formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew (u k) (uTilde (k + 1))) (htraj k).1

/-- Picard Lipschitz difference bound
$\|\tilde{u}_{k+1} - \tilde{u}_k\|_A \le \sigma \|u_k - u_{k-1}\|_A$ for $k \ge 1$. -/
theorem formNorm_uTilde_sub_le_of_aapnm (hA : IsInnerProductForm A) {M F : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    {k : ℕ} (hk : 1 ≤ k) :
    formNorm A (uTilde (k + 1) - uTilde k) ≤ oseenKappa M ν F * formNorm A (u k - u (k - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega]
  exact formNorm_sub_le_of_isOseenPicardStep hA hν hM (hskew (u (n + 1))) hbBound
    (formNorm_uTilde_le_of_aapnm hA hν hF hf hskew htraj n) (htraj (n + 1)).1 (htraj n).1

/-- Telescoping bound $\|\tilde{u}_{k+1} - \tilde{u}_{k+1-j}\|_A \le
\sigma \sum_{i=0}^{m-1} \|u_{k-i} - u_{k-1-i}\|_A$ for $j \le m$ and $k \ge m + 1$. -/
lemma formNorm_uTilde_sub_past_le (hA : IsInnerProductForm A) {M F : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    {k j : ℕ} (hk : m + 1 ≤ k) (hjm : j ≤ m) :
    formNorm A (uTilde (k + 1) - uTilde (k + 1 - j)) ≤
      oseenKappa M ν F * ∑ i ∈ Finset.range m, formNorm A (u (k - i) - u (k - 1 - i)) := by
  have htel : ∀ r : ℕ, r ≤ m → formNorm A (uTilde (k + 1) - uTilde (k + 1 - r)) ≤
      oseenKappa M ν F * ∑ i ∈ Finset.range r, formNorm A (u (k - i) - u (k - 1 - i)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hsplit : uTilde (k + 1) - uTilde (k + 1 - (r + 1)) =
          (uTilde (k + 1) - uTilde (k + 1 - r)) + (uTilde (k - r + 1) - uTilde (k - r)) := by
        rw [show k + 1 - (r + 1) = k - r by omega, show k + 1 - r = k - r + 1 by omega]; abel
      have hstep := formNorm_uTilde_sub_le_of_aapnm hA hν hM hF hf hskew hbBound htraj
        (k := k - r) (by omega)
      rw [show k - r - 1 = k - 1 - r by omega] at hstep
      have htri := formNorm_add_le hA (uTilde (k + 1) - uTilde (k + 1 - r))
        (uTilde (k - r + 1) - uTilde (k - r))
      rw [hsplit, Finset.sum_range_succ, mul_add]
      linarith [ih (by omega)]
  refine (htel j hjm).trans (mul_le_mul_of_nonneg_left ?_ (oseenKappa_nonneg hM hF))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjm)
    (fun _ _ _ ↦ formNorm_nonneg A _)

/-- Uniform intermediate velocity bound $\|\hat{u}_{k+1}\|_A \le \max\{1, L\} C_A \nu^{-1} F$
for general depth $m \ge 1$. -/
theorem formNorm_uHat_le_of_aapnm (hA : IsInnerProductForm A) {F C_A L : ℝ}
    (hν : 0 < ν) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hL : HasBoundedIterates A ν F u L) (k : ℕ) :
    formNorm A (uHat (k + 1)) ≤ max 1 L * C_A * (ν⁻¹ * F) := by
  have hνF_nn : 0 ≤ ν⁻¹ * F := mul_nonneg (inv_nonneg.mpr hν.le) hF
  have hs := htraj k
  have hβ0 : 0 < β (k + 1) := hs.2.1; have h1mβ : 0 ≤ 1 - β (k + 1) := sub_nonneg.mpr hs.2.2.1
  have hL_bd := hasBoundedIterates_iff.mp hL
  have hc1 := (formNorm_general_aff_le hA hνF_nn hCA (fun j ↦ uTilde (k + 1 - j)) fun j hj ↦ by
    have hj_le : j ≤ k := by
      have hj1 : j ≤ k - 1 := ((Finset.mem_Icc.mp hj).2).trans (min_le_left _ _)
      omega
    rw [show k + 1 - j = (k - j) + 1 by omega]
    exact formNorm_uTilde_le_of_aapnm hA hν hF hf hskew htraj (k - j)).trans
    ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCA.1.le (le_max_left 1 L))
      hνF_nn).trans_eq' (by ring))
  have hc2 := (formNorm_general_aff_le (k := k) hA (mul_nonneg hL_bd.1.le hνF_nn) hCA
    (fun j ↦ u (k - j)) fun j _ ↦ hL_bd.2 (k - j)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 L) hCA.1.le) hνF_nn).trans_eq' (by ring))
  rw [hs.2.2.2.2.1, aapnmHatUpdate_def]; refine (formNorm_add_le hA _ _).trans ?_
  rw [formNorm_smul, formNorm_smul, abs_of_pos hβ0, abs_of_nonneg h1mβ]
  exact (add_le_add (mul_le_mul_of_nonneg_left hc1 hβ0.le)
    (mul_le_mul_of_nonneg_left hc2 h1mβ)).trans_eq (by ring)

/-- Unconditional intermediate bound $\|\hat{u}_{k+1}\|_A \le C_A \nu^{-1} F$ at $\beta = 1$. -/
theorem formNorm_uHat_le_of_aapnm_beta_one (hA : IsInnerProductForm A) {F C_A : ℝ}
    (hν : 0 < ν) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hβ : ∀ k : ℕ, β (k + 1) = 1) (k : ℕ) :
    formNorm A (uHat (k + 1)) ≤ C_A * (ν⁻¹ * F) := by
  have hνF_nn : 0 ≤ ν⁻¹ * F := mul_nonneg (inv_nonneg.mpr hν.le) hF
  rw [(htraj k).2.2.2.2.1, aapnmHatUpdate_one_beta _ _ _ _ _ _ (hβ k)]
  refine formNorm_general_aff_le hA hνF_nn hCA (fun j ↦ uTilde (k + 1 - j)) fun j hj ↦ ?_
  have hj_le : j ≤ k := by
    have hj1 : j ≤ k - 1 := ((Finset.mem_Icc.mp hj).2).trans (min_le_left _ _)
    omega
  rw [show k + 1 - j = (k - j) + 1 by omega]
  exact formNorm_uTilde_le_of_aapnm hA hν hF hf hskew htraj (k - j)

/-- Global stability at $\beta \equiv 1$ under $\sigma C_A < 1$ for general depth $m \ge 1$. -/
theorem formNorm_uNext_le_of_aapnm_beta_one (hA : IsInnerProductForm A) {M F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hβ : ∀ k : ℕ, β (k + 1) = 1)
    (hσC : oseenKappa M ν F * C_A < 1) (k : ℕ) : formNorm A (u (k + 1)) ≤
      (1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A) * (ν⁻¹ * F) :=
  formNorm_le_of_isNewtonNSStep_scaled hA hν hM hF hf
    (hskew (uHat (k + 1)) (u (k + 1))) (hbBound _ _ _) (hbBound _ _ _)
    (formNorm_uHat_le_of_aapnm_beta_one hA hν hF hf hskew htraj hCA hβ k) hσC (htraj k).2.2.2.2.2

/-- Automatic `HasBoundedIterates` when $\beta \equiv 1$ and $\sigma C_A < 1$ (`Remark 3.18`). -/
theorem hasBoundedIterates_of_aapnm_beta_one (hA : IsInnerProductForm A) {M F C_A L₀ : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hβ : ∀ k : ℕ, β (k + 1) = 1)
    (hσC : oseenKappa M ν F * C_A < 1) (hu0 : formNorm A (u 0) ≤ L₀ * (ν⁻¹ * F)) :
    HasBoundedIterates A ν F u
      (max L₀ ((1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A))) := by
  have hσ_nn : 0 ≤ oseenKappa M ν F := oseenKappa_nonneg hM hF
  have hden : 0 < 1 - oseenKappa M ν F * C_A := sub_pos.mpr hσC
  have hfrac : 0 < (1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A) := by positivity
  rw [hasBoundedIterates_iff]
  refine ⟨lt_of_lt_of_le hfrac (le_max_right _ _), fun k ↦ ?_⟩
  cases k with
  | zero => exact hu0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (inv_nonneg.mpr hν.le) hF))
  | succ n =>
    exact (formNorm_uNext_le_of_aapnm_beta_one hA hν hM hF hf hskew hbBound htraj hCA hβ hσC
      n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (inv_nonneg.mpr hν.le) hF))

/-- Trajectory-level quadratic defect $\|\tilde{u}_{k+1} - u_k\|_A \le
\nu^{-1} M \|u_k - \hat{u}_k\|_A^2$ for $k \ge 1$ under general depth $m$. -/
theorem formNorm_uTilde_sub_u_le_sq_of_aapnm (hA : IsInnerProductForm A) {M : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    {k : ℕ} (hk : 1 ≤ k) :
    formNorm A (uTilde (k + 1) - u k) ≤ ν⁻¹ * M * formNorm A (u k - uHat k) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact formNorm_oseenPicard_sub_newton_le hA hν hM (hskew _ _) (hbBound _ _ _)
    (htraj n).2.2.2.2.2 (htraj (n + 1)).1

/-- Complete norm-equivalence package for `aapnEquivRatio` at every $k \ge 1$ under general
depth $m$. -/
theorem aapnEquivRatio_spec_of_aapnm (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) {k : ℕ} (hk : 1 ≤ k) :
    let σ := oseenKappa M ν F; let C := aapnEquivRatio A L σ u uHat uTilde k
    0 < C ∧ (Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2))⁻¹ ≤ C ∧
      C ≤ (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ ∧
      C⁻¹ ≤ Real.sqrt (2 + 4 * σ ^ 2 * L ^ 2) ∧
      formNorm A (uTilde (k + 1) - uHat k) = C * formNorm A (u k - uHat k) ∧
      formNorm A (u k - uHat k) = C⁻¹ * formNorm A (uTilde (k + 1) - uHat k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [aapnEquivRatio_def]
  have hKσ_nn : 0 ≤ max 1 L * C_A * oseenKappa M ν F :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left 1 L)) hCA.1.le)
      (oseenKappa_nonneg hM hF)
  exact stepEquivRatio_spec (uHat (n + 1)) (u (n + 1)) (uTilde (n + 2)) hKσ_nn (by linarith)
    (formNorm_newton_sub_uHat_sq_le hA hν (hskew _ _) (hskew _ _) (hbBound _ _ _)
      ((hasBoundedIterates_iff.mp hL).2 (n + 1)) (htraj n).2.2.2.2.2 (htraj (n + 1)).1)
    (one_sub_mul_formNorm_picard_sub_uHat_sq_le hA hν hM (hskew _ _) (hbBound _ _ _)
      (formNorm_uHat_le_of_aapnm hA hν hF hf hskew htraj hCA hL n) (by linarith)
      (htraj n).2.2.2.2.2 (htraj (n + 1)).1)

/-- Upper perturbation bound $C_k \le 1 + \nu^{-1} M \|u_k - \hat{u}_k\|_A$ for $k \ge 1$. -/
lemma aapnEquivRatio_le_one_add_of_aapnm (hA : IsInnerProductForm A) {M F L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    {k : ℕ} (hk : 1 ≤ k) :
    aapnEquivRatio A L (oseenKappa M ν F) u uHat uTilde k ≤
      1 + ν⁻¹ * M * formNorm A (u k - uHat k) := by
  rw [aapnEquivRatio_def, stepEquivRatio_def]; set a := formNorm A (u k - uHat k)
  split_ifs with ha
  · rw [ha, mul_zero, add_zero]
    exact inv_le_one_of_one_le₀ (by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (oseenKappa M ν F * L)]))
  · have ha_pos : 0 < a := lt_of_le_of_ne (formNorm_nonneg A _) (Ne.symm ha)
    have htri := formNorm_sub_le hA (uTilde (k + 1)) (u k) (uHat k)
    have hq := formNorm_uTilde_sub_u_le_sq_of_aapnm hA hν hM hskew hbBound htraj hk
    refine (div_le_iff₀ ha_pos).mpr ?_; nlinarith [htri, hq]

/-- General-depth successive $\hat{u}$ difference bound ($k \ge m + 1$):
$\|\hat{u}_{k+1} - \hat{u}_k\|_A \le \|\tilde{u}_{k+1} - \hat{u}_k\|_A +
\sigma C_A \sum_{i=0}^{m-1} \|u_{k-i} - u_{k-1-i}\|_A +
(1 - \beta_{k+1})\theta_{k+1,m}\|\tilde{u}_{k+1} - u_k\|_A$. -/
theorem formNorm_uHat_sub_le_of_aapnm (hA : IsInnerProductForm A) {M F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) {k : ℕ} (hk : m + 1 ≤ k) :
    formNorm A (uHat (k + 1) - uHat k) ≤ formNorm A (uTilde (k + 1) - uHat k) +
      oseenKappa M ν F * C_A * ∑ i ∈ Finset.range m, formNorm A (u (k - i) - u (k - 1 - i)) +
      (1 - β (k + 1)) * aapnmGain A u uTilde α m k * formNorm A (uTilde (k + 1) - u k) := by
  have hs := htraj k; have h1mβ : 0 ≤ 1 - β (k + 1) := sub_nonneg.mpr hs.2.2.1
  have hmk : aapnWindowDepth m k = m := aapnWindowDepth_eq_of_le hk
  have hdiff : uHat (k + 1) - uHat k = (uTilde (k + 1) - uHat k) -
      (∑ j ∈ Finset.Icc 1 m, α (k + 1) j • (uTilde (k + 1) - uTilde (k + 1 - j))) -
      (1 - β (k + 1)) • aapnmResidualComb u uTilde α m k := by
    rw [hs.2.2.2.2.1, aapnmHatUpdate_eq_sub_smul_residual, aapnmLeadingWeight_def, hmk]
    have hsum1 : (1 - ∑ j ∈ Finset.Icc 1 m, α (k + 1) j) • uTilde (k + 1) +
        ∑ j ∈ Finset.Icc 1 m, α (k + 1) j • uTilde (k + 1 - j) =
        uTilde (k + 1) -
          ∑ j ∈ Finset.Icc 1 m, α (k + 1) j • (uTilde (k + 1) - uTilde (k + 1 - j)) := by
      simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      abel
    rw [hsum1]; abel
  have hw_eq : formNorm A (aapnmResidualComb u uTilde α m k) =
      aapnmGain A u uTilde α m k * formNorm A (uTilde (k + 1) - u k) :=
    formNorm_aapnmResidualComb_eq_gain_mul htraj
  rw [hdiff]
  have htri1 := formNorm_sub_le hA (uTilde (k + 1) - uHat k -
      ∑ j ∈ Finset.Icc 1 m, α (k + 1) j • (uTilde (k + 1) - uTilde (k + 1 - j)))
    0 ((1 - β (k + 1)) • aapnmResidualComb u uTilde α m k)
  have htri2 := formNorm_sub_le hA (uTilde (k + 1) - uHat k)
    0 (∑ j ∈ Finset.Icc 1 m, α (k + 1) j • (uTilde (k + 1) - uTilde (k + 1 - j)))
  simp only [sub_zero, zero_sub, formNorm_neg, formNorm_smul, abs_of_nonneg h1mβ, hw_eq]
    at htri1 htri2
  have hsum_bd :
      formNorm A (∑ j ∈ Finset.Icc 1 m, α (k + 1) j • (uTilde (k + 1) - uTilde (k + 1 - j))) ≤
      oseenKappa M ν F * C_A * ∑ i ∈ Finset.range m, formNorm A (u (k - i) - u (k - 1 - i)) := by
    refine (formNorm_sum_le hA (Finset.Icc 1 m) _).trans ?_
    set D := ∑ i ∈ Finset.range m, formNorm A (u (k - i) - u (k - 1 - i))
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ formNorm_nonneg A _
    have hσ_nn : 0 ≤ oseenKappa M ν F := oseenKappa_nonneg hM hF
    have h1 :
        ∑ j ∈ Finset.Icc 1 m, formNorm A (α (k + 1) j • (uTilde (k + 1) - uTilde (k + 1 - j))) ≤
        (∑ j ∈ Finset.Icc 1 m, |α (k + 1) j|) * (oseenKappa M ν F * D) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [formNorm_smul]
      exact mul_le_mul_of_nonneg_left
        (formNorm_uTilde_sub_past_le hA hν hM hF hf hskew hbBound htraj hk
          (Finset.mem_Icc.mp hj).2)
        (abs_nonneg _)
    have hCA_sum : ∑ j ∈ Finset.Icc 1 m, |α (k + 1) j| ≤ C_A := by
      have h := hCA.2 k; rw [hmk] at h
      linarith [abs_nonneg (aapnmLeadingWeight α m k)]
    exact h1.trans
      ((mul_le_mul_of_nonneg_right hCA_sum (mul_nonneg hσ_nn hD_nn)).trans_eq (by ring))
  linarith

/-- Cauchy–Schwarz inequality for finite sums:
$(\sum_{i \in s} f(i))^2 \le |s| \sum_{i \in s} f(i)^2$. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- General-depth Lemma `lemma20m` (generalizing `\eqref{eqn:newterr}` and `\eqref{eqn:newterrm2}`):
successive Newton difference bound for $k \ge m + 1$. -/
theorem formNorm_u_succ_sub_le_of_aapnm {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {u uTilde uHat : ℕ → Vh} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m : ℕ}
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) {k : ℕ} (hk : m + 1 ≤ k) :
    let σ := oseenKappa M ν F; let C := aapnEquivRatio A L σ u uHat uTilde k
    let θ := aapnmGain A u uTilde α m k
    formNorm A (u (k + 1) - u k) ≤
      (2 * ((m : ℝ) + 2) * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / (1 - σ * C_A * max 1 L) *
        (∑ i ∈ Finset.range m, formNorm A (u (k - i) - u (k - 1 - i)) ^ 2) +
      ((C⁻¹ ^ 2 + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / (1 - σ * C_A * max 1 L) *
        formNorm A (uTilde (k + 1) - uHat k) ^ 2 +
      (2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (k + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4) /
        (1 - σ * C_A * max 1 L) * formNorm A (uTilde (k + 1) - uHat k) ^ 4 := by
  dsimp only; set σ := oseenKappa M ν F; set C := aapnEquivRatio A L σ u uHat uTilde k
  set θ := aapnmGain A u uTilde α m k; set r := formNorm A (uTilde (k + 1) - uHat k)
  set D := ∑ i ∈ Finset.range m, formNorm A (u (k - i) - u (k - 1 - i))
  set Dsq := ∑ i ∈ Finset.range m, formNorm A (u (k - i) - u (k - 1 - i)) ^ 2
  have hC := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k) (by omega)
  have hu_eq : formNorm A (u k - uHat k) ^ 2 = C⁻¹ ^ 2 * r ^ 2 := by rw [hC.2.2.2.2.2, mul_pow]
  have hθ_nn : 0 ≤ θ := (aapnmGain_mem_Icc htraj).1
  have h1mβ : 0 ≤ 1 - β (k + 1) := sub_nonneg.mpr (htraj k).2.2.1
  have hq : formNorm A (uTilde (k + 1) - u k) ≤ ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2) := by
    rw [← hu_eq]; exact formNorm_uTilde_sub_u_le_sq_of_aapnm hA hν hM hskew hbBound htraj (by omega)
  have hhat : formNorm A (uHat (k + 1) - uHat k) ≤
      r + σ * C_A * D + (1 - β (k + 1)) * θ * (ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2)) := by
    linarith [formNorm_uHat_sub_le_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hk,
      mul_le_mul_of_nonneg_left hq (mul_nonneg h1mβ hθ_nn)]
  have hhat_sq : formNorm A (uHat (k + 1) - uHat k) ^ 2 ≤
      ((m : ℝ) + 2) * (r ^ 2 + σ ^ 2 * C_A ^ 2 * Dsq +
        (1 - β (k + 1)) ^ 2 * θ ^ 2 * ν⁻¹ ^ 2 * M ^ 2 * C⁻¹ ^ 4 * r ^ 4) := by
    set X := r
    set Z := (1 - β (k + 1)) * θ * (ν⁻¹ * M * (C⁻¹ ^ 2 * r ^ 2))
    let g : ℕ → ℝ := fun j ↦
      if j = 0 then X
      else if j = m + 1 then Z
      else σ * C_A * formNorm A (u (k - (j - 1)) - u (k - 1 - (j - 1)))
    have hg_sum : ∑ j ∈ Finset.range (m + 2), g j = X + σ * C_A * D + Z := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ i ∈ Finset.range m, g (i + 1) = σ * C_A * D := by
        dsimp only [D]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        simp only [g, show i + 1 ≠ 0 by omega, show i + 1 ≠ m + 1 by omega, ↓reduceIte,
          Nat.add_sub_cancel]
      have hg0 : g 0 = X := by simp [g]
      have hgm1 : g (m + 1) = Z := by simp [g]
      rw [hg0, hgm1, hmid]; ring
    have hg_sq : ∑ j ∈ Finset.range (m + 2), g j ^ 2 =
        X ^ 2 + σ ^ 2 * C_A ^ 2 * Dsq + Z ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ i ∈ Finset.range m, g (i + 1) ^ 2 = σ ^ 2 * C_A ^ 2 * Dsq := by
        dsimp only [Dsq]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        simp only [g, show i + 1 ≠ 0 by omega, show i + 1 ≠ m + 1 by omega, ↓reduceIte,
          Nat.add_sub_cancel]
        ring
      have hg0 : g 0 ^ 2 = X ^ 2 := by simp [g]
      have hgm1 : g (m + 1) ^ 2 = Z ^ 2 := by simp [g]
      rw [hg0, hgm1, hmid]; ring
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.range (m + 2)) g
    rw [hg_sum, hg_sq, Finset.card_range, Nat.cast_add, Nat.cast_ofNat] at hcs
    refine (pow_le_pow_left₀ (formNorm_nonneg A _) hhat 2).trans (hcs.trans_eq ?_)
    dsimp only [X, Z]; ring
  have hm := mul_formNorm_newton_pair_sub_le hA hν hM (K := max 1 L * C_A) (hskew _ _)
    (fun x y z ↦ hbBound x y z) (formNorm_uHat_le_of_aapnm hA hν hF hf hskew htraj hCA hL k)
    (htraj (k - 1)).2.2.2.2.2 (htraj k).2.2.2.2.2
  rw [show k - 1 + 1 = k by omega] at hm
  have hcomb : ν * (1 - σ * C_A * max 1 L) * formNorm A (u (k + 1) - u k) ≤
      2 * ((m : ℝ) + 2) * M * σ ^ 2 * C_A ^ 2 * Dsq + (C⁻¹ ^ 2 + 2 * ((m : ℝ) + 2)) * M * r ^ 2 +
        2 * ((m : ℝ) + 2) * ν⁻¹ ^ 2 * M ^ 3 * (1 - β (k + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4 * r ^ 4 := by
    have h1 : M * formNorm A (u k - uHat k) ^ 2 = M * (C⁻¹ ^ 2 * r ^ 2) := by rw [hu_eq]
    have h2 : 2 * M * formNorm A (uHat (k + 1) - uHat k) ^ 2 ≤
        2 * M * (((m : ℝ) + 2) * (r ^ 2 + σ ^ 2 * C_A ^ 2 * Dsq +
          (1 - β (k + 1)) ^ 2 * θ ^ 2 * ν⁻¹ ^ 2 * M ^ 2 * C⁻¹ ^ 4 * r ^ 4)) :=
      mul_le_mul_of_nonneg_left hhat_sq (by linarith)
    nlinarith [hm, h1, h2]
  exact ((le_div_iff₀' (mul_pos hν (sub_pos.mpr hσCL))).mpr hcomb).trans_eq
    (by field_simp [hν.ne', (sub_pos.mpr hσCL).ne'])

end GeneralTrajectoryBounds

end GeneralWeightsAndBounds

end Papers.arxiv_2501_08855
