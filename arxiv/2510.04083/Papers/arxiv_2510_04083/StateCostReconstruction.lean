module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming
   Hu, "Inverse Continuous-Time Linear Quadratic Regulator: From Control Cost Matrix to Entire
   Cost Reconstruction", arXiv:2510.04083, https://arxiv.org/abs/2510.04083. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04083.StateCostControllability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Explicit State and Terminal Cost Reconstruction for Continuous-Time Inverse LQR

This module formalizes Section 4 (Part 2) of `arXiv:2510.04083v1`
(`jssc-module.tex`, lines 680–870), deriving explicit closed-form and linear-matrix-inequality
(LMI) reconstructions of the state cost matrix `Q` and terminal cost matrix `F` when the control
cost matrix `R ≻ 0` and feedback gain trajectory `K(t)` are given:

1. **Particular DRE decomposition (`\label{lemma:Pt_representation_by_R}`,
   `\label{equ:GivenR_vectorYt}`)**: `particularP0`, `terminalF0`, `residualG`, and
   `dre_sub_particularP0_props`, showing that `Y(t) = P(t) - P₀(t)` is symmetric, satisfies
   `Y'(t) = -Aᵀ Y(t) - Y(t) A - Q - G(t)` with terminal value `Y(t_f) = F - F₀`, and satisfies
   `Bᵀ Y(t) = 0` on `[t₀, t_f]`.
2. **Higher-order derivative trajectory relations (`\label{equ:nsquare_derivatives_Yt}`,
   `\label{equ:nsquare_derivatives_Yt_dn}`, `\label{equ:nsquare_derivatives_Yt_f}`)**:
   `obsResidualVec` (`g(t)`) and the linear algebraic constraints relating `(F - F₀).vech`,
   `Q.vech`, and `g(t_f)` via `kroneckerObsHDup` and `kroneckerObsNDup`.
3. **Analytical recovery for Problem 2(a) under controllability
   (`\label{theorem:GivenRstar_QFstar_unique}`, `\label{equ:Qstar_RFgiven_ABcontrol}`,
   `\label{equ:Fstar_RQgiven_ABcontrol}`)**: `recoveredQOfControllable`,
   `recoveredFTildeOfControllable`, `recoveredFOfControllable`, and singleton uniqueness of
   `problem2aQSolutions` and `problem2aFSolutions`.
4. **LMI solution-space characterization for uncontrollable systems
   (`\label{proposition:GivenRstar_QFstar_notunique}`)**:
   `mem_problem2aQSolutions_iff_exists_span_ker` and `mem_problem2aFSolutions_iff_exists_span_ker`.
5. **Joint reconstruction of `(Q, F)` from `R` alone (`\label{proposition:P2b_onlyR_given}` &
   Remark 3)**: `obsUQ`, `obsMQ`, `obsSQ`, `recoveredQOnlyR`,
   `problem2bSolutions_eq_singleton_of_injective_obsMQ`, and
   `mem_problem2bSolutions_imp_exists_span_ker_obsMQ`.
6. **Concrete `Fin 2` witnesses**: controllable and uncontrollable `Fin 2` systems verifying
   Lemma 4, Theorem 4, Proposition 6, and Proposition 7.

## Main declarations

- `particularP0` (`_def`, `_apply`), `terminalF0` (`_def`, `_apply`),
  `residualG` (`_def`, `_apply`), `dre_sub_particularP0_props`.
- `obsResidualVec` (`_def`, `_apply`),
  `kroneckerObsH_mulVec_add_kroneckerObsN_mulVec_add_obsResidualVec_eq_zero_on`,
  `kroneckerObsHDup_mulVec_vech_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero_on`,
  and its terminal evaluation at `t_f`.
- `recoveredQOfControllable`, `recoveredFTildeOfControllable`, `recoveredFOfControllable`,
  `eq_recoveredQOfControllable_and_problem2aQSolutions_eq_singleton`,
  `eq_recoveredFOfControllable_and_problem2aFSolutions_eq_singleton`.
- `mem_problem2aQSolutions_iff_exists_span_ker`, `mem_problem2aFSolutions_iff_exists_span_ker`.
- `obsUQ`, `obsMQ`, `obsSQ`, `recoveredQOnlyR`, `obsMQ_mulVec_vech_eq_obsSQ`,
  `problem2bSolutions_eq_singleton_of_injective_obsMQ`,
  `mem_problem2bSolutions_imp_exists_span_ker_obsMQ`.
- `controllable_stateCostReconstruction_fin2_witness`,
  `uncontrollable_stateCostReconstruction_fin2_witness`.

## Source correspondence

Corresponds to `arXiv:2510.04083v1`
(`jssc-module.tex`, lines 680–870):
- `\label{lemma:Pt_representation_by_R}`, `\label{equ:GivenR_vectorYt}`: `particularP0`,
  `terminalF0`, `residualG`, `dre_sub_particularP0_props`.
- `\label{equ:nsquare_derivatives_Yt}`, `\label{equ:nsquare_derivatives_Yt_dn}`,
  `\label{equ:nsquare_derivatives_Yt_f}`: `obsResidualVec`,
  `kroneckerObsHDup_mulVec_vech_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero_on`,
  and its terminal evaluation at `t_f`.
- `\label{theorem:GivenRstar_QFstar_unique}`, `\label{equ:Qstar_RFgiven_ABcontrol}`,
  `\label{equ:Fstar_RQgiven_ABcontrol}`: `recoveredQOfControllable`,
  `recoveredFTildeOfControllable`, `recoveredFOfControllable`,
  `eq_recoveredQOfControllable_and_problem2aQSolutions_eq_singleton`,
  `eq_recoveredFOfControllable_and_problem2aFSolutions_eq_singleton`.
- `\label{proposition:GivenRstar_QFstar_notunique}`, `\label{equ:GivenRF_DQplus_not_unique}`,
  `\label{equ:GivenRQ_DFplus_not_unique}`: `mem_problem2aQSolutions_iff_exists_span_ker`,
  `mem_problem2aFSolutions_iff_exists_span_ker`.
- `\label{proposition:P2b_onlyR_given}`, `\label{equ:MQ_UQ_expression}`,
  `\label{equ:GivenR_only_Qstar_unique}`: `obsUQ`, `obsMQ`, `obsSQ`, `recoveredQOnlyR`,
  `obsMQ_mulVec_vech_eq_obsSQ`, `problem2bSolutions_eq_singleton_of_injective_obsMQ`,
  `mem_problem2bSolutions_imp_exists_span_ker_obsMQ`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2510_04083

/-! ### Private Calculus and Linear-Algebra Helpers -/

section PrivateHelpers

private lemma isBackwardSylvesterOn_of_isGeneratedFeedback {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hGen : IsGeneratedFeedback A B Q F R K t₀ t_f) :
    IsBackwardSylvesterOn A Q B K (matrixDRESol A B Q R F t₀ t_f) t₀ t_f := by
  classical
  rcases isGeneratedFeedback_iff.mp hGen with ⟨hQ, hF, hR, hEq⟩
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hPdre := isMatrixDREOn_matrixDRESol (A := A) (B := B) ht hQ hR hF
  rw [isBackwardSylvesterOn_iff]
  intro t ht_mem
  have hKt : R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t = -K t := by
    have hmul := congrArg (R⁻¹ * ·) (hEq t ht_mem)
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R⁻¹ R (K t),
      Matrix.nonsing_inv_mul _ hRunit, Matrix.one_mul] at hmul
    rw [Matrix.mul_assoc, hmul]
  open scoped Matrix.Norms.Elementwise in
  refine (hPdre t ht_mem).congr_deriv ?_
  rw [matrixDRERHS_def]
  have hquad :
      matrixDRESol A B Q R F t₀ t_f t * B * R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t =
        -(matrixDRESol A B Q R F t₀ t_f t * (B * K t)) := by
    calc matrixDRESol A B Q R F t₀ t_f t * B * R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t
        = matrixDRESol A B Q R F t₀ t_f t * B *
            (R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t) := by simp only [Matrix.mul_assoc]
      _ = -(matrixDRESol A B Q R F t₀ t_f t * (B * K t)) := by
            rw [hKt]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
  rw [hquad, Matrix.mul_add]
  abel

private lemma hasDerivWithinAt_vec {n : ℕ} {Y : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {dY : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y dY s t) :
    HasDerivWithinAt (fun τ ↦ (Y τ).vec) dY.vec s t := by
  let _ := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin n) (n := Fin n) (α := ℝ)
  let f : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n × Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.vec, map_add' := vec_add
        map_smul' := fun r X ↦ by rw [vec_smul, RingHom.id_apply] }
  open scoped Matrix.Norms.Elementwise in
  exact f.hasFDerivAt.comp_hasDerivWithinAt t hY

private lemma hasDerivWithinAt_mulVec {p q : Type*} [Fintype p] [Finite q]
    (N : Matrix q p ℝ) {y : ℝ → p → ℝ} {dy : p → ℝ} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y dy s t) :
    HasDerivWithinAt (fun τ ↦ N *ᵥ y τ) (N *ᵥ dy) s t := by
  let _ := Fintype.ofFinite q
  let f : (p → ℝ) →L[ℝ] (q → ℝ) := LinearMap.toContinuousLinearMap N.mulVecLin
  exact f.hasFDerivAt.comp_hasDerivWithinAt t hy

private lemma continuousOn_mulVec {p q : Type*} [Fintype p]
    (N : Matrix q p ℝ) {y : ℝ → p → ℝ} {s : Set ℝ}
    (hy : ContinuousOn y s) :
    ContinuousOn (fun τ ↦ N *ᵥ y τ) s :=
  (LinearMap.toContinuousLinearMap N.mulVecLin).continuous.comp_continuousOn hy

private lemma eqOn_Icc_of_eqOn_Ioo_pi {ι : Type*} {f g : ℝ → ι → ℝ} {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (hf : ContinuousOn f (Icc t₀ t_f)) (hg : ContinuousOn g (Icc t₀ t_f))
    (h : EqOn f g (Ioo t₀ t_f)) : EqOn f g (Icc t₀ t_f) := by
  intro t ht_mem
  ext i
  have hclosed : IsClosed { τ ∈ Icc t₀ t_f | f τ i - g τ i = 0 } :=
    ((continuous_apply i).comp_continuousOn hf |>.sub
      ((continuous_apply i).comp_continuousOn hg)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hsub : Icc t₀ t_f ⊆ { τ ∈ Icc t₀ t_f | f τ i - g τ i = 0 } := by
    nth_rw 1 [← closure_Ioo ht.ne]
    exact hclosed.closure_subset_iff.mpr fun τ hτ ↦
      ⟨Ioo_subset_Icc_self hτ, sub_eq_zero.mpr (congrFun (h hτ) i)⟩
  exact sub_eq_zero.mp (hsub ht_mem).2

private lemma normalEq_solve_of_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {M : Matrix α β ℝ} (hinj : Function.Injective M.mulVec)
    {x : β → ℝ} {y : α → ℝ} (h : M *ᵥ x = y) :
    x = (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ y) := by
  have hunit : IsUnit (Mᵀ * M) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hinj
  have hdet : IsUnit (Mᵀ * M).det := (isUnit_iff_isUnit_det _).mp hunit
  calc x = ((Mᵀ * M)⁻¹ * (Mᵀ * M)) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
    _ = (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ y) := by rw [← mulVec_mulVec, ← mulVec_mulVec, h]

end PrivateHelpers

/-! ### 1. Particular DRE Solution and Residual Trajectory (Lemma 4) -/

section Lemma4

variable {n m : ℕ}

/-- Particular matrix `P₀ = -Kᵀ * R * (R * K * B)† * R * K` satisfying `Bᵀ * P₀ = -R * K`
(`\label{lemma:Pt_representation_by_R}`). -/
noncomputable def particularP0 (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(Kᵀ * R * (R * K * B).pinv * R * K)

/-- Definitional formula for `Papers.«arxiv-2510.04083».particularP0`. -/
theorem particularP0_def (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    particularP0 B R K = -(Kᵀ * R * (R * K * B).pinv * R * K) := rfl

@[simp, grind =]
theorem particularP0_apply (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    particularP0 B R K i j = (-(Kᵀ * R * (R * K * B).pinv * R * K)) i j := rfl

/-- Terminal particular matrix `F₀ = particularP0 B R K_f`
(`\label{lemma:Pt_representation_by_R}`). -/
noncomputable def terminalF0 (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  particularP0 B R K_f

/-- Definitional formula for `Papers.«arxiv-2510.04083».terminalF0`. -/
theorem terminalF0_def (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ) :
    terminalF0 B R K_f = particularP0 B R K_f := rfl

@[simp, grind =]
theorem terminalF0_apply (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    terminalF0 B R K_f i j = particularP0 B R K_f i j := rfl

/-- Residual forcing matrix `G(t) = Aᵀ * P₀(t) + P₀(t) * A + P₀(t) * B * K(t) + P₀_dot(t)`
(`\label{lemma:Pt_representation_by_R}`). -/
noncomputable def residualG (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * particularP0 B R (K t) + particularP0 B R (K t) * A +
    particularP0 B R (K t) * B * K t + P₀_dot t

/-- Definitional formula for `Papers.«arxiv-2510.04083».residualG`. -/
theorem residualG_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    residualG A B R K P₀_dot t =
      Aᵀ * particularP0 B R (K t) + particularP0 B R (K t) * A +
        particularP0 B R (K t) * B * K t + P₀_dot t := rfl

@[simp, grind =]
theorem residualG_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    residualG A B R K P₀_dot t i j =
      (Aᵀ * particularP0 B R (K t) + particularP0 B R (K t) * A +
        particularP0 B R (K t) * B * K t + P₀_dot t) i j := rfl

private lemma particularP0_isSymm_and_mul_eq {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hEq : Bᵀ * P = -R * K) :
    (particularP0 B R K).IsSymm ∧ Bᵀ * particularP0 B R K = -R * K := by
  have hAdm : IsAdmissibleGainAt B K :=
    (exists_posDef_posSemidef_feedbackEq_iff B K).mp ⟨R, P, hR, hP, hEq⟩
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  set M : Matrix (Fin m) (Fin m) ℝ := R * K * B
  have hM_eq : M = -(Bᵀ * P * B) := by
    have h1 : R * K = -(Bᵀ * P) := by rw [hEq, Matrix.neg_mul, neg_neg]
    simp only [M, h1, Matrix.neg_mul]
  have hM_symm : M.IsSymm := by
    rw [hM_eq, IsSymm, transpose_neg, transpose_mul, transpose_mul, transpose_transpose,
      hPsymm.eq, Matrix.mul_assoc]
  have hMpinv_symm : M.pinv.IsSymm := isSymm_pinv hM_symm
  have hP₀_symm : (particularP0 B R K).IsSymm := by
    rw [particularP0_def, IsSymm, transpose_neg]
    simp only [transpose_mul, transpose_transpose, hRsymm.eq]
    rw [show (R * K * B).pinvᵀ = (R * K * B).pinv from hMpinv_symm.eq]
    simp only [Matrix.mul_assoc]
  have hM_rank : M.rank = (R * K).rank := by
    rw [show M = R * (K * B) by simp only [M, Matrix.mul_assoc],
      rank_mul_eq_right_of_isUnit_det R _ hRunit, hAdm.2.2,
      rank_mul_eq_right_of_isUnit_det R K hRunit]
  have hMMpinv : M * M.pinv * (R * K) = R * K :=
    mul_mul_pinv_mul_eq_self_of_rank_eq (R * K) B hM_rank
  have hBtKTR : Bᵀ * Kᵀ * R = M := by
    rw [← hM_symm.eq]; simp only [M, transpose_mul, hRsymm.eq, Matrix.mul_assoc]
  have hBtP₀ : Bᵀ * particularP0 B R K = -R * K := by
    rw [particularP0_def, Matrix.mul_neg]
    have h1 : Bᵀ * (Kᵀ * R * M.pinv * R * K) = M * M.pinv * (R * K) := by
      calc Bᵀ * (Kᵀ * R * M.pinv * R * K)
          = (Bᵀ * Kᵀ * R) * M.pinv * (R * K) := by simp only [Matrix.mul_assoc]
        _ = M * M.pinv * (R * K) := by rw [hBtKTR]
    rw [h1, hMMpinv, Matrix.neg_mul]
  exact ⟨hP₀_symm, hBtP₀⟩

/-- **Lemma 4 (`\label{lemma:Pt_representation_by_R}`, `\label{equ:GivenR_vectorYt}`)**:
if `t₀ ≤ t_f`, `IsGeneratedFeedback A B Q F R K t₀ t_f`, and `P₀_dot` is the derivative of
`t ↦ particularP0 B R (K t)` within `Set.Icc t₀ t_f`, then the residual matrix trajectory
`Y t := matrixDRESol A B Q R F t₀ t_f t - particularP0 B R (K t)` satisfies:
(a) `(Y t).IsSymm` on `[t₀, t_f]`,
(b) `HasDerivWithinAt Y (-Aᵀ * Y t - Y t * A - Q - residualG A B R K P₀_dot t) (Set.Icc t₀ t_f) t`,
(c) `Y t_f = F - terminalF0 B R (K t_f)`, and
(d) `Bᵀ * Y t = 0` on `[t₀, t_f]`. -/
theorem dre_sub_particularP0_props {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q F : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hGen : IsGeneratedFeedback A B Q F R K t₀ t_f)
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t) :
    let Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
      matrixDRESol A B Q R F t₀ t_f t - particularP0 B R (K t)
    (∀ t ∈ Set.Icc t₀ t_f, (Y t).IsSymm) ∧
      (∀ t ∈ Set.Icc t₀ t_f,
        HasDerivWithinAt Y (-Aᵀ * Y t - Y t * A - Q - residualG A B R K P₀_dot t)
          (Set.Icc t₀ t_f) t) ∧
      Y t_f = F - terminalF0 B R (K t_f) ∧
      (∀ t ∈ Set.Icc t₀ t_f, Bᵀ * Y t = 0) := by
  intro Y
  rcases isGeneratedFeedback_iff.mp hGen with ⟨hQ, hF, hR, hEq⟩
  have hSylv := isBackwardSylvesterOn_of_isGeneratedFeedback ht hGen
  have hP₀_pt : ∀ t ∈ Set.Icc t₀ t_f,
      (particularP0 B R (K t)).IsSymm ∧ Bᵀ * particularP0 B R (K t) = -R * K t :=
    fun t ht_mem ↦ particularP0_isSymm_and_mul_eq hR
      (posSemidef_matrixDRESol ht hQ hR hF t ht_mem) (hEq t ht_mem)
  have hY_symm : ∀ t ∈ Set.Icc t₀ t_f, (Y t).IsSymm := fun t ht_mem ↦
    (isSymm_matrixDRESol ht hQ hR hF t ht_mem).sub (hP₀_pt t ht_mem).1
  have hBtY : ∀ t ∈ Set.Icc t₀ t_f, Bᵀ * Y t = 0 := fun t ht_mem ↦ by
    simp only [Y, Matrix.mul_sub, hEq t ht_mem, (hP₀_pt t ht_mem).2, sub_self]
  refine ⟨hY_symm, fun t ht_mem ↦ ?_, by simp [Y, terminalF0_def], hBtY⟩
  open scoped Matrix.Norms.Elementwise in
  refine ((hSylv t ht_mem).sub (hP₀_deriv t ht_mem)).congr_deriv ?_
  have hYB : Y t * B = 0 := by
    rw [← transpose_inj, transpose_mul, (hY_symm t ht_mem).eq, hBtY t ht_mem, transpose_zero]
  have hYBK : Y t * (B * K t) = 0 := by rw [← Matrix.mul_assoc, hYB, Matrix.zero_mul]
  rw [show matrixDRESol A B Q R F t₀ t_f t = Y t + particularP0 B R (K t) by simp [Y],
    residualG_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hYBK]
  abel

end Lemma4

/-! ### 2. Iterated Derivative Residual and Higher-Order Trajectory Identities -/

section HigherOrderTrajectory

variable {n m : ℕ}

/-- Stacked residual forcing vector `g(t)` (`\label{theorem:GivenRstar_QFstar_unique}`):
`g_0(t) = 0` and `g_k(t) = -∑_{i=0}^{k-1} \tilde{B}^T (\tilde{A}^T)^i vec(G^{(k-1-i)}(t))`. -/
def obsResidualVec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Fin (n * n + 1) × (Fin n × Fin m) → ℝ :=
  fun ⟨k, c⟩ ↦
    -∑ i ∈ Finset.range (k : ℕ),
      ((kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ i *ᵥ (G_deriv ((k : ℕ) - 1 - i) t).vec)) c

/-- Definitional formula for `Papers.«arxiv-2510.04083».obsResidualVec`. -/
theorem obsResidualVec_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    obsResidualVec A B G_deriv t = fun ⟨k, c⟩ ↦
      -∑ i ∈ Finset.range (k : ℕ),
        ((kroneckerInputOp B)ᵀ *ᵥ
          ((kroneckerLyapOp A)ᵀ ^ i *ᵥ (G_deriv ((k : ℕ) - 1 - i) t).vec)) c := rfl

@[simp, grind =]
theorem obsResidualVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (kc : Fin (n * n + 1) × (Fin n × Fin m)) :
    obsResidualVec A B G_deriv t kc =
      -∑ i ∈ Finset.range (kc.1 : ℕ),
        ((kroneckerInputOp B)ᵀ *ᵥ
          ((kroneckerLyapOp A)ᵀ ^ i *ᵥ (G_deriv ((kc.1 : ℕ) - 1 - i) t).vec)) kc.2 := rfl

/-- The `k = 0` block of `obsResidualVec A B G_deriv t` vanishes identically. -/
theorem obsResidualVec_zero_row (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (c : Fin n × Fin m) :
    obsResidualVec A B G_deriv t (0, c) = 0 := by
  simp [obsResidualVec]

private lemma hasDerivAt_mulVec_apply {p q : Type*} [Fintype p]
    (N : Matrix q p ℝ) {y : ℝ → p → ℝ} {dy : p → ℝ} {t : ℝ}
    (hy : HasDerivAt y dy t) (idx : q) :
    HasDerivAt (fun s ↦ (N *ᵥ y s) idx) ((N *ᵥ dy) idx) t := by
  simpa only [mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_pi.mp hy j).const_mul (N idx j)

private lemma iter_deriv_forced_ode {p q : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} {C : Matrix q p ℝ} {b : p → ℝ}
    {y : ℝ → p → ℝ} {w : ℕ → ℝ → p → ℝ} {N : ℕ} {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (hy_deriv : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt y (M *ᵥ y t - b - w 0 t) (Icc t₀ t_f) t)
    (hy_obs : ∀ t ∈ Icc t₀ t_f, C *ᵥ y t = 0)
    (hw_deriv : ∀ j < N, ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt (w j) (w (j + 1) t) (Icc t₀ t_f) t) :
    ∀ k ≤ N, ∀ t ∈ Icc t₀ t_f,
      C *ᵥ (M ^ k *ᵥ y t) - (if k = 0 then 0 else C *ᵥ (M ^ (k - 1) *ᵥ b)) -
        ∑ i ∈ Finset.range k, C *ᵥ (M ^ i *ᵥ w (k - 1 - i) t) = 0 := by
  have hy_cont : ContinuousOn y (Icc t₀ t_f) :=
    fun t ht_mem ↦ (hy_deriv t ht_mem).continuousWithinAt
  have hw_cont : ∀ j < N, ContinuousOn (w j) (Icc t₀ t_f) :=
    fun j hj t ht_mem ↦ (hw_deriv j hj t ht_mem).continuousWithinAt
  intro k
  induction k with
  | zero => intro _ t ht_mem; simpa using hy_obs t ht_mem
  | succ k ih =>
    intro hk_le t ht_mem
    have hk_lt : k < N := Nat.lt_of_succ_le hk_le
    let φ : ℝ → q → ℝ := fun τ ↦
      (C * M ^ k) *ᵥ y τ - (if k = 0 then 0 else C *ᵥ (M ^ (k - 1) *ᵥ b)) -
        ∑ i ∈ Finset.range k, (C * M ^ i) *ᵥ w (k - 1 - i) τ
    have hφ_eq_zero : ∀ τ ∈ Icc t₀ t_f, φ τ = 0 := fun τ hτ ↦ by
      simpa only [φ, mulVec_mulVec] using ih hk_lt.le τ hτ
    let dφ : ℝ → q → ℝ := fun τ ↦
      C *ᵥ (M ^ (k + 1) *ᵥ y τ) - C *ᵥ (M ^ k *ᵥ b) -
        ∑ i ∈ Finset.range (k + 1), C *ᵥ (M ^ i *ᵥ w (k - i) τ)
    ext idx
    have hφ_deriv : ∀ τ ∈ Ioo t₀ t_f, HasDerivAt (fun s ↦ φ s idx) (dφ τ idx) τ := by
      intro τ hτ
      have hτ_cc : τ ∈ Icc t₀ t_f := Ioo_subset_Icc_self hτ
      have h1 := hasDerivAt_mulVec_apply (C * M ^ k)
        ((hy_deriv τ hτ_cc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)) idx
      have h2 : HasDerivAt
          (fun _ : ℝ ↦ (if k = 0 then (0 : q → ℝ) else C *ᵥ (M ^ (k - 1) *ᵥ b)) idx) 0 τ :=
        hasDerivAt_const τ _
      have h3 : HasDerivAt (fun s ↦ (∑ i ∈ Finset.range k, (C * M ^ i) *ᵥ w (k - 1 - i) s) idx)
          (∑ i ∈ Finset.range k, ((C * M ^ i) *ᵥ w (k - 1 - i + 1) τ) idx) τ := by
        simpa only [Finset.sum_apply] using HasDerivAt.fun_sum fun i hi ↦
          hasDerivAt_mulVec_apply (C * M ^ i)
            ((hw_deriv (k - 1 - i) (by have := Finset.mem_range.mp hi; omega) τ hτ_cc).hasDerivAt
              (Icc_mem_nhds hτ.1 hτ.2)) idx
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      have hsplit : (∑ i ∈ Finset.range (k + 1), C *ᵥ (M ^ i *ᵥ w (k - i) τ)) idx =
          (∑ i ∈ Finset.range k, ((C * M ^ i) *ᵥ w (k - 1 - i + 1) τ) idx) +
            ((C * M ^ k) *ᵥ w 0 τ) idx := by
        rw [Finset.sum_range_succ, Pi.add_apply, Finset.sum_apply]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          rw [mulVec_mulVec (w _ τ) C (M ^ i), show k - 1 - i + 1 = k - i by omega]
        · rw [Nat.sub_self, mulVec_mulVec (w 0 τ) C (M ^ k)]
      dsimp only [dφ]
      rw [mulVec_sub, mulVec_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_zero,
        mulVec_mulVec (y τ) C (M ^ (k + 1)), mulVec_mulVec (y τ) (C * M ^ k) M,
        Matrix.mul_assoc, ← pow_succ, mulVec_mulVec b C (M ^ k), hsplit]
      ring
    have hdφ_Ioo : EqOn (fun τ ↦ dφ τ idx) 0 (Ioo t₀ t_f) := fun τ hτ ↦
      (hφ_deriv τ hτ).unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs ↦
          congrFun (hφ_eq_zero s (Ioo_subset_Icc_self hs)) idx))
    have hdφ_cont : ContinuousOn (fun τ ↦ dφ τ idx) (Icc t₀ t_f) := by
      have h1 : ContinuousOn (fun τ ↦ (C *ᵥ (M ^ (k + 1) *ᵥ y τ)) idx) (Icc t₀ t_f) :=
        (continuous_apply idx).comp_continuousOn
          (continuousOn_mulVec C (continuousOn_mulVec (M ^ (k + 1)) hy_cont))
      have h3 : ContinuousOn
          (fun τ ↦ ∑ i ∈ Finset.range (k + 1), (C *ᵥ (M ^ i *ᵥ w (k - i) τ)) idx) (Icc t₀ t_f) := by
        induction Finset.range (k + 1) using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          refine ContinuousOn.add ?_ ih
          by_cases ha_le : a ≤ k
          · exact (continuous_apply idx).comp_continuousOn
              (continuousOn_mulVec C (continuousOn_mulVec (M ^ a) (hw_cont (k - a) (by omega))))
          · rw [show k - a = 0 by omega]
            exact (continuous_apply idx).comp_continuousOn
              (continuousOn_mulVec C (continuousOn_mulVec (M ^ a) (hw_cont 0 (by omega))))
      have hsub : ContinuousOn
          (fun τ ↦ (C *ᵥ (M ^ (k + 1) *ᵥ y τ)) idx - (C *ᵥ (M ^ k *ᵥ b)) idx -
            ∑ i ∈ Finset.range (k + 1), (C *ᵥ (M ^ i *ᵥ w (k - i) τ)) idx) (Icc t₀ t_f) :=
        (h1.sub continuousOn_const).sub h3
      exact hsub.congr fun τ _ ↦ by
        simp only [dφ, Pi.sub_apply, Finset.sum_apply]
    have hres := eqOn_Icc_of_eqOn_Ioo_pi (ι := Unit) ht
      (continuousOn_pi.mpr fun _ ↦ hdφ_cont) continuousOn_const
      (fun τ hτ ↦ funext fun _ ↦ hdφ_Ioo hτ) ht_mem
    exact congrFun hres ()

/-- **Vectorized higher-order trajectory relation (`\label{equ:nsquare_derivatives_Yt}`)**:
for `t₀ < t_f` and `IsGeneratedFeedback A B Q F R K t₀ t_f`, if
`G_deriv 0 = residualG A B R K P₀_dot` and `G_deriv (j + 1)` is the derivative of `G_deriv j`
within `Set.Icc t₀ t_f` for `j < n * n`, then
`kroneckerObsH A B *ᵥ (Y t).vec + kroneckerObsN A B *ᵥ Q.vec + obsResidualVec A B G_deriv t = 0`
for all `t ∈ Set.Icc t₀ t_f`. -/
theorem kroneckerObsH_mulVec_add_kroneckerObsN_mulVec_add_obsResidualVec_eq_zero_on
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hGen : IsGeneratedFeedback A B Q F R K t₀ t_f)
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t) :
    ∀ t ∈ Set.Icc t₀ t_f,
      kroneckerObsH A B *ᵥ (matrixDRESol A B Q R F t₀ t_f t - particularP0 B R (K t)).vec +
        kroneckerObsN A B *ᵥ Q.vec + obsResidualVec A B G_deriv t = 0 := by
  obtain ⟨_, hY_deriv, _, hBtY⟩ := dre_sub_particularP0_props ht.le hGen hP₀_deriv
  let y : ℝ → Fin n × Fin n → ℝ := fun t ↦
    (matrixDRESol A B Q R F t₀ t_f t - particularP0 B R (K t)).vec
  let w : ℕ → ℝ → Fin n × Fin n → ℝ := fun j t ↦ (G_deriv j t).vec
  have hy_deriv_vec : ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt y ((kroneckerLyapOp A)ᵀ *ᵥ y t - Q.vec - w 0 t) (Icc t₀ t_f) t := by
    intro t ht_mem
    refine (hasDerivWithinAt_vec (hY_deriv t ht_mem)).congr_deriv ?_
    set Yt := matrixDRESol A B Q R F t₀ t_f t - particularP0 B R (K t)
    have hmat : -Aᵀ * Yt - Yt * A - Q - residualG A B R K P₀_dot t =
        -(Aᵀ * Yt + Yt * A) - Q - G_deriv 0 t := by rw [hG0, Matrix.neg_mul]; abel
    rw [hmat, vec_sub, vec_sub, kroneckerLyapOp_transpose_mulVec_vec]
  have hy_obs_vec : ∀ t ∈ Icc t₀ t_f, (kroneckerInputOp B)ᵀ *ᵥ y t = 0 := fun t ht_mem ↦ by
    simp only [y, kroneckerInputOp_transpose_mulVec_vec, hBtY t ht_mem, vec_zero]
  have hw_deriv_vec : ∀ j < n * n, ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt (w j) (w (j + 1) t) (Icc t₀ t_f) t :=
    fun j hj t ht_mem ↦ hasDerivWithinAt_vec (hG_deriv j hj t ht_mem)
  have hiter := iter_deriv_forced_ode ht hy_deriv_vec hy_obs_vec hw_deriv_vec
  intro t ht_mem; ext ⟨k, c⟩
  have hk := congrFun (hiter (k : ℕ) (Nat.lt_succ_iff.mp k.2) t ht_mem) c
  simp only [Pi.add_apply, Pi.zero_apply]
  have hH_row : (kroneckerObsH A B *ᵥ y t) (k, c) =
      ((kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ (k : ℕ) *ᵥ y t)) c := by
    rw [mulVec_mulVec (y t), ← transpose_pow, ← transpose_mul]; rfl
  have hN_row : (kroneckerObsN A B *ᵥ Q.vec) (k, c) =
      -(if (k : ℕ) = 0 then (0 : Fin n × Fin m → ℝ)
        else (kroneckerInputOp B)ᵀ *ᵥ ((kroneckerLyapOp A)ᵀ ^ ((k : ℕ) - 1) *ᵥ Q.vec)) c := by
    by_cases hk0 : (k : ℕ) = 0
    · simp [mulVec, dotProduct, hk0]
    · simp only [hk0, ↓reduceIte]; rw [mulVec_mulVec Q.vec, ← transpose_pow, ← transpose_mul]
      simp [mulVec, dotProduct, kroneckerObsN_apply, transpose_apply, hk0, neg_mul,
        Finset.sum_neg_distrib]
  rw [hH_row, hN_row, obsResidualVec_apply]; simpa [y, w, sub_eq_add_neg, add_assoc] using hk

/-- **Half-vectorized higher-order trajectory relation (`\label{equ:nsquare_derivatives_Yt_dn}`)**:
for all `t ∈ Set.Icc t₀ t_f`,
`kroneckerObsHDup A B *ᵥ (Y t).vech + kroneckerObsNDup A B *ᵥ Q.vech +`
`obsResidualVec A B G_deriv t = 0`. -/
theorem kroneckerObsHDup_mulVec_vech_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero_on
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hGen : IsGeneratedFeedback A B Q F R K t₀ t_f)
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t) :
    ∀ t ∈ Set.Icc t₀ t_f,
      kroneckerObsHDup A B *ᵥ (matrixDRESol A B Q R F t₀ t_f t - particularP0 B R (K t)).vech +
        kroneckerObsNDup A B *ᵥ Q.vech + obsResidualVec A B G_deriv t = 0 := by
  obtain ⟨hY_symm, _, _, _⟩ := dre_sub_particularP0_props ht.le hGen hP₀_deriv
  have hQ_symm : Q.IsSymm := (isGeneratedFeedback_iff.mp hGen).1.isHermitian.isSymm
  have hvec := kroneckerObsH_mulVec_add_kroneckerObsN_mulVec_add_obsResidualVec_eq_zero_on
    ht hGen hP₀_deriv hG0 hG_deriv
  intro t ht_mem
  rw [kroneckerObsHDup_def, kroneckerObsNDup_def,
    ← mulVec_mulVec _ (kroneckerObsH A B) (duplicationMatrix ℝ (Fin n)),
    ← mulVec_mulVec _ (kroneckerObsN A B) (duplicationMatrix ℝ (Fin n)),
    Matrix.duplicationMatrix_mulVec_vech (hY_symm t ht_mem),
    Matrix.duplicationMatrix_mulVec_vech hQ_symm]
  exact hvec t ht_mem

/-- **Terminal higher-order trajectory relation (`\label{equ:nsquare_derivatives_Yt_f}`)**:
`kroneckerObsHDup A B *ᵥ (F - terminalF0 B R (K t_f)).vech +`
`kroneckerObsNDup A B *ᵥ Q.vech + obsResidualVec A B G_deriv t_f = 0`. -/
theorem
  kroneckerObsHDup_mulVec_vech_terminal_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hGen : IsGeneratedFeedback A B Q F R K t₀ t_f)
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t) :
    kroneckerObsHDup A B *ᵥ (F - terminalF0 B R (K t_f)).vech +
      kroneckerObsNDup A B *ᵥ Q.vech + obsResidualVec A B G_deriv t_f = 0 := by
  simpa [terminalF0_def] using
    kroneckerObsHDup_mulVec_vech_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero_on
      ht hGen hP₀_deriv hG0 hG_deriv t_f ⟨ht.le, le_rfl⟩

end HigherOrderTrajectory

/-! ### 3. Analytical Reconstruction for Problem 2(a) Under Controllability (Theorem 4) -/

section Theorem4

variable {n m : ℕ}

/-- Explicit state-cost reconstruction `Q` from `(R, F)` under controllability
(`\label{equ:Qstar_RFgiven_ABcontrol}`). -/
noncomputable def recoveredQOfControllable
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(Matrix.symmOfVech
    (((kroneckerObsNDup A B)ᵀ * kroneckerObsNDup A B)⁻¹ *ᵥ
      ((kroneckerObsNDup A B)ᵀ *ᵥ
        (kroneckerObsHDup A B *ᵥ (F - terminalF0 B R K_f).vech + g_tf))))

/-- Definitional formula for `Papers.«arxiv-2510.04083».recoveredQOfControllable`. -/
theorem recoveredQOfControllable_def
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredQOfControllable A B R K_f F g_tf =
      -Matrix.symmOfVech
        (((kroneckerObsNDup A B)ᵀ * kroneckerObsNDup A B)⁻¹ *ᵥ
          ((kroneckerObsNDup A B)ᵀ *ᵥ
            (kroneckerObsHDup A B *ᵥ (F - terminalF0 B R K_f).vech + g_tf))) := rfl

/-- Equivalence of `recoveredQOfControllable` with `vecLinearEquiv.symm (D_n *ᵥ ...)`
(`\label{equ:Qstar_RFgiven_ABcontrol}`). -/
theorem recoveredQOfControllable_eq_vecLinearEquiv_symm
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredQOfControllable A B R K_f F g_tf =
      -(vecLinearEquiv ℝ (Fin n) (Fin n)).symm (duplicationMatrix ℝ (Fin n) *ᵥ
        (((kroneckerObsNDup A B)ᵀ * kroneckerObsNDup A B)⁻¹ *ᵥ
          ((kroneckerObsNDup A B)ᵀ *ᵥ
            (kroneckerObsHDup A B *ᵥ (F - terminalF0 B R K_f).vech + g_tf)))) := by
  rw [recoveredQOfControllable_def, Matrix.vecLinearEquiv_symm_duplicationMatrix_mulVec]

/-- Explicit terminal-cost residual `\tilde{F} = F - F₀` from `(R, Q)` under controllability
(`\label{equ:Fstar_RQgiven_ABcontrol}`). -/
noncomputable def recoveredFTildeOfControllable
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(Matrix.symmOfVech
    (((kroneckerObsHDup A B)ᵀ * kroneckerObsHDup A B)⁻¹ *ᵥ
      ((kroneckerObsHDup A B)ᵀ *ᵥ (kroneckerObsNDup A B *ᵥ Q.vech + g_tf))))

/-- Definitional formula for `Papers.«arxiv-2510.04083».recoveredFTildeOfControllable`. -/
theorem recoveredFTildeOfControllable_def
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredFTildeOfControllable A B Q g_tf =
      -Matrix.symmOfVech
        (((kroneckerObsHDup A B)ᵀ * kroneckerObsHDup A B)⁻¹ *ᵥ
          ((kroneckerObsHDup A B)ᵀ *ᵥ (kroneckerObsNDup A B *ᵥ Q.vech + g_tf))) := rfl

/-- Equivalence of `recoveredFTildeOfControllable` with `vecLinearEquiv.symm (D_n *ᵥ ...)`
(`\label{equ:Fstar_RQgiven_ABcontrol}`). -/
theorem recoveredFTildeOfControllable_eq_vecLinearEquiv_symm
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredFTildeOfControllable A B Q g_tf =
      -(vecLinearEquiv ℝ (Fin n) (Fin n)).symm (duplicationMatrix ℝ (Fin n) *ᵥ
        (((kroneckerObsHDup A B)ᵀ * kroneckerObsHDup A B)⁻¹ *ᵥ
          ((kroneckerObsHDup A B)ᵀ *ᵥ (kroneckerObsNDup A B *ᵥ Q.vech + g_tf)))) := by
  rw [recoveredFTildeOfControllable_def, Matrix.vecLinearEquiv_symm_duplicationMatrix_mulVec]

/-- Explicit terminal-cost reconstruction `F = F₀ + \tilde{F}` from `(R, Q)` under controllability
(`\label{equ:Fstar_RQgiven_ABcontrol}`). -/
noncomputable def recoveredFOfControllable
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  terminalF0 B R K_f + recoveredFTildeOfControllable A B Q g_tf

/-- Definitional formula for `Papers.«arxiv-2510.04083».recoveredFOfControllable`. -/
theorem recoveredFOfControllable_def
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredFOfControllable A B R K_f Q g_tf =
      terminalF0 B R K_f + recoveredFTildeOfControllable A B Q g_tf := rfl

/-- Equivalence of `recoveredFOfControllable` with `F₀ - vecLinearEquiv.symm (D_n *ᵥ ...)`
(`\label{equ:Fstar_RQgiven_ABcontrol}`). -/
theorem recoveredFOfControllable_eq_vecLinearEquiv_symm
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (g_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredFOfControllable A B R K_f Q g_tf =
      terminalF0 B R K_f - (vecLinearEquiv ℝ (Fin n) (Fin n)).symm (duplicationMatrix ℝ (Fin n) *ᵥ
        (((kroneckerObsHDup A B)ᵀ * kroneckerObsHDup A B)⁻¹ *ᵥ
          ((kroneckerObsHDup A B)ᵀ *ᵥ (kroneckerObsNDup A B *ᵥ Q.vech + g_tf)))) := by
  rw [recoveredFOfControllable_def, recoveredFTildeOfControllable_eq_vecLinearEquiv_symm,
    sub_eq_add_neg]

private lemma injective_kroneckerObsHDup_mulVec_of_isControllable
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    Function.Injective (kroneckerObsHDup A B).mulVec := by
  simpa only [← coe_mulVecLin, ← LinearMap.ker_eq_bot, ker_kroneckerObsHDup_eq] using
    (injective_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_iff A B).mpr hctrl

private lemma injective_kroneckerObsNDup_mulVec_of_isControllable
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    Function.Injective (kroneckerObsNDup A B).mulVec := by
  simpa only [← coe_mulVecLin, ← LinearMap.ker_eq_bot, ker_kroneckerObsNDup_eq] using
    (injective_kroneckerCtrlMatrix_transpose_mul_duplicationMatrix_iff A B).mpr hctrl

/-- **Theorem 4, Part 1 (`\label{theorem:GivenRstar_QFstar_unique}`,
`\label{equ:Qstar_RFgiven_ABcontrol}`)**: when `(A, B)` is controllable, `t₀ < t_f`, `K` is
continuous on `[t₀, t_f]`, and `(Q, F) ∈ problem2bSolutions A B R K t₀ t_f`, the state cost `Q`
is uniquely recovered as `recoveredQOfControllable A B R (K t_f) F (obsResidualVec A B G_deriv t_f)`
and `problem2aQSolutions A B R F K t₀ t_f = {Q}`. -/
theorem eq_recoveredQOfControllable_and_problem2aQSolutions_eq_singleton
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hctrl : Matrix.IsControllable A B)
    (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t)
    (hQF : (Q, F) ∈ problem2bSolutions A B R K t₀ t_f) :
    Q = recoveredQOfControllable A B R (K t_f) F (obsResidualVec A B G_deriv t_f) ∧
      problem2aQSolutions A B R F K t₀ t_f = {Q} := by
  have hGen : IsGeneratedFeedback A B Q F R K t₀ t_f := mem_problem2bSolutions_iff.mp hQF
  have hrel :=
  kroneckerObsHDup_mulVec_vech_terminal_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero
      ht hGen hP₀_deriv hG0 hG_deriv
  have hN_eq : kroneckerObsNDup A B *ᵥ Q.vech =
      -(kroneckerObsHDup A B *ᵥ (F - terminalF0 B R (K t_f)).vech +
        obsResidualVec A B G_deriv t_f) := by
    ext i; have hi := congrFun hrel i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
  have hvech :=
    normalEq_solve_of_injective (injective_kroneckerObsNDup_mulVec_of_isControllable hctrl) hN_eq
  rw [mulVec_neg, mulVec_neg] at hvech
  refine ⟨?_, problem2aQSolutions_eq_singleton_of_isControllable ht hK hQF hctrl⟩
  rw [← Matrix.symmOfVech_vech (isGeneratedFeedback_iff.mp hGen).1.isHermitian.isSymm, hvech,
    Matrix.symmOfVech_neg, recoveredQOfControllable_def]

/-- **Theorem 4, Part 2 (`\label{theorem:GivenRstar_QFstar_unique}`,
`\label{equ:Fstar_RQgiven_ABcontrol}`)**: when `(A, B)` is controllable, `t₀ < t_f`, `K` is
continuous on `[t₀, t_f]`, and `(Q, F) ∈ problem2bSolutions A B R K t₀ t_f`, the terminal cost `F`
is uniquely recovered as `recoveredFOfControllable A B R (K t_f) Q (obsResidualVec A B G_deriv t_f)`
and `problem2aFSolutions A B R Q K t₀ t_f = {F}`. -/
theorem eq_recoveredFOfControllable_and_problem2aFSolutions_eq_singleton
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hctrl : Matrix.IsControllable A B)
    (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t)
    (hQF : (Q, F) ∈ problem2bSolutions A B R K t₀ t_f) :
    F = recoveredFOfControllable A B R (K t_f) Q (obsResidualVec A B G_deriv t_f) ∧
      problem2aFSolutions A B R Q K t₀ t_f = {F} := by
  have hGen : IsGeneratedFeedback A B Q F R K t₀ t_f := mem_problem2bSolutions_iff.mp hQF
  obtain ⟨hY_symm, _, hY_end, _⟩ := dre_sub_particularP0_props ht.le hGen hP₀_deriv
  have hYf_symm : (F - terminalF0 B R (K t_f)).IsSymm := by
    rw [← hY_end]; exact hY_symm t_f ⟨ht.le, le_rfl⟩
  have hrel :=
  kroneckerObsHDup_mulVec_vech_terminal_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero
      ht hGen hP₀_deriv hG0 hG_deriv
  have hH_eq : kroneckerObsHDup A B *ᵥ (F - terminalF0 B R (K t_f)).vech =
      -(kroneckerObsNDup A B *ᵥ Q.vech + obsResidualVec A B G_deriv t_f) := by
    ext i; have hi := congrFun hrel i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
  have hvech :=
    normalEq_solve_of_injective (injective_kroneckerObsHDup_mulVec_of_isControllable hctrl) hH_eq
  rw [mulVec_neg, mulVec_neg] at hvech
  refine ⟨?_, problem2aFSolutions_eq_singleton_of_isControllable ht hK hQF hctrl⟩
  have hsub : F - terminalF0 B R (K t_f) =
      recoveredFTildeOfControllable A B Q (obsResidualVec A B G_deriv t_f) := by
    rw [← Matrix.symmOfVech_vech hYf_symm, hvech, Matrix.symmOfVech_neg,
      recoveredFTildeOfControllable_def]
  rw [recoveredFOfControllable_def, ← hsub, add_sub_cancel]

end Theorem4

/-! ### 4. LMI Solution-Space Characterization for Uncontrollable Systems (Proposition 6) -/

section Proposition6

variable {n m r : ℕ}

private lemma mem_add_symmOfVech_span_iff
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Γ : Fin r → HalfVecIdx (Fin n) → ℝ}
    {X₁ X : Matrix (Fin n) (Fin n) ℝ} {v₀ : HalfVecIdx (Fin n) → ℝ}
    (hX₁ : X₁.IsSymm) (hX : X.IsSymm)
    (hspan : Submodule.span ℝ (Set.range Γ) =
      LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVecLin)
    (hdiff : X₁.vech - v₀ ∈ Submodule.span ℝ (Set.range Γ)) :
    (∃ Δ : Matrix (Fin n) (Fin n) ℝ,
        X = X₁ + Δ ∧ Δ.IsSymm ∧ (kroneckerCtrlMatrix A B)ᵀ *ᵥ Δ.vec = 0) ↔
      ∃ α : Fin r → ℝ, X = Matrix.symmOfVech (v₀ + ∑ i, α i • Γ i) := by
  obtain ⟨α₀, hα₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hdiff
  constructor
  · rintro ⟨Δ, hX_eq, hΔ_symm, hΔ_ker⟩
    have hΔ_mem : Δ.vech ∈ Submodule.span ℝ (Set.range Γ) := by
      rw [hspan, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec,
        Matrix.duplicationMatrix_mulVec_vech hΔ_symm, hΔ_ker]
    obtain ⟨α₁, hα₁⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hΔ_mem
    refine ⟨fun i ↦ α₀ i + α₁ i, ?_⟩
    rw [← Matrix.symmOfVech_vech hX, hX_eq, Matrix.vech_add]
    congr 1; ext u; have h0 := congrFun hα₀ u; have h1 := congrFun hα₁ u
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib] at h0 h1 ⊢; linarith
  · rintro ⟨α, hX_eq⟩
    let δ : HalfVecIdx (Fin n) → ℝ := ∑ i, (α i - α₀ i) • Γ i
    have hΔ_symm : (Matrix.symmOfVech δ).IsSymm := Matrix.isSymm_symmOfVech δ
    have hΔ_ker : (kroneckerCtrlMatrix A B)ᵀ *ᵥ (Matrix.symmOfVech δ).vec = 0 := by
      have hδ_mem : δ ∈ Submodule.span ℝ (Set.range Γ) :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hspan, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec,
        Matrix.duplicationMatrix_mulVec_eq_vec_symmOfVech] at hδ_mem
      exact hδ_mem
    refine ⟨Matrix.symmOfVech δ, ?_, hΔ_symm, hΔ_ker⟩
    rw [hX_eq, ← Matrix.symmOfVech_vech hX₁, ← Matrix.symmOfVech_add]
    congr 1; ext u; have h0 := congrFun hα₀ u
    simp only [δ, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib] at h0 ⊢; linarith

/-- **Proposition 6, Part 1 (`\label{proposition:GivenRstar_QFstar_notunique}`,
`\label{equ:GivenRF_DQplus_not_unique}`)**: when `Γ : Fin r → HalfVecIdx (Fin n) → ℝ` spans
`LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVecLin`,
`(Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f`, and `q` solves
`kroneckerObsNDup A B *ᵥ q = -(kroneckerObsHDup A B *ᵥ (F₁ - terminalF0 B R (K t_f)).vech) -`
`obsResidualVec A B G_deriv t_f`, `Q ∈ problem2aQSolutions A B R F₁ K t₀ t_f` holds if and only if
`Q = Matrix.symmOfVech (q + ∑ i, α i • Γ i)` and `Q.PosSemidef` for some `α : Fin r → ℝ`. -/
theorem mem_problem2aQSolutions_iff_exists_span_ker
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q₁ F₁ Q : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    {Γ : Fin r → HalfVecIdx (Fin n) → ℝ} {q : HalfVecIdx (Fin n) → ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t)
    (hQF₁ : (Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f)
    (hspan : Submodule.span ℝ (Set.range Γ) =
      LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVecLin)
    (hq : kroneckerObsNDup A B *ᵥ q =
      -(kroneckerObsHDup A B *ᵥ (F₁ - terminalF0 B R (K t_f)).vech) -
        obsResidualVec A B G_deriv t_f) :
    Q ∈ problem2aQSolutions A B R F₁ K t₀ t_f ↔
      ∃ α : Fin r → ℝ, Q = Matrix.symmOfVech (q + ∑ i, α i • Γ i) ∧ Q.PosSemidef := by
  have hGen₁ : IsGeneratedFeedback A B Q₁ F₁ R K t₀ t_f := mem_problem2bSolutions_iff.mp hQF₁
  have hrel :=
  kroneckerObsHDup_mulVec_vech_terminal_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero
      ht hGen₁ hP₀_deriv hG0 hG_deriv
  have hNq₁ : kroneckerObsNDup A B *ᵥ Q₁.vech = kroneckerObsNDup A B *ᵥ q := by
    rw [hq]; ext i; have hi := congrFun hrel i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
  have hdiff : Q₁.vech - q ∈ Submodule.span ℝ (Set.range Γ) := by
    rw [hspan, ← ker_kroneckerObsNDup_eq A B, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
      hNq₁, sub_self]
  rw [mem_problem2aQSolutions_iff_fixed_F ht hK hQF₁]
  refine ⟨fun ⟨hQ_psd, hrest⟩ ↦ ?_, fun ⟨α, hQ_eq, hQ_psd⟩ ↦ ⟨hQ_psd, ?_⟩⟩
  · obtain ⟨α, hQ_eq⟩ := (mem_add_symmOfVech_span_iff
      (isGeneratedFeedback_iff.mp hGen₁).1.isHermitian.isSymm
      hQ_psd.isHermitian.isSymm hspan hdiff).mp hrest
    exact ⟨α, hQ_eq, hQ_psd⟩
  · exact (mem_add_symmOfVech_span_iff
      (isGeneratedFeedback_iff.mp hGen₁).1.isHermitian.isSymm
      hQ_psd.isHermitian.isSymm hspan hdiff).mpr ⟨α, hQ_eq⟩

/-- **Proposition 6, Part 2 (`\label{proposition:GivenRstar_QFstar_notunique}`,
`\label{equ:GivenRQ_DFplus_not_unique}`)**: when `Γ : Fin r → HalfVecIdx (Fin n) → ℝ` spans
`LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVecLin`,
`(Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f`, and `f` solves
`kroneckerObsHDup A B *ᵥ f = -(kroneckerObsNDup A B *ᵥ Q₁.vech) - obsResidualVec A B G_deriv t_f`,
`F ∈ problem2aFSolutions A B R Q₁ K t₀ t_f` holds if and only if
`F = terminalF0 B R (K t_f) + Matrix.symmOfVech (f + ∑ i, β i • Γ i)` and `F.PosSemidef` for some
`β : Fin r → ℝ`. -/
theorem mem_problem2aFSolutions_iff_exists_span_ker
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q₁ F₁ F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t_f : ℝ}
    {Γ : Fin r → HalfVecIdx (Fin n) → ℝ} {f : HalfVecIdx (Fin n) → ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t)
    (hQF₁ : (Q₁, F₁) ∈ problem2bSolutions A B R K t₀ t_f)
    (hspan : Submodule.span ℝ (Set.range Γ) =
      LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin n)).mulVecLin)
    (hf : kroneckerObsHDup A B *ᵥ f =
      -(kroneckerObsNDup A B *ᵥ Q₁.vech) - obsResidualVec A B G_deriv t_f) :
    F ∈ problem2aFSolutions A B R Q₁ K t₀ t_f ↔
      ∃ β : Fin r → ℝ,
        F = terminalF0 B R (K t_f) + Matrix.symmOfVech (f + ∑ i, β i • Γ i) ∧ F.PosSemidef := by
  have hGen₁ : IsGeneratedFeedback A B Q₁ F₁ R K t₀ t_f := mem_problem2bSolutions_iff.mp hQF₁
  obtain ⟨hY_symm, _, hY_end, _⟩ := dre_sub_particularP0_props ht.le hGen₁ hP₀_deriv
  set F₀ := terminalF0 B R (K t_f)
  have hY₁_symm : (F₁ - F₀).IsSymm := by rw [← hY_end]; exact hY_symm t_f ⟨ht.le, le_rfl⟩
  have hF₀_symm : F₀.IsSymm := by
    simpa using (isGeneratedFeedback_iff.mp hGen₁).2.1.isHermitian.isSymm.sub hY₁_symm
  have hrel :=
  kroneckerObsHDup_mulVec_vech_terminal_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero
      ht hGen₁ hP₀_deriv hG0 hG_deriv
  have hHy₁ : kroneckerObsHDup A B *ᵥ (F₁ - F₀).vech = kroneckerObsHDup A B *ᵥ f := by
    rw [hf]; ext i; have hi := congrFun hrel i
    simp only [F₀, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
  have hdiff : (F₁ - F₀).vech - f ∈ Submodule.span ℝ (Set.range Γ) := by
    rw [hspan, ← ker_kroneckerObsHDup_eq A B, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
      hHy₁, sub_self]
  rw [mem_problem2aFSolutions_iff_fixed_Q ht hK hQF₁]
  refine ⟨fun ⟨hF_psd, ΔF, hF_eq, hΔF_symm, hΔF_ker⟩ ↦ ?_, fun ⟨β, hF_eq, hF_psd⟩ ↦ ⟨hF_psd, ?_⟩⟩
  · obtain ⟨β, hsub_eq⟩ := (mem_add_symmOfVech_span_iff
      hY₁_symm (hF_psd.isHermitian.isSymm.sub hF₀_symm) hspan hdiff).mp
      ⟨ΔF, by rw [hF_eq]; abel, hΔF_symm, hΔF_ker⟩
    exact ⟨β, by rw [(add_sub_cancel F₀ F).symm, hsub_eq], hF_psd⟩
  · obtain ⟨ΔF, hsub_eq, hΔF_symm, hΔF_ker⟩ := (mem_add_symmOfVech_span_iff
      hY₁_symm (hF_psd.isHermitian.isSymm.sub hF₀_symm) hspan hdiff).mpr
      ⟨β, by rw [hF_eq, add_sub_cancel_left]⟩
    exact ⟨ΔF, by calc F = F₀ + (F - F₀) := (add_sub_cancel F₀ F).symm
        _ = F₀ + (F₁ - F₀ + ΔF) := by rw [← hsub_eq]
        _ = F₁ + ΔF := by abel, hΔF_symm, hΔF_ker⟩

end Proposition6

/-! ### 5. Joint Reconstruction of `(Q, F)` from `R` Alone (Proposition 7 & Remark 3) -/

section Proposition7

variable {n m : ℕ}

/-- Auxiliary operator
`U_Q = \tilde{H} \tilde{A}^T D_n (\tilde{H}_{d_n}^T \tilde{H}_{d_n})^{-1} \tilde{H}_{d_n}^T`
(`\label{equ:MQ_UQ_expression}`). -/
noncomputable def obsUQ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n * n + 1) × (Fin n × Fin m)) (Fin (n * n + 1) × (Fin n × Fin m)) ℝ :=
  let H := kroneckerObsH A B
  let H_dn := kroneckerObsHDup A B
  H * (kroneckerLyapOp A)ᵀ * duplicationMatrix ℝ (Fin n) * (H_dnᵀ * H_dn)⁻¹ * H_dnᵀ

/-- Definitional formula for `Papers.«arxiv-2510.04083».obsUQ`. -/
theorem obsUQ_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    obsUQ A B =
      kroneckerObsH A B * (kroneckerLyapOp A)ᵀ * duplicationMatrix ℝ (Fin n) *
        ((kroneckerObsHDup A B)ᵀ * kroneckerObsHDup A B)⁻¹ * (kroneckerObsHDup A B)ᵀ := rfl

@[simp, grind =]
theorem obsUQ_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin (n * n + 1) × (Fin n × Fin m)) :
    obsUQ A B i j =
      (kroneckerObsH A B * (kroneckerLyapOp A)ᵀ * duplicationMatrix ℝ (Fin n) *
        ((kroneckerObsHDup A B)ᵀ * kroneckerObsHDup A B)⁻¹ * (kroneckerObsHDup A B)ᵀ) i j := rfl

/-- Coefficient matrix `M_Q = U_Q * \tilde{N}_{d_n} + \tilde{H}_{d_n}` governing `Q.vech` when only
`R` is given (`\label{equ:MQ_UQ_expression}`). -/
noncomputable def obsMQ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n * n + 1) × (Fin n × Fin m)) (HalfVecIdx (Fin n)) ℝ :=
  obsUQ A B * kroneckerObsNDup A B + kroneckerObsHDup A B

/-- Definitional formula for `Papers.«arxiv-2510.04083».obsMQ`. -/
theorem obsMQ_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    obsMQ A B = obsUQ A B * kroneckerObsNDup A B + kroneckerObsHDup A B := rfl

@[simp, grind =]
theorem obsMQ_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (n * n + 1) × (Fin n × Fin m)) (j : HalfVecIdx (Fin n)) :
    obsMQ A B i j = (obsUQ A B * kroneckerObsNDup A B + kroneckerObsHDup A B) i j := rfl

/-- Right-hand side vector `S_Q = -U_Q g(t_f) - \tilde{H} vec(G(t_f)) + \dot{g}(t_f)`
(`\label{proposition:P2b_onlyR_given}`). -/
noncomputable def obsSQ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_tf : Matrix (Fin n) (Fin n) ℝ)
    (g_tf g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    Fin (n * n + 1) × (Fin n × Fin m) → ℝ :=
  -obsUQ A B *ᵥ g_tf - kroneckerObsH A B *ᵥ G_tf.vec + g_dot_tf

/-- Definitional formula for `Papers.«arxiv-2510.04083».obsSQ`. -/
theorem obsSQ_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_tf : Matrix (Fin n) (Fin n) ℝ)
    (g_tf g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    obsSQ A B G_tf g_tf g_dot_tf =
      -obsUQ A B *ᵥ g_tf - kroneckerObsH A B *ᵥ G_tf.vec + g_dot_tf := rfl

@[simp, grind =]
theorem obsSQ_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_tf : Matrix (Fin n) (Fin n) ℝ)
    (g_tf g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ)
    (i : Fin (n * n + 1) × (Fin n × Fin m)) :
    obsSQ A B G_tf g_tf g_dot_tf i =
      (-obsUQ A B *ᵥ g_tf - kroneckerObsH A B *ᵥ G_tf.vec + g_dot_tf) i := rfl

/-- Explicit state-cost reconstruction `Q = symmOfVech ((M_Qᵀ * M_Q)⁻¹ *ᵥ (M_Qᵀ *ᵥ S_Q))` when
only `R` is given (`\label{equ:GivenR_only_Qstar_unique}`). -/
noncomputable def recoveredQOnlyR (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_tf : Matrix (Fin n) (Fin n) ℝ)
    (g_tf g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let M_Q := obsMQ A B
  let S_Q := obsSQ A B G_tf g_tf g_dot_tf
  Matrix.symmOfVech ((M_Qᵀ * M_Q)⁻¹ *ᵥ (M_Qᵀ *ᵥ S_Q))

/-- Definitional formula for `Papers.«arxiv-2510.04083».recoveredQOnlyR`. -/
theorem recoveredQOnlyR_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_tf : Matrix (Fin n) (Fin n) ℝ)
    (g_tf g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredQOnlyR A B G_tf g_tf g_dot_tf =
      Matrix.symmOfVech
        (((obsMQ A B)ᵀ * obsMQ A B)⁻¹ *ᵥ
          ((obsMQ A B)ᵀ *ᵥ obsSQ A B G_tf g_tf g_dot_tf)) := rfl

/-- Equivalence of `recoveredQOnlyR` with `vecLinearEquiv.symm (D_n *ᵥ ...)`
(`\label{equ:GivenR_only_Qstar_unique}`). -/
theorem recoveredQOnlyR_eq_vecLinearEquiv_symm
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G_tf : Matrix (Fin n) (Fin n) ℝ)
    (g_tf g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ) :
    recoveredQOnlyR A B G_tf g_tf g_dot_tf =
      (vecLinearEquiv ℝ (Fin n) (Fin n)).symm (duplicationMatrix ℝ (Fin n) *ᵥ
        (((obsMQ A B)ᵀ * obsMQ A B)⁻¹ *ᵥ
          ((obsMQ A B)ᵀ *ᵥ obsSQ A B G_tf g_tf g_dot_tf))) := by
  rw [recoveredQOnlyR_def, Matrix.vecLinearEquiv_symm_duplicationMatrix_mulVec]

/-- **Linear system `M_Q *ᵥ Q.vech = S_Q` (`\label{equ:MQ_SQ_unique_Q}`)**: when `(A, B)` is
controllable, `t₀ < t_f`, and `(Q, F) ∈ problem2bSolutions A B R K t₀ t_f`, `Q.vech` satisfies
`obsMQ A B *ᵥ Q.vech = obsSQ A B (G_deriv 0 t_f) (obsResidualVec A B G_deriv t_f) g_dot_tf`. -/
theorem obsMQ_mulVec_vech_eq_obsSQ
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hctrl : Matrix.IsControllable A B)
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t)
    (hg_deriv : HasDerivWithinAt (obsResidualVec A B G_deriv) g_dot_tf (Set.Icc t₀ t_f) t_f)
    (hQF : (Q, F) ∈ problem2bSolutions A B R K t₀ t_f) :
    obsMQ A B *ᵥ Q.vech =
      obsSQ A B (G_deriv 0 t_f) (obsResidualVec A B G_deriv t_f) g_dot_tf := by
  have hGen : IsGeneratedFeedback A B Q F R K t₀ t_f := mem_problem2bSolutions_iff.mp hQF
  have hQ_symm : Q.IsSymm := (isGeneratedFeedback_iff.mp hGen).1.isHermitian.isSymm
  obtain ⟨hY_symm, hY_deriv, _, _⟩ := dre_sub_particularP0_props ht.le hGen hP₀_deriv
  have hrel_on :=
    kroneckerObsHDup_mulVec_vech_add_kroneckerObsNDup_mulVec_vech_add_obsResidualVec_eq_zero_on
      ht hGen hP₀_deriv hG0 hG_deriv
  set H := kroneckerObsH A B; set H_dn := kroneckerObsHDup A B
  set N_dn := kroneckerObsNDup A B; set D_n := duplicationMatrix ℝ (Fin n)
  let Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    matrixDRESol A B Q R F t₀ t_f t - particularP0 B R (K t)
  have hH_eq : H_dn *ᵥ (Y t_f).vech = -(N_dn *ᵥ Q.vech + obsResidualVec A B G_deriv t_f) := by
    have htf := hrel_on t_f ⟨ht.le, le_rfl⟩
    ext i; have hi := congrFun htf i
    simp only [Y, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
  have hY_vech_tf := normalEq_solve_of_injective
    (injective_kroneckerObsHDup_mulVec_of_isControllable hctrl) hH_eq
  rw [mulVec_neg, mulVec_neg] at hY_vech_tf
  let lhs : ℝ → Fin (n * n + 1) × (Fin n × Fin m) → ℝ := fun t ↦
    H *ᵥ (Y t).vec + N_dn *ᵥ Q.vech + obsResidualVec A B G_deriv t
  have hlhs_zero : EqOn lhs 0 (Icc t₀ t_f) := fun t ht_mem ↦ by
    have h1 := hrel_on t ht_mem
    simp only [H_dn, kroneckerObsHDup_def] at h1
    dsimp only [lhs, Y]
    rwa [← mulVec_mulVec _ H D_n, Matrix.duplicationMatrix_mulVec_vech (hY_symm t ht_mem)] at h1
  have hY_vec_deriv : HasDerivWithinAt (fun t ↦ (Y t).vec)
      ((kroneckerLyapOp A)ᵀ *ᵥ (Y t_f).vec - Q.vec - (G_deriv 0 t_f).vec) (Icc t₀ t_f) t_f := by
    refine (hasDerivWithinAt_vec (hY_deriv t_f ⟨ht.le, le_rfl⟩)).congr_deriv ?_
    have hmat : -Aᵀ * Y t_f - Y t_f * A - Q - residualG A B R K P₀_dot t_f =
        -(Aᵀ * Y t_f + Y t_f * A) - Q - G_deriv 0 t_f := by rw [hG0, Matrix.neg_mul]; abel
    rw [hmat, vec_sub, vec_sub, kroneckerLyapOp_transpose_mulVec_vec]
  have hlhs_deriv : HasDerivWithinAt lhs
      (H *ᵥ ((kroneckerLyapOp A)ᵀ *ᵥ (Y t_f).vec - Q.vec - (G_deriv 0 t_f).vec) + g_dot_tf)
      (Icc t₀ t_f) t_f := by
    refine (((hasDerivWithinAt_mulVec H hY_vec_deriv).add_const (N_dn *ᵥ Q.vech)).add
      hg_deriv).congr_deriv (by simp)
  have hderiv_eq :
      H *ᵥ ((kroneckerLyapOp A)ᵀ *ᵥ (Y t_f).vec - Q.vec - (G_deriv 0 t_f).vec) + g_dot_tf = 0 := by
    ext idx
    have hd0 : HasDerivWithinAt (fun t ↦ lhs t idx) 0 (Icc t₀ t_f) t_f :=
      (hasDerivWithinAt_const t_f (Icc t₀ t_f) 0).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht_mem ↦
          congrFun (hlhs_zero ht_mem) idx) (congrFun (hlhs_zero ⟨ht.le, le_rfl⟩) idx)
    exact (uniqueDiffOn_Icc ht t_f ⟨ht.le, le_rfl⟩).eq_deriv (Icc t₀ t_f)
      (hasDerivWithinAt_pi.mp hlhs_deriv idx) hd0
  have hY_vec_tf : (Y t_f).vec = -(D_n *ᵥ ((H_dnᵀ * H_dn)⁻¹ *ᵥ
      (H_dnᵀ *ᵥ (N_dn *ᵥ Q.vech + obsResidualVec A B G_deriv t_f)))) := by
    rw [← Matrix.duplicationMatrix_mulVec_vech (hY_symm t_f ⟨ht.le, le_rfl⟩), hY_vech_tf,
      mulVec_neg]
  rw [hY_vec_tf, (Matrix.duplicationMatrix_mulVec_vech hQ_symm).symm] at hderiv_eq
  simp only [mulVec_neg, mulVec_sub, mulVec_add] at hderiv_eq
  have hUQ_term : H *ᵥ ((kroneckerLyapOp A)ᵀ *ᵥ
      (D_n *ᵥ ((H_dnᵀ * H_dn)⁻¹ *ᵥ (H_dnᵀ *ᵥ (N_dn *ᵥ Q.vech))))) =
      (obsUQ A B * N_dn) *ᵥ Q.vech := by
    simp only [obsUQ_def, H, H_dn, N_dn, D_n, mulVec_mulVec, Matrix.mul_assoc]
  have hUQ_g : H *ᵥ ((kroneckerLyapOp A)ᵀ *ᵥ
      (D_n *ᵥ ((H_dnᵀ * H_dn)⁻¹ *ᵥ (H_dnᵀ *ᵥ obsResidualVec A B G_deriv t_f)))) =
      obsUQ A B *ᵥ obsResidualVec A B G_deriv t_f := by
    simp only [obsUQ_def, H, H_dn, D_n, mulVec_mulVec, Matrix.mul_assoc]
  have hHdn_term : H *ᵥ (D_n *ᵥ Q.vech) = H_dn *ᵥ Q.vech := by
    simp only [H_dn, kroneckerObsHDup_def, H, D_n, mulVec_mulVec]
  rw [hUQ_term, hUQ_g, hHdn_term] at hderiv_eq
  rw [obsMQ_def, obsSQ_def, add_mulVec, neg_mulVec]
  ext i; have hi := congrFun hderiv_eq i
  simp only [H, H_dn, N_dn, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
  linarith

/-- **Proposition 7 (`\label{proposition:P2b_onlyR_given}`,
`\label{equ:GivenR_only_Qstar_unique}`)**: when `(A, B)` is controllable,
`Function.Injective (obsMQ A B).mulVec`, `t₀ < t_f`, `K` is continuous on `[t₀, t_f]`, and
`HasDerivWithinAt (obsResidualVec A B G_deriv) g_dot_tf (Set.Icc t₀ t_f) t_f`, any
`(Q, F) ∈ problem2bSolutions A B R K t₀ t_f` satisfies
`Q = recoveredQOnlyR A B (G_deriv 0 t_f) (obsResidualVec A B G_deriv t_f) g_dot_tf` and
`F = recoveredFOfControllable A B R (K t_f) Q (obsResidualVec A B G_deriv t_f)`, and
`problem2bSolutions A B R K t₀ t_f = {(Q, F)}`. -/
theorem problem2bSolutions_eq_singleton_of_injective_obsMQ
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hctrl : Matrix.IsControllable A B)
    (hinjMQ : Function.Injective (obsMQ A B).mulVec)
    (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t)
    (hg_deriv : HasDerivWithinAt (obsResidualVec A B G_deriv) g_dot_tf (Set.Icc t₀ t_f) t_f)
    (hQF : (Q, F) ∈ problem2bSolutions A B R K t₀ t_f) :
    Q = recoveredQOnlyR A B (G_deriv 0 t_f) (obsResidualVec A B G_deriv t_f) g_dot_tf ∧
      F = recoveredFOfControllable A B R (K t_f) Q (obsResidualVec A B G_deriv t_f) ∧
      problem2bSolutions A B R K t₀ t_f = {(Q, F)} := by
  have hrecQ : ∀ Q' F', (Q', F') ∈ problem2bSolutions A B R K t₀ t_f →
      Q' = recoveredQOnlyR A B (G_deriv 0 t_f) (obsResidualVec A B G_deriv t_f) g_dot_tf := by
    intro Q' F' hQF'
    have hQ'_symm : Q'.IsSymm :=
      (isGeneratedFeedback_iff.mp (mem_problem2bSolutions_iff.mp hQF')).1.isHermitian.isSymm
    have hvech := normalEq_solve_of_injective hinjMQ
      (obsMQ_mulVec_vech_eq_obsSQ ht hctrl hP₀_deriv hG0 hG_deriv hg_deriv hQF')
    rw [← Matrix.symmOfVech_vech hQ'_symm, hvech, recoveredQOnlyR_def]
  have hQ_eq := hrecQ Q F hQF
  have hF_eq := (eq_recoveredFOfControllable_and_problem2aFSolutions_eq_singleton
    ht hctrl hK hP₀_deriv hG0 hG_deriv hQF).1
  refine ⟨hQ_eq, hF_eq, ?_⟩
  ext ⟨Q', F'⟩
  rw [Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun hQF' ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hQF⟩
  have hQ'_eq : Q' = Q := (hrecQ Q' F' hQF').trans hQ_eq.symm
  exact ⟨hQ'_eq, by rw [(eq_recoveredFOfControllable_and_problem2aFSolutions_eq_singleton
    ht hctrl hK hP₀_deriv hG0 hG_deriv hQF').1, hQ'_eq, ← hF_eq]⟩

/-- **Remark 3 (`\label{proposition:P2b_onlyR_given}`)**: when `(A, B)` is controllable and
`ξ : Fin s → HalfVecIdx (Fin n) → ℝ` spans `LinearMap.ker (obsMQ A B).mulVecLin`, for any
particular solution `q` of
`obsMQ A B *ᵥ q = obsSQ A B (G_deriv 0 t_f) (obsResidualVec A B G_deriv t_f) g_dot_tf`, every
`(Q, F) ∈ problem2bSolutions A B R K t₀ t_f` satisfies
`Q = Matrix.symmOfVech (q + ∑ i, θ i • ξ i)` and `Q.PosSemidef` for some `θ : Fin s → ℝ`, while
`F = recoveredFOfControllable A B R (K t_f) Q (obsResidualVec A B G_deriv t_f)` is uniquely
determined by `Q` (`problem2aFSolutions A B R Q K t₀ t_f = {F}`). -/
theorem mem_problem2bSolutions_imp_exists_span_ker_obsMQ {s : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {P₀_dot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_deriv : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g_dot_tf : Fin (n * n + 1) × (Fin n × Fin m) → ℝ} {t₀ t_f : ℝ}
    {ξ : Fin s → HalfVecIdx (Fin n) → ℝ} {q : HalfVecIdx (Fin n) → ℝ}
    (ht : t₀ < t_f) (hctrl : Matrix.IsControllable A B)
    (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hP₀_deriv : ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc t₀ t_f) t)
    (hG0 : G_deriv 0 = residualG A B R K P₀_dot)
    (hG_deriv : ∀ j < n * n, ∀ t ∈ Set.Icc t₀ t_f,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc t₀ t_f) t)
    (hg_deriv : HasDerivWithinAt (obsResidualVec A B G_deriv) g_dot_tf (Set.Icc t₀ t_f) t_f)
    (hspan : Submodule.span ℝ (Set.range ξ) = LinearMap.ker (obsMQ A B).mulVecLin)
    (hq : obsMQ A B *ᵥ q = obsSQ A B (G_deriv 0 t_f) (obsResidualVec A B G_deriv t_f) g_dot_tf)
    (hQF : (Q, F) ∈ problem2bSolutions A B R K t₀ t_f) :
    (∃ θ : Fin s → ℝ, Q = Matrix.symmOfVech (q + ∑ i, θ i • ξ i) ∧ Q.PosSemidef) ∧
      F = recoveredFOfControllable A B R (K t_f) Q (obsResidualVec A B G_deriv t_f) ∧
      problem2aFSolutions A B R Q K t₀ t_f = {F} := by
  have hQ_psd : Q.PosSemidef := (isGeneratedFeedback_iff.mp (mem_problem2bSolutions_iff.mp hQF)).1
  have hlin := obsMQ_mulVec_vech_eq_obsSQ ht hctrl hP₀_deriv hG0 hG_deriv hg_deriv hQF
  have hdiff_mem : Q.vech - q ∈ Submodule.span ℝ (Set.range ξ) := by
    rw [hspan, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hlin, hq, sub_self]
  obtain ⟨θ, hθ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hdiff_mem
  have hQ_eq : Q = Matrix.symmOfVech (q + ∑ i, θ i • ξ i) := by
    rw [← Matrix.symmOfVech_vech hQ_psd.isHermitian.isSymm]
    congr 1; ext u; have hu := congrFun hθ u
    simp only [Pi.sub_apply, Pi.add_apply] at hu ⊢; linarith
  exact ⟨⟨θ, hQ_eq, hQ_psd⟩,
    eq_recoveredFOfControllable_and_problem2aFSolutions_eq_singleton
      ht hctrl hK hP₀_deriv hG0 hG_deriv hQF⟩

end Proposition7

/-! ### 6. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma injective_obsMQ_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hctrl : Matrix.IsControllable A (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Function.Injective (obsMQ A (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv; rw [LinearMap.mem_ker, mulVecLin_apply] at hv
  set H := kroneckerObsH A (1 : Matrix (Fin n) (Fin n) ℝ)
  set H_dn := kroneckerObsHDup A (1 : Matrix (Fin n) (Fin n) ℝ)
  set N_dn := kroneckerObsNDup A (1 : Matrix (Fin n) (Fin n) ℝ)
  set D_n := duplicationMatrix ℝ (Fin n)
  have hIn1 : kroneckerInputOp (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
      simp [kroneckerInputOp_apply, Matrix.one_apply, h1, h2]
  have hH_entry : ∀ (k : Fin (n * n + 1)) (r c : Fin n × Fin n),
      H (k, r) c = ((kroneckerLyapOp A)ᵀ ^ (k : ℕ)) r c := fun k r c ↦ by
    simp [H, kroneckerObsH_apply, hIn1, ← transpose_pow]
  have hH_row0 : ∀ (u : Fin n × Fin n → ℝ) (c : Fin n × Fin n), (H *ᵥ u) (0, c) = u c := by
    intro u c; rw [mulVec, dotProduct, Fintype.sum_eq_single c]
    · simp [hH_entry]
    · intro j hj; exact mul_eq_zero_of_left (by simp [hH_entry, Matrix.one_apply_ne hj.symm]) _
  have hH_rowk : ∀ (u : Fin n × Fin n → ℝ) (k : Fin (n * n + 1)) (c : Fin n × Fin n),
      (H *ᵥ u) (k, c) = ((kroneckerLyapOp A)ᵀ ^ (k : ℕ) *ᵥ u) c := fun u k c ↦ by
    simp [mulVec, dotProduct, hH_entry]
  have hN_rowk : ∀ (u : HalfVecIdx (Fin n) → ℝ) (k : Fin (n * n + 1)) (c : Fin n × Fin n),
      (N_dn *ᵥ u) (k, c) = if (k : ℕ) = 0 then 0
        else -(((kroneckerLyapOp A)ᵀ ^ ((k : ℕ) - 1) *ᵥ (D_n *ᵥ u)) c) := by
    intro u k c; simp only [N_dn, kroneckerObsNDup_def]
    rw [← mulVec_mulVec u (kroneckerObsN A _) D_n]
    by_cases hk0 : (k : ℕ) = 0
    · simp [mulVec, dotProduct, kroneckerObsN_apply, hk0]
    · simp [mulVec, dotProduct, kroneckerObsN_apply, hIn1, ← transpose_pow, hk0,
        Finset.sum_neg_distrib]
  let w : HalfVecIdx (Fin n) → ℝ := ((H_dnᵀ * H_dn)⁻¹ * H_dnᵀ * N_dn) *ᵥ v
  have hHw_N : H_dnᵀ *ᵥ (H_dn *ᵥ w - N_dn *ᵥ v) = 0 := by
    rw [mulVec_sub]
    have hunit : IsUnit (H_dnᵀ * H_dn) := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (isUnit_conjTranspose_mul_self_iff_mulVec_injective H_dn).mpr
          (injective_kroneckerObsHDup_mulVec_of_isControllable hctrl)
    calc H_dnᵀ *ᵥ (H_dn *ᵥ w) - H_dnᵀ *ᵥ (N_dn *ᵥ v)
        = ((H_dnᵀ * H_dn) * (H_dnᵀ * H_dn)⁻¹ * (H_dnᵀ * N_dn)) *ᵥ v - H_dnᵀ *ᵥ (N_dn *ᵥ v) := by
          simp only [w, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mul,
            mulVec_mulVec, sub_self]
  have hHv : H *ᵥ ((kroneckerLyapOp A)ᵀ *ᵥ (D_n *ᵥ w) + D_n *ᵥ v) = 0 := by
    have hv' : (obsUQ A (1 : Matrix (Fin n) (Fin n) ℝ) * N_dn + H_dn) *ᵥ v = 0 := hv
    rw [add_mulVec] at hv'
    have hterm1 : (obsUQ A (1 : Matrix (Fin n) (Fin n) ℝ) * N_dn) *ᵥ v =
        H *ᵥ ((kroneckerLyapOp A)ᵀ *ᵥ (D_n *ᵥ w)) := by
      simp only [obsUQ_def, H, H_dn, N_dn, D_n, w, mulVec_mulVec, Matrix.mul_assoc]
    have hterm2 : H_dn *ᵥ v = H *ᵥ (D_n *ᵥ v) := by
      simp only [H_dn, kroneckerObsHDup_def, H, D_n, mulVec_mulVec]
    rwa [hterm1, hterm2, ← mulVec_add] at hv'
  have hDv : D_n *ᵥ v = -((kroneckerLyapOp A)ᵀ *ᵥ (D_n *ᵥ w)) := by
    ext c; have h0 := congrFun hHv (0, c); rw [hH_row0] at h0
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h0 ⊢; linarith
  have hdiff_eq : ∀ (k : Fin (n * n + 1)) (c : Fin n × Fin n),
      (H_dn *ᵥ w - N_dn *ᵥ v) (k, c) = if (k : ℕ) = 0 then (D_n *ᵥ w) c else 0 := by
    intro k c; simp only [Pi.sub_apply, H_dn, kroneckerObsHDup_def, hN_rowk]
    rw [← mulVec_mulVec w H D_n, hH_rowk]
    by_cases hk0 : (k : ℕ) = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, sub_neg_eq_add]
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [hm', Nat.add_sub_cancel m' 1, pow_succ, ← mulVec_mulVec (D_n *ᵥ w), hDv, mulVec_neg,
        Pi.neg_apply, add_neg_cancel]
  have hHt_diff : Hᵀ *ᵥ (H_dn *ᵥ w - N_dn *ᵥ v) = D_n *ᵥ w := by
    ext c; simp only [mulVec, dotProduct, transpose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (n * n + 1))]
    · simp only [hdiff_eq, Fin.val_zero, ↓reduceIte]; rw [Fintype.sum_eq_single c]
      · simp [hH_entry]; rfl
      · intro j hj; exact mul_eq_zero_of_left (by simp [hH_entry, Matrix.one_apply_ne hj]) _
    · intro k _ hk_ne; have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk_ne (Fin.ext h); simp [hdiff_eq, hk0]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hDw0 : D_nᵀ *ᵥ (D_n *ᵥ w) = 0 := by
    have h1 : H_dnᵀ *ᵥ (H_dn *ᵥ w - N_dn *ᵥ v) = D_nᵀ *ᵥ (Hᵀ *ᵥ (H_dn *ᵥ w - N_dn *ᵥ v)) := by
      change (H * D_n)ᵀ *ᵥ _ = _; rw [transpose_mul, mulVec_mulVec _ D_nᵀ Hᵀ]
    rwa [h1, hHt_diff] at hHw_N
  have hw0 : w = 0 := (normalEq_solve_of_injective Matrix.mulVec_duplicationMatrix_injective
    (rfl : D_n *ᵥ w = D_n *ᵥ w)).trans (by rw [hDw0, mulVec_zero])
  rw [hw0, mulVec_zero, mulVec_zero, neg_zero] at hDv
  exact Matrix.mulVec_duplicationMatrix_injective (hDv.trans (mulVec_zero D_n).symm)

/-- **Controllable `Fin 2` witness for Lemma 4, Theorem 4, and Proposition 7**:
for `A = [[0, 1], [-1, 0]]`, `B = I₂`, `R = I₂`, `(Q, F) = (0, I₂)`, and
`K(t) = -(2 - t)⁻¹ • I₂` on `[0, 1]`, `particularP0 B R (K t) = (2 - t)⁻¹ • I₂`, `Y t = 0`,
`residualG = 0`, `obsMQ A B` has injective `mulVec`, `Q` and `F` match `recoveredQOfControllable`,
`recoveredFOfControllable`, and `recoveredQOnlyR`, and
`problem2bSolutions A B R K 0 1 = {(0, I₂)}`. -/
theorem controllable_stateCostReconstruction_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ -((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let P₀_dot : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ ((2 - t)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let G_deriv : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j t ↦ if j = 0 then residualG A B R K P₀_dot t else 0
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
        particularP0 B R (K t) = (2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        matrixDRESol A B Q R F 0 1 t - particularP0 B R (K t) = 0) ∧
      Function.Injective (obsMQ A B).mulVec ∧
      Q = recoveredQOfControllable A B R (K 1) F (obsResidualVec A B G_deriv 1) ∧
      F = recoveredFOfControllable A B R (K 1) Q (obsResidualVec A B G_deriv 1) ∧
      Q = recoveredQOnlyR A B (G_deriv 0 1) (obsResidualVec A B G_deriv 1) 0 ∧
      problem2bSolutions A B R K 0 1 = {(Q, F)} := by
  intro A B Q F R K P₀_dot G_deriv
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x; simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B x
  have hGen : IsGeneratedFeedback A B Q F R K 0 1 :=
    (inverseLQR_preliminaries_fin2_witnesses).2.2.2.1
  have hQF : (Q, F) ∈ problem2bSolutions A B R K 0 1 := hGen
  have hCont : ContinuousOn K (Set.Icc (0 : ℝ) 1) :=
    (((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
      fun t ht ↦ show (2 : ℝ) - t ≠ 0 by linarith [ht.2]).smul continuousOn_const |>.neg
  have hP₀_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      particularP0 B R (K t) = (2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro t ht
    have hne : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hRKB : R * K t * B = (-((2 - t)⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [B, R, K]
    have h1 : (R * K t * B) * ((-(2 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
      rw [hRKB, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        neg_mul_neg, inv_mul_cancel₀ hne, one_smul]
    have h2 : ((-(2 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (R * K t * B) = 1 := by
      rw [hRKB, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        neg_mul_neg, mul_inv_cancel₀ hne, one_smul]
    have hpinv : (R * K t * B).pinv = (-(2 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
      exact ⟨by rw [h1, Matrix.one_mul], by rw [h2, Matrix.one_mul],
        by rw [h1]; exact isHermitian_one, by rw [h2]; exact isHermitian_one⟩
    have hKt : (K t)ᵀ = K t := by simp [K]
    have hprod : K t * R * ((-(2 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * R * K t = K t := by
      calc K t * R * ((-(2 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * R * K t
          = K t * (((-(2 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (R * K t * B)) := by
            simp only [R, B, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = K t := by rw [h2, Matrix.mul_one]
    rw [particularP0_def, hpinv, hKt, hprod]; simp [K]
  have hP₀_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (P₀_dot t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht; have hne : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) - s) (-1 : ℝ) t :=
      ((hasDerivAt_id' t).const_sub (2 : ℝ)).congr_deriv (by ring)
    have hinv : HasDerivAt (fun s : ℝ ↦ ((2 : ℝ) - s)⁻¹) ((2 - t)⁻¹ ^ 2) t :=
      (hsub.inv hne).congr_deriv (by field_simp [hne])
    open scoped Matrix.Norms.Elementwise in
    exact (((hinv.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)).smul_const
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).congr_deriv (by simp [P₀_dot])).congr hP₀_eq (hP₀_eq t ht)
  have hskew : Aᵀ + A = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Function.swap]
  have hres0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, residualG A B R K P₀_dot t = 0 := by
    intro t ht; rw [residualG_def, hP₀_eq t ht]
    have hlin : Aᵀ * ((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * A = (2 - t)⁻¹ • (Aᵀ + A) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← smul_add]
    have hquad : ((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * B * K t + P₀_dot t = 0 := by
      simp only [B, K, P₀_dot, Matrix.mul_one, Matrix.mul_smul, smul_smul, ← neg_smul, ← add_smul]
      rw [show -(2 - t)⁻¹ * (2 - t)⁻¹ + (2 - t)⁻¹ ^ 2 = 0 by ring, zero_smul]
    rw [add_assoc (Aᵀ * _ + _ * A), hlin, hskew, smul_zero, hquad, add_zero]
  have hG_deriv : ∀ j < 2 * 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (G_deriv j) (G_deriv (j + 1) t) (Set.Icc (0 : ℝ) 1) t := by
    intro j _ t ht; open scoped Matrix.Norms.Elementwise in
    cases j with
    | zero => exact (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) 0).congr hres0 (hres0 t ht)
    | succ j => exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) 0
  have hg_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, obsResidualVec A B G_deriv t = 0 := fun t ht ↦ by
    ext ⟨k, c⟩; rw [obsResidualVec_apply, Pi.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hidx : (k : ℕ) - 1 - i = 0 <;> simp [G_deriv, hidx, hres0 t ht]
  have hg_deriv : HasDerivWithinAt (obsResidualVec A B G_deriv) 0 (Set.Icc (0 : ℝ) 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Set.Icc (0 : ℝ) 1) 0).congr hg_zero
      (hg_zero 1 ⟨zero_le_one, le_rfl⟩)
  have hY0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      matrixDRESol A B Q R F 0 1 t - particularP0 B R (K t) = 0 := fun t ht ↦ by
    have h1 := (isGeneratedFeedback_iff.mp hGen).2.2.2 t ht
    simp only [B, R, K, Matrix.transpose_one, Matrix.one_mul, Matrix.neg_mul, neg_neg] at h1
    rw [h1, hP₀_eq t ht, sub_self]
  have hinjMQ : Function.Injective (obsMQ A B).mulVec := injective_obsMQ_one A hctrl
  obtain ⟨hQ_thm4, _⟩ := eq_recoveredQOfControllable_and_problem2aQSolutions_eq_singleton
    zero_lt_one hctrl hCont hP₀_deriv rfl hG_deriv hQF
  obtain ⟨hQ_prop7, hF_prop7, hset_prop7⟩ := problem2bSolutions_eq_singleton_of_injective_obsMQ
    zero_lt_one hctrl hinjMQ hCont hP₀_deriv rfl hG_deriv hg_deriv hQF
  exact ⟨hP₀_eq, hY0, hinjMQ, hQ_thm4, hF_prop7, hQ_prop7, hset_prop7⟩

/-- **Uncontrollable `Fin 2` witness for Proposition 6**:
for `A = 0`, `B = diag(1, 0)`, `R = I₂`, `(Q₁, F₁) = (0, 0)`, and `K(t) = 0` on `[0, 1]`,
`Γ 0 = diag(0, 1).vech` spans
`LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)).mulVecLin`,
Proposition 6 characterizes `problem2aQSolutions` and `problem2aFSolutions` as the positive
semidefinite matrices in `{ symmOfVech (α 0 • Γ 0) }`, and both `0` and `diag(0, 1) ≠ 0` belong to
`problem2aQSolutions A B R F₁ K 0 1`. -/
theorem uncontrollable_stateCostReconstruction_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let F₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let ΔQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(0 : ℝ), 1]
    let Γ : Fin 1 → HalfVecIdx (Fin 2) → ℝ := fun _ ↦ ΔQ.vech
    Submodule.span ℝ (Set.range Γ) =
        LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)).mulVecLin ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
        Q ∈ problem2aQSolutions A B R F₁ K 0 1 ↔
          ∃ α : Fin 1 → ℝ, Q = Matrix.symmOfVech (0 + ∑ i, α i • Γ i) ∧ Q.PosSemidef) ∧
      (∀ F : Matrix (Fin 2) (Fin 2) ℝ,
        F ∈ problem2aFSolutions A B R Q₁ K 0 1 ↔
          ∃ β : Fin 1 → ℝ,
            F = terminalF0 B R (K 1) + Matrix.symmOfVech (0 + ∑ i, β i • Γ i) ∧ F.PosSemidef) ∧
      Q₁ ∈ problem2aQSolutions A B R F₁ K 0 1 ∧
      Q₁ + ΔQ ∈ problem2aQSolutions A B R F₁ K 0 1 ∧
      Q₁ + ΔQ ≠ Q₁ := by
  intro A B Q₁ F₁ R K ΔQ Γ
  obtain ⟨_, _, hdup_ker, hQ₁_mem, hQ₂_mem, hne, _⟩ :=
    uncontrollable_stateCost_nonuniqueness_fin2_witness
  have hP₀_eq : ∀ t : ℝ, particularP0 B R (K t) = 0 := fun t ↦ by simp [particularP0_def, K]
  have hP₀_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ particularP0 B R (K s)) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : Matrix (Fin 2) (Fin 2) ℝ)).congr
      (fun s _ ↦ hP₀_eq s) (hP₀_eq t)
  have hG0 : (fun _ (_ : ℝ) ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 =
      residualG A B R K (fun _ ↦ 0) := by
    ext t i j; simp [residualG_apply, hP₀_eq t, A, K]
  have hG_deriv : ∀ j < 2 * 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun (_ : ℝ) ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin 2) ℝ) (Set.Icc (0 : ℝ) 1) t := fun _ _ t _ ↦ by
    open scoped Matrix.Norms.Elementwise in exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) 0
  have hspan : Submodule.span ℝ (Set.range Γ) =
      LinearMap.ker ((kroneckerCtrlMatrix A B)ᵀ * duplicationMatrix ℝ (Fin 2)).mulVecLin := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (fun v hv ↦ ?_)
    · rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]; exact hdup_ker
    · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec,
        Matrix.duplicationMatrix_mulVec_eq_vec_symmOfVech] at hv
      set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.symmOfVech v
      have hBtX : Bᵀ * X = 0 := by
        have hk0 := (kroneckerCtrlMatrix_transpose_mulVec_eq_zero_iff A B X.vec).mp hv 0
        rw [pow_zero, one_mulVec, kroneckerInputOp_transpose_mulVec_vec] at hk0
        exact vec_inj.mp (hk0.trans vec_zero.symm)
      have hv_eq : v = (X 1 1) • Γ 0 := by
        ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j
        · exact (by simpa [B, Matrix.mul_apply, Fin.sum_univ_two] using congrFun₂ hBtX 0 0 :
            X 0 0 = 0).trans (by simp [Γ, ΔQ, Matrix.vech_apply])
        · exact (by simpa [B, Matrix.mul_apply, Fin.sum_univ_two] using congrFun₂ hBtX 0 1 :
            X 0 1 = 0).trans (by simp [Γ, ΔQ, Matrix.vech_apply])
        · exact absurd hij (by decide)
        · simp [Γ, ΔQ, Matrix.vech_apply]; rfl
      rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hF₀ : terminalF0 B R (K 1) = 0 := by rw [terminalF0_def, hP₀_eq 1]
  have hq : kroneckerObsNDup A B *ᵥ 0 = -(kroneckerObsHDup A B *ᵥ
      (F₁ - terminalF0 B R (K 1)).vech) - obsResidualVec A B (fun _ _ ↦ 0) 1 := by
    rw [hF₀, sub_zero]; ext ⟨k, c⟩; simp [F₁, obsResidualVec_apply]
  have hf : kroneckerObsHDup A B *ᵥ 0 =
      -(kroneckerObsNDup A B *ᵥ Q₁.vech) - obsResidualVec A B (fun _ _ ↦ 0) 1 := by
    ext ⟨k, c⟩; simp [Q₁, obsResidualVec_apply]
  exact ⟨hspan, fun Q ↦ mem_problem2aQSolutions_iff_exists_span_ker
      zero_lt_one continuousOn_const hP₀_deriv hG0 hG_deriv hQ₁_mem hspan hq,
    fun F ↦ mem_problem2aFSolutions_iff_exists_span_ker
      zero_lt_one continuousOn_const hP₀_deriv hG0 hG_deriv hQ₁_mem hspan hf,
    hQ₁_mem, hQ₂_mem, hne⟩

end Witnesses

end Papers.arxiv_2510_04083
