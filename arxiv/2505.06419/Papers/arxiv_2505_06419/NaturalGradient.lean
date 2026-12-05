module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_06419.QuantumTomography
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Natural Gradient Descent for MPS Optimization and Projected Gradient Flow

This module formalizes the natural gradient descent (NGD) algorithm for matrix product state (MPS)
optimization from Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and training of matrix
product state probabilistic models* (`arXiv:2505.06419v1`), proving Proposition 1
(`\label{prop: projected gradient flow}`) and Appendix C
(`\label{appendix: proof of prop projected}`) together with Algorithm 1 (`\label{alg:1}`) and the
operator-splitting forward-Euler gradient flow discretization (`\label{eqn: projected GF cont}`).

## Main declarations

- `cplxToRealPair`, `realPairToCplx`, `flattenCplxState`, `unflattenCplxState`,
  `sum_sq_flattenCplxState_eq_mpsStateNormSq`: isometric real embedding of complex $n$-qubit MPS
  tensors into real Euclidean vectors `(Fin n → Fin 2) × Fin 2 → ℝ`.
- `addSingleSiteCore`, `eval_addSingleSiteCore`, `siteRealJacobian`,
  `flattenCplxState_addSingleSiteCore_sub`, `dotProductCLM`, `hasFDerivAt_inducedSiteLoss`:
  exact multilinearity of the MPS map in core $i$ yielding $q_{\theta_t + \delta\theta} -
  q_{\theta_t} = M \delta G_i$ for $\delta\theta \in S_i$ and the Fréchet chain-rule gradient
  $\nabla_{G_i}\mathcal{L}|_{\theta = \theta_t} =
  M^\top \nabla_q \mathcal{F}|_{q = q_{\theta_t}}$.
- `ngdSiteQuadObj`, `ngdSiteMinimizer`, `tangentRangeProj`, `mem_range_tangentRangeProj_iff`,
  `dotProduct_sub_tangentRangeProj_mulVec_eq_zero`, `ngdSiteQuadObj_sub_minimizer_eq`,
  `isMinOn_ngdSiteMinimizer`, `prop_projected_gradient_flow`,
  `prop_projected_gradient_flow_of_isMin`, `prop_projected_gradient_flow_of_isUnit`,
  `not_isMinOn_pos_sign_ngd_counterexample`, `ngd_operator_splitting_euler_step`: exact quadratic
  minimization via the Moore–Penrose pseudoinverse $M^\dagger$ (characterizing every global
  minimizer even for rank-deficient $M$, and specializing to $(M^\top M)^{-1} M^\top$ when
  $\det(M^\top M)$ is a unit), proving
  $q_{\theta_t + \delta\theta^\star} = q_{\theta_t} - \eta^{-1} \Pi_i(\nabla_q \mathcal{F}|_{q =
  q_{\theta_t}})$ where $\Pi_i = M M^\dagger$ is the orthogonal projector onto $\mathrm{range}(M)$.
- `ngdSweepSchedule`, `ngdSiteStep`, `ngdSweepUpdate`, `loss_ngdSweepUpdate_le`: Algorithm 1
  forward-and-backward site sweep with optional exact line search and monotone descent guarantee.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.06419v1`):
- `\label{eqn: NGD for TN}` (Section IV, line 317): `ngdSiteQuadObj`, `ngdSiteMinimizer`.
- `\label{alg:1}` (Section IV.A, lines 329–354): `ngdSweepSchedule`, `ngdSiteStep`,
  `ngdSweepUpdate`, `loss_ngdSweepUpdate_le`.
- `\label{prop: projected gradient flow}` (Section IV.B, lines 361–372) and
  `\label{appendix: proof of prop projected}` (Appendix C, lines 570–605):
  `flattenCplxState`, `addSingleSiteCore`, `eval_addSingleSiteCore`, `siteRealJacobian`,
  `flattenCplxState_addSingleSiteCore_sub`, `dotProductCLM`, `hasFDerivAt_inducedSiteLoss`,
  `ngdSiteQuadObj_sub_minimizer_eq`, `isMinOn_ngdSiteMinimizer`, `tangentRangeProj`,
  `mem_range_tangentRangeProj_iff`, `dotProduct_sub_tangentRangeProj_mulVec_eq_zero`,
  `prop_projected_gradient_flow`, `prop_projected_gradient_flow_of_isMin`,
  `prop_projected_gradient_flow_of_isUnit`, `not_isMinOn_pos_sign_ngd_counterexample`.
- `\label{eqn: projected GF cont}` (Section IV.B, line 382): `ngd_operator_splitting_euler_step`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators Matrix
open TensorTrain QuantumInformation

/-! ### 1. Real Euclidean flattening of complex MPS tensors and single-site perturbations -/

section RealFlatteningAndMultilinearity

/-- Real-and-imaginary pair representation `ℂ ≃ (Fin 2 → ℝ)`. -/
def cplxToRealPair (z : ℂ) : Fin 2 → ℝ := fun c ↦ if c = 0 then z.re else z.im

/-- Inverse map `(Fin 2 → ℝ) → ℂ` reconstructing `⟨v 0, v 1⟩`. -/
def realPairToCplx (v : Fin 2 → ℝ) : ℂ := ⟨v 0, v 1⟩

@[simp] theorem cplxToRealPair_zero (z : ℂ) : cplxToRealPair z 0 = z.re := rfl
@[simp] theorem cplxToRealPair_one (z : ℂ) : cplxToRealPair z 1 = z.im := rfl
@[simp] theorem realPairToCplx_cplxToRealPair (z : ℂ) : realPairToCplx (cplxToRealPair z) = z :=
  Complex.ext rfl rfl
@[simp] theorem cplxToRealPair_realPairToCplx (v : Fin 2 → ℝ) :
    cplxToRealPair (realPairToCplx v) = v := by
  ext c; fin_cases c <;> rfl

theorem cplxToRealPair_add (z w : ℂ) :
    cplxToRealPair (z + w) = cplxToRealPair z + cplxToRealPair w := by
  ext c; fin_cases c <;> simp [cplxToRealPair]

theorem cplxToRealPair_sub (z w : ℂ) :
    cplxToRealPair (z - w) = cplxToRealPair z - cplxToRealPair w := by
  ext c; fin_cases c <;> simp [cplxToRealPair]

theorem cplxToRealPair_smul (a : ℝ) (z : ℂ) :
    cplxToRealPair ((a : ℂ) * z) = a • cplxToRealPair z := by
  ext c; fin_cases c <;> simp [cplxToRealPair]

theorem sum_sq_cplxToRealPair (z : ℂ) :
    (∑ c : Fin 2, (cplxToRealPair z c) ^ 2) = ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_two, cplxToRealPair_zero, cplxToRealPair_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, sq, sq]

/-- Real Euclidean flattening of a complex $n$-qubit tensor `q : (Fin n → Fin 2) → ℂ` into
`(Fin n → Fin 2) × Fin 2 → ℝ` (real part at `c = 0`, imaginary part at `c = 1`). -/
def flattenCplxState {n : ℕ} (q : (Fin n → Fin 2) → ℂ) : (Fin n → Fin 2) × Fin 2 → ℝ :=
  fun xc ↦ cplxToRealPair (q xc.1) xc.2

/-- Inverse of `flattenCplxState`. -/
def unflattenCplxState {n : ℕ} (v : (Fin n → Fin 2) × Fin 2 → ℝ) : (Fin n → Fin 2) → ℂ :=
  fun x ↦ realPairToCplx (fun c ↦ v (x, c))

@[simp] theorem unflattenCplxState_flattenCplxState {n : ℕ} (q : (Fin n → Fin 2) → ℂ) :
    unflattenCplxState (flattenCplxState q) = q := by
  funext x; exact realPairToCplx_cplxToRealPair (q x)

@[simp] theorem flattenCplxState_unflattenCplxState {n : ℕ} (v : (Fin n → Fin 2) × Fin 2 → ℝ) :
    flattenCplxState (unflattenCplxState v) = v := by
  funext ⟨x, c⟩; fin_cases c <;> rfl

theorem flattenCplxState_sub {n : ℕ} (q₁ q₂ : (Fin n → Fin 2) → ℂ) :
    flattenCplxState (fun x ↦ q₁ x - q₂ x) = flattenCplxState q₁ - flattenCplxState q₂ := by
  funext ⟨x, c⟩; fin_cases c <;> simp [flattenCplxState, cplxToRealPair]

/-- Squared Euclidean norm of `flattenCplxState T.eval` equals the Frobenius norm squared
`mpsStateNormSq T`. -/
theorem sum_sq_flattenCplxState_eq_mpsStateNormSq {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    (∑ xc : (Fin n → Fin 2) × Fin 2, (flattenCplxState T.eval xc) ^ 2) = mpsStateNormSq T := by
  rw [Fintype.sum_prod_type, mpsStateNormSq_eq_sum_fin]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact sum_sq_cplxToRealPair (T.eval x)

/-- Real-flattened parameter index type for core `i` of an MPS with bond ranks `r`:
`(α, s, β, c)` where `c : Fin 2` selects real (`0`) or imaginary (`1`) part. -/
abbrev CoreParamIdx {n : ℕ} (r : Fin (n + 1) → ℕ) (i : Fin n) : Type :=
  (Fin (r i.castSucc) × Fin 2 × Fin (r i.succ)) × Fin 2

/-- Flatten a complex site-`i` tensor perturbation `δG` into real coordinates
`CoreParamIdx r i → ℝ`. -/
def flattenCorePerturb {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin n)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ) : CoreParamIdx r i → ℝ :=
  fun idx ↦ cplxToRealPair (δG idx.1.1 idx.1.2.1 idx.1.2.2) idx.2

/-- Reconstruct a complex site-`i` tensor perturbation from real coordinates
`CoreParamIdx r i → ℝ`. -/
def unflattenCorePerturb {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin n)
    (v : CoreParamIdx r i → ℝ) : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ :=
  fun α s β ↦ realPairToCplx (fun c ↦ v ((α, s, β), c))

@[simp] theorem flattenCorePerturb_unflattenCorePerturb {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin n)
    (v : CoreParamIdx r i → ℝ) :
    flattenCorePerturb i (unflattenCorePerturb i v) = v := by
  funext ⟨⟨α, s, β⟩, c⟩; fin_cases c <;> rfl

/-- Squared Euclidean norm over `c : Fin 2` of `v ((α, s, β), c)` equals the squared norm of the
complex entry `unflattenCorePerturb i v α s β`. -/
theorem sum_sq_unflattenCorePerturb {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin n)
    (v : CoreParamIdx r i → ℝ) (α : Fin (r i.castSucc)) (s : Fin 2) (β : Fin (r i.succ)) :
    (∑ c : Fin 2, v ((α, s, β), c) ^ 2) = ‖unflattenCorePerturb i v α s β‖ ^ 2 := by
  have hsq := sum_sq_cplxToRealPair (unflattenCorePerturb i v α s β)
  simp only [cplxToRealPair, unflattenCorePerturb, realPairToCplx, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, one_ne_zero] at hsq ⊢
  linarith

/-- Update a complex MPS `T` exclusively at site `i` by adding `δG` (`δθ ∈ S_i`). -/
def addSingleSiteCore {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ) :
    TTDecomposition n (fun _ ↦ 2) r ℂ where
  cores p α s β :=
    if h : p = i then T.cores p α s β + δG (h ▸ α) s (h ▸ β) else T.cores p α s β

@[simp] theorem addSingleSiteCore_zero {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n) :
    addSingleSiteCore T i 0 = T := by
  ext p α s β; by_cases h : p = i <;> simp [addSingleSiteCore]

private lemma prefixMat_addSingleSiteCore_of_le {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ)
    (k : ℕ) (hk : k ≤ n) (hki : k ≤ i.1) (x : Fin n → Fin 2) :
    (addSingleSiteCore T i δG).prefixMat k hk x = T.prefixMat k hk x := by
  induction k with
  | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
  | succ k ih =>
    have hne : (⟨k, hk⟩ : Fin n) ≠ i := fun h ↦ by have hv : k = i.1 := congr_arg Fin.val h; omega
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hki)]
    congr 1; ext α β; simp [TTDecomposition.slice_apply, addSingleSiteCore, hne]

private lemma suffixMat_addSingleSiteCore_of_gt {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ)
    (k : ℕ) (hk : k ≤ n) (hik : i.1 < k) (x : Fin n → Fin 2) :
    (addSingleSiteCore T i δG).suffixMat k hk x = T.suffixMat k hk x := by
  generalize hm : n - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = n := by omega
    subst hkd; simp [TTDecomposition.suffixMat_last]
  | succ m ih =>
    have hlt : k < n := by omega
    have hne : (⟨k, hlt⟩ : Fin n) ≠ i := fun h ↦ by
      have hv : k = i.1 := congr_arg Fin.val h; omega
    rw [TTDecomposition.suffixMat_eq_slice_mul _ k hlt,
      TTDecomposition.suffixMat_eq_slice_mul _ k hlt, ih (k + 1) hlt (by omega) (by omega)]
    congr 1; ext α β; simp [TTDecomposition.slice_apply, addSingleSiteCore, hne]

/-- **Exact Multilinearity of MPS Evaluation at Site `i`**: varying only core `i` by `δG` shifts
`T.eval x` linearly in `δG` via the prefix and suffix contractions of `T`. -/
theorem eval_addSingleSiteCore {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ) (x : Fin n → Fin 2) :
    (addSingleSiteCore T i δG).eval x =
      T.eval x +
        ∑ α : Fin (r ⟨i.1, Nat.lt_succ_of_le i.2.le⟩),
          ∑ β : Fin (r ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
            T.prefixMat i.1 i.2.le x ⟨0, NeZero.pos (r 0)⟩ α *
              δG α (x i) β *
              T.suffixMat (i.1 + 1) i.2 x β ⟨0, NeZero.pos (r (Fin.last n))⟩ := by
  rw [TTDecomposition.eval_eq_sum_prefix_slice_suffix (addSingleSiteCore T i δG) i x,
    TTDecomposition.eval_eq_sum_prefix_slice_suffix T i x,
    prefixMat_addSingleSiteCore_of_le T i δG i.1 i.2.le le_rfl x,
    suffixMat_addSingleSiteCore_of_gt T i δG (i.1 + 1) i.2 (Nat.lt_succ_self i.1) x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcore : (addSingleSiteCore T i δG).cores i α (x i) β =
      T.cores i α (x i) β + δG α (x i) β := by
    simp [addSingleSiteCore]
  rw [hcore]; ring

/-- Complex environment contraction factor
`E_i(x; α, β) = prefixMat_i(x)[0, α] * suffixMat_{i+1}(x)[β, 0]` for site `i`. -/
def siteEnvFactor {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n) (x : Fin n → Fin 2)
    (α : Fin (r i.castSucc)) (β : Fin (r i.succ)) : ℂ :=
  T.prefixMat i.1 i.2.le x ⟨0, NeZero.pos (r 0)⟩ α *
    T.suffixMat (i.1 + 1) i.2 x β ⟨0, NeZero.pos (r (Fin.last n))⟩

/-- Real Jacobian matrix `M = (δ q_θ / δ G_i)|_{θ = θ_t}` mapping flattened real site-`i`
perturbations `CoreParamIdx r i → ℝ` to flattened real state variations
`(Fin n → Fin 2) × Fin 2 → ℝ`. -/
def siteRealJacobian {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n) :
    Matrix ((Fin n → Fin 2) × Fin 2) (CoreParamIdx r i) ℝ :=
  Matrix.of fun xc idx ↦
    if xc.1 i = idx.1.2.1 then
      let e := siteEnvFactor T i xc.1 idx.1.1 idx.1.2.2
      match xc.2, idx.2 with
      | 0, 0 => e.re
      | 0, 1 => -e.im
      | 1, 0 => e.im
      | 1, 1 => e.re
    else 0

/-- **Exact Affine-Linearity of Flattened MPS State (`q_{θ_t + δθ} = q_{θ_t} + M δG_i`)**: for
every single-site perturbation `δG`, the flattened difference `q_{θ_t + δθ} - q_{θ_t}` equals
`siteRealJacobian T i *ᵥ flattenCorePerturb i δG`. -/
theorem flattenCplxState_addSingleSiteCore_sub {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ) :
    flattenCplxState (addSingleSiteCore T i δG).eval - flattenCplxState T.eval =
      (siteRealJacobian T i).mulVec (flattenCorePerturb i δG) := by
  rw [← flattenCplxState_sub]
  funext ⟨x, c⟩
  rw [flattenCplxState, eval_addSingleSiteCore]
  dsimp only
  have hdiff : T.eval x +
      (∑ α : Fin (r ⟨i.1, Nat.lt_succ_of_le i.2.le⟩),
        ∑ β : Fin (r ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
          T.prefixMat i.1 i.2.le x ⟨0, NeZero.pos (r 0)⟩ α *
            δG α (x i) β *
            T.suffixMat (i.1 + 1) i.2 x β ⟨0, NeZero.pos (r (Fin.last n))⟩) - T.eval x =
      ∑ α : Fin (r i.castSucc), ∑ β : Fin (r i.succ),
        siteEnvFactor T i x α β * δG α (x i) β := by
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [siteEnvFactor]; ring
  rw [hdiff, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases c
  · simp only [cplxToRealPair, Fin.mk_eq_zero, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun (α : Fin (r i.castSucc)) _ ↦ ?_
    rcases hxi : x i with ⟨_ | _ | s, hs⟩
    · simp [hxi, siteRealJacobian, flattenCorePerturb, Complex.mul_re, sub_eq_add_neg]
    · simp [hxi, siteRealJacobian, flattenCorePerturb, Complex.mul_re, sub_eq_add_neg]
    · omega
  · simp only [cplxToRealPair, Fin.mk_eq_zero, one_ne_zero, ↓reduceIte, Complex.im_sum]
    refine Finset.sum_congr rfl fun (α : Fin (r i.castSucc)) _ ↦ ?_
    rcases hxi : x i with ⟨_ | _ | s, hs⟩
    · simp [hxi, siteRealJacobian, flattenCorePerturb, Complex.mul_im, add_comm]
    · simp [hxi, siteRealJacobian, flattenCorePerturb, Complex.mul_im, add_comm]
    · omega

/-- Continuous linear functional `v ↦ dotProduct w v` on a finite-dimensional real function space
`κ → ℝ`. -/
def dotProductCLM {κ : Type*} [Fintype κ] (w : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  ∑ j : κ, w j • ContinuousLinearMap.proj j

theorem dotProductCLM_def {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    dotProductCLM w = ∑ j : κ, w j • ContinuousLinearMap.proj j := rfl

@[simp, grind =] theorem dotProductCLM_apply {κ : Type*} [Fintype κ] (w v : κ → ℝ) :
    dotProductCLM w v = dotProduct w v := by
  simp [dotProductCLM_def, dotProduct]

private lemma dotProduct_transpose_mulVec {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (u : m → ℝ) (v : k → ℝ) :
    dotProduct (Aᵀ.mulVec u) v = dotProduct u (A.mulVec v) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.transpose_transpose]

/-- **Chain Rule for Single-Site Induced Loss**: if the state-space loss `F` has Fréchet
derivative `f'` at `flattenCplxState T.eval` represented by Euclidean gradient `gF`
(`∀ u, f' u = dotProduct gF u`), then the induced site-`i` parameter loss has Fréchet derivative
`dotProductCLM ((siteRealJacobian T i)ᵀ.mulVec gF)` at `0`. -/
theorem hasFDerivAt_inducedSiteLoss {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    {F : ((Fin n → Fin 2) × Fin 2 → ℝ) → ℝ}
    {f' : ((Fin n → Fin 2) × Fin 2 → ℝ) →L[ℝ] ℝ}
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ)
    (hF : HasFDerivAt F f' (flattenCplxState T.eval))
    (hf' : ∀ u, f' u = dotProduct gF u) :
    HasFDerivAt
      (fun v : CoreParamIdx r i → ℝ ↦
        F (flattenCplxState (addSingleSiteCore T i (unflattenCorePerturb i v)).eval))
      (dotProductCLM ((siteRealJacobian T i)ᵀ.mulVec gF)) 0 := by
  set M := siteRealJacobian T i
  let L_M : (CoreParamIdx r i → ℝ) →L[ℝ] ((Fin n → Fin 2) × Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun xc ↦ dotProductCLM (M xc)
  have hL_M_apply : ∀ v : CoreParamIdx r i → ℝ, L_M v = M.mulVec v := fun v ↦ by
    funext xc; simp [L_M, Matrix.mulVec]
  have haff_eq : (fun v : CoreParamIdx r i → ℝ ↦
      flattenCplxState (addSingleSiteCore T i (unflattenCorePerturb i v)).eval) =
      fun v ↦ flattenCplxState T.eval + L_M v := by
    funext v
    have hsub := flattenCplxState_addSingleSiteCore_sub T i (unflattenCorePerturb i v)
    rw [flattenCorePerturb_unflattenCorePerturb, ← hL_M_apply] at hsub
    exact eq_add_of_sub_eq' hsub
  have haff : HasFDerivAt (fun v : CoreParamIdx r i → ℝ ↦ flattenCplxState T.eval + L_M v)
      L_M 0 := by
    convert (hasFDerivAt_const (flattenCplxState T.eval) 0).add L_M.hasFDerivAt using 1
    exact (zero_add L_M).symm
  have hF0 : HasFDerivAt F f' (flattenCplxState T.eval + L_M 0) := by
    simpa only [map_zero, add_zero] using hF
  have hcomp : HasFDerivAt
      (F ∘ fun v : CoreParamIdx r i → ℝ ↦ flattenCplxState T.eval + L_M v)
      (f'.comp L_M) 0 := hF0.comp 0 haff
  have hclm : f'.comp L_M = dotProductCLM (Mᵀ.mulVec gF) := by
    ext v
    rw [ContinuousLinearMap.comp_apply, hf', hL_M_apply, ← dotProduct_transpose_mulVec,
      dotProductCLM_apply]
  rw [← haff_eq, hclm] at hcomp
  exact hcomp

end RealFlatteningAndMultilinearity

/-! ### 2. Quadratic NGD subproblem, Moore–Penrose projection, and Proposition 1 -/

section ProjectedGradientFlow

variable {m k : Type*} [Fintype m] [Fintype k]

/-- Site-$i$ natural gradient descent quadratic subproblem objective
`Φ_{M, g_F, η}(v) = ⟪Mᵀ *ᵥ g_F, v⟫ + (1 / 2) * η * ‖M *ᵥ v‖₂^2` (`\label{eqn: NGD for TN}`). -/
noncomputable def ngdSiteQuadObj (M : Matrix m k ℝ) (gF : m → ℝ) (η : ℝ) (v : k → ℝ) : ℝ :=
  dotProduct (Mᵀ.mulVec gF) v + (1 / 2 : ℝ) * η * dotProduct (M.mulVec v) (M.mulVec v)

/-- Closed-form site-$i$ NGD update `v* = -η⁻¹ • (M† *ᵥ g_F)` using the Moore–Penrose
pseudoinverse `Matrix.pinv M` (valid for arbitrary, possibly rank-deficient `M`). -/
noncomputable def ngdSiteMinimizer (M : Matrix m k ℝ) (gF : m → ℝ) (η : ℝ) :
    k → ℝ := by
  classical exact (-η⁻¹) • M.pinv.mulVec gF

/-- Orthogonal projector `Π_M = M * M†` onto the tangent column space `range(M)`. -/
noncomputable def tangentRangeProj (M : Matrix m k ℝ) : Matrix m m ℝ := by
  classical exact M * M.pinv

/-- `tangentRangeProj M` is idempotent (`Π_M * Π_M = Π_M`). -/
theorem tangentRangeProj_mul_self (M : Matrix m k ℝ) :
    tangentRangeProj M * tangentRangeProj M = tangentRangeProj M := by
  classical
  have hmp := M.isMoorePenroseInverse_pinv
  calc (M * M.pinv) * (M * M.pinv) = (M * M.pinv * M) * M.pinv := by simp only [Matrix.mul_assoc]
    _ = M * M.pinv := by rw [hmp.1]

/-- `tangentRangeProj M` is symmetric (`(Π_M)ᵀ = Π_M`). -/
theorem transpose_tangentRangeProj (M : Matrix m k ℝ) :
    (tangentRangeProj M)ᵀ = tangentRangeProj M := by
  classical
  have h3 := M.isMoorePenroseInverse_pinv.2.2.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h3

/-- `tangentRangeProj M` acts as the identity on every vector in the column space of `M`. -/
theorem tangentRangeProj_mulVec_self (M : Matrix m k ℝ) (v : k → ℝ) :
    (tangentRangeProj M).mulVec (M.mulVec v) = M.mulVec v := by
  classical
  have hmp := M.isMoorePenroseInverse_pinv
  calc (tangentRangeProj M).mulVec (M.mulVec v)
      = (M * M.pinv).mulVec (M.mulVec v) := rfl
    _ = ((M * M.pinv) * M).mulVec v := Matrix.mulVec_mulVec v (M * M.pinv) M
    _ = M.mulVec v := by rw [hmp.1]

/-- The column space of `tangentRangeProj M` equals the column space of `M`. -/
theorem mem_range_tangentRangeProj_iff (M : Matrix m k ℝ) (w : m → ℝ) :
    (∃ u : m → ℝ, (tangentRangeProj M).mulVec u = w) ↔ ∃ v : k → ℝ, M.mulVec v = w := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨M.pinv.mulVec u, by rw [tangentRangeProj, Matrix.mulVec_mulVec]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨M.mulVec v, tangentRangeProj_mulVec_self M v⟩

/-- Euclidean orthogonality of the residual `gF - Π_M gF` to every tangent vector `M *ᵥ v`. -/
theorem dotProduct_sub_tangentRangeProj_mulVec_eq_zero (M : Matrix m k ℝ)
    (gF : m → ℝ) (v : k → ℝ) :
    dotProduct (gF - (tangentRangeProj M).mulVec gF) (M.mulVec v) = 0 := by
  rw [sub_dotProduct, ← transpose_tangentRangeProj M, dotProduct_transpose_mulVec,
    tangentRangeProj_mulVec_self, sub_self]

/-- **Exact Completion-of-Squares Identity for the NGD Subproblem**: for every matrix `M`, every
`η ≠ 0`, and every candidate perturbation `v`,
`Φ(v) - Φ(v*) = (1 / 2) * η * ‖M *ᵥ (v - v*)‖₂^2`. -/
theorem ngdSiteQuadObj_sub_minimizer_eq (M : Matrix m k ℝ) (gF : m → ℝ)
    {η : ℝ} (hη : η ≠ 0) (v : k → ℝ) :
    ngdSiteQuadObj M gF η v - ngdSiteQuadObj M gF η (ngdSiteMinimizer M gF η) =
      (1 / 2 : ℝ) * η *
        dotProduct (M.mulVec (v - ngdSiteMinimizer M gF η))
          (M.mulVec (v - ngdSiteMinimizer M gF η)) := by
  set vStar := ngdSiteMinimizer M gF η
  have hMvStar : M.mulVec vStar = (-η⁻¹) • (tangentRangeProj M).mulVec gF := by
    simp only [vStar, ngdSiteMinimizer, tangentRangeProj, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
  have horth : ∀ w : k → ℝ,
      dotProduct gF (M.mulVec w) + η * dotProduct (M.mulVec vStar) (M.mulVec w) = 0 := by
    intro w
    rw [hMvStar, smul_dotProduct, smul_eq_mul,
      show η * (-η⁻¹ * dotProduct ((tangentRangeProj M).mulVec gF) (M.mulVec w)) =
        -dotProduct ((tangentRangeProj M).mulVec gF) (M.mulVec w) by field_simp [hη],
      ← transpose_tangentRangeProj M, dotProduct_transpose_mulVec,
      tangentRangeProj_mulVec_self, add_neg_cancel]
  set w := v - vStar
  have hlin : dotProduct (Mᵀ.mulVec gF) v - dotProduct (Mᵀ.mulVec gF) vStar =
      dotProduct gF (M.mulVec w) := by
    rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec,
      ← dotProduct_sub, ← Matrix.mulVec_sub]
  have hquad : dotProduct (M.mulVec v) (M.mulVec v) -
      dotProduct (M.mulVec vStar) (M.mulVec vStar) =
      2 * dotProduct (M.mulVec vStar) (M.mulVec w) + dotProduct (M.mulVec w) (M.mulVec w) := by
    have hMw : M.mulVec v = M.mulVec vStar + M.mulVec w := by
      rw [← Matrix.mulVec_add, add_sub_cancel]
    rw [hMw, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (M.mulVec w) (M.mulVec vStar)]
    ring
  calc ngdSiteQuadObj M gF η v - ngdSiteQuadObj M gF η vStar
      = (dotProduct (Mᵀ.mulVec gF) v - dotProduct (Mᵀ.mulVec gF) vStar) +
          (1 / 2 : ℝ) * η *
            (dotProduct (M.mulVec v) (M.mulVec v) -
              dotProduct (M.mulVec vStar) (M.mulVec vStar)) := by
        dsimp only [ngdSiteQuadObj]; ring
    _ = (dotProduct gF (M.mulVec w) + η * dotProduct (M.mulVec vStar) (M.mulVec w)) +
          (1 / 2 : ℝ) * η * dotProduct (M.mulVec w) (M.mulVec w) := by
        rw [hlin, hquad]; ring
    _ = (1 / 2 : ℝ) * η * dotProduct (M.mulVec w) (M.mulVec w) := by
        rw [horth w, zero_add]

/-- Global optimality of `ngdSiteMinimizer M gF η` for every `η > 0`. -/
theorem isMinOn_ngdSiteMinimizer (M : Matrix m k ℝ) (gF : m → ℝ)
    {η : ℝ} (hη : 0 < η) (v : k → ℝ) :
    ngdSiteQuadObj M gF η (ngdSiteMinimizer M gF η) ≤ ngdSiteQuadObj M gF η v := by
  have hdiff := ngdSiteQuadObj_sub_minimizer_eq M gF hη.ne' v
  have hnn : 0 ≤ (1 / 2 : ℝ) * η *
      dotProduct (M.mulVec (v - ngdSiteMinimizer M gF η))
        (M.mulVec (v - ngdSiteMinimizer M gF η)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  linarith

/-- **Proposition 1 (`\label{prop: projected gradient flow}`)**: the site-$i$ NGD update moves the
MPS state in tensor space by `-η⁻¹ • Π_i(∇_q F|_{q = q_{θ_t}})`, where `Π_i = M * M†` is the
orthogonal projector onto the tangent space `range(M)` of varying site `i`. -/
theorem prop_projected_gradient_flow {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ) (η : ℝ) :
    let M := siteRealJacobian T i
    let δGStar := unflattenCorePerturb i (ngdSiteMinimizer M gF η)
    flattenCplxState (addSingleSiteCore T i δGStar).eval - flattenCplxState T.eval =
      (-η⁻¹) • (tangentRangeProj M).mulVec gF := by
  dsimp only
  rw [flattenCplxState_addSingleSiteCore_sub, flattenCorePerturb_unflattenCorePerturb,
    ngdSiteMinimizer, Matrix.mulVec_smul, tangentRangeProj, Matrix.mulVec_mulVec]

private lemma ngdSiteQuadObj_flattenCorePerturb_eq {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ) (η : ℝ)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ) :
    dotProduct ((siteRealJacobian T i)ᵀ.mulVec gF) (flattenCorePerturb i δG) +
        (1 / 2 : ℝ) * η *
          (∑ x : Fin n → Fin 2, ‖(addSingleSiteCore T i δG).eval x - T.eval x‖ ^ 2) =
      ngdSiteQuadObj (siteRealJacobian T i) gF η (flattenCorePerturb i δG) := by
  dsimp only [ngdSiteQuadObj]
  congr 2
  have hvec : (siteRealJacobian T i).mulVec (flattenCorePerturb i δG) =
      flattenCplxState (fun x ↦ (addSingleSiteCore T i δG).eval x - T.eval x) := by
    rw [flattenCplxState_sub, flattenCplxState_addSingleSiteCore_sub]
  rw [hvec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [flattenCplxState]
  simpa only [sq] using
    (sum_sq_cplxToRealPair ((addSingleSiteCore T i δG).eval x - T.eval x)).symm

/-- **Universal Minimizer Characterization of Projected Gradient Flow**: for any `η > 0`, a
single-site perturbation `δG` globally minimizes the site-`i` NGD quadratic objective over all
`δG'` if and only if it updates `flattenCplxState T.eval` by
`-η⁻¹ • (tangentRangeProj (siteRealJacobian T i)).mulVec gF`. -/
theorem prop_projected_gradient_flow_of_isMin {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ) {η : ℝ} (hη : 0 < η)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ) :
    (∀ δG' : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ,
      dotProduct ((siteRealJacobian T i)ᵀ.mulVec gF) (flattenCorePerturb i δG) +
          (1 / 2 : ℝ) * η *
            (∑ x : Fin n → Fin 2, ‖(addSingleSiteCore T i δG).eval x - T.eval x‖ ^ 2) ≤
        dotProduct ((siteRealJacobian T i)ᵀ.mulVec gF) (flattenCorePerturb i δG') +
          (1 / 2 : ℝ) * η *
            (∑ x : Fin n → Fin 2, ‖(addSingleSiteCore T i δG').eval x - T.eval x‖ ^ 2)) ↔
      flattenCplxState (addSingleSiteCore T i δG).eval =
        flattenCplxState T.eval - η⁻¹ • (tangentRangeProj (siteRealJacobian T i)).mulVec gF := by
  simp_rw [ngdSiteQuadObj_flattenCorePerturb_eq]
  set M := siteRealJacobian T i
  set v := flattenCorePerturb i δG
  set vStar := ngdSiteMinimizer M gF η
  have hMvStar : M.mulVec vStar = (-η⁻¹) • (tangentRangeProj M).mulVec gF := by
    simp only [vStar, ngdSiteMinimizer, tangentRangeProj, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
  refine ⟨fun hmin ↦ ?_, fun hstate δG' ↦ ?_⟩
  · have hle : ngdSiteQuadObj M gF η v ≤ ngdSiteQuadObj M gF η vStar := by
      simpa only [flattenCorePerturb_unflattenCorePerturb] using
        hmin (unflattenCorePerturb i vStar)
    have hge := isMinOn_ngdSiteMinimizer M gF hη v
    have hdiff := ngdSiteQuadObj_sub_minimizer_eq M gF hη.ne' v
    have hdot0 : dotProduct (M.mulVec (v - vStar)) (M.mulVec (v - vStar)) = 0 := by
      have hprod0 : (1 / 2 : ℝ) * η *
          dotProduct (M.mulVec (v - vStar)) (M.mulVec (v - vStar)) = 0 := by linarith
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) * η := by positivity
      exact (mul_eq_zero.mp hprod0).resolve_left hpos.ne'
    have hzero_vec : M.mulVec (v - vStar) = 0 := by
      funext xc
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ ↦ mul_self_nonneg (M.mulVec (v - vStar) y))).mp hdot0
      exact mul_self_eq_zero.mp (hall xc (Finset.mem_univ xc))
    have hMv : M.mulVec v = M.mulVec vStar :=
      sub_eq_zero.mp (by rwa [← Matrix.mulVec_sub])
    have hsub := flattenCplxState_addSingleSiteCore_sub T i δG
    rw [hMv, hMvStar, neg_smul] at hsub
    exact eq_of_sub_eq_zero (by
      funext xc
      have hxc := congr_fun hsub xc
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hxc ⊢
      linarith)
  · have hsub := flattenCplxState_addSingleSiteCore_sub T i δG
    have hMv : M.mulVec v = M.mulVec vStar := by
      rw [← hsub, hstate, hMvStar]
      funext xc; simp [sub_eq_add_neg]
    have hdiff := ngdSiteQuadObj_sub_minimizer_eq M gF hη.ne' v
    have hw0 : M.mulVec (v - vStar) = 0 := by rw [Matrix.mulVec_sub, hMv, sub_self]
    rw [hw0, dotProduct_zero, mul_zero] at hdiff
    have heq : ngdSiteQuadObj M gF η v = ngdSiteQuadObj M gF η vStar := sub_eq_zero.mp hdiff
    rw [heq]
    exact isMinOn_ngdSiteMinimizer M gF hη (flattenCorePerturb i δG')

/-- **Full-Column-Rank Specialization of Proposition 1 (`Eq. (602)`)**: when `Mᵀ * M` is
invertible (`IsUnit (Mᵀ * M).det`), `ngdSiteMinimizer` equals the unique normal-equation minimizer
`-η⁻¹ • ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ gF))` and `tangentRangeProj M = M * (Mᵀ * M)⁻¹ * Mᵀ`. -/
theorem prop_projected_gradient_flow_of_isUnit [DecidableEq k] (M : Matrix m k ℝ)
    (gF : m → ℝ) (η : ℝ) (hdet : IsUnit (Mᵀ * M).det) :
    ngdSiteMinimizer M gF η = (-η⁻¹) • ((Mᵀ * M)⁻¹ * Mᵀ).mulVec gF ∧
      tangentRangeProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := by
  have hinj : Function.Injective M.mulVec := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hdet
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  have hpinv : M.pinv = (Mᵀ * M)⁻¹ * Mᵀ := by
    rw [M.pinv_eq_of_mulVec_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · rw [← hpinv]; dsimp only [ngdSiteMinimizer]
  · rw [Matrix.mul_assoc, ← hpinv]; dsimp only [tangentRangeProj]

/-- **Operator-Splitting Forward-Euler Step (`\label{eqn: projected GF cont}`)**: summing the
single-site NGD tensor displacements across all sites `i : Fin n` yields `-η⁻¹ • ∑_i Π_i(g_F)`,
matching the forward-Euler discretization of `q̇ = -∑_{i=1}^n Π_i(∇_q F)`. -/
theorem ngd_operator_splitting_euler_step {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ)
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ) (η : ℝ) :
    (∑ i : Fin n,
      (flattenCplxState
        (addSingleSiteCore T i
          (unflattenCorePerturb i (ngdSiteMinimizer (siteRealJacobian T i) gF η))).eval -
        flattenCplxState T.eval)) =
      (-η⁻¹) • ∑ i : Fin n, (tangentRangeProj (siteRealJacobian T i)).mulVec gF := by
  simp_rw [prop_projected_gradient_flow, ← Finset.smul_sum]

end ProjectedGradientFlow

/-- Concrete 1-site open-boundary MPS witness (`r = ![1, 1]`, `i = 0`, `η = 1`) with invertible
Gram matrix `Mᵀ * M` for which both positive-sign expressions
`η⁻¹ • ((Mᵀ * M).mulVec (Mᵀ.mulVec gF))` and `η⁻¹ • (((Mᵀ * M)⁻¹ * Mᵀ).mulVec gF)` yield strictly
larger `ngdSiteQuadObj` values than `ngdSiteMinimizer M gF η`. -/
theorem not_isMinOn_pos_sign_ngd_counterexample :
    ∃ (r : Fin 2 → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 1)))
      (T : TTDecomposition 1 (fun _ ↦ 2) r ℂ)
      (gF : (Fin 1 → Fin 2) × Fin 2 → ℝ),
      r = ![1, 1] ∧
      let M := siteRealJacobian T 0
      let η : ℝ := 1
      IsUnit (Mᵀ * M).det ∧
      ngdSiteQuadObj M gF η (ngdSiteMinimizer M gF η) <
        ngdSiteQuadObj M gF η (η⁻¹ • ((Mᵀ * M).mulVec (Mᵀ.mulVec gF))) ∧
      ngdSiteQuadObj M gF η (ngdSiteMinimizer M gF η) <
        ngdSiteQuadObj M gF η (η⁻¹ • (((Mᵀ * M)⁻¹ * Mᵀ).mulVec gF)) := by
  let r : Fin 2 → ℕ := fun _ ↦ 1
  have hr_eq : r = ![1, 1] := funext fun k ↦ by fin_cases k <;> rfl
  let T : TTDecomposition 1 (fun _ ↦ 2) r ℂ := { cores := fun _ _ _ _ ↦ 1 }
  let gF : (Fin 1 → Fin 2) × Fin 2 → ℝ := fun _ ↦ 1
  let M := siteRealJacobian T 0
  have henv : ∀ x α β, siteEnvFactor T 0 x α β = 1 := fun x α β ↦ by
    have hα : α = 0 := Subsingleton.elim _ _
    have hβ : β = 0 := Subsingleton.elim _ _
    subst hα hβ
    simp [siteEnvFactor, TTDecomposition.prefixMat_zero, TTDecomposition.suffixMat_last]
  have hM_mulVec : ∀ v : CoreParamIdx r 0 → ℝ,
      M.mulVec v = fun xc ↦ v ((0, xc.1 0, 0), xc.2) := fun v ↦ by
    funext ⟨x, c⟩
    change ∑ idx : CoreParamIdx r 0, siteRealJacobian T 0 (x, c) idx * v idx =
      v ((0, x 0, 0), c)
    rw [Finset.sum_eq_single ((0, x 0, 0), c)]
    · fin_cases c <;> simp [siteRealJacobian, henv]
    · rintro ⟨⟨α, s, β⟩, c'⟩ _ hne
      have hα : α = 0 := Subsingleton.elim _ _
      have hβ : β = 0 := Subsingleton.elim _ _
      subst hα hβ
      fin_cases c <;> fin_cases c' <;> by_cases hs : x 0 = s <;>
        simp_all [siteRealJacobian]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgram : Mᵀ * M = 1 := by
    ext idx₁ idx₂
    rcases idx₁ with ⟨⟨α₁, s₁, β₁⟩, c₁⟩
    rcases idx₂ with ⟨⟨α₂, s₂, β₂⟩, c₂⟩
    have hα₁ : α₁ = 0 := Subsingleton.elim _ _
    have hβ₁ : β₁ = 0 := Subsingleton.elim _ _
    have hα₂ : α₂ = 0 := Subsingleton.elim _ _
    have hβ₂ : β₂ = 0 := Subsingleton.elim _ _
    subst hα₁ hβ₁ hα₂ hβ₂
    let e : (Fin 2 × Fin 2) ≃ ((Fin 1 → Fin 2) × Fin 2) :=
      { toFun := fun sc ↦ (fun _ ↦ sc.1, sc.2)
        invFun := fun xc ↦ (xc.1 0, xc.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨x, c⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl }
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
      simp [e, M, siteRealJacobian, henv, Fin.sum_univ_two]
  have hdet : IsUnit (Mᵀ * M).det := by rw [hgram, Matrix.det_one]; exact isUnit_one
  have hinv1 : (1 : Matrix (CoreParamIdx r 0) (CoreParamIdx r 0) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hMt_gF : Mᵀ.mulVec gF = fun _ ↦ 1 := by
    funext idx
    have hdot := dotProduct_transpose_mulVec M gF (Pi.single idx 1)
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hdot
    rw [hdot, hM_mulVec]
    rcases idx with ⟨⟨α, s, β⟩, c⟩
    have hα : α = 0 := Subsingleton.elim _ _
    have hβ : β = 0 := Subsingleton.elim _ _
    subst hα hβ
    let e : (Fin 2 × Fin 2) ≃ ((Fin 1 → Fin 2) × Fin 2) :=
      { toFun := fun sc ↦ (fun _ ↦ sc.1, sc.2)
        invFun := fun xc ↦ (xc.1 0, xc.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨x, c'⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two]
    fin_cases s <;> fin_cases c <;> simp [e, gF]
  have hmin_eq : ngdSiteMinimizer M gF 1 = fun _ ↦ -1 := by
    rw [(prop_projected_gradient_flow_of_isUnit M gF 1 hdet).1, hgram, hinv1, Matrix.one_mul,
      hMt_gF]
    funext _; norm_num
  have hv1 : (1 : ℝ)⁻¹ • ((Mᵀ * M).mulVec (Mᵀ.mulVec gF)) = fun _ ↦ 1 := by
    rw [hgram, Matrix.one_mulVec, hMt_gF]; funext _; norm_num
  have hv2 : (1 : ℝ)⁻¹ • (((Mᵀ * M)⁻¹ * Mᵀ).mulVec gF) = fun _ ↦ 1 := by
    rw [hgram, hinv1, Matrix.one_mul, hMt_gF]; funext _; norm_num
  have hlt : ngdSiteQuadObj M gF 1 (ngdSiteMinimizer M gF 1) <
      ngdSiteQuadObj M gF 1 (fun _ ↦ 1) := by
    have hdiff := ngdSiteQuadObj_sub_minimizer_eq M gF one_ne_zero (fun _ ↦ 1)
    have hM2 : M.mulVec ((fun _ ↦ 1) - ngdSiteMinimizer M gF 1) = fun _ ↦ 2 := by
      rw [hmin_eq, hM_mulVec]; funext _; norm_num
    rw [hM2] at hdiff
    have hdot_pos : 0 < dotProduct (fun _ : (Fin 1 → Fin 2) × Fin 2 ↦ (2 : ℝ)) (fun _ ↦ 2) :=
      Finset.sum_pos (fun _ _ ↦ by norm_num) Finset.univ_nonempty
    linarith
  refine ⟨r, inferInstance, inferInstance, T, gF, hr_eq, hdet, ?_, ?_⟩
  · rwa [hv1]
  · rwa [hv2]

/-! ### 3. Algorithm 1: Forward-and-backward NGD sweep with optional line search -/

section AlgorithmOne

/-- Forward-and-backward site sweep schedule `[0, ..., n - 1, n - 1, ..., 0]`
(`\label{alg:1}`). -/
def ngdSweepSchedule (n : ℕ) : List (Fin n) :=
  List.finRange n ++ (List.finRange n).reverse

theorem length_ngdSweepSchedule (n : ℕ) : (ngdSweepSchedule n).length = 2 * n := by
  simp [ngdSweepSchedule]; omega

/-- Single-site NGD update (`\label{alg:1}`, lines 3–8) with step size `α > 0` (`α = 1` without
line search, or a line-search step size `α > 0`). -/
noncomputable def ngdSiteStep {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ) (η α : ℝ) :
    TTDecomposition n (fun _ ↦ 2) r ℂ :=
  addSingleSiteCore T i
    (unflattenCorePerturb i (α • ngdSiteMinimizer (siteRealJacobian T i) gF η))

theorem ngdSiteStep_def {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ) (η α : ℝ) :
    ngdSiteStep T i gF η α =
      addSingleSiteCore T i
        (unflattenCorePerturb i (α • ngdSiteMinimizer (siteRealJacobian T i) gF η)) := rfl

/-- Full Algorithm 1 sweep updating `T` sequentially along `schedule : List (Fin n)` using
state-space gradient oracle `gradF` and step-size rule `stepRule`. -/
noncomputable def ngdSweepUpdate {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (gradF : TTDecomposition n (fun _ ↦ 2) r ℂ → (Fin n → Fin 2) × Fin 2 → ℝ)
    (η : ℝ)
    (stepRule : TTDecomposition n (fun _ ↦ 2) r ℂ → Fin n → ℝ)
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    TTDecomposition n (fun _ ↦ 2) r ℂ :=
  (ngdSweepSchedule n).foldl
    (fun T i ↦ ngdSiteStep T i (gradF T) η (stepRule T i)) T₀

/-- **Monotone Descent of Algorithm 1 under Line Search**: whenever each single-site step in the
sweep does not increase the loss `L` (e.g., via exact or backtracking line search along a descent
direction), the full sweep update satisfies `L(T_{t+1}) ≤ L(T_t)`. -/
theorem loss_ngdSweepUpdate_le {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (L : TTDecomposition n (fun _ ↦ 2) r ℂ → ℝ)
    (gradF : TTDecomposition n (fun _ ↦ 2) r ℂ → (Fin n → Fin 2) × Fin 2 → ℝ)
    (η : ℝ)
    (stepRule : TTDecomposition n (fun _ ↦ 2) r ℂ → Fin n → ℝ)
    (hstep : ∀ (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n),
      L (ngdSiteStep T i (gradF T) η (stepRule T i)) ≤ L T)
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    L (ngdSweepUpdate gradF η stepRule T₀) ≤ L T₀ := by
  rw [ngdSweepUpdate]
  generalize ngdSweepSchedule n = sched
  induction sched generalizing T₀ with
  | nil => exact le_rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (hstep T₀ i)

end AlgorithmOne

end Papers.arxiv_2505_06419
