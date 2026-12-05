module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_06419.NaturalGradient

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Multilinear Scale Invariance of NGD and Equivalence with 1-Site DMRG

This module formalizes Appendices B and D of Xun Tang, Yuehaw Khoo, and Lexing Ying,
*Initialization and training of matrix product state probabilistic models* (`arXiv:2505.06419v1`):
1. **Appendix B (`\label{sec: multi-linearity induced vanishing gradient}`)**: scalar-scaled MPS
   family `scalarScaledMPS T₀ c` with product coordinate `x = ∏_{i=1}^n c_i`, proving that NGD
   on `c_i` with learning rate `α` induces the scale- and site-invariant update
   `x ↦ x - α * l'(x)` (`\label{eq: scalar TN dynamics}`), whereas standard GD on `c_i` induces
   `x ↦ x - α * (∏_{k ≠ i} c_k)^2 * l'(x)` with exponentially vanishing or exploding effective step
   size.
2. **Appendix D (`\label{appendix: NGD versus DMRG}`)**: left/right core orthonormality and mixed
   canonical form centered at site `i`, the exact mixed-canonical isometric displacement identity
   `‖q_{θ_t + δθ} - q_{θ_t}‖_F^2 = ‖δG_i‖_F^2`, equivalence between Algorithm 1 (`\label{alg:1}`)
   and 1-site DMRG (`\label{alg:1-site dmrg}`), exact state preservation under 2-site core merging
   (`mergeTwoSiteCore`, `\label{eqn: Merge step}`), and an explicit witness showing that
   non-variational Frobenius-norm truncation (`\label{eqn: DMRG truncation}`) in 2-site DMRG can
   strictly increase a smooth convex loss `L`.

## Main declarations

- `scalarScaledMPS`, `eval_scalarScaledMPS`, `mpsStateNormSq_scalarScaledMPS`,
  `scalarProd`, `scalarProdExcept`, `scalarNGDQuadObj`, `scalarNGDMinimizer`,
  `scalarNGD_induced_x_update`, `scalarGD_induced_x_update`: Appendix B multilinear scaling
  comparison between NGD and GD.
- `IsLeftOrthonormalCore`, `IsRightOrthonormalCore`, `IsMixedCanonicalAt`,
  `exists_entangled_isMixedCanonicalAt`, `mixedCanonical_state_disp_normSq_eq`,
  `transpose_siteRealJacobian_mul_self_of_mixedCanonical`,
  `dmrg1SiteStep_eq_ngdSiteStep_on_gauge`, `dmrg1SiteSweepUpdate`: Appendix D mixed-canonical
  isometry, entangled mixed-canonical witness, and equivalence of Algorithm 1 with 1-site DMRG
  (`\label{alg:1-site dmrg}`).
- `mergeTwoSiteCore`, `mergedModeDim`, `mergedBondRank`, `mergeTwoSiteIndexEquiv`,
  `mergeTwoSiteMPS`, `eval_mergeTwoSiteMPS`, `twoSiteTruncation_can_increase_loss`: Appendix D
  2-site DMRG merge identity (`q_{\tilde{\theta}_t} = q_{\theta_t}`) and non-variational optimal
  rank-1 Frobenius truncation counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.06419v1`):
- `\label{sec: multi-linearity induced vanishing gradient}` and `\label{eq: scalar TN dynamics}`
  (Appendix B, lines 537–566): `scalarScaledMPS`, `eval_scalarScaledMPS`,
  `mpsStateNormSq_scalarScaledMPS`, `scalarNGDQuadObj`, `scalarNGDMinimizer`,
  `scalarNGD_induced_x_update`, `scalarGD_induced_x_update`.
- `\label{appendix: NGD versus DMRG}` and `\label{alg:1-site dmrg}` (Appendix D, lines 610–679):
  `IsLeftOrthonormalCore`, `IsRightOrthonormalCore`, `IsMixedCanonicalAt`,
  `exists_entangled_isMixedCanonicalAt`, `mixedCanonical_state_disp_normSq_eq`,
  `transpose_siteRealJacobian_mul_self_of_mixedCanonical`,
  `dmrg1SiteStep_eq_ngdSiteStep_on_gauge`, `dmrg1SiteSweepUpdate`, `mergeTwoSiteCore`,
  `mergedModeDim`, `mergedBondRank`, `mergeTwoSiteIndexEquiv`, `mergeTwoSiteMPS`,
  `eval_mergeTwoSiteMPS`, `twoSiteTruncation_can_increase_loss`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators Matrix
open TensorTrain QuantumInformation

/-! ### 1. Appendix B: Multilinear scalar parameterization and NGD vs. GD dynamics -/

section MultilinearScaling

/-- Scalar-scaled MPS family `q_θ` with cores `(c_p * G_p)_{p=1}^n` (`\label{sec: multi-linearity
induced vanishing gradient}`, line 539). -/
def scalarScaledMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) (c : Fin n → ℝ) :
    TTDecomposition n (fun _ ↦ 2) r ℂ where
  cores p α s β := (c p : ℂ) * T₀.cores p α s β

/-- Total scalar product `x = ∏_{p=1}^n c_p`. -/
def scalarProd {n : ℕ} (c : Fin n → ℝ) : ℝ := ∏ p : Fin n, c p

/-- Leave-one-out scalar product `∏_{k ≠ i} c_k`. -/
def scalarProdExcept {n : ℕ} (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, c k

theorem scalarProd_eq_mul_scalarProdExcept {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    scalarProd c = c i * scalarProdExcept c i := by
  rw [scalarProd, scalarProdExcept, ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)]

theorem scalarProd_update {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    scalarProd (Function.update c i y) = y * scalarProdExcept c i := by
  rw [scalarProd_eq_mul_scalarProdExcept _ i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  exact Function.update_of_ne (Finset.ne_of_mem_erase hk) y c

private lemma prefixMat_scalarScaledMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) (c : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) (x : Fin n → Fin 2) :
    (scalarScaledMPS T₀ c).prefixMat k hk x =
      ((∏ q : Fin k, c ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩ : ℝ) : ℂ) •
        T₀.prefixMat k hk x := by
  induction k with
  | zero =>
    rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_smul]
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk)]
    have hslice : (scalarScaledMPS T₀ c).slice ⟨k, hk⟩ (x ⟨k, hk⟩) =
        (c ⟨k, hk⟩ : ℂ) • T₀.slice ⟨k, hk⟩ (x ⟨k, hk⟩) := by
      ext α β; simp [TTDecomposition.slice_apply, scalarScaledMPS]
    rw [hslice, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Fin.prod_univ_castSucc]
    rfl

/-- **Multilinear Homogeneity of `scalarScaledMPS`**: `(scalarScaledMPS T₀ c).eval x` depends on
`c` exclusively through the product `x_prod = ∏_{p=1}^n c_p`. -/
theorem eval_scalarScaledMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) (c : Fin n → ℝ) (x : Fin n → Fin 2) :
    (scalarScaledMPS T₀ c).eval x = ((scalarProd c : ℝ) : ℂ) * T₀.eval x := by
  rw [TTDecomposition.eval_def, TTDecomposition.eval_def,
    prefixMat_scalarScaledMPS T₀ c n le_rfl x, Matrix.smul_apply, smul_eq_mul, scalarProd]

/-- Squared Frobenius norm of `scalarScaledMPS T₀ c` equals `(∏ c_p)^2 * mpsStateNormSq T₀`
(reducing to `(∏ c_p)^2` under the paper's normalization `mpsStateNormSq T₀ = 1`). -/
theorem mpsStateNormSq_scalarScaledMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) (c : Fin n → ℝ) :
    mpsStateNormSq (scalarScaledMPS T₀ c) = (scalarProd c) ^ 2 * mpsStateNormSq T₀ := by
  rw [mpsStateNormSq_eq_sum_fin, mpsStateNormSq_eq_sum_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eval_scalarScaledMPS, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Squared state displacement induced by perturbing `c_i` by `δc` when `mpsStateNormSq T₀ = 1`
equals `(δx)^2` where `δx = δc * ∏_{k ≠ i} c_k` (Appendix B, line 548). -/
theorem scalarScaledMPS_disp_normSq {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) (hunit : mpsStateNormSq T₀ = 1)
    (c : Fin n → ℝ) (i : Fin n) (δc : ℝ) :
    (∑ x : Fin n → Fin 2,
      ‖(scalarScaledMPS T₀ (Function.update c i (c i + δc))).eval x -
        (scalarScaledMPS T₀ c).eval x‖ ^ 2) =
      (δc * scalarProdExcept c i) ^ 2 := by
  have hsum : (∑ x : Fin n → Fin 2,
      ‖(scalarScaledMPS T₀ (Function.update c i (c i + δc))).eval x -
        (scalarScaledMPS T₀ c).eval x‖ ^ 2) =
      (δc * scalarProdExcept c i) ^ 2 * mpsStateNormSq T₀ := by
    rw [mpsStateNormSq_eq_sum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_scalarScaledMPS, eval_scalarScaledMPS, scalarProd_update,
      scalarProd_eq_mul_scalarProdExcept c i]
    have hdiff : (((c i + δc) * scalarProdExcept c i : ℝ) : ℂ) * T₀.eval x -
        ((c i * scalarProdExcept c i : ℝ) : ℂ) * T₀.eval x =
        ((δc * scalarProdExcept c i : ℝ) : ℂ) * T₀.eval x := by
      push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, hunit, mul_one]

/-- Derivative of the composite scalar loss `y ↦ l (scalarProd (Function.update c i y))` at
`y = c i` equals `l'(scalarProd c) * ∏_{k ≠ i} c_k`. -/
theorem hasDerivAt_scalarLoss_coord {n : ℕ} {l : ℝ → ℝ} {l' : ℝ}
    {c : Fin n → ℝ} (i : Fin n)
    (hl : HasDerivAt l l' (scalarProd c)) :
    HasDerivAt (fun y ↦ l (scalarProd (Function.update c i y)))
      (l' * scalarProdExcept c i) (c i) := by
  have hlin : HasDerivAt (fun y ↦ y * scalarProdExcept c i) (1 * scalarProdExcept c i) (c i) :=
    (hasDerivAt_id (c i)).mul_const (scalarProdExcept c i)
  rw [one_mul] at hlin
  have hcomp := HasDerivAt.comp (c i)
    (by simpa [scalarProd_update, scalarProd_eq_mul_scalarProdExcept c i] using hl) hlin
  simpa [Function.comp_def, scalarProd_update] using hcomp

/-- Site-`i` NGD quadratic subproblem for the scalar-scaled MPS (`\label{eq: scalar TN dynamics}`,
line 550): `(l'(x) * p_{\neq i}) * δc + (1 / 2) * α⁻¹ * (δc * p_{\neq i})^2`. -/
noncomputable def scalarNGDQuadObj (l' pNotI α δc : ℝ) : ℝ :=
  l' * pNotI * δc + (1 / 2 : ℝ) * α⁻¹ * (δc * pNotI) ^ 2

/-- Closed-form NGD step `δc_i^⋆ = -α * l'(x) / p_{\neq i}` on coordinate `c_i`. -/
noncomputable def scalarNGDMinimizer (l' pNotI α : ℝ) : ℝ :=
  -α * l' / pNotI

theorem scalarNGDQuadObj_sub_minimizer_eq (l' pNotI α : ℝ)
    (hp : pNotI ≠ 0) (hα : α ≠ 0) (δc : ℝ) :
    scalarNGDQuadObj l' pNotI α δc -
      scalarNGDQuadObj l' pNotI α (scalarNGDMinimizer l' pNotI α) =
      (1 / 2 : ℝ) * α⁻¹ * ((δc - scalarNGDMinimizer l' pNotI α) * pNotI) ^ 2 := by
  dsimp only [scalarNGDQuadObj, scalarNGDMinimizer]
  field_simp [hp, hα]
  ring

theorem isMinOn_scalarNGDMinimizer (l' pNotI α : ℝ)
    (hp : pNotI ≠ 0) (hα : 0 < α) (δc : ℝ) :
    scalarNGDQuadObj l' pNotI α (scalarNGDMinimizer l' pNotI α) ≤
      scalarNGDQuadObj l' pNotI α δc := by
  have hdiff := scalarNGDQuadObj_sub_minimizer_eq l' pNotI α hp hα.ne' δc
  have hnn : 0 ≤ (1 / 2 : ℝ) * α⁻¹ * ((δc - scalarNGDMinimizer l' pNotI α) * pNotI) ^ 2 := by
    positivity
  linarith

/-- **Scale- and Site-Invariant Induced NGD Update (`\label{eq: scalar TN dynamics}`, Eq. (554))**:
performing NGD on `c_i` with learning rate `α` updates `x = ∏ c_k` to `x - α * l'(x)`,
independent of both site `i` and the surrounding factor `∏_{k ≠ i} c_k`. -/
theorem scalarNGD_induced_x_update {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (l' α : ℝ)
    (hp : scalarProdExcept c i ≠ 0) :
    let δc := scalarNGDMinimizer l' (scalarProdExcept c i) α
    scalarProd (Function.update c i (c i + δc)) = scalarProd c - α * l' := by
  dsimp only [scalarNGDMinimizer]
  rw [scalarProd_update, scalarProd_eq_mul_scalarProdExcept c i]
  field_simp [hp]
  ring

/-- **Exploding / Vanishing Effective Step Size under Standard GD (Eq. (561))**:
performing standard gradient descent `c_i ← c_i - α * (l'(x) * ∏_{k ≠ i} c_k)` updates
`x = ∏ c_k` to `x - α * (∏_{k ≠ i} c_k)^2 * l'(x)`. -/
theorem scalarGD_induced_x_update {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (l' α : ℝ) :
    let cGD := Function.update c i (c i - α * (l' * scalarProdExcept c i))
    scalarProd cGD = scalarProd c - α * (scalarProdExcept c i) ^ 2 * l' := by
  dsimp only
  rw [scalarProd_update, scalarProd_eq_mul_scalarProdExcept c i]
  ring

end MultilinearScaling

/-! ### 2. Appendix D: Mixed canonical form, 1-site DMRG equivalence, and 2-site DMRG merge -/

section MixedCanonicalAndDMRG

/-- Left-orthonormality of core `p`: `∑_{s ∈ Fin 2} G_p[:, s, :]ᴴ * G_p[:, s, :] = I`. -/
def IsLeftOrthonormalCore {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (p : Fin n) : Prop :=
  ∑ s : Fin 2, (T.slice p s)ᴴ * T.slice p s = 1

/-- Right-orthonormality of core `p`: `∑_{s ∈ Fin 2} G_p[:, s, :] * G_p[:, s, :]ᴴ = I`. -/
def IsRightOrthonormalCore {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (p : Fin n) : Prop :=
  ∑ s : Fin 2, T.slice p s * (T.slice p s)ᴴ = 1

/-- Mixed canonical form centered at site `i` (`\label{appendix: NGD versus DMRG}`, line 614):
all sites `p < i` are left-orthonormal and all sites `p > i` are right-orthonormal. -/
structure IsMixedCanonicalAt {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n) : Prop where
  left_ortho : ∀ p : Fin n, p < i → IsLeftOrthonormalCore T p
  right_ortho : ∀ p : Fin n, i < p → IsRightOrthonormalCore T p

private def prefixChainCplx {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    (k : ℕ) → (hk : k ≤ n) → (Fin k → Fin 2) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ n⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ
  | 0, _, _ => 1
  | k + 1, hk, w =>
    prefixChainCplx T k (Nat.le_of_succ_le hk) (Fin.init w) * T.slice ⟨k, hk⟩ (w (Fin.last k))

private lemma prefixChainCplx_eq_prefixMat {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (k : ℕ) (hk : k ≤ n) (z : Fin n → Fin 2) :
    prefixChainCplx T k hk (fun q : Fin k ↦ z ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) =
      T.prefixMat k hk z := by
  induction k with
  | zero => rw [prefixChainCplx, TTDecomposition.prefixMat_zero]
  | succ k ih =>
    rw [prefixChainCplx, TTDecomposition.prefixMat_succ, ← ih (Nat.le_of_succ_le hk)]; rfl

private lemma sum_prefixChainCplx_conjTranspose_mul_self {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (k : ℕ) (hk : k ≤ n)
    (hortho : ∀ p : Fin n, p.1 < k → IsLeftOrthonormalCore T p) :
    (∑ w : Fin k → Fin 2, (prefixChainCplx T k hk w)ᴴ * prefixChainCplx T k hk w) = 1 := by
  induction k with
  | zero =>
    have huniq : Unique (Fin 0 → Fin 2) := inferInstance
    rw [Fintype.sum_unique, prefixChainCplx, Matrix.conjTranspose_one, Matrix.one_mul]
  | succ k ih =>
    let e : (Fin 2 × (Fin k → Fin 2)) ≃ (Fin (k + 1) → Fin 2) := Fin.snocEquiv (fun _ ↦ Fin 2)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (s : Fin 2) (u : Fin k → Fin 2),
        (prefixChainCplx T (k + 1) hk (e (s, u)))ᴴ * prefixChainCplx T (k + 1) hk (e (s, u)) =
          (T.slice ⟨k, hk⟩ s)ᴴ *
            ((prefixChainCplx T k (Nat.le_of_succ_le hk) u)ᴴ *
              prefixChainCplx T k (Nat.le_of_succ_le hk) u) *
            T.slice ⟨k, hk⟩ s := fun s u ↦ by
      have hinit : Fin.init (e (s, u)) = u := @Fin.init_snoc k (fun _ ↦ Fin 2) s u
      have hlast : e (s, u) (Fin.last k) = s := @Fin.snoc_last k (fun _ ↦ Fin 2) s u
      rw [show prefixChainCplx T (k + 1) hk (e (s, u)) =
          prefixChainCplx T k (Nat.le_of_succ_le hk) (Fin.init (e (s, u))) *
            T.slice ⟨k, hk⟩ (e (s, u) (Fin.last k)) from rfl,
        hinit, hlast, Matrix.conjTranspose_mul,
        ← Matrix.mul_assoc ((T.slice ⟨k, hk⟩ s)ᴴ *
          (prefixChainCplx T k (Nat.le_of_succ_le hk) u)ᴴ)
          (prefixChainCplx T k (Nat.le_of_succ_le hk) u) (T.slice ⟨k, hk⟩ s)]
      congr 1
      exact Matrix.mul_assoc _ _ _
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ih (Nat.le_of_succ_le hk) (fun p hp ↦ hortho p (Nat.lt_succ_of_lt hp)),
      Matrix.mul_one]
    exact hortho ⟨k, hk⟩ (Nat.lt_succ_self k)

private def suffixChainCplx {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    (m : ℕ) → (k : ℕ) → (hkm : k + m = n) → (Fin m → Fin 2) →
      Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨n, Nat.lt_succ_self n⟩)) ℂ
  | 0, k, hkm, _ =>
    have hkn : k = n := by omega
    hkn ▸ (1 : Matrix (Fin (r ⟨n, Nat.lt_succ_self n⟩)) (Fin (r ⟨n, Nat.lt_succ_self n⟩)) ℂ)
  | m + 1, k, hkm, w =>
    T.slice ⟨k, by omega⟩ (w 0) * suffixChainCplx T m (k + 1) (by omega) (Fin.tail w)

private lemma suffixChainCplx_eq_suffixMat {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (m k : ℕ) (hkm : k + m = n) (z : Fin n → Fin 2) :
    suffixChainCplx T m k hkm (fun q : Fin m ↦ z ⟨k + q.1, by omega⟩) =
      T.suffixMat k (by omega) z := by
  induction m generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn; simp [suffixChainCplx, TTDecomposition.suffixMat_last]
  | succ m ih =>
    rw [suffixChainCplx, TTDecomposition.suffixMat_eq_slice_mul T k (by omega),
      ← ih (k + 1) (by omega)]
    congr 2
    funext q
    simp only [Fin.tail, Fin.succ]
    congr 1
    ext
    dsimp
    omega

private lemma sum_suffixChainCplx_mul_conjTranspose_self {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (m k : ℕ) (hkm : k + m = n)
    (hortho : ∀ p : Fin n, k ≤ p.1 → IsRightOrthonormalCore T p) :
    (∑ w : Fin m → Fin 2, suffixChainCplx T m k hkm w * (suffixChainCplx T m k hkm w)ᴴ) = 1 := by
  induction m generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    have huniq : Unique (Fin 0 → Fin 2) := inferInstance
    rw [Fintype.sum_unique, suffixChainCplx, Matrix.conjTranspose_one, Matrix.mul_one]
  | succ m ih =>
    let e : (Fin 2 × (Fin m → Fin 2)) ≃ (Fin (m + 1) → Fin 2) := Fin.consEquiv (fun _ ↦ Fin 2)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (s : Fin 2) (u : Fin m → Fin 2),
        suffixChainCplx T (m + 1) k hkm (e (s, u)) * (suffixChainCplx T (m + 1) k hkm (e (s, u)))ᴴ =
          T.slice ⟨k, by omega⟩ s *
            (suffixChainCplx T m (k + 1) (by omega) u *
              (suffixChainCplx T m (k + 1) (by omega) u)ᴴ) *
            (T.slice ⟨k, by omega⟩ s)ᴴ := fun s u ↦ by
      have h0 : e (s, u) 0 = s := @Fin.cons_zero m (fun _ ↦ Fin 2) s u
      have htail : Fin.tail (e (s, u)) = u := @Fin.tail_cons m (fun _ ↦ Fin 2) s u
      rw [show suffixChainCplx T (m + 1) k hkm (e (s, u)) =
          T.slice ⟨k, by omega⟩ (e (s, u) 0) *
            suffixChainCplx T m (k + 1) (by omega) (Fin.tail (e (s, u))) from rfl,
        h0, htail, Matrix.conjTranspose_mul,
        ← Matrix.mul_assoc (T.slice ⟨k, by omega⟩ s *
          suffixChainCplx T m (k + 1) (by omega) u)
          (suffixChainCplx T m (k + 1) (by omega) u)ᴴ (T.slice ⟨k, by omega⟩ s)ᴴ]
      congr 1
      exact Matrix.mul_assoc _ _ _
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ih (k + 1) (by omega) (fun p hp ↦ hortho p (by omega)), Matrix.mul_one]
    exact hortho ⟨k, by omega⟩ le_rfl

/-- Splitting `Fin n → Fin 2` at site `i : Fin n` into `(prefix : Fin i.1 → Fin 2,
site : Fin 2, suffix : Fin (n - (i.1 + 1)) → Fin 2)`. -/
private def splitConfigAt {n : ℕ} (i : Fin n) :
    ((Fin i.1 → Fin 2) × Fin 2 × (Fin (n - (i.1 + 1)) → Fin 2)) ≃ (Fin n → Fin 2) where
  toFun triple p :=
    if hlt : p.1 < i.1 then triple.1 ⟨p.1, hlt⟩
    else if heq : p.1 = i.1 then triple.2.1
    else triple.2.2 ⟨p.1 - (i.1 + 1), by omega⟩
  invFun x :=
    (fun q ↦ x ⟨q.1, Nat.lt_trans q.2 i.2⟩, x i, fun q ↦ x ⟨i.1 + 1 + q.1, by omega⟩)
  left_inv triple := by
    rcases triple with ⟨wL, s, wR⟩
    ext p
    · simp
    · simp
    · simp only [show ¬ (i.1 + 1 + p.1 < i.1) by omega, ↓reduceDIte,
        show ¬ (i.1 + 1 + p.1 = i.1) by omega]
      congr 1; ext; simp
  right_inv x := by
    funext p
    by_cases hlt : p.1 < i.1
    · simp [hlt]
    · by_cases heq : p.1 = i.1
      · have hpi : p = i := Fin.ext heq
        simp [hpi]
      · simp only [hlt, heq, ↓reduceDIte]
        congr 1; ext; dsimp; omega

/-- **Mixed-Canonical Isometry (`Eq. (619)`)**: when `T` is in mixed canonical form centered at
site `i` with unit boundary ranks `r 0 = 1` and `r (Fin.last n) = 1`, the squared Frobenius state
displacement `‖q_{T + δG_i} - q_T‖_F^2` equals the squared Frobenius core norm `‖δG_i‖_F^2`. -/
theorem mixedCanonical_state_disp_normSq_eq {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hr0 : r 0 = 1) (hrn : r (Fin.last n) = 1)
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (hcan : IsMixedCanonicalAt T i)
    (δG : Fin (r i.castSucc) → Fin 2 → Fin (r i.succ) → ℂ) :
    have : NeZero (r 0) := ⟨by omega⟩
    have : NeZero (r (Fin.last n)) := ⟨by omega⟩
    (∑ x : Fin n → Fin 2, ‖(addSingleSiteCore T i δG).eval x - T.eval x‖ ^ 2) =
      ∑ α : Fin (r i.castSucc), ∑ s : Fin 2, ∑ β : Fin (r i.succ), ‖δG α s β‖ ^ 2 := by
  have : NeZero (r 0) := ⟨by omega⟩
  have : NeZero (r (Fin.last n)) := ⟨by omega⟩
  have hr0' : r ⟨0, Nat.zero_lt_succ n⟩ = 1 := hr0
  have hrn' : r ⟨n, Nat.lt_succ_self n⟩ = 1 := hrn
  dsimp only
  have hP_orth := sum_prefixChainCplx_conjTranspose_mul_self T i.1 i.2.le
    (fun p hp ↦ hcan.left_ortho p (Fin.mk_lt_mk.mpr hp))
  have hS_orth := sum_suffixChainCplx_mul_conjTranspose_self T (n - (i.1 + 1)) (i.1 + 1)
    (by omega) (fun p hp ↦ hcan.right_ortho p (Fin.mk_lt_mk.mpr (Nat.lt_of_succ_le hp)))
  set P : (Fin i.1 → Fin 2) → Fin (r i.castSucc) → ℂ := fun wL α ↦
    prefixChainCplx T i.1 i.2.le wL ⟨0, by omega⟩ α
  set S : (Fin (n - (i.1 + 1)) → Fin 2) → Fin (r i.succ) → ℂ := fun wR β ↦
    suffixChainCplx T (n - (i.1 + 1)) (i.1 + 1) (by omega) wR β ⟨0, by omega⟩
  rw [← (splitConfigAt i).sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (wL : Fin i.1 → Fin 2) (s : Fin 2) (wR : Fin (n - (i.1 + 1)) → Fin 2),
      ((‖(addSingleSiteCore T i δG).eval (splitConfigAt i (wL, s, wR)) -
        T.eval (splitConfigAt i (wL, s, wR))‖ ^ 2 : ℝ) : ℂ) =
      ∑ α, ∑ α', ∑ β, ∑ β',
        (star (P wL α') * P wL α) * (S wR β * star (S wR β')) *
          (star (δG α' s β') * δG α s β) := by
    intro wL s wR
    rw [eval_addSingleSiteCore, add_sub_cancel_left]
    have hx_i : splitConfigAt i (wL, s, wR) i = s := by simp [splitConfigAt]
    have hP_eq : ∀ α : Fin (r i.castSucc),
        T.prefixMat i.1 i.2.le (splitConfigAt i (wL, s, wR)) ⟨0, by omega⟩ α =
          P wL α := fun α ↦ by
      dsimp only [P]; rw [← prefixChainCplx_eq_prefixMat]
      congr 2; funext q; simp only [splitConfigAt, Equiv.coe_fn_mk, q.2, ↓reduceDIte]
    have hS_last : ∀ β : Fin (r i.succ),
        T.suffixMat (i.1 + 1) i.2 (splitConfigAt i (wL, s, wR)) β
          ⟨0, NeZero.pos (r (Fin.last n))⟩ = S wR β := fun β ↦ by
      dsimp only [S]
      have hS_eq : T.suffixMat (i.1 + 1) i.2 (splitConfigAt i (wL, s, wR)) =
          suffixChainCplx T (n - (i.1 + 1)) (i.1 + 1) (by omega) wR := by
        rw [← suffixChainCplx_eq_suffixMat T (n - (i.1 + 1)) (i.1 + 1) (by omega)]
        congr 1; funext q
        simp only [splitConfigAt, Equiv.coe_fn_mk, show ¬ (i.1 + 1 + q.1 < i.1) by omega,
          ↓reduceDIte, show ¬ (i.1 + 1 + q.1 = i.1) by omega]
        congr 1; ext; dsimp; omega
      rw [hS_eq]
    have h0_eq : (⟨0, NeZero.pos (r 0)⟩ : Fin (r ⟨0, Nat.zero_lt_succ n⟩)) = ⟨0, by omega⟩ := rfl
    simp_rw [h0_eq, hx_i, hP_eq, hS_last]
    have hsq_cplx : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq]; apply Complex.ext <;> simp [Complex.normSq_apply]; ring
    rw [hsq_cplx, map_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
    simp only [Complex.star_def, RingHom.map_mul]; ring
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum, hterm]
  have hP_entry : ∀ α' α : Fin (r i.castSucc),
      (∑ wL, star (P wL α') * P wL α) = if α' = α then 1 else 0 := fun α' α ↦ by
    have h0_uniq : ∀ u : Fin (r ⟨0, Nat.zero_lt_succ n⟩), u = ⟨0, by omega⟩ := fun u ↦
      Fin.ext (Nat.lt_one_iff.mp (by have hu := u.2; omega))
    have hentry := congr_fun (congr_fun hP_orth α') α
    rw [Matrix.sum_apply, Matrix.one_apply] at hentry
    refine Eq.trans (Finset.sum_congr rfl fun wL _ ↦ ?_) hentry
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩ (fun u _ hu ↦ absurd (h0_uniq u) hu)
      (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.conjTranspose_apply]
  have hS_entry : ∀ β β' : Fin (r i.succ),
      (∑ wR, S wR β * star (S wR β')) = if β = β' then 1 else 0 := fun β β' ↦ by
    have hn_uniq : ∀ u : Fin (r ⟨n, Nat.lt_succ_self n⟩), u = ⟨0, by omega⟩ := fun u ↦
      Fin.ext (Nat.lt_one_iff.mp (by have hu := u.2; omega))
    have hentry := congr_fun (congr_fun hS_orth β) β'
    rw [Matrix.sum_apply, Matrix.one_apply] at hentry
    refine Eq.trans (Finset.sum_congr rfl fun wR _ ↦ ?_) hentry
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩ (fun u _ hu ↦ absurd (hn_uniq u) hu)
      (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.conjTranspose_apply]
  calc
    (∑ wL, ∑ s, ∑ wR, ∑ α, ∑ α', ∑ β, ∑ β',
      (star (P wL α') * P wL α) * (S wR β * star (S wR β')) * (star (δG α' s β') * δG α s β))
      = ∑ s, ∑ α, ∑ α', ∑ β, ∑ β',
          (if α' = α then (1 : ℂ) else 0) * (if β = β' then (1 : ℂ) else 0) *
            (star (δG α' s β') * δG α s β) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hwR : ∀ wL,
              (∑ wR, ∑ α, ∑ α', ∑ β, ∑ β',
                (star (P wL α') * P wL α) * (S wR β * star (S wR β')) *
                  (star (δG α' s β') * δG α s β)) =
              ∑ α, ∑ α', ∑ β, ∑ β', ∑ wR,
                (star (P wL α') * P wL α) * (S wR β * star (S wR β')) *
                  (star (δG α' s β') * δG α s β) := fun wL ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
          rw [Finset.sum_congr rfl fun wL _ ↦ hwR wL, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β' _ ↦ ?_
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp only [hS_entry, ← Finset.sum_mul, hP_entry]
    _ = ∑ α : Fin (r i.castSucc), ∑ s : Fin 2, ∑ β : Fin (r i.succ),
          ((‖δG α s β‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, ← Complex.normSq_eq_norm_sq]
          apply Complex.ext <;> simp [Complex.normSq_apply]; ring

/-- In mixed canonical form centered at `i`, the real Jacobian `M = siteRealJacobian T i` is
column-orthonormal: `Mᵀ * M = 1`. -/
theorem transpose_siteRealJacobian_mul_self_of_mixedCanonical {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hr0 : r 0 = 1) (hrn : r (Fin.last n) = 1)
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (hcan : IsMixedCanonicalAt T i) :
    have : NeZero (r 0) := ⟨by omega⟩
    have : NeZero (r (Fin.last n)) := ⟨by omega⟩
    (siteRealJacobian T i)ᵀ * siteRealJacobian T i = 1 := by
  have : NeZero (r 0) := ⟨by omega⟩
  have : NeZero (r (Fin.last n)) := ⟨by omega⟩
  set M := siteRealJacobian T i
  have hnorm : ∀ v : CoreParamIdx r i → ℝ,
      dotProduct (M.mulVec v) (M.mulVec v) = dotProduct v v := by
    intro v
    have hdisp := mixedCanonical_state_disp_normSq_eq hr0 hrn T i hcan (unflattenCorePerturb i v)
    have h1 : dotProduct (M.mulVec v) (M.mulVec v) =
        ∑ x : Fin n → Fin 2,
          ‖(addSingleSiteCore T i (unflattenCorePerturb i v)).eval x - T.eval x‖ ^ 2 := by
      have hvec : M.mulVec v =
          flattenCplxState
            (fun x ↦ (addSingleSiteCore T i (unflattenCorePerturb i v)).eval x - T.eval x) := by
        rw [flattenCplxState_sub, flattenCplxState_addSingleSiteCore_sub,
          flattenCorePerturb_unflattenCorePerturb]
      rw [hvec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hpair := sum_sq_cplxToRealPair
        ((addSingleSiteCore T i (unflattenCorePerturb i v)).eval x - T.eval x)
      simp only [sq] at hpair
      rw [sq]
      exact hpair
    have h2 : dotProduct v v =
        ∑ α : Fin (r i.castSucc), ∑ s : Fin 2, ∑ β : Fin (r i.succ),
          ‖unflattenCorePerturb i v α s β‖ ^ 2 := by
      rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      simpa only [sq] using sum_sq_unflattenCorePerturb i v α s β
    rw [h1, hdisp, h2]
  ext a b
  have hpol : dotProduct (M.mulVec (Pi.single a 1 + Pi.single b 1))
      (M.mulVec (Pi.single a 1 + Pi.single b 1)) =
      dotProduct (Pi.single a 1 + Pi.single b 1) (Pi.single a 1 + Pi.single b 1) :=
    hnorm _
  have ha := hnorm (Pi.single a 1)
  have hb := hnorm (Pi.single b 1)
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (M.mulVec (Pi.single b 1)) (M.mulVec (Pi.single a 1)), ha, hb] at hpol
  rw [add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (Pi.single b 1) (Pi.single a 1)] at hpol
  have hdot_lhs : dotProduct (M.mulVec (Pi.single a 1)) (M.mulVec (Pi.single b 1)) =
      (Mᵀ * M) a b := by
    rw [Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun xc _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdot_rhs : dotProduct (Pi.single a (1 : ℝ)) (Pi.single b 1) = (1 : Matrix _ _ ℝ) a b := by
    rw [Matrix.one_apply, dotProduct]
    by_cases hab : a = b
    · subst hab; simp [Pi.single_apply]
    · simp [hab, Ne.symm hab, Pi.single_apply]
  linarith

/-- **Equivalence of Algorithm 1 (NGD) and Algorithm 2 (1-site DMRG, `\label{alg:1-site dmrg}`)**:
when `T` is in mixed canonical form centered at site `i`, the NGD step `ngdSiteStep T i gF η 1`
equals the plain Euclidean gradient step `G_i ← G_i - η⁻¹ ∇_{G_i} L` of 1-site DMRG. -/
theorem dmrg1SiteStep_eq_ngdSiteStep_on_gauge {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hr0 : r 0 = 1) (hrn : r (Fin.last n) = 1)
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : Fin n)
    (hcan : IsMixedCanonicalAt T i)
    (gF : (Fin n → Fin 2) × Fin 2 → ℝ) (η : ℝ) :
    have : NeZero (r 0) := ⟨by omega⟩
    have : NeZero (r (Fin.last n)) := ⟨by omega⟩
    let gradGi := (siteRealJacobian T i)ᵀ.mulVec gF
    addSingleSiteCore T i (unflattenCorePerturb i ((-η⁻¹) • gradGi)) =
      ngdSiteStep T i gF η 1 := by
  intro _h0 _hn
  dsimp only
  have horth := transpose_siteRealJacobian_mul_self_of_mixedCanonical hr0 hrn T i hcan
  have hdet : IsUnit ((siteRealJacobian T i)ᵀ * siteRealJacobian T i).det := by
    rw [horth, Matrix.det_one]; exact isUnit_one
  have hmin := (prop_projected_gradient_flow_of_isUnit (siteRealJacobian T i) gF η hdet).1
  have hinv1 : (1 : Matrix (CoreParamIdx r i) (CoreParamIdx r i) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [horth, hinv1, Matrix.one_mul] at hmin
  rw [ngdSiteStep_def, one_smul, hmin]

/-- Algorithm 2 (`\label{alg:1-site dmrg}`): forward-and-backward 1-site DMRG sweep using gauge
canonicalization `canonicalizeAt T i` followed by the Euclidean gradient step
`G_i ← G_i - η⁻¹ ∇_{G_i} L`. -/
noncomputable def dmrg1SiteSweepUpdate {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (canonicalizeAt : TTDecomposition n (fun _ ↦ 2) r ℂ → Fin n →
      TTDecomposition n (fun _ ↦ 2) r ℂ)
    (gradF : TTDecomposition n (fun _ ↦ 2) r ℂ → (Fin n → Fin 2) × Fin 2 → ℝ)
    (η : ℝ)
    (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    TTDecomposition n (fun _ ↦ 2) r ℂ :=
  (ngdSweepSchedule n).foldl (fun T i ↦
    let T' := canonicalizeAt T i
    let gradGi := (siteRealJacobian T' i)ᵀ.mulVec (gradF T')
    addSingleSiteCore T' i (unflattenCorePerturb i ((-η⁻¹) • gradGi))) T₀

/-- **Full-Sweep Equivalence of Algorithm 2 (1-site DMRG) and Gauge-Canonicalized NGD**:
if `canonicalizeAt T i` produces a mixed canonical form centered at `i`, then `dmrg1SiteSweepUpdate`
coincides step-by-step with `ngdSiteStep · i (gradF ·) η 1` applied to `canonicalizeAt T i`. -/
theorem dmrg1SiteSweepUpdate_eq_canonicalized_ngd {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hr0 : r 0 = 1) (hrn : r (Fin.last n) = 1)
    (canonicalizeAt : TTDecomposition n (fun _ ↦ 2) r ℂ → Fin n →
      TTDecomposition n (fun _ ↦ 2) r ℂ)
    (hcan : ∀ T i, IsMixedCanonicalAt (canonicalizeAt T i) i)
    (gradF : TTDecomposition n (fun _ ↦ 2) r ℂ → (Fin n → Fin 2) × Fin 2 → ℝ)
    (η : ℝ) (T₀ : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    have : NeZero (r 0) := ⟨by omega⟩
    have : NeZero (r (Fin.last n)) := ⟨by omega⟩
    dmrg1SiteSweepUpdate canonicalizeAt gradF η T₀ =
      (ngdSweepSchedule n).foldl
        (fun T i ↦ ngdSiteStep (canonicalizeAt T i) i (gradF (canonicalizeAt T i)) η 1) T₀ := by
  have : NeZero (r 0) := ⟨by omega⟩
  have : NeZero (r (Fin.last n)) := ⟨by omega⟩
  dsimp only [dmrg1SiteSweepUpdate]
  generalize ngdSweepSchedule n = sched
  induction sched generalizing T₀ with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [dmrg1SiteStep_eq_ngdSiteStep_on_gauge hr0 hrn (canonicalizeAt T₀ i) i (hcan T₀ i)]
    exact ih _

/-- Two-site core merging (`\label{eqn: Merge step}`, line 658): contracts cores `i` and `i + 1`
over their shared bond index `γ : Fin (r ⟨i + 1, ...⟩)` to form a single merged core
`G_{i,i+1}(α, (s_i, s_{i+1}), β) = ∑_γ G_i(α, s_i, γ) * G_{i+1}(γ, s_{i+1}, β)`. -/
def mergeTwoSiteCore {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : ℕ) (hi : i + 1 < n)
    (α : Fin (r ⟨i, by omega⟩)) (s : Fin 2 × Fin 2) (β : Fin (r ⟨i + 2, by omega⟩)) : ℂ :=
  ∑ γ : Fin (r ⟨i + 1, by omega⟩),
    T.cores ⟨i, by omega⟩ α s.1 γ * T.cores ⟨i + 1, hi⟩ γ s.2 β

/-- **Exact State Preservation under 2-Site Merging (`Eq. (664)`)**: replacing adjacent slices
`T.slice ⟨i, _⟩ x_i * T.slice ⟨i + 1, _⟩ x_{i+1}` with the merged 2-site slice
`G_{i,i+1}[:, (x_i, x_{i+1}), :]` leaves the contracted MPS amplitude `T.eval x` invariant. -/
theorem eval_eq_merged_prefix_suffix {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : ℕ) (hi : i + 1 < n) (x : Fin n → Fin 2) :
    let mergedSlice : Matrix (Fin (r ⟨i, by omega⟩)) (Fin (r ⟨i + 2, by omega⟩)) ℂ :=
      Matrix.of (fun (α : Fin (r ⟨i, by omega⟩)) (β : Fin (r ⟨i + 2, by omega⟩)) ↦
        mergeTwoSiteCore T i hi α (x ⟨i, by omega⟩, x ⟨i + 1, hi⟩) β)
    T.eval x =
      ((T.prefixMat i (by omega) x * mergedSlice) * T.suffixMat (i + 2) hi x)
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last n))⟩ := by
  intro mergedSlice
  dsimp only [mergedSlice]
  rw [TTDecomposition.eval_eq_sum_prefix_slice_suffix T ⟨i, by omega⟩ x]
  simp only [TTDecomposition.suffixMat_eq_slice_mul T (i + 1) hi x, Matrix.mul_apply,
    TTDecomposition.slice_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  simp only [mergeTwoSiteCore, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro γ _
  ring

/-- Mode dimensions of the `(n - 1)`-site MPS obtained by merging sites `i` and `i + 1`:
dimension `4` (`Fin 2 × Fin 2 ≃ Fin 4`) at site `i` and `2` at all other sites. -/
def mergedModeDim (n i : ℕ) (p : Fin (n - 1)) : ℕ :=
  if p.1 = i then 4 else 2

theorem mergedModeDim_def (n i : ℕ) (p : Fin (n - 1)) :
    mergedModeDim n i p = if p.1 = i then 4 else 2 := rfl

/-- Bond-rank profile of the `(n - 1)`-site merged MPS at `(i, i + 1)`, omitting the contracted
shared bond `r ⟨i + 1, ...⟩`. -/
def mergedBondRank {n : ℕ} (r : Fin (n + 1) → ℕ) (i : ℕ) (hi : i + 1 < n)
    (k : Fin (n - 1 + 1)) : ℕ :=
  if k.1 ≤ i then r ⟨k.1, by omega⟩ else r ⟨k.1 + 1, by omega⟩

theorem mergedBondRank_def {n : ℕ} (r : Fin (n + 1) → ℕ) (i : ℕ) (hi : i + 1 < n)
    (k : Fin (n - 1 + 1)) :
    mergedBondRank r i hi k =
      if k.1 ≤ i then r ⟨k.1, by omega⟩ else r ⟨k.1 + 1, by omega⟩ := rfl

@[simp] theorem mergedBondRank_zero {n : ℕ} (r : Fin (n + 1) → ℕ) (i : ℕ) (hi : i + 1 < n) :
    mergedBondRank r i hi 0 = r 0 := by simp [mergedBondRank]

@[simp] theorem mergedBondRank_last {n : ℕ} (r : Fin (n + 1) → ℕ) (i : ℕ) (hi : i + 1 < n) :
    mergedBondRank r i hi (Fin.last (n - 1)) = r (Fin.last n) := by
  simp only [mergedBondRank, Fin.val_last, show ¬ (n - 1 ≤ i) by omega, ↓reduceIte]
  congr 1; ext; dsimp; omega

/-- Left boundary `NeZero` instance for `mergedBondRank`. -/
instance instNeZeroMergedBondRankZero {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    (i : ℕ) (hi : i + 1 < n) : NeZero (mergedBondRank r i hi 0) :=
  ⟨by rw [mergedBondRank_zero]; exact NeZero.ne (r 0)⟩

/-- Right boundary `NeZero` instance for `mergedBondRank`. -/
instance instNeZeroMergedBondRankLast {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r (Fin.last n))]
    (i : ℕ) (hi : i + 1 < n) : NeZero (mergedBondRank r i hi (Fin.last (n - 1))) :=
  ⟨by rw [mergedBondRank_last]; exact NeZero.ne (r (Fin.last n))⟩

/-- Canonical bijection between `n`-qubit configurations `Fin n → Fin 2` and configurations of the
`(n - 1)`-site merged MPS with mode dimensions `mergedModeDim n i`, encoding `(x_i, x_{i + 1})`
via `finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4`. -/
def mergeTwoSiteIndexEquiv (n i : ℕ) (hi : i + 1 < n) :
    (Fin n → Fin 2) ≃ ((p : Fin (n - 1)) → Fin (mergedModeDim n i p)) :=
  let e22 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let f : (Fin n → Fin 2) → (p : Fin (n - 1)) → Fin (mergedModeDim n i p) := fun x p ↦
    if hp : p.1 < i then
      Fin.cast (by simp [mergedModeDim, hp.ne]) (x ⟨p.1, by omega⟩)
    else if heq : p.1 = i then
      Fin.cast (by simp [mergedModeDim, heq]) (e22 (x ⟨i, by omega⟩, x ⟨i + 1, hi⟩))
    else
      Fin.cast (by simp [mergedModeDim, show p.1 ≠ i by omega]) (x ⟨p.1 + 1, by omega⟩)
  let g : ((p : Fin (n - 1)) → Fin (mergedModeDim n i p)) → Fin n → Fin 2 := fun y q ↦
    if hq : q.1 < i then
      Fin.cast (by simp [mergedModeDim, hq.ne]) (y ⟨q.1, by omega⟩)
    else if hq0 : q.1 = i then
      (e22.symm (Fin.cast (by simp [mergedModeDim]) (y ⟨i, by omega⟩))).1
    else if hq1 : q.1 = i + 1 then
      (e22.symm (Fin.cast (by simp [mergedModeDim]) (y ⟨i, by omega⟩))).2
    else
      Fin.cast (by simp [mergedModeDim, show q.1 - 1 ≠ i by omega]) (y ⟨q.1 - 1, by omega⟩)
  { toFun := f
    invFun := g
    left_inv := fun x ↦ funext fun q ↦ by
      dsimp only [f, g]
      by_cases hq : q.1 < i
      · simp only [hq, ↓reduceDIte]; apply Fin.ext; simp
      · by_cases hq0 : q.1 = i
        · simp only [hq0, lt_irrefl, ↓reduceDIte]
          rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
          exact congr_arg x (Fin.ext hq0.symm)
        · by_cases hq1 : q.1 = i + 1
          · simp only [hq1, show ¬ (i + 1 < i) by omega, show ¬ (i + 1 = i) by omega,
              lt_irrefl, ↓reduceDIte]
            rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            exact congr_arg x (Fin.ext hq1.symm)
          · simp only [hq, hq0, hq1, show ¬ (q.1 - 1 < i) by omega,
              show ¬ (q.1 - 1 = i) by omega, ↓reduceDIte]
            apply Fin.ext; simp only [Fin.val_cast]
            exact congr_arg Fin.val (congr_arg x (Fin.ext (by dsimp; omega)))
    right_inv := fun y ↦ funext fun p ↦ by
      dsimp only [f, g]
      by_cases hp : p.1 < i
      · simp only [hp, ↓reduceDIte]; apply Fin.ext; simp
      · by_cases heq : p.1 = i
        · simp only [heq, lt_irrefl, show ¬ (i + 1 < i) by omega,
            show ¬ (i + 1 = i) by omega, ↓reduceDIte, Prod.mk.eta, Equiv.apply_symm_apply]
          apply Fin.ext; simp only [Fin.val_cast]
          exact congr_arg (fun u ↦ (y u).1) (Fin.ext heq.symm)
        · simp only [hp, heq, show ¬ (p.1 + 1 < i) by omega, show ¬ (p.1 + 1 = i) by omega,
            show ¬ (p.1 + 1 = i + 1) by omega, ↓reduceDIte]
          apply Fin.ext; simp }

/-- Bundled `(n - 1)`-site merged MPS obtained from `T` by contracting neighboring cores `i` and
`i + 1` via `mergeTwoSiteCore` and encoding `(x_i, x_{i + 1})` via `finProdFinEquiv`. -/
def mergeTwoSiteMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : ℕ) (hi : i + 1 < n) :
    TTDecomposition (n - 1) (mergedModeDim n i) (mergedBondRank r i hi) ℂ where
  cores p α s β :=
    if hp : p.1 < i then
      T.cores ⟨p.1, by omega⟩
        (Fin.cast (by simp [mergedBondRank, le_of_lt hp]) α)
        (Fin.cast (by simp [mergedModeDim, hp.ne]) s)
        (Fin.cast (by simp [mergedBondRank, show p.1 + 1 ≤ i by omega]) β)
    else if heq : p.1 = i then
      mergeTwoSiteCore T i hi
        (Fin.cast (by simp [mergedBondRank, heq]) α)
        ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm
          (Fin.cast (by simp [mergedModeDim, heq]) s))
        (Fin.cast (by simp [mergedBondRank, heq]) β)
    else
      T.cores ⟨p.1 + 1, by omega⟩
        (Fin.cast (by simp [mergedBondRank, show ¬ (p.1 ≤ i) by omega]) α)
        (Fin.cast (by simp [mergedModeDim, heq]) s)
        (Fin.cast (by simp [mergedBondRank, show ¬ (p.1 + 1 ≤ i) by omega]) β)

/-- **Exact State Preservation of Bundled `mergeTwoSiteMPS`**: the `(n - 1)`-site merged MPS
`mergeTwoSiteMPS T i hi` evaluates identically to `T` under `mergeTwoSiteIndexEquiv`. -/
theorem eval_mergeTwoSiteMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (i : ℕ) (hi : i + 1 < n) (x : Fin n → Fin 2) :
    (mergeTwoSiteMPS T i hi).eval (mergeTwoSiteIndexEquiv n i hi x) = T.eval x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hcores_congr : ∀ {q₁ q₂ : Fin (m + 2)} (_ : q₁ = q₂)
      {a₁ : Fin (r q₁.castSucc)} {a₂ : Fin (r q₂.castSucc)} (_ : a₁.1 = a₂.1)
      {s₁ s₂ : Fin 2} (_ : s₁.1 = s₂.1)
      {b₁ : Fin (r q₁.succ)} {b₂ : Fin (r q₂.succ)} (_ : b₁.1 = b₂.1),
      T.cores q₁ a₁ s₁ b₁ = T.cores q₂ a₂ s₂ b₂ := by
    rintro q _ rfl a₁ a₂ ha s₁ s₂ hs b₁ b₂ hb; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]
  set T' := mergeTwoSiteMPS T i hi
  set y := mergeTwoSiteIndexEquiv (m + 2) i hi x
  have hleft : ∀ (k : ℕ) (hki : k ≤ i)
      (α₀ : Fin (mergedBondRank r i hi ⟨0, by omega⟩))
      (β : Fin (mergedBondRank r i hi ⟨k, by omega⟩)),
      T'.prefixMat k (by omega) y α₀ β =
        T.prefixMat k (by omega) x
          ⟨α₀.1, by simpa [mergedBondRank] using α₀.2⟩
          ⟨β.1, by simpa [mergedBondRank, hki] using β.2⟩ := by
    intro k hki; induction k with
    | zero =>
      intro α₀ β
      rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero,
        Matrix.one_apply, Matrix.one_apply]
      simp only [Fin.ext_iff]
    | succ k ih =>
      intro α₀ β
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      have hrk : mergedBondRank r i hi ⟨k, by omega⟩ = r ⟨k, by omega⟩ := by
        simp [mergedBondRank, show k ≤ i by omega]
      refine Fintype.sum_equiv (finCongr hrk) _ _ fun γ ↦ ?_
      rw [ih (by omega) α₀ γ, TTDecomposition.slice_apply, TTDecomposition.slice_apply]
      congr 1
      have hlt : (⟨k, by omega⟩ : Fin (m + 1)).1 < i := by dsimp; omega
      dsimp only [T', mergeTwoSiteMPS]; simp only [hlt, ↓reduceDIte]
      refine hcores_congr rfl rfl ?_ rfl
      dsimp only [y, mergeTwoSiteIndexEquiv, Equiv.coe_fn_mk]
      simp only [show (⟨k, by omega⟩ : Fin (m + 2 - 1)).1 < i by dsimp; omega, ↓reduceDIte,
        Fin.val_cast]
  have hright : ∀ (k : ℕ) (hik : i < k) (hkm : k ≤ m + 1)
      (α₀ : Fin (mergedBondRank r i hi ⟨0, by omega⟩))
      (β : Fin (mergedBondRank r i hi ⟨k, by omega⟩)),
      T'.prefixMat k hkm y α₀ β =
        T.prefixMat (k + 1) (Nat.succ_le_succ hkm) x
          ⟨α₀.1, by simpa [mergedBondRank] using α₀.2⟩
          ⟨β.1, by simpa [mergedBondRank, show ¬ (k ≤ i) by omega] using β.2⟩ := by
    intro k hik hkm; induction k with
    | zero => omega
    | succ k ih =>
      intro α₀ β
      by_cases hki : k = i
      · subst hki
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
          TTDecomposition.prefixMat_succ, Matrix.mul_apply]
        simp_rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
        have hri : mergedBondRank r k hi ⟨k, by omega⟩ = r ⟨k, by omega⟩ := by
          simp [mergedBondRank]
        have hlhs : (∑ α : Fin (mergedBondRank r k hi ⟨k, by omega⟩),
            T'.prefixMat k (by omega) y α₀ α * T'.slice ⟨k, by omega⟩ (y ⟨k, by omega⟩) α β) =
          ∑ α' : Fin (r ⟨k, by omega⟩), ∑ γ : Fin (r ⟨k + 1, by omega⟩),
            T.prefixMat k (by omega) x
              ⟨α₀.1, by simpa [mergedBondRank] using α₀.2⟩ α' *
              (T.cores ⟨k, by omega⟩ α' (x ⟨k, by omega⟩) γ *
                T.cores ⟨k + 1, hi⟩ γ (x ⟨k + 1, hi⟩)
                  ⟨β.1, by simpa [mergedBondRank, show ¬ (k + 1 ≤ k) by omega] using β.2⟩) := by
          refine Fintype.sum_equiv (finCongr hri) _ _ fun α ↦ ?_
          rw [hleft k le_rfl α₀ α, TTDecomposition.slice_apply]
          have hcore : T'.cores ⟨k, by omega⟩ α (y ⟨k, by omega⟩) β =
              mergeTwoSiteCore T k hi ⟨α.1, Nat.lt_of_lt_of_eq α.2 hri⟩
                (x ⟨k, by omega⟩, x ⟨k + 1, hi⟩)
                ⟨β.1, by simpa [mergedBondRank, show ¬ (k + 1 ≤ k) by omega] using β.2⟩ := by
            dsimp only [T', mergeTwoSiteMPS, y, mergeTwoSiteIndexEquiv, Equiv.coe_fn_mk]
            simp only [lt_irrefl, ↓reduceDIte]
            rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
            rfl
          rw [hcore, mergeTwoSiteCore, Finset.mul_sum]; rfl
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; simp only [TTDecomposition.slice_apply]
      · have hik' : i < k := by omega
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
          TTDecomposition.prefixMat_succ, Matrix.mul_apply]
        have hrk : mergedBondRank r i hi ⟨k, by omega⟩ = r ⟨k + 1, by omega⟩ := by
          simp [mergedBondRank, show ¬ (k ≤ i) by omega]
        refine Fintype.sum_equiv (finCongr hrk) _ _ fun γ ↦ ?_
        rw [ih hik' (Nat.le_of_succ_le hkm) α₀ γ,
          TTDecomposition.slice_apply, TTDecomposition.slice_apply]
        congr 1
        have hnot_lt : ¬ ((⟨k, by omega⟩ : Fin (m + 1)).1 < i) := by dsimp; omega
        have hne_i : (⟨k, by omega⟩ : Fin (m + 1)).1 ≠ i := hki
        dsimp only [T', mergeTwoSiteMPS]; simp only [hnot_lt, hne_i, ↓reduceDIte]
        refine hcores_congr rfl rfl ?_ rfl
        dsimp only [y, mergeTwoSiteIndexEquiv, Equiv.coe_fn_mk]
        simp only [show ¬ ((⟨k, hkm⟩ : Fin (m + 2 - 1)).1 < i) by dsimp; omega,
          show ¬ ((⟨k, hkm⟩ : Fin (m + 2 - 1)).1 = i) by dsimp; omega, ↓reduceDIte, Fin.val_cast]
  rw [TTDecomposition.eval_def, TTDecomposition.eval_def]
  exact hright (m + 1) (by omega) le_rfl
    ⟨0, NeZero.pos (mergedBondRank r i hi 0)⟩
    ⟨0, NeZero.pos (mergedBondRank r i hi (Fin.last (m + 2 - 1)))⟩

private lemma eval_two_site_rank_one
    (S : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℂ) (x : Fin 2 → Fin 2) :
    S.eval x = S.cores 0 0 (x 0) 0 * S.cores 1 0 (x 1) 0 := by
  rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_one,
    TTDecomposition.slice_apply, TTDecomposition.slice_apply]
  rfl

/-- Concrete entangled 2-site MPS (`r = ![1, 2, 1]`) satisfying `IsMixedCanonicalAt` at both sites
`0` and `1` (exercising both `IsLeftOrthonormalCore` and `IsRightOrthonormalCore` on an interior
bond of dimension `2`) while not admitting any rank-`1` tensor-train representation. -/
theorem exists_entangled_isMixedCanonicalAt :
    ∃ (r : Fin 3 → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 2)))
      (T : TTDecomposition 2 (fun _ ↦ 2) r ℂ),
      r = ![1, 2, 1] ∧
      IsLeftOrthonormalCore T 0 ∧
      IsRightOrthonormalCore T 1 ∧
      IsMixedCanonicalAt T 0 ∧
      IsMixedCanonicalAt T 1 ∧
      ¬ AdmitsTTWithRanks (fun _ ↦ 1) T.eval := by
  let r : Fin 3 → ℕ := fun k ↦ if k = 1 then 2 else 1
  have hr0 : NeZero (r 0) := ⟨by decide⟩
  have hrn : NeZero (r (Fin.last 2)) := ⟨by decide⟩
  have hr_eq : r = ![1, 2, 1] := funext fun k ↦ by fin_cases k <;> rfl
  let T : TTDecomposition 2 (fun _ ↦ 2) r ℂ :=
    { cores := fun p a s b ↦
        if p = 0 then (if s.1 = b.1 then 1 else 0) else (if a.1 = s.1 then 1 else 0) }
  have hleft0 : IsLeftOrthonormalCore T 0 := by
    rw [IsLeftOrthonormalCore, Fin.sum_univ_two]
    ext α β
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    fin_cases α <;> fin_cases β <;> simp [T, r, TTDecomposition.slice_apply]
  have hright1 : IsRightOrthonormalCore T 1 := by
    rw [IsRightOrthonormalCore, Fin.sum_univ_two]
    ext α β
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    fin_cases α <;> fin_cases β <;> simp [T, r, TTDecomposition.slice_apply]
  have hcan0 : IsMixedCanonicalAt T 0 :=
    ⟨fun p hp ↦ absurd hp (Fin.not_lt_zero p),
      fun p hp ↦ by
        have hp1 : p = 1 := by fin_cases p <;> [omega; rfl]
        rwa [hp1]⟩
  have hcan1 : IsMixedCanonicalAt T 1 :=
    ⟨fun p hp ↦ by
        have hp0 : p = 0 := by fin_cases p <;> [rfl; omega]
        rwa [hp0],
      fun p hp ↦ by fin_cases p <;> omega⟩
  have heval : ∀ x : Fin 2 → Fin 2, T.eval x = if x 0 = x 1 then 1 else 0 := fun x ↦ by
    rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_zero, Matrix.one_mul]
    dsimp only [T, r]
    simp only [Matrix.mul_apply, TTDecomposition.slice_apply]
    rcases hx0 : x 0 with ⟨_ | _ | a, ha⟩ <;> rcases hx1 : x 1 with ⟨_ | _ | b, hb⟩ <;>
      simp [hx0, hx1]; omega
  have hnot_rank1 : ¬ AdmitsTTWithRanks (fun _ ↦ 1) T.eval := by
    rw [admitsTTWithRanks_iff_eval]
    rintro ⟨_, _, S, hS⟩
    have hdet0 : S.eval ![0, 0] * S.eval ![1, 1] = S.eval ![0, 1] * S.eval ![1, 0] := by
      simp only [eval_two_site_rank_one S, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hS, heval, heval, heval, heval] at hdet0
    norm_num at hdet0
  exact ⟨r, hr0, hrn, T, hr_eq, hleft0, hright1, hcan0, hcan1, hnot_rank1⟩

/-- **Non-Variational Frobenius Truncation Can Strictly Increase Loss `L`**: for a 2-site state
`q_0 = diag(2, 1)` (encoded by a rank-2 MPS `T_full`) and smooth convex loss
`L(q) = (Re(q(1, 1)) - 1)^2`, the rank-1 MPS `T_trunc` (`diag(2, 0)`, Frobenius error `1`) is a
global minimizer of `‖T_full - T'‖_F^2` over all rank-1 MPS `T'` yet strictly increases the loss
(`L(T_trunc) = 1 > 0 = L(T_full)`). -/
theorem twoSiteTruncation_can_increase_loss :
    ∃ (rFull rTrunc : Fin 3 → ℕ)
      (_ : NeZero (rFull 0)) (_ : NeZero (rFull (Fin.last 2)))
      (_ : NeZero (rTrunc 0)) (_ : NeZero (rTrunc (Fin.last 2)))
      (T_full : TTDecomposition 2 (fun _ ↦ 2) rFull ℂ)
      (T_trunc : TTDecomposition 2 (fun _ ↦ 2) rTrunc ℂ)
      (L : ((Fin 2 → Fin 2) → ℂ) → ℝ),
      (∀ q, 0 ≤ L q) ∧
      L T_full.eval = 0 ∧
      (∑ x : Fin 2 → Fin 2, ‖T_full.eval x - T_trunc.eval x‖ ^ 2) = 1 ∧
      (∀ T' : TTDecomposition 2 (fun _ ↦ 2) rTrunc ℂ,
        (∑ x : Fin 2 → Fin 2, ‖T_full.eval x - T_trunc.eval x‖ ^ 2) ≤
          ∑ x : Fin 2 → Fin 2, ‖T_full.eval x - T'.eval x‖ ^ 2) ∧
      L T_full.eval < L T_trunc.eval := by
  let rFull : Fin 3 → ℕ := fun k ↦ if k = 1 then 2 else 1
  let rTrunc : Fin 3 → ℕ := fun _ ↦ 1
  have hrF0 : NeZero (rFull 0) := ⟨by decide⟩
  have hrFn : NeZero (rFull (Fin.last 2)) := ⟨by decide⟩
  have hrT0 : NeZero (rTrunc 0) := ⟨by decide⟩
  have hrTn : NeZero (rTrunc (Fin.last 2)) := ⟨by decide⟩
  let T_full : TTDecomposition 2 (fun _ ↦ 2) rFull ℂ :=
    { cores := fun p a s b ↦
        if p = 0 then
          if s.1 = b.1 then (if s.1 = 0 then 2 else 1) else 0
        else
          if a.1 = s.1 then 1 else 0 }
  let T_trunc : TTDecomposition 2 (fun _ ↦ 2) rTrunc ℂ :=
    { cores := fun p _ s _ ↦ if s = 0 then (if p = 0 then 2 else 1) else 0 }
  let L : ((Fin 2 → Fin 2) → ℂ) → ℝ := fun q ↦ (q ![1, 1]).re ^ 2 - 2 * (q ![1, 1]).re + 1
  have hsplit : ∀ (f : (Fin 2 → Fin 2) → ℝ),
      (∑ x : Fin 2 → Fin 2, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : e (0, 0) = ![0, 0] := by ext i; fin_cases i <;> rfl
    have h01 : e (0, 1) = ![0, 1] := by ext i; fin_cases i <;> rfl
    have h10 : e (1, 0) = ![1, 0] := by ext i; fin_cases i <;> rfl
    have h11 : e (1, 1) = ![1, 1] := by ext i; fin_cases i <;> rfl
    rw [h00, h01, h10, h11]
    ring
  have heval_full : ∀ x : Fin 2 → Fin 2,
      T_full.eval x = if x 0 = x 1 then (if x 0 = 0 then 2 else 1) else 0 := by
    intro x
    rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_zero, Matrix.one_mul]
    dsimp only [T_full, rFull]
    simp only [Matrix.mul_apply, TTDecomposition.slice_apply]
    rcases hx0 : x 0 with ⟨_ | _ | a, ha⟩ <;> rcases hx1 : x 1 with ⟨_ | _ | b, hb⟩ <;>
      simp [hx0, hx1]; omega
  have heval_trunc : ∀ x : Fin 2 → Fin 2,
      T_trunc.eval x = if x 0 = 0 ∧ x 1 = 0 then 2 else 0 := by
    intro x
    rw [eval_two_site_rank_one T_trunc]
    by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> simp [T_trunc, h0, h1]
  have herr_trunc : (∑ x : Fin 2 → Fin 2, ‖T_full.eval x - T_trunc.eval x‖ ^ 2) = 1 := by
    rw [hsplit]
    simp only [heval_full, heval_trunc]
    norm_num
  have hreal_sub_sq : ∀ {c : ℝ} (hc : 0 ≤ c) (z : ℂ), (c - ‖z‖) ^ 2 ≤ ‖(c : ℂ) - z‖ ^ 2 := by
    intro c hc z
    have h1 : ‖(c : ℂ) - z‖ ^ 2 = c ^ 2 - 2 * c * z.re + ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
      ring
    rw [h1]
    nlinarith [Complex.re_le_norm z]
  refine ⟨rFull, rTrunc, hrF0, hrFn, hrT0, hrTn, T_full, T_trunc, L, ?_, ?_, herr_trunc, ?_, ?_⟩
  · intro q; dsimp only [L]; nlinarith [sq_nonneg ((q ![1, 1]).re - 1)]
  · dsimp only [L]; rw [heval_full]; norm_num
  · intro T'
    rw [herr_trunc, hsplit]
    simp only [heval_full, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Fin.isValue, zero_ne_one, one_ne_zero, zero_sub, norm_neg]
    set a := ‖T'.eval ![0, 0]‖
    set b := ‖T'.eval ![0, 1]‖
    set c := ‖T'.eval ![1, 0]‖
    set d := ‖T'.eval ![1, 1]‖
    have hd_nn : 0 ≤ d := norm_nonneg _
    have hdet : a * d = b * c := by
      rw [← norm_mul, ← norm_mul]
      congr 1
      simp only [eval_two_site_rank_one T', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have h00 := hreal_sub_sq (c := 2) (by norm_num) (T'.eval ![0, 0])
    have h11 := hreal_sub_sq (c := 1) (by norm_num) (T'.eval ![1, 1])
    norm_num at h00 h11
    nlinarith [sq_nonneg (b - c), sq_nonneg (a + d - 2)]
  · dsimp only [L]; rw [heval_full, heval_trunc]; norm_num

end MixedCanonicalAndDMRG

end Papers.arxiv_2505_06419
