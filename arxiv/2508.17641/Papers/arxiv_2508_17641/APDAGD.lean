/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Adaptive Primal-Dual Accelerated Gradient Descent (APDAGD) for Entropic MOT

Formalization of `alg: APDAGD` (`\label{appendix: APDAGD}` in `arXiv:2508.17641`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2508_17641.apdagdAlpha`, `apdagdAlpha_pos`, `apdagd_nesterov_identity`,
  `apdagd_tau_pos`, `apdagd_tau_le_one`, `apdagdCandidate`, `apdagdLineCond`, `apdagdDoublingExp`,
  `apdagdAcceptedM`, `apdagdNextL`, `ApdagdState`, `apdagdInit`, `apdagdStep`, `apdagdIter`,
  `apdagdOutput`: algorithm primitives and outer iteration.
* `Papers.arxiv_2508_17641.exists_apdagdLineCond_of_hasLipschitzGrad`, `apdagdAcceptedM_le_max`,
  `apdagdLyapunov`, `apdagdCandidate_lyapunov_le`, `apdagdStep_lyapunov_le`, `apdagdIter_beta_ge`,
  `sub_apdagdIter_le`, `sub_apdagdOutput_le`, `apdagd_euclidean_fin2_witness`: termination,
  Lyapunov decrease, quadratic `β_k` growth, `O(1 / k^2)` rate, and `Fin 2` witness.

## Source correspondence

Appendix A (`\label{appendix: APDAGD}`, lines 661–695 of `main.tex`,
`arXiv:2508.17641`).

## Formalization Notes

Line 690 of `main.tex` writes `\z_{N-1}` after `While k < N` (`k = 0`),
computing `\z_1, ..., \z_N` (undefined at `N = 0` and discarding `\z_N` for `N ≥ 1`). `apdagdOutput`
outputs `(apdagdIter f gradF z₀ N).z` (`\z_N`), satisfying `O(1 / N^2)` for `N ≥ 1`.
-/

@[expose] public section
noncomputable section
open Set
open scoped InnerProductSpace
namespace Papers.arxiv_2508_17641

/-! ### Adaptive Nesterov step-size primitives and algebraic identities -/

section ScalarPrimitives
/-- Adaptive Nesterov step size `α = (1 + √(1 + 4 * M * β)) / (2 * M)` in APDAGD. -/
def apdagdAlpha (M β : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * M * β)) / (2 * M)
theorem apdagdAlpha_def (M β : ℝ) :
    apdagdAlpha M β = (1 + Real.sqrt (1 + 4 * M * β)) / (2 * M) := rfl
@[simp, grind =] theorem apdagdAlpha_zero_right (M : ℝ) : apdagdAlpha M 0 = M⁻¹ := by
  rw [apdagdAlpha_def]; ring_nf; simp only [Real.sqrt_one]; field_simp; ring
/-- Positivity of `apdagdAlpha M β` for `0 < M` and `0 ≤ β`. -/
theorem apdagdAlpha_pos {M β : ℝ} (hM : 0 < M) (hβ : 0 ≤ β) : 0 < apdagdAlpha M β := by
  have hs : 1 ≤ Real.sqrt (1 + 4 * M * β) := Real.one_le_sqrt.2 (by nlinarith)
  rw [apdagdAlpha_def]; exact div_pos (by linarith) (by positivity)
/-- Exact Nesterov quadratic step-size identity `M * α ^ 2 = β + α` for `0 < M`, `0 ≤ β`. -/
theorem apdagd_nesterov_identity {M β : ℝ} (hM : 0 < M) (hβ : 0 ≤ β) :
    M * apdagdAlpha M β ^ 2 = β + apdagdAlpha M β := by
  rw [apdagdAlpha_def]; set s := Real.sqrt (1 + 4 * M * β)
  have hs : s ^ 2 = 1 + 4 * M * β := Real.sq_sqrt (by positivity)
  have hMne := hM.ne'; field_simp; nlinarith [hs]
/-- Strict positivity `0 < α / (β + α)` for `0 < M` and `0 ≤ β`. -/
theorem apdagd_tau_pos {M β : ℝ} (hM : 0 < M) (hβ : 0 ≤ β) :
    0 < apdagdAlpha M β / (β + apdagdAlpha M β) :=
  div_pos (apdagdAlpha_pos hM hβ) (by linarith [apdagdAlpha_pos hM hβ])
/-- Upper bound `α / (β + α) ≤ 1` for `0 < M` and `0 ≤ β`. -/
theorem apdagd_tau_le_one {M β : ℝ} (hM : 0 < M) (hβ : 0 ≤ β) :
    apdagdAlpha M β / (β + apdagdAlpha M β) ≤ 1 :=
  (div_le_one (by linarith [apdagdAlpha_pos hM hβ])).2 (by linarith)
end ScalarPrimitives

/-! ### Single-trial primal-dual candidate update -/

section Candidate
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Single trial update of APDAGD returning `(z_next, ζ_next, lam, α, β_next)`. -/
def apdagdCandidate (gradF : E → E) (z ζ : E) (M β : ℝ) : E × E × E × ℝ × ℝ :=
  let α := apdagdAlpha M β; let τ := α / (β + α)
  let lam := τ • ζ + (1 - τ) • z; let ζNext := ζ + α • gradF lam
  (τ • ζNext + (1 - τ) • z, ζNext, lam, α, β + α)
theorem apdagdCandidate_def (gradF : E → E) (z ζ : E) (M β : ℝ) :
    apdagdCandidate gradF z ζ M β = let α := apdagdAlpha M β; let τ := α / (β + α)
      (τ • (ζ + α • gradF (τ • ζ + (1 - τ) • z)) + (1 - τ) • z,
        ζ + α • gradF (τ • ζ + (1 - τ) • z), τ • ζ + (1 - τ) • z, α, β + α) := rfl
@[simp, grind =] theorem apdagdCandidate_alpha (gradF : E → E) (z ζ : E) (M β : ℝ) :
    (apdagdCandidate gradF z ζ M β).2.2.2.1 = apdagdAlpha M β := rfl
@[simp, grind =] theorem apdagdCandidate_beta (gradF : E → E) (z ζ : E) (M β : ℝ) :
    (apdagdCandidate gradF z ζ M β).2.2.2.2 = β + apdagdAlpha M β := rfl
/-- Extrapolated query difference `z_next - lam` equals `M⁻¹ • gradF lam` for `0 < M`, `0 ≤ β`. -/
theorem apdagdCandidate_z_sub_lam (gradF : E → E) (z ζ : E) {M β : ℝ} (hM : 0 < M) (hβ : 0 ≤ β) :
    let c := apdagdCandidate gradF z ζ M β; c.1 - c.2.2.1 = M⁻¹ • gradF c.2.2.1 := by
  dsimp only [apdagdCandidate]; set α := apdagdAlpha M β
  have hβN : β + α ≠ 0 := (by linarith [apdagdAlpha_pos hM hβ] : 0 < β + α).ne'
  have hid : (α / (β + α)) * α = M⁻¹ := by
    have hnes := apdagd_nesterov_identity hM hβ; have hMne := hM.ne'; field_simp; nlinarith [hnes]
  rw [← hid, ← smul_smul]; module
/-- Mirror anchor relation `α • (ζ - zStar) = β • (lam - z) + α • (lam - zStar)`. -/
theorem apdagdCandidate_alpha_smul_zeta_sub (gradF : E → E) (z ζ zStar : E) {M β : ℝ}
    (hM : 0 < M) (hβ : 0 ≤ β) :
    let c := apdagdCandidate gradF z ζ M β
    c.2.2.2.1 • (ζ - zStar) = β • (c.2.2.1 - z) + c.2.2.2.1 • (c.2.2.1 - zStar) := by
  dsimp only [apdagdCandidate]; set α := apdagdAlpha M β; set βN := β + α
  have hβN : βN ≠ 0 := (by linarith [apdagdAlpha_pos hM hβ] : 0 < βN).ne'
  have hτ : βN * (α / βN) = α := mul_div_cancel₀ α hβN
  have h1τ : βN * (1 - α / βN) = β := by rw [mul_sub, mul_one, hτ]; simp [βN]
  have hlam : βN • ((α / βN) • ζ + (1 - α / βN) • z) = α • ζ + β • z := by
    rw [smul_add, smul_smul, smul_smul, hτ, h1τ]
  calc α • (ζ - zStar) = βN • ((α / βN) • ζ + (1 - α / βN) • z) - β • z - α • zStar := by
        rw [hlam]; module
    _ = _ := by module
end Candidate

/-! ### Algorithm state, doubling line search, and outer iteration -/

/-- State `(z_k, ζ_k, β_k, L_k)` of the APDAGD algorithm. -/
@[ext] structure ApdagdState (E : Type*) where
  /-- Current primal dual iterate `z_k`. -/
  z : E
  /-- Current auxiliary mirror iterate `ζ_k`. -/
  ζ : E
  /-- Accumulated step-size weight `β_k`. -/
  β : ℝ
  /-- Current local smoothness estimate `L_k`. -/
  L : ℝ
/-- Initial APDAGD state `(z₀, z₀, 0, 1)`. -/
def apdagdInit {E : Type*} (z₀ : E) : ApdagdState E := ⟨z₀, z₀, 0, 1⟩
@[simp, grind =] theorem apdagdInit_z {E : Type*} (z₀ : E) : (apdagdInit z₀).z = z₀ := rfl
@[simp, grind =] theorem apdagdInit_ζ {E : Type*} (z₀ : E) : (apdagdInit z₀).ζ = z₀ := rfl
@[simp, grind =] theorem apdagdInit_β {E : Type*} (z₀ : E) : (apdagdInit z₀).β = 0 := rfl
@[simp, grind =] theorem apdagdInit_L {E : Type*} (z₀ : E) : (apdagdInit z₀).L = 1 := rfl

section Algorithm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Concave quadratic lower-model line-search condition in `alg: APDAGD`. -/
def apdagdLineCond (f : E → ℝ) (gradF : E → E) (z ζ : E) (M β : ℝ) : Prop :=
  let (zNext, _, lam, _, _) := apdagdCandidate gradF z ζ M β
  f lam + ⟪gradF lam, zNext - lam⟫_ℝ - (M / 2) * ‖zNext - lam‖ ^ 2 ≤ f zNext
@[simp, grind =] theorem apdagdLineCond_iff {f : E → ℝ} {gradF : E → E} {z ζ : E} {M β : ℝ} :
    apdagdLineCond f gradF z ζ M β ↔ let c := apdagdCandidate gradF z ζ M β
      f c.2.2.1 + ⟪gradF c.2.2.1, c.1 - c.2.2.1⟫_ℝ - (M / 2) * ‖c.1 - c.2.2.1‖ ^ 2 ≤ f c.1 :=
  Iff.rfl
/-- Number of doubling steps `j` in the inner line search of `alg: APDAGD`. -/
def apdagdDoublingExp (f : E → ℝ) (gradF : E → E) (z ζ : E) (L_k β : ℝ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, apdagdLineCond f gradF z ζ (2 ^ j * L_k) β then Nat.find h else 0
/-- Accepted local smoothness parameter `M_k = 2 ^ j * L_k` returned by the inner loop. -/
def apdagdAcceptedM (f : E → ℝ) (gradF : E → E) (z ζ : E) (L_k β : ℝ) : ℝ :=
  2 ^ apdagdDoublingExp f gradF z ζ L_k β * L_k
/-- Updated local smoothness estimate `L_{k+1} = M_k / 2` for the next outer iteration. -/
def apdagdNextL (f : E → ℝ) (gradF : E → E) (z ζ : E) (L_k β : ℝ) : ℝ :=
  apdagdAcceptedM f gradF z ζ L_k β / 2
theorem apdagdAcceptedM_def (f : E → ℝ) (gradF : E → E) (z ζ : E) (L_k β : ℝ) :
    apdagdAcceptedM f gradF z ζ L_k β = 2 ^ apdagdDoublingExp f gradF z ζ L_k β * L_k := rfl
theorem apdagdNextL_def (f : E → ℝ) (gradF : E → E) (z ζ : E) (L_k β : ℝ) :
    apdagdNextL f gradF z ζ L_k β = apdagdAcceptedM f gradF z ζ L_k β / 2 := rfl
/-- Whenever a doubling exponent satisfies `apdagdLineCond`, `apdagdDoublingExp` is at most it. -/
theorem apdagdDoublingExp_le {f : E → ℝ} {gradF : E → E} {z ζ : E} {L_k β : ℝ} {j : ℕ}
    (hj : apdagdLineCond f gradF z ζ (2 ^ j * L_k) β) :
    apdagdDoublingExp f gradF z ζ L_k β ≤ j := by
  classical
  rw [apdagdDoublingExp]; split_ifs with hex; exacts [Nat.find_min' hex hj, absurd ⟨j, hj⟩ hex]
/-- Whenever some doubling exponent succeeds, `apdagdAcceptedM` satisfies `apdagdLineCond`. -/
theorem apdagdLineCond_apdagdAcceptedM {f : E → ℝ} {gradF : E → E} {z ζ : E} {L_k β : ℝ}
    (h : ∃ j : ℕ, apdagdLineCond f gradF z ζ (2 ^ j * L_k) β) :
    apdagdLineCond f gradF z ζ (apdagdAcceptedM f gradF z ζ L_k β) β := by
  classical
  rw [apdagdAcceptedM_def, apdagdDoublingExp]; split_ifs with hex
  exacts [Nat.find_spec hex, absurd h hex]
/-- Minimality of `apdagdDoublingExp`: smaller exponents fail `apdagdLineCond`. -/
theorem not_apdagdLineCond_of_lt_apdagdDoublingExp {f : E → ℝ} {gradF : E → E}
    {z ζ : E} {L_k β : ℝ} (h : ∃ m : ℕ, apdagdLineCond f gradF z ζ (2 ^ m * L_k) β)
    {j : ℕ} (hj : j < apdagdDoublingExp f gradF z ζ L_k β) :
    ¬ apdagdLineCond f gradF z ζ (2 ^ j * L_k) β := by
  classical
  rw [apdagdDoublingExp] at hj; split_ifs at hj with hex
  exacts [Nat.find_min hex hj, absurd h hex]
/-- Strict positivity of `apdagdAcceptedM` when `0 < L_k`. -/
theorem apdagdAcceptedM_pos {f : E → ℝ} {gradF : E → E} {z ζ : E} {L_k β : ℝ} (hLk : 0 < L_k) :
    0 < apdagdAcceptedM f gradF z ζ L_k β := by rw [apdagdAcceptedM_def]; positivity
/-- Strict positivity of `apdagdNextL` when `0 < L_k`. -/
theorem apdagdNextL_pos {f : E → ℝ} {gradF : E → E} {z ζ : E} {L_k β : ℝ} (hLk : 0 < L_k) :
    0 < apdagdNextL f gradF z ζ L_k β := half_pos (apdagdAcceptedM_pos hLk)
/-- One outer iteration of `alg: APDAGD`. -/
def apdagdStep (f : E → ℝ) (gradF : E → E) (s : ApdagdState E) : ApdagdState E :=
  let M := apdagdAcceptedM f gradF s.z s.ζ s.L s.β
  let (zNext, ζNext, _, _, βNext) := apdagdCandidate gradF s.z s.ζ M s.β
  ⟨zNext, ζNext, βNext, apdagdNextL f gradF s.z s.ζ s.L s.β⟩
theorem apdagdStep_def (f : E → ℝ) (gradF : E → E) (s : ApdagdState E) :
    apdagdStep f gradF s =
      let c := apdagdCandidate gradF s.z s.ζ (apdagdAcceptedM f gradF s.z s.ζ s.L s.β) s.β
      ⟨c.1, c.2.1, c.2.2.2.2, apdagdNextL f gradF s.z s.ζ s.L s.β⟩ := rfl
@[simp, grind =] theorem apdagdStep_L (f : E → ℝ) (gradF : E → E) (s : ApdagdState E) :
    (apdagdStep f gradF s).L = apdagdNextL f gradF s.z s.ζ s.L s.β := rfl
@[simp, grind =] theorem apdagdStep_β (f : E → ℝ) (gradF : E → E) (s : ApdagdState E) :
    (apdagdStep f gradF s).β =
      s.β + apdagdAlpha (apdagdAcceptedM f gradF s.z s.ζ s.L s.β) s.β := rfl
/-- `k`-fold outer iteration of APDAGD starting from `apdagdInit z₀`. -/
def apdagdIter (f : E → ℝ) (gradF : E → E) (z₀ : E) : ℕ → ApdagdState E
  | 0 => apdagdInit z₀
  | k + 1 => apdagdStep f gradF (apdagdIter f gradF z₀ k)
@[simp, grind =] theorem apdagdIter_zero (f : E → ℝ) (gradF : E → E) (z₀ : E) :
    apdagdIter f gradF z₀ 0 = apdagdInit z₀ := rfl
@[simp, grind =] theorem apdagdIter_succ (f : E → ℝ) (gradF : E → E) (z₀ : E) (k : ℕ) :
    apdagdIter f gradF z₀ (k + 1) = apdagdStep f gradF (apdagdIter f gradF z₀ k) := rfl
/-- Dual iterate `z_N` returned after `N` iterations of APDAGD starting from `z₀`. -/
def apdagdOutput (f : E → ℝ) (gradF : E → E) (z₀ : E) (N : ℕ) : E := (apdagdIter f gradF z₀ N).z
theorem apdagdOutput_def (f : E → ℝ) (gradF : E → E) (z₀ : E) (N : ℕ) :
    apdagdOutput f gradF z₀ N = (apdagdIter f gradF z₀ N).z := rfl
end Algorithm

/-! ### Line-search termination and trajectory step-size bounds -/

section LineSearchAndInvariants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Any `M ≥ L_lip` satisfies `apdagdLineCond` when `-f` has `L_lip`-Lipschitz gradient `-gradF`. -/
theorem apdagdLineCond_of_hasLipschitzGrad {f : E → ℝ} {gradF : E → E} {L_lip M β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (hM : L_lip ≤ M) (z ζ : E) : apdagdLineCond f gradF z ζ M β := by
  rw [apdagdLineCond_iff]; dsimp only; set c := apdagdCandidate gradF z ζ M β
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq c.2.2.1 c.1
  simp only [inner_neg_left] at hdesc
  linarith [mul_le_mul_of_nonneg_right (by linarith : L_lip / 2 ≤ M / 2)
    (sq_nonneg ‖c.1 - c.2.2.1‖)]
/-- Finite termination of the APDAGD doubling line search under `TauCeti.HasLipschitzGrad`. -/
theorem exists_apdagdLineCond_of_hasLipschitzGrad {f : E → ℝ} {gradF : E → E} {L_lip L_k β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (hLk : 0 < L_k) (z ζ : E) : ∃ j : ℕ, apdagdLineCond f gradF z ζ (2 ^ j * L_k) β := by
  obtain ⟨j, hj⟩ := exists_nat_gt (L_lip / L_k)
  exact ⟨j, apdagdLineCond_of_hasLipschitzGrad hsmooth
    ((div_le_iff₀ hLk).1 (hj.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le))) z ζ⟩
/-- Upper bound `apdagdAcceptedM ≤ max L_k (2 * L_lip)` under `TauCeti.HasLipschitzGrad`. -/
theorem apdagdAcceptedM_le_max {f : E → ℝ} {gradF : E → E} {L_lip L_k β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (hLk : 0 < L_k) (z ζ : E) : apdagdAcceptedM f gradF z ζ L_k β ≤ max L_k (2 * L_lip) := by
  have hex := exists_apdagdLineCond_of_hasLipschitzGrad (β := β) hsmooth hLk z ζ
  rw [apdagdAcceptedM_def]
  cases hj : apdagdDoublingExp f gradF z ζ L_k β with
  | zero => simp only [pow_zero, one_mul]; exact le_max_left _ _
  | succ m =>
    have hnot :=
      not_apdagdLineCond_of_lt_apdagdDoublingExp hex (by rw [hj]; exact Nat.lt_succ_self m)
    have hlt : 2 ^ m * L_k < L_lip := by
      by_contra! hge; exact hnot (apdagdLineCond_of_hasLipschitzGrad hsmooth hge z ζ)
    exact (show (2 : ℝ) ^ (m + 1) * L_k < 2 * L_lip by rw [pow_succ']; linarith).le.trans
      (le_max_right _ _)
/-- Positivity of `(apdagdIter f gradF z₀ k).L` for all `k`. -/
theorem apdagdIter_L_pos (f : E → ℝ) (gradF : E → E) (z₀ : E) (k : ℕ) :
    0 < (apdagdIter f gradF z₀ k).L := by
  induction k with | zero => simp | succ k ih => exact apdagdNextL_pos ih
/-- Nonnegativity of `(apdagdIter f gradF z₀ k).β` for all `k`. -/
theorem apdagdIter_beta_nonneg (f : E → ℝ) (gradF : E → E) (z₀ : E) (k : ℕ) :
    0 ≤ (apdagdIter f gradF z₀ k).β := by
  induction k with | zero => simp | succ k ih =>
    exact add_nonneg ih (apdagdAlpha_pos (apdagdAcceptedM_pos (apdagdIter_L_pos f gradF z₀ k))
      ih).le
/-- Uniform upper bound `(apdagdIter f gradF z₀ k).L ≤ max 1 L_lip` under `HasLipschitzGrad`. -/
theorem apdagdIter_L_le {f : E → ℝ} {gradF : E → E} {L_lip : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (z₀ : E) (k : ℕ) : (apdagdIter f gradF z₀ k).L ≤ max 1 L_lip := by
  induction k with | zero => simp | succ k ih =>
    rw [apdagdIter_succ, apdagdStep_L, apdagdNextL_def]; set s := apdagdIter f gradF z₀ k
    have hacc := apdagdAcceptedM_le_max (β := s.β) hsmooth (apdagdIter_L_pos f gradF z₀ k) s.z s.ζ
    exact (div_le_div_of_nonneg_right hacc (by positivity)).trans ((div_le_iff₀ two_pos).2
      (max_le (by linarith [le_max_left (1 : ℝ) L_lip])
        (by linarith [le_max_right (1 : ℝ) L_lip])))

private lemma sqrt_apdagdIter_beta_ge {f : E → ℝ} {gradF : E → E} {L_lip : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (z₀ : E) (k : ℕ) :
    (k : ℝ) / (2 * Real.sqrt (max 1 (2 * L_lip))) ≤ Real.sqrt ((apdagdIter f gradF z₀ k).β) := by
  set Mmax := max 1 (2 * L_lip)
  have hMmax : 0 < Mmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  induction k with | zero => simp | succ k ih =>
    set s := apdagdIter f gradF z₀ k; set M := apdagdAcceptedM f gradF s.z s.ζ s.L s.β
    have hMpos := apdagdAcceptedM_pos (f := f) (gradF := gradF) (z := s.z) (ζ := s.ζ)
      (β := s.β) (apdagdIter_L_pos f gradF z₀ k)
    have hβ := apdagdIter_beta_nonneg f gradF z₀ k
    have hMle : M ≤ Mmax := (apdagdAcceptedM_le_max (β := s.β) hsmooth
      (apdagdIter_L_pos f gradF z₀ k) s.z s.ζ).trans (max_le ((apdagdIter_L_le hsmooth z₀ k).trans
      (max_le (le_max_left _ _) ((by linarith [hsmooth.nonneg] : L_lip ≤ 2 * L_lip).trans
      (le_max_right _ _)))) (le_max_right _ _))
    have h1 : 1 / (4 * Mmax) ≤ 1 / (2 * M) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
    have h2 : Real.sqrt s.β / Real.sqrt Mmax ≤ Real.sqrt (1 + 4 * M * s.β) / (2 * M) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hMmax) (by positivity), ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, mul_pow, Real.sq_sqrt hβ]
      nlinarith [mul_le_mul_of_nonneg_right hMle (mul_nonneg hMpos.le hβ)]
    have hstep : Real.sqrt s.β + 1 / (2 * Real.sqrt Mmax) ≤
        Real.sqrt (s.β + apdagdAlpha M s.β) := by
      refine Real.le_sqrt_of_sq_le ?_; rw [apdagdAlpha_def]
      have hid : (Real.sqrt s.β + 1 / (2 * Real.sqrt Mmax)) ^ 2 =
          s.β + Real.sqrt s.β / Real.sqrt Mmax + 1 / (4 * Mmax) := by
        rw [add_sq, div_pow, mul_pow, Real.sq_sqrt hβ, Real.sq_sqrt hMmax.le]; ring
      linarith [hid, show (1 + Real.sqrt (1 + 4 * M * s.β)) / (2 * M) =
        1 / (2 * M) + Real.sqrt (1 + 4 * M * s.β) / (2 * M) by ring]
    rw [apdagdIter_succ, apdagdStep_β, show ((k + 1 : ℕ) : ℝ) / (2 * Real.sqrt Mmax) =
      (k : ℝ) / (2 * Real.sqrt Mmax) + 1 / (2 * Real.sqrt Mmax) by push_cast; ring]
    linarith [ih, hstep]
/-- Quadratic lower bound `β_k ≥ k ^ 2 / (4 * max 1 (2 * L_lip))` for all `k`. -/
theorem apdagdIter_beta_ge {f : E → ℝ} {gradF : E → E} {L_lip : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (z₀ : E) (k : ℕ) : (k : ℝ) ^ 2 / (4 * max 1 (2 * L_lip)) ≤ (apdagdIter f gradF z₀ k).β := by
  set Mmax := max 1 (2 * L_lip)
  have hMmax : 0 < Mmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpow := pow_le_pow_left₀ (by positivity) (sqrt_apdagdIter_beta_ge hsmooth z₀ k) 2
  rw [Real.sq_sqrt (apdagdIter_beta_nonneg f gradF z₀ k), div_pow, mul_pow,
    Real.sq_sqrt hMmax.le] at hpow
  linarith [show ((2 : ℝ) ^ 2 * Mmax) = 4 * Mmax by ring]
end LineSearchAndInvariants

/-! ### Lyapunov potential decrease and `O(1 / k^2)` convergence theorem -/

section LyapunovConvergence
section LyapunovDef
variable {E : Type*} [NormedAddCommGroup E]
/-- Lyapunov potential `β * (f zStar - f z) + (1 / 2) * ‖ζ - zStar‖ ^ 2` for APDAGD. -/
def apdagdLyapunov (f : E → ℝ) (zStar : E) (s : ApdagdState E) : ℝ :=
  s.β * (f zStar - f s.z) + (1 / 2 : ℝ) * ‖s.ζ - zStar‖ ^ 2
theorem apdagdLyapunov_def (f : E → ℝ) (zStar : E) (s : ApdagdState E) :
    apdagdLyapunov f zStar s = s.β * (f zStar - f s.z) + (1 / 2 : ℝ) * ‖s.ζ - zStar‖ ^ 2 := rfl
@[simp, grind =] theorem apdagdLyapunov_apdagdInit (f : E → ℝ) (z₀ zStar : E) :
    apdagdLyapunov f zStar (apdagdInit z₀) = (1 / 2 : ℝ) * ‖z₀ - zStar‖ ^ 2 := by
  simp [apdagdLyapunov_def]
end LyapunovDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- One-step Lyapunov potential decrease for `apdagdCandidate`. -/
theorem apdagdCandidate_lyapunov_le {f : E → ℝ} {gradF : E → E} {z ζ zStar : E} {M β : ℝ}
    (hf : ConcaveOn ℝ univ f) (hM : 0 < M) (hβ : 0 ≤ β)
    (hd : HasFDerivAt f (innerSL ℝ (gradF (apdagdCandidate gradF z ζ M β).2.2.1))
      (apdagdCandidate gradF z ζ M β).2.2.1)
    (hline : apdagdLineCond f gradF z ζ M β) :
    let c := apdagdCandidate gradF z ζ M β
    c.2.2.2.2 * (f zStar - f c.1) + (1 / 2 : ℝ) * ‖c.2.1 - zStar‖ ^ 2 ≤
      β * (f zStar - f z) + (1 / 2 : ℝ) * ‖ζ - zStar‖ ^ 2 := by
  dsimp only; set c := apdagdCandidate gradF z ζ M β
  set zN := c.1; set ζN := c.2.1; set lam := c.2.2.1; set α := c.2.2.2.1; set βN := c.2.2.2.2
  have hα : 0 < α := apdagdAlpha_pos hM hβ
  have hβN : βN = β + α := rfl; have hnes : M * α ^ 2 = βN := apdagd_nesterov_identity hM hβ
  have hnorm : (1 / 2 : ℝ) * ‖ζN - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖ζ - zStar‖ ^ 2 =
      α * ⟪gradF lam, ζ - zStar⟫_ℝ + (1 / 2 : ℝ) * α ^ 2 * ‖gradF lam‖ ^ 2 := by
    rw [show ζN - zStar = (ζ - zStar) + α • gradF lam by
      change (ζ + α • gradF lam) - zStar = (ζ - zStar) + α • gradF lam; abel,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm (ζ - zStar) (gradF lam),
      norm_smul, Real.norm_of_nonneg hα.le, mul_pow]; ring
  have hinner : α * ⟪gradF lam, ζ - zStar⟫_ℝ ≤ βN * f lam - β * f z - α * f zStar := by
    have hanc : α * ⟪gradF lam, ζ - zStar⟫_ℝ =
        β * ⟪gradF lam, lam - z⟫_ℝ + α * ⟪gradF lam, lam - zStar⟫_ℝ := by
      rw [← real_inner_smul_right, apdagdCandidate_alpha_smul_zeta_sub gradF z ζ zStar hM hβ,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hd' : HasFDerivAt (-f) (innerSL ℝ ((-gradF) lam)) lam := by
      simpa only [Pi.neg_apply, map_neg] using hd.neg
    have htan : ∀ w : E, ⟪gradF lam, lam - w⟫_ℝ ≤ f lam - f w := fun w ↦ by
      have hconv := hf.neg.add_inner_le_of_hasFDerivAt hd' w
      simp only [Pi.neg_apply, inner_neg_left] at hconv
      rw [← inner_neg_right, neg_sub] at hconv; linarith
    linarith [mul_le_mul_of_nonneg_left (htan z) hβ, mul_le_mul_of_nonneg_left (htan zStar) hα.le,
      mul_sub β (f lam) (f z), mul_sub α (f lam) (f zStar),
      show βN * f lam = β * f lam + α * f lam by rw [hβN, add_mul]]
  have hline' : βN * f lam + (1 / 2 : ℝ) * α ^ 2 * ‖gradF lam‖ ^ 2 ≤ βN * f zN := by
    rw [apdagdLineCond_iff] at hline
    change f lam + ⟪gradF lam, zN - lam⟫_ℝ - (M / 2) * ‖zN - lam‖ ^ 2 ≤ f zN at hline
    rw [apdagdCandidate_z_sub_lam gradF z ζ hM hβ, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le),
      mul_pow] at hline
    have hMne := hM.ne'
    have hid : M⁻¹ * ‖gradF lam‖ ^ 2 - (M / 2) * (M⁻¹ ^ 2 * ‖gradF lam‖ ^ 2) =
        (1 / (2 * M)) * ‖gradF lam‖ ^ 2 := by field_simp; ring
    have hm := mul_le_mul_of_nonneg_left (by linarith :
      f lam + (1 / (2 * M)) * ‖gradF lam‖ ^ 2 ≤ f zN) (by linarith : 0 ≤ βN)
    have hcoeff : βN * (1 / (2 * M)) = (1 / 2 : ℝ) * α ^ 2 := by rw [← hnes]; field_simp
    nlinarith [hcoeff]
  linarith [mul_sub βN (f zStar) (f zN), mul_sub β (f zStar) (f z),
    show βN * f zStar = β * f zStar + α * f zStar by rw [hβN, add_mul]]
/-- One-step Lyapunov potential decrease for `apdagdStep` under concavity and smoothness. -/
theorem apdagdStep_lyapunov_le {f : E → ℝ} {gradF : E → E} {L_lip : ℝ}
    (hf : ConcaveOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    {s : ApdagdState E} (hβ : 0 ≤ s.β) (hL : 0 < s.L) (zStar : E) :
    (apdagdStep f gradF s).β * (f zStar - f (apdagdStep f gradF s).z) +
        (1 / 2 : ℝ) * ‖(apdagdStep f gradF s).ζ - zStar‖ ^ 2 ≤
      s.β * (f zStar - f s.z) + (1 / 2 : ℝ) * ‖s.ζ - zStar‖ ^ 2 := by
  set lam := (apdagdCandidate gradF s.z s.ζ (apdagdAcceptedM f gradF s.z s.ζ s.L s.β) s.β).2.2.1
  have hd : HasFDerivAt f (innerSL ℝ (gradF lam)) lam := by
    have hdn : HasFDerivAt (fun x ↦ -(-f x)) (-innerSL ℝ (-gradF lam)) lam :=
      (hsmooth.hasFDerivAt lam).neg
    simpa only [neg_neg, map_neg] using hdn
  exact apdagdCandidate_lyapunov_le hf (apdagdAcceptedM_pos hL) hβ hd
    (apdagdLineCond_apdagdAcceptedM (exists_apdagdLineCond_of_hasLipschitzGrad hsmooth hL s.z s.ζ))
/-- Antitonicity of `k ↦ apdagdLyapunov f zStar (apdagdIter f gradF z₀ k)`. -/
theorem antitone_apdagdLyapunov {f : E → ℝ} {gradF : E → E} {L_lip : ℝ}
    (hf : ConcaveOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (z₀ zStar : E) : Antitone (fun k ↦ apdagdLyapunov f zStar (apdagdIter f gradF z₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [apdagdLyapunov_def, apdagdLyapunov_def, apdagdIter_succ]
    exact apdagdStep_lyapunov_le hf hsmooth (apdagdIter_beta_nonneg f gradF z₀ k)
      (apdagdIter_L_pos f gradF z₀ k) zStar
/-- Global `O(1 / k^2)` convergence guarantee of `alg: APDAGD` along `apdagdIter` (`1 ≤ k`). -/
theorem sub_apdagdIter_le {f : E → ℝ} {gradF : E → E} {L_lip : ℝ}
    (hf : ConcaveOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (z₀ zStar : E) {k : ℕ} (hk : 1 ≤ k) :
    f zStar - f (apdagdIter f gradF z₀ k).z ≤
      2 * max 1 (2 * L_lip) * ‖z₀ - zStar‖ ^ 2 / (k : ℝ) ^ 2 := by
  have hdrop : (apdagdIter f gradF z₀ k).β * (f zStar - f (apdagdIter f gradF z₀ k).z) ≤
      (1 / 2 : ℝ) * ‖z₀ - zStar‖ ^ 2 := by
    have hlyap := antitone_apdagdLyapunov hf hsmooth z₀ zStar (Nat.zero_le k)
    dsimp only at hlyap
    rw [apdagdIter_zero, apdagdLyapunov_apdagdInit, apdagdLyapunov_def] at hlyap
    linarith [sq_nonneg ‖(apdagdIter f gradF z₀ k).ζ - zStar‖]
  set Mmax := max 1 (2 * L_lip)
  have hMmax : 0 < Mmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  by_cases hgap : f zStar - f (apdagdIter f gradF z₀ k).z ≤ 0
  · exact hgap.trans (by positivity)
  · have hle := (mul_le_mul_of_nonneg_right (apdagdIter_beta_ge hsmooth z₀ k)
      (not_le.1 hgap).le).trans hdrop
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 hk) 2)]
    have hm2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * Mmax)
    have hc : 4 * Mmax * ((k : ℝ) ^ 2 / (4 * Mmax) * (f zStar - f (apdagdIter f gradF z₀ k).z)) =
        (f zStar - f (apdagdIter f gradF z₀ k).z) * (k : ℝ) ^ 2 := by field_simp
    linarith
/-- Global `O(1 / N^2)` convergence guarantee for `apdagdOutput` (`1 ≤ N`). -/
theorem sub_apdagdOutput_le {f : E → ℝ} {gradF : E → E} {L_lip : ℝ} (hf : ConcaveOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_lip (fun x ↦ -f x) (fun x ↦ -gradF x))
    (z₀ zStar : E) {N : ℕ} (hN : 1 ≤ N) :
    f zStar - f (apdagdOutput f gradF z₀ N) ≤
      2 * max 1 (2 * L_lip) * ‖z₀ - zStar‖ ^ 2 / (N : ℝ) ^ 2 :=
  sub_apdagdIter_le hf hsmooth z₀ zStar hN
end LyapunovConvergence

/-! ### Non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness
private lemma concaveOn_neg_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ConcaveOn ℝ univ (fun x : E ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖), show a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
    ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 by
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2
        = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - ‖a • x + b • y‖ ^ 2 := by rw [hab, one_mul]
      _ = a * b * ‖x - y‖ ^ 2 := by rw [h1, norm_sub_sq_real x y]; ring]

/-- Non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)` with quadratic concave
objective `f x = -(1 / 2) * ‖x‖ ^ 2`, gradient `gradF x = -x`, `zStar = 0`, and `z₀ = !₂[1, 0]`. -/
theorem apdagd_euclidean_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let zStar : EuclideanSpace ℝ (Fin 2) := 0
    ConcaveOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 (fun x ↦ -f x) (fun x ↦ -gradF x) ∧
      z₀ ≠ zStar ∧ ‖z₀ - zStar‖ ^ 2 = 1 ∧ apdagdDoublingExp f gradF z₀ z₀ 1 0 = 0 ∧
      apdagdAcceptedM f gradF z₀ z₀ 1 0 = 1 ∧ ¬ apdagdLineCond f gradF z₀ z₀ (1 / 2) 0 ∧
      apdagdDoublingExp f gradF z₀ z₀ (1 / 2) 0 = 1 ∧ (apdagdIter f gradF z₀ 1).z = zStar ∧
      apdagdOutput f gradF z₀ 1 = zStar ∧ ∀ k : ℕ, 1 ≤ k →
        f zStar - f (apdagdIter f gradF z₀ k).z ≤
          2 * max 1 (2 * (1 : ℝ)) * ‖z₀ - zStar‖ ^ 2 / (k : ℝ) ^ 2 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
  let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let zStar : EuclideanSpace ℝ (Fin 2) := 0
  have hsmooth : TauCeti.HasLipschitzGrad 1 (fun x ↦ -f x) (fun x ↦ -gradF x) := by
    convert TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)) using 1 <;>
      ext x <;> simp [f, gradF]; ring
  have hz₀_ne : z₀ ≠ zStar :=
    fun h ↦ by simpa [z₀, zStar] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hz₀_norm : ‖z₀ - zStar‖ ^ 2 = 1 := by simp [z₀, zStar, EuclideanSpace.norm_sq_eq]
  have hcond1 := apdagdLineCond_of_hasLipschitzGrad (β := 0) hsmooth le_rfl z₀ z₀
  have hexp1 : apdagdDoublingExp f gradF z₀ z₀ 1 0 = 0 :=
    Nat.eq_zero_of_le_zero (apdagdDoublingExp_le (by simpa using hcond1))
  have hacc1 : apdagdAcceptedM f gradF z₀ z₀ 1 0 = 1 := by rw [apdagdAcceptedM_def, hexp1]; norm_num
  have hnot_half : ¬ apdagdLineCond f gradF z₀ z₀ (1 / 2) 0 := by
    rw [apdagdLineCond_iff]; dsimp only [apdagdCandidate]
    have hz : ‖z₀‖ ^ 2 = 1 := by simpa [zStar] using hz₀_norm
    rw [show apdagdAlpha (1 / 2 : ℝ) 0 = 2 by simp, zero_add, div_self two_ne_zero]
    simp only [sub_self, zero_smul, add_zero, one_smul, f, gradF,
      show z₀ + (2 : ℝ) • (-z₀) = (-1 : ℝ) • z₀ by module,
      show (-1 : ℝ) • z₀ - z₀ = (-2 : ℝ) • z₀ by module, real_inner_smul_right, inner_neg_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0),
      Real.norm_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), mul_pow, hz]; norm_num
  have hexp_half : apdagdDoublingExp f gradF z₀ z₀ (1 / 2) 0 = 1 := by
    have h1 : apdagdLineCond f gradF z₀ z₀ (2 ^ 1 * (1 / 2 : ℝ)) 0 := by simpa using hcond1
    have hne : apdagdDoublingExp f gradF z₀ z₀ (1 / 2) 0 ≠ 0 := fun h0 ↦ hnot_half (by
      have hs := apdagdLineCond_apdagdAcceptedM ⟨1, h1⟩
      rwa [apdagdAcceptedM_def, h0, pow_zero, one_mul] at hs)
    exact Nat.le_antisymm (apdagdDoublingExp_le h1) (Nat.pos_of_ne_zero hne)
  have hz1 : (apdagdIter f gradF z₀ 1).z = zStar := by
    rw [apdagdIter_succ, apdagdIter_zero]; simp [apdagdStep, apdagdCandidate, hacc1, gradF, zStar]
  exact ⟨concaveOn_neg_half_norm_sq, hsmooth, hz₀_ne, hz₀_norm, hexp1, hacc1, hnot_half,
    hexp_half, hz1, by rw [apdagdOutput_def, hz1],
    fun k hk ↦ sub_apdagdIter_le concaveOn_neg_half_norm_sq hsmooth z₀ zStar hk⟩

end Witness
end Papers.arxiv_2508_17641
end
