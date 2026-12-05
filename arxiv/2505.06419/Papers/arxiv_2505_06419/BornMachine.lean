module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import PaperLib.Probability.StatisticalMechanics.IsingModel

/-!
# Matrix Product State Born Machines and Likelihood-KL Decomposition

This module formalizes the matrix product state (MPS) Born machine probabilistic ansatz, its
transfer-matrix partition-function contraction, and empirical and population negative log-likelihood
objectives from Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and training of matrix
product state probabilistic models* (`arXiv:2505.06419v1`).

## Main declarations

- `boolToFin2Equiv`, `spinConfigEquiv`, `spinVal`, `flipSpin`, `flipSpinConfig`: canonical
  bijections between Boolean spin configurations `Fin n → Bool` and binary tensor indices
  `Fin n → Fin 2`, together with the `{-1, +1}` spin valuation bridged to
  `ProbabilityTheory.isingSpin`.
- `IsOpenBoundaryRank`, `maxInternalRank`, `ttEval_eq_sum_prod_cores`, `ttEval_eq_chain_sum`:
  unit open-boundary rank condition, maximal interior bond rank
  `r_max = max_{1 ≤ k ≤ n - 1} r_k`, and explicit chain-sum expansions of `TTDecomposition.eval`
  over internal bond indices.
- `bornNormConst`, `bornTransferMat`, `bornTransferPrefix`, `bornNormConst_eq_transferContract`,
  `bornMachineDist`, `IsBornMachineRepresentable`: Born machine normalization constant `Z_θ`,
  `O(n)` Kronecker transfer-matrix contraction of `Z_θ`, Born machine probability density
  `p_θ(x) = |q_θ(x)|^2 / Z_θ`, projective scale invariance, and bounded-rank Born machine
  representability.
- `bornMachineEmpiricalNLL`, `bornMachinePopNLL`, `bornMachineEmpiricalNLL_eq_empiricalMean`,
  `integral_bornMachineEmpiricalNLL_eq_popNLL`, `bornMachinePopNLL_eq_discreteKLDiv_sub`,
  `bornMachinePopNLL_sub_eq_discreteKLDiv`, `bornMachinePopNLL_eq_iff`: empirical and population
  negative log-likelihoods, bridge to `ProbabilityTheory.empiricalMean` and unbiased sample
  expectation, and exact Kullback-Leibler gap characterization of population maximum likelihood
  estimation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.06419v1`):
- `\label{sec: analysis}` (Section II.A):
  - `\label{eqn: NLL formula}`: `bornMachineEmpiricalNLL`, `bornMachineEmpiricalNLL_def`,
    `bornMachineEmpiricalNLL_nonneg`, `bornMachineEmpiricalNLL_eq_empiricalMean`,
    `bornMachineEmpiricalNLL_eq_empiricalMean_unit`.
  - Open-boundary MPS chain formula and `\label{eq: BM equation}`: `IsOpenBoundaryRank`,
    `ttEval_eq_sum_prod_cores`, `ttEval_eq_chain_sum`, `bornNormConst`, `bornTransferMat`,
    `bornTransferPrefix`, `bornNormConst_eq_transferContract`, `bornMachineDist`,
    `isProbDist_bornMachineDist`, `bornMachineDist_smul`.
- `\label{sec: experiment setting}` (Section II.B): `maxInternalRank`,
  `IsBornMachineRepresentable`.
- `\label{appendix: KL analysis}` (Appendix A, population NLL limit and KL gap):
  `bornMachinePopNLL`, `integral_bornMachineEmpiricalNLL_eq_popNLL`,
  `bornMachinePopNLL_eq_discreteKLDiv_sub`, `bornMachinePopNLL_eq_discreteKLDiv_add_entropy`,
  `bornMachinePopNLL_sub_eq_discreteKLDiv`, `bornMachinePopNLL_ge_of_eq`,
  `bornMachinePopNLL_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators Kronecker Matrix
open TensorTrain MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. Binary tensor-index and Ising spin configuration encodings -/

section SpinEncoding

/-- Equivalence between `Bool` and `Fin 2` sending `false` to `0` and `true` to `1`. -/
def boolToFin2Equiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun s := decide (s = 1)
  left_inv b := by cases b <;> rfl
  right_inv s := by fin_cases s <;> rfl

theorem boolToFin2Equiv_def :
    boolToFin2Equiv =
      { toFun := fun b ↦ if b then 1 else 0
        invFun := fun s ↦ decide (s = 1)
        left_inv := fun b ↦ by cases b <;> rfl
        right_inv := fun s ↦ by fin_cases s <;> rfl } := rfl

theorem boolToFin2Equiv_apply (b : Bool) : boolToFin2Equiv b = if b then 1 else 0 := rfl
@[simp, grind =] theorem boolToFin2Equiv_false : boolToFin2Equiv false = 0 := rfl
@[simp, grind =] theorem boolToFin2Equiv_true : boolToFin2Equiv true = 1 := rfl
theorem boolToFin2Equiv_symm_apply (s : Fin 2) : boolToFin2Equiv.symm s = decide (s = 1) := rfl
@[simp, grind =] theorem boolToFin2Equiv_symm_zero : boolToFin2Equiv.symm 0 = false := rfl
@[simp, grind =] theorem boolToFin2Equiv_symm_one : boolToFin2Equiv.symm 1 = true := rfl

/-- Coordinatewise bijection `(Fin n → Bool) ≃ (Fin n → Fin 2)` induced by `boolToFin2Equiv`. -/
def spinConfigEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Fin 2) where
  toFun ω i := boolToFin2Equiv (ω i)
  invFun x i := boolToFin2Equiv.symm (x i)
  left_inv ω := funext fun i ↦ boolToFin2Equiv.symm_apply_apply (ω i)
  right_inv x := funext fun i ↦ boolToFin2Equiv.apply_symm_apply (x i)

theorem spinConfigEquiv_def (n : ℕ) :
    spinConfigEquiv n =
      { toFun := fun ω i ↦ boolToFin2Equiv (ω i)
        invFun := fun x i ↦ boolToFin2Equiv.symm (x i)
        left_inv := fun ω ↦ funext fun i ↦ boolToFin2Equiv.symm_apply_apply (ω i)
        right_inv := fun x ↦ funext fun i ↦ boolToFin2Equiv.apply_symm_apply (x i) } := rfl

@[simp, grind =] theorem spinConfigEquiv_apply (n : ℕ) (ω : Fin n → Bool) (i : Fin n) :
    spinConfigEquiv n ω i = boolToFin2Equiv (ω i) := rfl
@[simp, grind =] theorem spinConfigEquiv_symm_apply (n : ℕ) (x : Fin n → Fin 2) (i : Fin n) :
    (spinConfigEquiv n).symm x i = boolToFin2Equiv.symm (x i) := rfl

/-- Spin valuation `Fin 2 → ℝ` sending `0 ↦ -1` and `1 ↦ 1`. -/
def spinVal (s : Fin 2) : ℝ := if s = 0 then -1 else 1

theorem spinVal_def (s : Fin 2) : spinVal s = if s = 0 then -1 else 1 := rfl
@[simp, grind =] theorem spinVal_zero : spinVal 0 = -1 := rfl
@[simp, grind =] theorem spinVal_one : spinVal 1 = 1 := rfl

/-- Every `±1` spin value squares to `1`. -/
@[simp, grind =] theorem spinVal_sq (s : Fin 2) : spinVal s ^ 2 = 1 := by fin_cases s <;> norm_num

/-- Self-product identity `spinVal s * spinVal s = 1`. -/
theorem spinVal_mul_self (s : Fin 2) : spinVal s * spinVal s = 1 := by fin_cases s <;> norm_num

/-- Absolute value `|spinVal s| = 1`. -/
theorem abs_spinVal (s : Fin 2) : |spinVal s| = 1 := by fin_cases s <;> norm_num

/-- Bridge between `spinVal` on `if b then 1 else 0` and `ProbabilityTheory.isingSpin`. -/
@[simp] theorem spinVal_boolToFin2 (b : Bool) :
    spinVal (if b then 1 else 0) = isingSpin b := by cases b <;> simp

@[simp, grind =] theorem spinVal_boolToFin2Equiv (b : Bool) :
    spinVal (boolToFin2Equiv b) = isingSpin b := by cases b <;> simp

@[simp, grind =] theorem isingSpin_boolToFin2Equiv_symm (s : Fin 2) :
    isingSpin (boolToFin2Equiv.symm s) = spinVal s := by fin_cases s <;> simp

/-- Single-spin involution `Fin 2 → Fin 2` swapping `0` and `1`. -/
def flipSpin (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

theorem flipSpin_def (s : Fin 2) : flipSpin s = if s = 0 then 1 else 0 := rfl
@[simp, grind =] theorem flipSpin_zero : flipSpin 0 = 1 := rfl
@[simp, grind =] theorem flipSpin_one : flipSpin 1 = 0 := rfl
@[simp, grind =] theorem flipSpin_flipSpin (s : Fin 2) : flipSpin (flipSpin s) = s := by
  fin_cases s <;> rfl
@[simp, grind =] theorem spinVal_flipSpin (s : Fin 2) : spinVal (flipSpin s) = -spinVal s := by
  fin_cases s <;> norm_num

/-- Global spin-flip involution on `Fin n → Fin 2`. -/
def flipSpinConfig {n : ℕ} (x : Fin n → Fin 2) : Fin n → Fin 2 := fun i ↦ flipSpin (x i)

theorem flipSpinConfig_def {n : ℕ} (x : Fin n → Fin 2) :
    flipSpinConfig x = fun i ↦ flipSpin (x i) := rfl
@[simp, grind =] theorem flipSpinConfig_apply {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) :
    flipSpinConfig x i = flipSpin (x i) := rfl
@[simp, grind =] theorem flipSpinConfig_flipSpinConfig {n : ℕ} (x : Fin n → Fin 2) :
    flipSpinConfig (flipSpinConfig x) = x := by ext i; simp

end SpinEncoding

/-! ### 2. Open-boundary MPS, explicit chain-sum contractions, and maximal internal rank -/

section OpenBoundaryAndRank

/-- Unit open-boundary condition `r 0 = 1 ∧ r (Fin.last n) = 1` on `n`-site MPS bond dimensions. -/
def IsOpenBoundaryRank {n : ℕ} (r : Fin (n + 1) → ℕ) : Prop :=
  r 0 = 1 ∧ r (Fin.last n) = 1

theorem isOpenBoundaryRank_def {n : ℕ} (r : Fin (n + 1) → ℕ) :
    IsOpenBoundaryRank r = (r 0 = 1 ∧ r (Fin.last n) = 1) := rfl
@[simp, grind =] theorem isOpenBoundaryRank_iff {n : ℕ} {r : Fin (n + 1) → ℕ} :
    IsOpenBoundaryRank r ↔ r 0 = 1 ∧ r (Fin.last n) = 1 := Iff.rfl

/-- An open-boundary rank function has nonzero left boundary rank `r 0`. -/
theorem IsOpenBoundaryRank.neZero_zero {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hr : IsOpenBoundaryRank r) : NeZero (r 0) :=
  ⟨by rw [hr.1]; exact one_ne_zero⟩

/-- An open-boundary rank function has nonzero right boundary rank `r (Fin.last n)`. -/
theorem IsOpenBoundaryRank.neZero_last {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hr : IsOpenBoundaryRank r) : NeZero (r (Fin.last n)) :=
  ⟨by rw [hr.2]; exact one_ne_zero⟩

/-- Maximal internal bond rank `r_max = max_{0 < k < n} r_k` of an `n`-site MPS. -/
def maxInternalRank {n : ℕ} (r : Fin (n + 1) → ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n).sup r

theorem maxInternalRank_def {n : ℕ} (r : Fin (n + 1) → ℕ) :
    maxInternalRank r = (Finset.univ.filter fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n).sup r := rfl

@[simp, grind =] theorem maxInternalRank_le_iff {n : ℕ} {r : Fin (n + 1) → ℕ} {M : ℕ} :
    maxInternalRank r ≤ M ↔ ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ M := by
  rw [maxInternalRank_def, Finset.sup_le_iff]
  exact ⟨fun h k hk0 hkn ↦ h k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hkn⟩),
    fun h k hk ↦ h k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2⟩

/-- Every interior bond rank `r k` (`0 < k < n`) is bounded above by `maxInternalRank r`. -/
@[simp] theorem le_maxInternalRank {n : ℕ} (r : Fin (n + 1) → ℕ) {k : Fin (n + 1)}
    (hk0 : 0 < k.1) (hkn : k.1 < n) : r k ≤ maxInternalRank r :=
  Finset.le_sup (f := r) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hkn⟩)

@[simp, grind =] theorem maxInternalRank_zero (r : Fin 1 → ℕ) : maxInternalRank r = 0 := by
  simp [maxInternalRank_def]

@[simp, grind =] theorem maxInternalRank_one (r : Fin 2 → ℕ) : maxInternalRank r = 0 := by
  rw [maxInternalRank_def]
  have hempty : (Finset.univ.filter fun k : Fin 2 ↦ 0 < k.1 ∧ k.1 < 1) = ∅ := by
    ext k; simp; omega
  rw [hempty]; rfl

private lemma prefixMat_eq_sum_bond_paths {n : ℕ} {m : Fin n → ℕ} {r : Fin (n + 1) → ℕ}
    {R : Type*} [CommSemiring R] (T : TTDecomposition n m r R)
    (k : ℕ) (hk : k ≤ n) (x : (p : Fin n) → Fin (m p))
    (α₀ : Fin (r ⟨0, Nat.zero_lt_succ n⟩)) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    T.prefixMat k hk x α₀ β =
      ∑ γ : (j : Fin (k + 1)) →
          Fin (r ⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hk)⟩),
        if (γ 0).1 = α₀.1 ∧ (γ (Fin.last k)).1 = β.1 then
          ∏ q : Fin k, T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩
            (γ q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) (γ q.succ)
        else 0 := by
  have hcc : ∀ {q₁ q₂ : Fin n} (hq : q₁ = q₂)
      {a₁ : Fin (r q₁.castSucc)} {a₂ : Fin (r q₂.castSucc)} (ha : a₁.1 = a₂.1)
      {s₁ : Fin (m q₁)} {s₂ : Fin (m q₂)} (hs : s₁.1 = s₂.1)
      {b₁ : Fin (r q₁.succ)} {b₂ : Fin (r q₂.succ)} (hb : b₁.1 = b₂.1),
      T.cores q₁ a₁ s₁ b₁ = T.cores q₂ a₂ s₂ b₂ := by
    rintro q _ rfl a₁ a₂ ha s₁ s₂ hs b₁ b₂ hb; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]
  induction k with
  | zero =>
    rw [TTDecomposition.prefixMat_zero, Matrix.one_apply]
    let e : ((j : Fin 1) → Fin (r ⟨j.1, Nat.lt_succ_of_le
        (Nat.le_trans (Nat.le_of_lt_succ j.2) hk)⟩)) ≃ Fin (r ⟨0, Nat.zero_lt_succ n⟩) :=
      { toFun := fun γ ↦ γ 0
        invFun := fun a j ↦ Fin.cast (congr_arg r (Fin.ext (by simp [Fin.eq_zero j]))) a
        left_inv := fun γ ↦ by ext j; fin_cases j; rfl
        right_inv := fun _ ↦ rfl }
    symm
    rw [← e.symm.sum_comp]
    by_cases hαβ : α₀ = β
    · subst hαβ
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single α₀]
      · have h0 : (e.symm α₀ 0).1 = α₀.1 := rfl
        have hl : (e.symm α₀ (Fin.last 0)).1 = α₀.1 := rfl
        rw [h0, hl, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]; simp
      · intro c _ hc
        have h0 : (e.symm c 0).1 = c.1 := rfl
        rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.1) hc]
      · intro h; exact False.elim (h (Finset.mem_univ α₀))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαβ]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have h0 : (e.symm c 0).1 = c.1 := rfl
      have hl : (e.symm c (Fin.last 0)).1 = c.1 := rfl
      rw [h0, hl]
      exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Fin.ext (h1.symm.trans h2)) hαβ
  | succ k ih =>
    have hlhs : T.prefixMat (k + 1) hk x α₀ β =
        ∑ μ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          T.prefixMat k (Nat.le_of_succ_le hk) x α₀ μ *
            T.slice ⟨k, hk⟩ (x ⟨k, hk⟩) μ β := by
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    rw [hlhs]
    let B (j : Fin (k + 2)) : Type :=
      Fin (r ⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hk)⟩)
    let e : (B (Fin.last (k + 1)) × ((j : Fin (k + 1)) → B j.castSucc)) ≃
        ((j : Fin (k + 2)) → B j) := Fin.snocEquiv B
    have he_init : ∀ (δ : B (Fin.last (k + 1))) (γ₀ : (j : Fin (k + 1)) → B j.castSucc)
        (i : Fin (k + 1)), (e (δ, γ₀) i.castSucc).1 = (γ₀ i).1 :=
      fun δ γ₀ i ↦ congr_arg Fin.val (@Fin.snoc_castSucc (k + 1) B δ γ₀ i)
    have he_last : ∀ (δ : B (Fin.last (k + 1))) (γ₀ : (j : Fin (k + 1)) → B j.castSucc),
        (e (δ, γ₀) (Fin.last (k + 1))).1 = δ.1 :=
      fun δ γ₀ ↦ congr_arg Fin.val (@Fin.snoc_last (k + 1) B δ γ₀)
    symm
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsplit : (∑ δ : B (Fin.last (k + 1)), ∑ γ₀ : (j : Fin (k + 1)) → B j.castSucc,
        if (e (δ, γ₀) 0).1 = α₀.1 ∧ (e (δ, γ₀) (Fin.last (k + 1))).1 = β.1 then
          ∏ q : Fin (k + 1), T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩
            (e (δ, γ₀) q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) (e (δ, γ₀) q.succ)
        else 0) =
      ∑ γ₀ : (j : Fin (k + 1)) → B j.castSucc,
        if (e (β, γ₀) 0).1 = α₀.1 ∧ (e (β, γ₀) (Fin.last (k + 1))).1 = β.1 then
          ∏ q : Fin (k + 1), T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩
            (e (β, γ₀) q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) (e (β, γ₀) q.succ)
        else 0 := by
      refine Finset.sum_eq_single β (fun δ _ hδ ↦ Finset.sum_eq_zero fun γ₀ _ ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ β)))
      exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ absurd (Fin.ext ((he_last δ γ₀).symm.trans h2)) hδ
    rw [hsplit]
    have h01 : ∀ γ₀ : (j : Fin (k + 1)) → B j.castSucc,
        (if (e (β, γ₀) 0).1 = α₀.1 ∧ (e (β, γ₀) (Fin.last (k + 1))).1 = β.1 then
          ∏ q : Fin (k + 1), T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩
            (e (β, γ₀) q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) (e (β, γ₀) q.succ)
        else 0) =
        if (γ₀ 0).1 = α₀.1 then
          (∏ q : Fin k, T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩
            (γ₀ q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩)
            (γ₀ q.succ)) * T.cores ⟨k, hk⟩ (γ₀ (Fin.last k)) (x ⟨k, hk⟩) β
        else 0 := fun γ₀ ↦ by
      have h0v : (e (β, γ₀) 0).1 = (γ₀ 0).1 := he_init β γ₀ 0
      have hlv : (e (β, γ₀) (Fin.last (k + 1))).1 = β.1 := he_last β γ₀
      by_cases h0 : (γ₀ 0).1 = α₀.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0v.trans h0, hlv⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun q _ ↦
            hcc rfl (he_init β γ₀ q.castSucc) rfl ?_
          have hidx : q.castSucc.succ = q.succ.castSucc := Fin.ext rfl
          exact (congr_arg (fun i ↦ (e (β, γ₀) i).1) hidx).trans (he_init β γ₀ q.succ)
        · refine hcc rfl (he_init β γ₀ (Fin.last k)) rfl ?_
          have hidx : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
          exact (congr_arg (fun i ↦ (e (β, γ₀) i).1) hidx).trans hlv
      · rw [ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd (h0v.symm.trans h1) h0,
          ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    simp_rw [h01]
    symm
    calc
      _ = ∑ μ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            ∑ γ₀ : (j : Fin (k + 1)) → B j.castSucc,
              (if (γ₀ 0).1 = α₀.1 ∧ (γ₀ (Fin.last k)).1 = μ.1 then
                ∏ q : Fin k, T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩
                  (γ₀ q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩)
                  (γ₀ q.succ)
              else 0) * T.cores ⟨k, hk⟩ μ (x ⟨k, hk⟩) β := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [ih (Nat.le_of_succ_le hk) μ, TTDecomposition.slice_apply, Finset.sum_mul]
          rfl
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
          have hsingle :
              (∑ μ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
                (if (γ₀ 0).1 = α₀.1 ∧ (γ₀ (Fin.last k)).1 = μ.1 then
                  ∏ q : Fin k, T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩
                    (γ₀ q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩)
                    (γ₀ q.succ)
                else 0) * T.cores ⟨k, hk⟩ μ (x ⟨k, hk⟩) β) =
              (if (γ₀ 0).1 = α₀.1 ∧ (γ₀ (Fin.last k)).1 = (γ₀ (Fin.last k)).1 then
                ∏ q : Fin k, T.cores ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩
                  (γ₀ q.castSucc) (x ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩)
                  (γ₀ q.succ)
              else 0) * T.cores ⟨k, hk⟩ (γ₀ (Fin.last k)) (x ⟨k, hk⟩) β := by
            refine Finset.sum_eq_single (γ₀ (Fin.last k)) (fun μ _ hμ ↦ ?_)
              (fun h ↦ False.elim (h (Finset.mem_univ _)))
            have hne : (γ₀ (Fin.last k)).1 ≠ μ.1 := Fin.ext_iff.not.mp (Ne.symm hμ)
            rw [ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ absurd h2 hne, zero_mul]
          refine hsingle.trans ?_
          by_cases h0 : (γ₀ 0).1 = α₀.1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, rfl⟩ h,
              ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
          · rw [ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd h1 h0,
              ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_mul]

/-- Open-boundary chain-product expansion of `TTDecomposition.eval`: when `r 0 = 1` and
`r (Fin.last n) = 1`, `T.eval x` equals the sum over all bond-index trajectories
`α : (k : Fin (n + 1)) → Fin (r k)` of `∏ p : Fin n, G_p(α_p, x_p, α_{p + 1})`. -/
theorem ttEval_eq_sum_prod_cores {n : ℕ} {m : Fin n → ℕ} {r : Fin (n + 1) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n m r R) (hr : IsOpenBoundaryRank r) (x : (p : Fin n) → Fin (m p)) :
    T.eval x = ∑ α : (k : Fin (n + 1)) → Fin (r k),
      ∏ p : Fin n, T.cores p (α p.castSucc) (x p) (α p.succ) := by
  rw [TTDecomposition.eval_def, prefixMat_eq_sum_bond_paths T n le_rfl x]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hr0 : r ⟨0, Nat.zero_lt_succ n⟩ = 1 := hr.1
  have hrn : r ⟨n, Nat.lt_succ_self n⟩ = 1 := hr.2
  have h0 : (α 0).1 = 0 := by have hlt : (α 0).1 < r ⟨0, _⟩ := (α 0).2; omega
  have hn : (α (Fin.last n)).1 = 0 := by
    have hlt : (α (Fin.last n)).1 < r ⟨n, _⟩ := (α (Fin.last n)).2; omega
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, hn⟩ h

/-- Explicit interior-bond chain-sum formula for `TTDecomposition.eval` on `d + 2` sites (`≥ 2`
modes), summing solely over the `d + 1` internal bond indices `α_0, …, α_d`:
`G_0(0, x_0, α_0) * (∏ k : Fin d, G_{k+1}(α_k, x_{k+1}, α_{k+1})) * G_{d+1}(α_d, x_{d+1}, 0)`. -/
theorem ttEval_eq_chain_sum {d : ℕ} {m : Fin (d + 2) → ℕ} {r : Fin (d + 3) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last (d + 2)))]
    (T : TTDecomposition (d + 2) m r R) (x : (p : Fin (d + 2)) → Fin (m p)) :
    T.eval x =
      ∑ α : (k : Fin (d + 1)) → Fin (r k.succ.castSucc),
        T.cores 0 ⟨0, NeZero.pos (r 0)⟩ (x 0) (α 0) *
          (∏ k : Fin d, T.cores k.castSucc.succ (α k.castSucc) (x k.castSucc.succ) (α k.succ)) *
          T.cores (Fin.last (d + 1)) (α (Fin.last d)) (x (Fin.last (d + 1)))
            ⟨0, NeZero.pos (r (Fin.last (d + 2)))⟩ := by
  have hcores_congr : ∀ {q₁ q₂ : Fin (d + 2)} (hq : q₁ = q₂)
      {a₁ : Fin (r q₁.castSucc)} {a₂ : Fin (r q₂.castSucc)} (ha : a₁.1 = a₂.1)
      {s₁ : Fin (m q₁)} {s₂ : Fin (m q₂)} (hs : s₁.1 = s₂.1)
      {b₁ : Fin (r q₁.succ)} {b₂ : Fin (r q₂.succ)} (hb : b₁.1 = b₂.1),
      T.cores q₁ a₁ s₁ b₁ = T.cores q₂ a₂ s₂ b₂ := by
    rintro q _ rfl a₁ a₂ ha s₁ s₂ hs b₁ b₂ hb; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]
  let r' : Fin (d + 3) → ℕ := fun k ↦ if k.1 = 0 ∨ k.1 = d + 2 then 1 else r k
  have hr' : IsOpenBoundaryRank r' := ⟨by simp [r'], by simp [r', Fin.last]⟩
  have h0' : NeZero (r' 0) := hr'.neZero_zero
  have hn' : NeZero (r' (Fin.last (d + 2))) := hr'.neZero_last
  have hr'_left : ∀ (p : Fin (d + 2)) (hp0 : p.1 ≠ 0), r' p.castSucc = r p.castSucc :=
    fun p hp0 ↦ by
      simp only [r', Fin.val_castSucc, hp0, show p.1 ≠ d + 2 by omega, or_self, ↓reduceIte]
  have hr'_right : ∀ (p : Fin (d + 2)) (hpn : p.1 + 1 ≠ d + 2), r' p.succ = r p.succ :=
    fun p hpn ↦ by simp only [r', Fin.val_succ, Nat.succ_ne_zero, hpn, or_self, ↓reduceIte]
  let T' : TTDecomposition (d + 2) m r' R :=
    { cores := fun p a s b ↦
        T.cores p
          (if hp0 : p.1 = 0 then
             ⟨0, by have hp : p = 0 := Fin.ext hp0; subst hp; exact NeZero.pos (r 0)⟩
           else Fin.cast (hr'_left p hp0) a)
          s
          (if hpn : p.1 + 1 = d + 2 then
             ⟨0, by
               have hp : p.succ = Fin.last (d + 2) := Fin.ext (by simp [hpn])
               rw [hp]; exact NeZero.pos (r (Fin.last (d + 2)))⟩
           else Fin.cast (hr'_right p hpn) b) }
  have hpref_eq : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d + 1)
      (β : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩)),
      T.prefixMat k (Nat.le_succ_of_le hk) x ⟨0, NeZero.pos (r 0)⟩ β =
        T'.prefixMat k (Nat.le_succ_of_le hk) x ⟨0, NeZero.pos (r' 0)⟩
          (Fin.cast (by
            simp only [r', show k ≠ 0 by omega, show k ≠ d + 2 by omega, or_self, ↓reduceIte])
            β) := by
    intro k hk1 hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro β
      by_cases hk0 : k = 0
      · subst hk0
        rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
          TTDecomposition.slice_apply, TTDecomposition.prefixMat_succ,
          TTDecomposition.prefixMat_zero, Matrix.one_mul, TTDecomposition.slice_apply]
        simp only [T', ↓reduceDIte, show ¬ (0 + 1 = d + 2) by omega]
        exact hcores_congr rfl rfl rfl rfl
      · rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, TTDecomposition.prefixMat_succ,
          Matrix.mul_apply]
        have heq_rk : r ⟨k, by omega⟩ = r' ⟨k, by omega⟩ := by
          simp only [r', hk0, show k ≠ d + 2 by omega, or_self, ↓reduceIte]
        refine Fintype.sum_equiv (finCongr heq_rk) _ _ fun γ ↦ ?_
        rw [ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hk) γ, TTDecomposition.slice_apply,
          TTDecomposition.slice_apply]
        congr 1
        simp only [T', hk0, show k + 1 ≠ d + 2 by omega, ↓reduceDIte]
        exact hcores_congr rfl rfl rfl rfl
  have heval_eq : T.eval x = T'.eval x := by
    rw [TTDecomposition.eval_eq_last_core, TTDecomposition.eval_eq_last_core]
    have heq_rd : r ⟨d + 1, by omega⟩ = r' ⟨d + 1, by omega⟩ := by simp [r']
    refine Fintype.sum_equiv (finCongr heq_rd) _ _ fun γ ↦ ?_
    rw [hpref_eq (d + 1) (by omega) le_rfl γ]
    congr 1
    simp only [T', Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]
    exact hcores_congr rfl rfl rfl rfl
  rw [heval_eq, ttEval_eq_sum_prod_cores T' hr' x]
  let B0 : Fin (d + 3) → Type := fun k ↦ Fin (r' k)
  let B1 : Fin (d + 2) → Type := fun k ↦ Fin (r' k.succ)
  have hB0_zero : r' 0 = 1 := hr'.1
  have hB1_last : r' (Fin.last (d + 1)).succ = 1 := by rw [Fin.succ_last]; exact hr'.2
  have h0_uniq : Unique (B0 0) :=
    ⟨⟨⟨0, by simp [hB0_zero]⟩⟩, fun a ↦ Fin.ext (Nat.lt_one_iff.mp (hB0_zero ▸ a.2))⟩
  have hn_uniq : Unique (B1 (Fin.last (d + 1))) :=
    ⟨⟨⟨0, by dsimp [B1]; rw [← Fin.succ_last, hB1_last]; exact Nat.zero_lt_one⟩⟩,
      fun a ↦ Fin.ext (Nat.lt_one_iff.mp (by
        have ha : a.1 < r' (Fin.last (d + 1 + 1)) := a.2
        rw [hr'.2] at ha; exact ha))⟩
  have hcast_inv : ∀ k : Fin (d + 1), r' k.succ.castSucc = r k.succ.castSucc := fun k ↦ by
    simp only [r', Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero,
      show k.1 + 1 ≠ d + 2 by omega, or_self, ↓reduceIte]
  let e_mid : ((k : Fin (d + 1)) → Fin (r k.succ.castSucc)) ≃ ((k : Fin (d + 1)) → B1 k.castSucc) :=
    Equiv.piCongrRight fun k ↦ finCongr (by
      change r k.succ.castSucc = r' k.castSucc.succ
      rw [← Fin.succ_castSucc]; exact (hcast_inv k).symm)
  let e1 : ((k : Fin (d + 1)) → B1 k.castSucc) ≃ ((k : Fin (d + 2)) → B1 k) :=
    (Equiv.uniqueProd _ (B1 (Fin.last (d + 1)))).symm.trans (Fin.snocEquiv B1)
  let e2 : ((k : Fin (d + 2)) → B0 k.succ) ≃ ((k : Fin (d + 3)) → B0 k) :=
    (Equiv.uniqueProd _ (B0 0)).symm.trans (Fin.consEquiv B0)
  let e : ((k : Fin (d + 1)) → Fin (r k.succ.castSucc)) ≃ ((k : Fin (d + 3)) → Fin (r' k)) :=
    (e_mid.trans e1).trans e2
  have he_val : ∀ (α : (k : Fin (d + 1)) → Fin (r k.succ.castSucc)) (j : Fin (d + 1)),
      (e α j.castSucc.succ).1 = (α j).1 := fun α j ↦ by
    have hcons : e α j.castSucc.succ = e1 (e_mid α) j.castSucc :=
      @Fin.cons_succ (d + 2) B0 default (e1 (e_mid α)) j.castSucc
    have hsnoc : e1 (e_mid α) j.castSucc = e_mid α j :=
      @Fin.snoc_castSucc (d + 1) B1 default (e_mid α) j
    rw [hcons, hsnoc]; rfl
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hfirst : T'.cores (0 : Fin (d + 1)).castSucc (e α (0 : Fin (d + 1)).castSucc.castSucc)
      (x (0 : Fin (d + 1)).castSucc) (e α (0 : Fin (d + 1)).castSucc.succ) =
      T.cores 0 ⟨0, NeZero.pos (r 0)⟩ (x 0) (α 0) := by
    simp only [T', Fin.val_castSucc, Fin.val_zero, ↓reduceDIte, show ¬ (0 + 1 = d + 2) by omega]
    refine hcores_congr rfl rfl rfl ?_
    rw [Fin.val_cast]; exact he_val α 0
  have hlast : T'.cores (Fin.last (d + 1)) (e α (Fin.last (d + 1)).castSucc)
      (x (Fin.last (d + 1))) (e α (Fin.last (d + 1)).succ) =
      T.cores (Fin.last (d + 1)) (α (Fin.last d)) (x (Fin.last (d + 1)))
        ⟨0, NeZero.pos (r (Fin.last (d + 2)))⟩ := by
    simp only [T', Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]
    refine hcores_congr rfl ?_ rfl rfl
    rw [Fin.val_cast]
    have hidx : (Fin.last (d + 1)).castSucc = (Fin.last d).castSucc.succ := Fin.ext (by simp)
    exact (congr_arg (fun i ↦ (e α i).1) hidx).trans (he_val α (Fin.last d))
  have hmid : (∏ k : Fin d, T'.cores k.succ.castSucc (e α k.succ.castSucc.castSucc)
      (x k.succ.castSucc) (e α k.succ.castSucc.succ)) =
      ∏ k : Fin d, T.cores k.castSucc.succ (α k.castSucc) (x k.castSucc.succ) (α k.succ) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [T', Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero,
      show k.1 + 1 + 1 ≠ d + 2 by omega, ↓reduceDIte]
    have hp_eq : k.succ.castSucc = k.castSucc.succ := Fin.succ_castSucc k
    refine hcores_congr hp_eq ?_ (by cases hp_eq; rfl) ?_
    · rw [Fin.val_cast]
      have hidx : k.succ.castSucc.castSucc = k.castSucc.castSucc.succ := Fin.ext (by simp)
      exact (congr_arg (fun i ↦ (e α i).1) hidx).trans (he_val α k.castSucc)
    · rw [Fin.val_cast]
      exact he_val α k.succ
  rw [hfirst, hmid, hlast, mul_assoc]

end OpenBoundaryAndRank

/-! ### 3. Born machine normalization constant, transfer matrices, and probability density -/

section BornMachineDensity

/-- Born machine normalization constant `Z_θ = ∑_{z ∈ {0, 1}^n} (T.eval z)^2`. -/
def bornNormConst {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) : ℝ :=
  ∑ z : Fin n → Fin 2, (T.eval z) ^ 2

theorem bornNormConst_def {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    bornNormConst T = ∑ z : Fin n → Fin 2, (T.eval z) ^ 2 := rfl

/-- The Born machine normalization constant `Z_θ` is always nonnegative. -/
theorem bornNormConst_nonneg {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    0 ≤ bornNormConst T :=
  Finset.sum_nonneg fun z _ ↦ sq_nonneg (T.eval z)

@[simp, grind =] theorem bornNormConst_eq_zero_iff {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] {T : TTDecomposition n (fun _ ↦ 2) r ℝ} :
    bornNormConst T = 0 ↔ T.eval = 0 := by
  rw [bornNormConst_def, Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ sq_nonneg (T.eval z)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

@[simp, grind =] theorem bornNormConst_pos_iff {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] {T : TTDecomposition n (fun _ ↦ 2) r ℝ} :
    0 < bornNormConst T ↔ T.eval ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (bornNormConst_nonneg T), ne_comm, ne_eq,
    bornNormConst_eq_zero_iff]

/-- Site-`p` Kronecker transfer matrix `E_p = ∑_{s ∈ Fin 2} G_p[:, s, :] ⊗ G_p[:, s, :]` of shape
`(r_p × r_p) × (r_{p + 1} × r_{p + 1})` for `O(n)` contraction of `Z_θ`. -/
def bornTransferMat {n : ℕ} {r : Fin (n + 1) → ℕ} (T : TTDecomposition n (fun _ ↦ 2) r ℝ)
    (p : Fin n) :
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩) × Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
      (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩) × Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) ℝ :=
  ∑ s : Fin 2, T.slice p s ⊗ₖ T.slice p s

theorem bornTransferMat_def {n : ℕ} {r : Fin (n + 1) → ℕ} (T : TTDecomposition n (fun _ ↦ 2) r ℝ)
    (p : Fin n) :
    bornTransferMat T p = ∑ s : Fin 2, T.slice p s ⊗ₖ T.slice p s := rfl

@[simp, grind =] theorem bornTransferMat_apply {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (p : Fin n)
    (α α' : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β β' : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    bornTransferMat T p (α, α') (β, β') =
      ∑ s : Fin 2, T.cores p α s β * T.cores p α' s β' := by
  simp [bornTransferMat_def, Matrix.sum_apply]

/-- Left-prefix transfer-matrix chain `E_0 * E_1 * ⋯ * E_{k - 1}` up to bond `k ≤ n`. -/
def bornTransferPrefix {n : ℕ} {r : Fin (n + 1) → ℕ} (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    (k : ℕ) → (hk : k ≤ n) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ n⟩) × Fin (r ⟨0, Nat.zero_lt_succ n⟩))
        (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩) × Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _ => 1
  | k + 1, hk => bornTransferPrefix T k (Nat.le_of_succ_le hk) * bornTransferMat T ⟨k, hk⟩

@[simp, grind =] theorem bornTransferPrefix_zero {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (h0 : 0 ≤ n) :
    bornTransferPrefix T 0 h0 = 1 := rfl

@[simp, grind =] theorem bornTransferPrefix_succ {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (k : ℕ) (hk : k + 1 ≤ n) :
    bornTransferPrefix T (k + 1) hk =
      bornTransferPrefix T k (Nat.le_of_succ_le hk) * bornTransferMat T ⟨k, hk⟩ := rfl

private def prefixChain {n : ℕ} {r : Fin (n + 1) → ℕ} (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    (k : ℕ) → (hk : k ≤ n) → (Fin k → Fin 2) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ n⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _, _ => 1
  | k + 1, hk, w =>
    prefixChain T k (Nat.le_of_succ_le hk) (Fin.init w) * T.slice ⟨k, hk⟩ (w (Fin.last k))

private lemma prefixChain_eq_prefixMat {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (k : ℕ) (hk : k ≤ n) (z : Fin n → Fin 2) :
    prefixChain T k hk (fun q : Fin k ↦ z ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) =
      T.prefixMat k hk z := by
  induction k with
  | zero => rw [prefixChain, TTDecomposition.prefixMat_zero]
  | succ k ih =>
    rw [prefixChain, TTDecomposition.prefixMat_succ, ← ih (Nat.le_of_succ_le hk)]; rfl

private lemma bornTransferPrefix_eq_sum_kronecker {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (k : ℕ) (hk : k ≤ n) :
    bornTransferPrefix T k hk =
      ∑ w : Fin k → Fin 2, prefixChain T k hk w ⊗ₖ prefixChain T k hk w := by
  induction k with
  | zero =>
    have huniq : Unique (Fin 0 → Fin 2) := inferInstance
    rw [bornTransferPrefix_zero, Fintype.sum_unique, prefixChain, Matrix.one_kronecker_one]
  | succ k ih =>
    rw [bornTransferPrefix_succ, ih (Nat.le_of_succ_le hk), bornTransferMat_def,
      Matrix.mul_sum]
    have hmul : ∀ s : Fin 2,
        (∑ w : Fin k → Fin 2,
          prefixChain T k (Nat.le_of_succ_le hk) w ⊗ₖ prefixChain T k (Nat.le_of_succ_le hk) w) *
          (T.slice ⟨k, hk⟩ s ⊗ₖ T.slice ⟨k, hk⟩ s) =
        ∑ w : Fin k → Fin 2,
          (prefixChain T k (Nat.le_of_succ_le hk) w * T.slice ⟨k, hk⟩ s) ⊗ₖ
            (prefixChain T k (Nat.le_of_succ_le hk) w * T.slice ⟨k, hk⟩ s) := fun s ↦ by
      rw [Matrix.sum_mul]
      exact Finset.sum_congr rfl fun w _ ↦ (Matrix.mul_kronecker_mul _ _ _ _).symm
    refine (Finset.sum_congr rfl fun s _ ↦ hmul s).trans ?_
    let e : (Fin 2 × (Fin k → Fin 2)) ≃ (Fin (k + 1) → Fin 2) := Fin.snocEquiv (fun _ ↦ Fin 2)
    symm
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hinit : Fin.init (e (s, u)) = u := @Fin.init_snoc k (fun _ ↦ Fin 2) s u
    have hlast : e (s, u) (Fin.last k) = s := @Fin.snoc_last k (fun _ ↦ Fin 2) s u
    rw [show prefixChain T (k + 1) hk (e (s, u)) =
        prefixChain T k (Nat.le_of_succ_le hk) (Fin.init (e (s, u))) *
          T.slice ⟨k, hk⟩ (e (s, u) (Fin.last k)) from rfl, hinit, hlast]

/-- **Transfer-matrix contraction identity for `Z_θ`**: the `((0, 0), (0, 0))` entry of the `n`-step
transfer-matrix product `bornTransferPrefix T n le_rfl` equals `bornNormConst T`. -/
theorem bornNormConst_eq_transferContract {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    bornNormConst T =
      bornTransferPrefix T n le_rfl
        (⟨0, NeZero.pos (r 0)⟩, ⟨0, NeZero.pos (r 0)⟩)
        (⟨0, NeZero.pos (r (Fin.last n))⟩, ⟨0, NeZero.pos (r (Fin.last n))⟩) := by
  rw [bornTransferPrefix_eq_sum_kronecker T n le_rfl, Matrix.sum_apply, bornNormConst_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [prefixChain_eq_prefixMat T n le_rfl z, Matrix.kroneckerMap_apply, TTDecomposition.eval_def,
    sq]

/-- Under open-boundary ranks `r 0 = 1` and `r (Fin.last n) = 1`, every entry of the `1 × 1`
contracted transfer matrix `bornTransferPrefix T n le_rfl` equals `bornNormConst T`. -/
theorem bornTransferPrefix_apply_of_isOpenBoundaryRank {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (T : TTDecomposition n (fun _ ↦ 2) r ℝ)
    (hr : IsOpenBoundaryRank r)
    (a : Fin (r ⟨0, Nat.zero_lt_succ n⟩) × Fin (r ⟨0, Nat.zero_lt_succ n⟩))
    (b : Fin (r ⟨n, Nat.lt_succ_self n⟩) × Fin (r ⟨n, Nat.lt_succ_self n⟩)) :
    bornTransferPrefix T n le_rfl a b = bornNormConst T := by
  have hr0 : r ⟨0, Nat.zero_lt_succ n⟩ = 1 := hr.1
  have hrn : r ⟨n, Nat.lt_succ_self n⟩ = 1 := hr.2
  have ha : a = (⟨0, NeZero.pos (r 0)⟩, ⟨0, NeZero.pos (r 0)⟩) := by
    apply Prod.ext <;> apply Fin.ext
    · have hlt : a.1.1 < r ⟨0, _⟩ := a.1.2; change a.1.1 = 0; omega
    · have hlt : a.2.1 < r ⟨0, _⟩ := a.2.2; change a.2.1 = 0; omega
  have hb : b = (⟨0, NeZero.pos (r (Fin.last n))⟩, ⟨0, NeZero.pos (r (Fin.last n))⟩) := by
    apply Prod.ext <;> apply Fin.ext
    · have hlt : b.1.1 < r ⟨n, _⟩ := b.1.2; change b.1.1 = 0; omega
    · have hlt : b.2.1 < r ⟨n, _⟩ := b.2.2; change b.2.1 = 0; omega
  rw [ha, hb, ← bornNormConst_eq_transferContract]

/-- Born machine probability distribution `p_θ(x) = (T.eval x)^2 / Z_θ` on `Fin n → Fin 2`. -/
noncomputable def bornMachineDist {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (x : Fin n → Fin 2) : ℝ :=
  (T.eval x) ^ 2 / bornNormConst T

theorem bornMachineDist_def {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    bornMachineDist T = fun x ↦ (T.eval x) ^ 2 / bornNormConst T := rfl
@[simp, grind =] theorem bornMachineDist_apply {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (x : Fin n → Fin 2) :
    bornMachineDist T x = (T.eval x) ^ 2 / bornNormConst T := rfl

/-- Pointwise nonnegativity `0 ≤ bornMachineDist T x`. -/
theorem bornMachineDist_nonneg {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (x : Fin n → Fin 2) :
    0 ≤ bornMachineDist T x :=
  div_nonneg (sq_nonneg _) (bornNormConst_nonneg T)

/-- Whenever `T.eval ≠ 0`, `bornMachineDist T` sums to `1` over `Fin n → Fin 2`. -/
theorem sum_bornMachineDist_eq_one {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {T : TTDecomposition n (fun _ ↦ 2) r ℝ} (hT : T.eval ≠ 0) :
    ∑ x : Fin n → Fin 2, bornMachineDist T x = 1 := by
  have hZ : bornNormConst T ≠ 0 := (bornNormConst_pos_iff.mpr hT).ne'
  simp only [bornMachineDist_apply, ← Finset.sum_div, ← bornNormConst_def]
  exact div_self hZ

/-- Whenever `T.eval ≠ 0`, `bornMachineDist T` is a probability distribution on `Fin n → Fin 2`. -/
theorem isProbDist_bornMachineDist {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {T : TTDecomposition n (fun _ ↦ 2) r ℝ} (hT : T.eval ≠ 0) :
    IsProbDist (bornMachineDist T) :=
  isProbDist_iff.mpr ⟨bornMachineDist_nonneg T, sum_bornMachineDist_eq_one hT⟩

/-- Scaling `T` by any scalar `c` (for `0 < n`) scales `bornNormConst` by `c^2`. -/
theorem bornNormConst_smul {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (c : ℝ) (hn : 0 < n) :
    bornNormConst (T.smul c) = c ^ 2 * bornNormConst T := by
  rw [bornNormConst_def, T.eval_smul c hn, bornNormConst_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Projective scale invariance of `bornMachineDist`: scaling an MPS by `c ≠ 0` (`0 < n`) leaves
`bornMachineDist` unchanged. -/
theorem bornMachineDist_smul {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) {c : ℝ} (hc : c ≠ 0) (hn : 0 < n) :
    bornMachineDist (T.smul c) = bornMachineDist T := by
  ext x
  rw [bornMachineDist_apply, bornMachineDist_apply, bornNormConst_smul T c hn, T.eval_smul c hn,
    Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Predicate asserting that `p : (Fin n → Fin 2) → ℝ` is realized by an open-boundary MPS Born
machine with maximal internal bond rank at most `rMax` and strictly positive partition function. -/
def IsBornMachineRepresentable (n rMax : ℕ) (p : (Fin n → Fin 2) → ℝ) : Prop :=
  ∃ (r : Fin (n + 1) → ℕ) (h0 : NeZero (r 0)) (hn : NeZero (r (Fin.last n)))
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ),
    r 0 = 1 ∧ r (Fin.last n) = 1 ∧ maxInternalRank r ≤ rMax ∧
      0 < @bornNormConst n r h0 hn T ∧ @bornMachineDist n r h0 hn T = p

theorem isBornMachineRepresentable_def (n rMax : ℕ) (p : (Fin n → Fin 2) → ℝ) :
    IsBornMachineRepresentable n rMax p ↔
      ∃ (r : Fin (n + 1) → ℕ) (h0 : NeZero (r 0)) (hn : NeZero (r (Fin.last n)))
        (T : TTDecomposition n (fun _ ↦ 2) r ℝ),
        r 0 = 1 ∧ r (Fin.last n) = 1 ∧ maxInternalRank r ≤ rMax ∧
          0 < @bornNormConst n r h0 hn T ∧ @bornMachineDist n r h0 hn T = p := Iff.rfl

/-- Constructor for `IsBornMachineRepresentable` from an open-boundary MPS witness. -/
theorem IsBornMachineRepresentable.of_mps {n rMax : ℕ} {p : (Fin n → Fin 2) → ℝ}
    {r : Fin (n + 1) → ℕ} [h0 : NeZero (r 0)] [hn : NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (hr0 : r 0 = 1) (hrn : r (Fin.last n) = 1)
    (hmax : maxInternalRank r ≤ rMax) (hpos : 0 < bornNormConst T) (hp : bornMachineDist T = p) :
    IsBornMachineRepresentable n rMax p :=
  ⟨r, h0, hn, T, hr0, hrn, hmax, hpos, hp⟩

/-- Monotonicity of `IsBornMachineRepresentable` in the internal bond-rank budget `rMax`. -/
theorem IsBornMachineRepresentable.mono {n rMax₁ rMax₂ : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hle : rMax₁ ≤ rMax₂) (hp : IsBornMachineRepresentable n rMax₁ p) :
    IsBornMachineRepresentable n rMax₂ p := by
  obtain ⟨r, h0, hn, T, hr0, hrn, hmax, hpos, hdist⟩ := hp
  exact ⟨r, h0, hn, T, hr0, hrn, hmax.trans hle, hpos, hdist⟩

/-- Every Born-machine-representable function `p` is a valid probability distribution. -/
theorem IsBornMachineRepresentable.isProbDist {n rMax : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hp : IsBornMachineRepresentable n rMax p) : IsProbDist p := by
  obtain ⟨r, h0, hn, T, _, _, _, hpos, rfl⟩ := hp
  exact isProbDist_bornMachineDist (bornNormConst_pos_iff.mp hpos)

end BornMachineDensity

/-! ### 4. Empirical and population negative log-likelihood and Kullback-Leibler gap -/

section LikelihoodAndKL

/-- Empirical negative log-likelihood `NLL_BM(θ) = -B⁻¹ * ∑_{j = 0}^{B - 1} log(p_θ(samples j))` of
an MPS Born machine `T` on a dataset `samples` of size `B`. -/
noncomputable def bornMachineEmpiricalNLL {n B : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (samples : Fin B → (Fin n → Fin 2)) (T : TTDecomposition n (fun _ ↦ 2) r ℝ) : ℝ :=
  -(B : ℝ)⁻¹ * ∑ j : Fin B, Real.log (bornMachineDist T (samples j))

theorem bornMachineEmpiricalNLL_def {n B : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (samples : Fin B → (Fin n → Fin 2)) (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    bornMachineEmpiricalNLL samples T =
      -(B : ℝ)⁻¹ * ∑ j : Fin B, Real.log (bornMachineDist T (samples j)) := rfl

/-- When `0 < B` and `bornMachineDist T` is strictly positive on every observed sample, the
empirical negative log-likelihood is nonnegative. -/
theorem bornMachineEmpiricalNLL_nonneg {n B : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {samples : Fin B → (Fin n → Fin 2)} {T : TTDecomposition n (fun _ ↦ 2) r ℝ}
    (hB : 0 < B) (hpos : ∀ j : Fin B, 0 < bornMachineDist T (samples j)) :
    0 ≤ bornMachineEmpiricalNLL samples T := by
  have hT : T.eval ≠ 0 := by
    intro hzero
    have hj0 := hpos ⟨0, hB⟩
    rw [bornMachineDist_apply, hzero, Pi.zero_apply, sq, zero_mul, zero_div] at hj0
    exact lt_irrefl 0 hj0
  have hprob : IsProbDist (bornMachineDist T) := isProbDist_bornMachineDist hT
  rw [bornMachineEmpiricalNLL_def, neg_mul, neg_nonneg]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg B)) ?_
  exact Finset.sum_nonpos fun j _ ↦ Real.log_nonpos (hpos j).le (hprob.le_one (samples j))

/-- Bridge identifying `bornMachineEmpiricalNLL` on an `Ω`-indexed sample `X` with
`ProbabilityTheory.empiricalMean` of `fun y ↦ -Real.log (bornMachineDist T y)`. -/
theorem bornMachineEmpiricalNLL_eq_empiricalMean {n B : ℕ} {Ω : Type*} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (X : Fin B → Ω → (Fin n → Fin 2)) (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (ω : Ω) :
    bornMachineEmpiricalNLL (fun j ↦ X j ω) T =
      ProbabilityTheory.empiricalMean X (fun y ↦ -Real.log (bornMachineDist T y)) ω := by
  rw [bornMachineEmpiricalNLL_def, ProbabilityTheory.empiricalMean_def, Finset.sum_neg_distrib]
  ring

/-- Deterministic-sample bridge expressing `bornMachineEmpiricalNLL samples T` directly via
`ProbabilityTheory.empiricalMean` on `Unit`. -/
theorem bornMachineEmpiricalNLL_eq_empiricalMean_unit {n B : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (samples : Fin B → (Fin n → Fin 2)) (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    bornMachineEmpiricalNLL samples T =
      ProbabilityTheory.empiricalMean (fun j (_ : Unit) ↦ samples j)
        (fun y ↦ -Real.log (bornMachineDist T y)) () :=
  bornMachineEmpiricalNLL_eq_empiricalMean (fun j (_ : Unit) ↦ samples j) T ()

/-- Population negative log-likelihood `-∑_{y ∈ {0, 1}^n} p*(y) log(p_θ(y))` under target
distribution `pStar`. -/
noncomputable def bornMachinePopNLL {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (pStar : (Fin n → Fin 2) → ℝ) (T : TTDecomposition n (fun _ ↦ 2) r ℝ) : ℝ :=
  -∑ y : Fin n → Fin 2, pStar y * Real.log (bornMachineDist T y)

theorem bornMachinePopNLL_def {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (pStar : (Fin n → Fin 2) → ℝ) (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    bornMachinePopNLL pStar T =
      -∑ y : Fin n → Fin 2, pStar y * Real.log (bornMachineDist T y) := rfl

/-- Unbiased expectation bridge: for any `B > 0` measurable samples `X_j : Ω → (Fin n → Fin 2)`
whose marginal law under probability measure `μ` is `pStar`, the expectation of
`bornMachineEmpiricalNLL` equals `bornMachinePopNLL pStar T`. -/
theorem integral_bornMachineEmpiricalNLL_eq_popNLL {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {X : Fin B → Ω → (Fin n → Fin 2)} {pStar : (Fin n → Fin 2) → ℝ}
    (hB : 0 < B) (hmeas : ∀ j : Fin B, Measurable (X j))
    (hlaw : ∀ (j : Fin B) (y : Fin n → Fin 2), μ.real (X j ⁻¹' {y}) = pStar y)
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    (∫ ω, bornMachineEmpiricalNLL (fun j ↦ X j ω) T ∂μ) = bornMachinePopNLL pStar T := by
  let φ : (Fin n → Fin 2) → ℝ := fun y ↦ Real.log (bornMachineDist T y)
  have hdecomp : ∀ (j : Fin B) (ω : Ω),
      φ (X j ω) = ∑ y : Fin n → Fin 2, (X j ⁻¹' {y}).indicator (fun _ ↦ φ y) ω := fun j ω ↦ by
    symm; rw [Finset.sum_eq_single (X j ω)]
    · simp
    · intro y _ hy
      have hnot : ω ∉ X j ⁻¹' ({y} : Set (Fin n → Fin 2)) :=
        fun h ↦ hy (Set.mem_singleton_iff.mp h).symm
      exact Set.indicator_of_notMem hnot _
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hint_ind : ∀ (j : Fin B) (y : Fin n → Fin 2),
      Integrable ((X j ⁻¹' {y}).indicator (fun _ : Ω ↦ φ y)) μ := fun j y ↦
    (integrable_const (φ y)).indicator (hmeas j (measurableSet_singleton y))
  have hint_j : ∀ j : Fin B, Integrable (fun ω ↦ φ (X j ω)) μ := fun j ↦ by
    rw [funext (hdecomp j)]; exact integrable_finsetSum Finset.univ fun y _ ↦ hint_ind j y
  have heval_j : ∀ j : Fin B, (∫ ω, φ (X j ω) ∂μ) = ∑ y : Fin n → Fin 2, pStar y * φ y := fun j ↦ by
    simp_rw [hdecomp j]
    rw [integral_finsetSum Finset.univ fun y _ ↦ hint_ind j y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator_const _ (hmeas j (measurableSet_singleton y)), smul_eq_mul, hlaw j y]
  have hrew : (fun ω ↦ bornMachineEmpiricalNLL (fun j ↦ X j ω) T) =
      fun ω ↦ -(B : ℝ)⁻¹ * ∑ j : Fin B, φ (X j ω) := rfl
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  simp_rw [heval_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [bornMachinePopNLL_def]; dsimp only [φ]; field_simp [hBne]

/-- **Population NLL–KL decomposition**: when `pStar` is supported inside the positive locus of
`bornMachineDist T`, the population NLL equals
`discreteKLDiv pStar (bornMachineDist T) - ∑ y, pStar y * Real.log (pStar y)`. -/
theorem bornMachinePopNLL_eq_discreteKLDiv_sub {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {pStar : (Fin n → Fin 2) → ℝ} {T : TTDecomposition n (fun _ ↦ 2) r ℝ}
    (hsupp : ∀ y : Fin n → Fin 2, pStar y ≠ 0 → 0 < bornMachineDist T y) :
    bornMachinePopNLL pStar T =
      discreteKLDiv pStar (bornMachineDist T) -
        ∑ y : Fin n → Fin 2, pStar y * Real.log (pStar y) := by
  rw [bornMachinePopNLL_def, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : pStar y = 0
  · simp [hy]
  · rw [Real.log_div hy (hsupp y hy).ne']; ring

/-- Entropy form of the population NLL–KL decomposition: for `hpStar : IsProbDist pStar` supported
inside the positive locus of `bornMachineDist T`, `bornMachinePopNLL pStar T` equals
`discreteKLDiv pStar (bornMachineDist T) + pmfShannonEntropyReal hpStar.toPMF`. -/
theorem bornMachinePopNLL_eq_discreteKLDiv_add_entropy {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {pStar : (Fin n → Fin 2) → ℝ} (hpStar : IsProbDist pStar)
    {T : TTDecomposition n (fun _ ↦ 2) r ℝ}
    (hsupp : ∀ y : Fin n → Fin 2, pStar y ≠ 0 → 0 < bornMachineDist T y) :
    bornMachinePopNLL pStar T =
      discreteKLDiv pStar (bornMachineDist T) + pmfShannonEntropyReal hpStar.toPMF := by
  rw [bornMachinePopNLL_eq_discreteKLDiv_sub hsupp, pmfShannonEntropyReal_def, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hpStar.toReal_toPMF_apply y, Real.negMulLog]; ring

private lemma discreteKLDiv_eq_zero_iff_of_isProbDist {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, p x ≠ 0 → 0 < q x) :
    discreteKLDiv p q = 0 ↔ q = p := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ by subst heq; exact discreteKLDiv_self q⟩
  let ψ : X → ℝ := fun x ↦ p x * Real.log (p x / q x) - (p x - q x)
  have hpsi_nn : ∀ x : X, 0 ≤ ψ x := fun x ↦ by
    dsimp only [ψ]
    by_cases hpx : p x = 0
    · simp [hpx, hq.nonneg x]
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hq_pos : 0 < q x := hsupp x hpx
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
      linarith
  have hsum_psi : ∑ x : X, ψ x = discreteKLDiv p q := by
    dsimp only [ψ]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  rw [hzero] at hsum_psi
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hpsi_nn x).mp hsum_psi
  ext x
  have hx := hall x (Finset.mem_univ x)
  dsimp only [ψ] at hx
  by_cases hpx : p x = 0
  · simp [hpx] at hx; linarith
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
    have hq_pos : 0 < q x := hsupp x hpx
    by_contra hqp
    have hrat_ne : q x / p x ≠ 1 := fun h1 ↦ hqp ((div_eq_one_iff_eq hp_pos.ne').mp h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hrat_ne
    rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hp_pos
    have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
    linarith

/-- **Population NLL gap equals KL divergence**: if `bornMachineDist TStar = pStar`, then for any
MPS `T` whose Born machine distribution is positive on `supp(pStar)`, the population NLL excess
`bornMachinePopNLL pStar T - bornMachinePopNLL pStar TStar` equals
`discreteKLDiv pStar (bornMachineDist T)`. -/
theorem bornMachinePopNLL_sub_eq_discreteKLDiv {n : ℕ} {r rStar : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    [NeZero (rStar 0)] [NeZero (rStar (Fin.last n))]
    {pStar : (Fin n → Fin 2) → ℝ} {T : TTDecomposition n (fun _ ↦ 2) r ℝ}
    {TStar : TTDecomposition n (fun _ ↦ 2) rStar ℝ}
    (hsupp : ∀ y : Fin n → Fin 2, pStar y ≠ 0 → 0 < bornMachineDist T y)
    (hTStar : bornMachineDist TStar = pStar) :
    bornMachinePopNLL pStar T - bornMachinePopNLL pStar TStar =
      discreteKLDiv pStar (bornMachineDist T) := by
  rw [bornMachinePopNLL_eq_discreteKLDiv_sub hsupp, bornMachinePopNLL_def, hTStar]
  ring

/-- **Population MLE optimality inequality**: when `pStar` is a probability distribution realized by
`TStar` (`bornMachineDist TStar = pStar`), every MPS `T` with `0 < bornNormConst T` and support
containing `supp(pStar)` satisfies `bornMachinePopNLL pStar TStar ≤ bornMachinePopNLL pStar T`. -/
theorem bornMachinePopNLL_ge_of_eq {n : ℕ} {r rStar : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    [NeZero (rStar 0)] [NeZero (rStar (Fin.last n))]
    {pStar : (Fin n → Fin 2) → ℝ} (hpStar : IsProbDist pStar)
    {T : TTDecomposition n (fun _ ↦ 2) r ℝ}
    {TStar : TTDecomposition n (fun _ ↦ 2) rStar ℝ}
    (hZ : 0 < bornNormConst T)
    (hsupp : ∀ y : Fin n → Fin 2, pStar y ≠ 0 → 0 < bornMachineDist T y)
    (hTStar : bornMachineDist TStar = pStar) :
    bornMachinePopNLL pStar TStar ≤ bornMachinePopNLL pStar T := by
  have hprobT : IsProbDist (bornMachineDist T) :=
    isProbDist_bornMachineDist (bornNormConst_pos_iff.mp hZ)
  have hkl_nn : 0 ≤ discreteKLDiv pStar (bornMachineDist T) :=
    discreteKLDiv_nonneg hpStar.nonneg hprobT.nonneg hpStar.sum_eq_one hprobT.sum_eq_one
      (fun y hy0 ↦ by by_contra hne; exact (hsupp y hne).ne' hy0)
  linarith [bornMachinePopNLL_sub_eq_discreteKLDiv hsupp hTStar]

/-- **Population MLE uniqueness in density space**: under the hypotheses of
`bornMachinePopNLL_ge_of_eq`, `bornMachinePopNLL pStar T = bornMachinePopNLL pStar TStar` if and
only if `bornMachineDist T = pStar`. -/
theorem bornMachinePopNLL_eq_iff {n : ℕ} {r rStar : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    [NeZero (rStar 0)] [NeZero (rStar (Fin.last n))]
    {pStar : (Fin n → Fin 2) → ℝ} (hpStar : IsProbDist pStar)
    {T : TTDecomposition n (fun _ ↦ 2) r ℝ}
    {TStar : TTDecomposition n (fun _ ↦ 2) rStar ℝ}
    (hZ : 0 < bornNormConst T)
    (hsupp : ∀ y : Fin n → Fin 2, pStar y ≠ 0 → 0 < bornMachineDist T y)
    (hTStar : bornMachineDist TStar = pStar) :
    bornMachinePopNLL pStar T = bornMachinePopNLL pStar TStar ↔ bornMachineDist T = pStar := by
  have hprobT : IsProbDist (bornMachineDist T) :=
    isProbDist_bornMachineDist (bornNormConst_pos_iff.mp hZ)
  rw [← sub_eq_zero, bornMachinePopNLL_sub_eq_discreteKLDiv hsupp hTStar]
  exact discreteKLDiv_eq_zero_iff_of_isProbDist hpStar hprobT hsupp

end LikelihoodAndKL

end Papers.arxiv_2505_06419
