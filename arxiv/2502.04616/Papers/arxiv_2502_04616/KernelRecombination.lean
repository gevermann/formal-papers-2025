module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.TemporalKernels
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel Recombination, Optimal Parameter $\eta_*$, and DCC Grönwall Inequality

This module formalizes the kernel recombination transformation, recombined discrete convolution
kernels $d^{(n)}_k$, the optimal recombination parameter analysis (Remark \ref{rem:eta}), and the
discrete complementary convolution (DCC) Grönwall inequality (Lemma \ref{lem:Gron}) from Sections
3.1 and 4 of `arXiv:2502.04616`.

## Main declarations

- `Papers.arxiv_2502_04616.recombinedSeq`,
  `Papers.arxiv_2502_04616.TemporalPartition.recombinedKernel`,
  `Papers.arxiv_2502_04616.bdf2Diff_eq_recombined`,
  `Papers.arxiv_2502_04616.bdf2Diff_eq_recombined_state`.
- `Papers.arxiv_2502_04616.optimalEta`,
  `Papers.arxiv_2502_04616.etaStepBoundCoeff`,
  `Papers.arxiv_2502_04616.etaStepBoundCoeff_properties` (\label{rem:eta}).
- `Papers.arxiv_2502_04616.recombined_discrete_gronwall` (\label{lem:Gron}).

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:491-529, 570-585`: `recombinedSeq`,
  `TemporalPartition.recombinedKernel`, `bdf2Diff_eq_recombined`, `optimalEta`,
  `etaStepBoundCoeff`, `etaStepBoundCoeff_properties` (\label{rem:eta}).
- `Linear_BDF2_sESAV.AllenCahn.tex:831-840`: `recombined_discrete_gronwall` (\label{lem:Gron}).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2502_04616

/-! ### 1. Kernel Recombination Transformation (Section 3.1) -/

section KernelRecombination

section SeqAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Recombined sequence $\psi^0 = \phi^0$, $\psi^k = \phi^k - \eta \phi^{k-1}$ for $k \ge 1$
(\eqref{def:new_ker}). -/
def recombinedSeq (η : ℝ) (ϕ : ℕ → E) (k : ℕ) : E :=
  if k = 0 then ϕ 0 else ϕ k - η • ϕ (k - 1)

theorem recombinedSeq_def (η : ℝ) (ϕ : ℕ → E) (k : ℕ) :
    recombinedSeq η ϕ k = if k = 0 then ϕ 0 else ϕ k - η • ϕ (k - 1) := rfl

@[simp]
theorem recombinedSeq_zero (η : ℝ) (ϕ : ℕ → E) : recombinedSeq η ϕ 0 = ϕ 0 := by
  simp [recombinedSeq_def]

@[simp]
theorem recombinedSeq_succ (η : ℝ) (ϕ : ℕ → E) (k : ℕ) :
    recombinedSeq η ϕ (k + 1) = ϕ (k + 1) - η • ϕ k := by
  simp [recombinedSeq_def]

theorem recombinedSeq_pos (η : ℝ) (ϕ : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    recombinedSeq η ϕ k = ϕ k - η • ϕ (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [recombinedSeq_def, hk0]

/-- Inversion identity $\phi^k = \sum_{\ell=0}^k \eta^{k-\ell} \psi^\ell$
(first part of \eqref{new_ker:f1}). -/
theorem eq_sum_recombinedSeq (η : ℝ) (ϕ : ℕ → E) (k : ℕ) :
    ϕ k = ∑ ℓ ∈ Finset.Icc 0 k, η ^ (k - ℓ) • recombinedSeq η ϕ ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_smul,
      recombinedSeq_succ]
    have hsum :
        ∑ ℓ ∈ Finset.Icc 0 k, η ^ (k + 1 - ℓ) • recombinedSeq η ϕ ℓ =
          η • ∑ ℓ ∈ Finset.Icc 0 k, η ^ (k - ℓ) • recombinedSeq η ϕ ℓ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ_le : ℓ ≤ k := (Finset.mem_Icc.mp hℓ).2
      rw [show k + 1 - ℓ = (k - ℓ) + 1 by omega, pow_succ', mul_smul]
    rw [hsum, ← ih]
    abel

/-- Backward difference inversion
$\nabla_\tau \phi^k = \sum_{\ell=1}^k \eta^{k-\ell} \nabla_\tau \psi^\ell + \eta^k \phi^0$
for $k \ge 1$ (second part of \eqref{new_ker:f1}). -/
theorem nablaTau_eq_sum_recombined (η : ℝ) (ϕ : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    nablaTau ϕ k =
      (∑ ℓ ∈ Finset.Icc 1 k, η ^ (k - ℓ) • nablaTau (recombinedSeq η ϕ) ℓ) +
        η ^ k • ϕ 0 := by
  have h1 : ϕ k = ∑ ℓ ∈ Finset.Icc 0 k, η ^ (k - ℓ) • recombinedSeq η ϕ ℓ :=
    eq_sum_recombinedSeq η ϕ k
  have h2 : ϕ (k - 1) = ∑ ℓ ∈ Finset.Icc 0 (k - 1), η ^ (k - 1 - ℓ) • recombinedSeq η ϕ ℓ :=
    eq_sum_recombinedSeq η ϕ (k - 1)
  have hIcc1 : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2_shift :
      ϕ (k - 1) = ∑ ℓ ∈ Finset.Icc 1 k, η ^ (k - ℓ) • recombinedSeq η ϕ (ℓ - 1) := by
    rw [h2]
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; omega
    · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; exact ⟨ℓ - 1, by simp; omega, by omega⟩
    · intro m hm
      have hm_le : m ≤ k - 1 := (Finset.mem_Icc.mp hm).2
      rw [show k - (m + 1) = k - 1 - m by omega, Nat.add_sub_cancel]
  rw [nablaTau_apply, h1, hIcc1, Finset.sum_insert (by simp), Nat.sub_zero,
    recombinedSeq_zero, h2_shift]
  calc (η ^ k • ϕ 0 + ∑ ℓ ∈ Finset.Icc 1 k, η ^ (k - ℓ) • recombinedSeq η ϕ ℓ) -
        ∑ ℓ ∈ Finset.Icc 1 k, η ^ (k - ℓ) • recombinedSeq η ϕ (ℓ - 1)
      = ((∑ ℓ ∈ Finset.Icc 1 k, η ^ (k - ℓ) • recombinedSeq η ϕ ℓ) -
          ∑ ℓ ∈ Finset.Icc 1 k, η ^ (k - ℓ) • recombinedSeq η ϕ (ℓ - 1)) +
          η ^ k • ϕ 0 := by abel
    _ = (∑ ℓ ∈ Finset.Icc 1 k, η ^ (k - ℓ) • nablaTau (recombinedSeq η ϕ) ℓ) +
          η ^ k • ϕ 0 := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [nablaTau_apply, smul_sub]

end SeqAlgebra

namespace TemporalPartition

/-- Recombined discrete convolution kernels $d^{(n)}_k$ (\eqref{Formula:new_ker_1}):
$d^{(n)}_0 = b^{(n)}_0$, $d^{(1)}_k = \eta^k d^{(1)}_0$ for $k \ge 1$, and
$d^{(n)}_k = \eta^{k-1}(b^{(n)}_0 \eta + b^{(n)}_1)$ for $n \ge 2, k \ge 1$. -/
noncomputable def recombinedKernel (P : TemporalPartition) (η : ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then P.bdf2Kernel n 0
  else if n = 1 then η ^ k * P.bdf2Kernel 1 0
  else if 2 ≤ n then η ^ (k - 1) * (P.bdf2Kernel n 0 * η + P.bdf2Kernel n 1)
  else 0

theorem recombinedKernel_def (P : TemporalPartition) (η : ℝ) (n k : ℕ) :
    P.recombinedKernel η n k =
      if k = 0 then P.bdf2Kernel n 0
      else if n = 1 then η ^ k * P.bdf2Kernel 1 0
      else if 2 ≤ n then η ^ (k - 1) * (P.bdf2Kernel n 0 * η + P.bdf2Kernel n 1)
      else 0 := rfl

@[simp]
theorem recombinedKernel_zero (P : TemporalPartition) (η : ℝ) (n : ℕ) :
    P.recombinedKernel η n 0 = P.bdf2Kernel n 0 := by
  simp [recombinedKernel_def]

theorem recombinedKernel_one_succ (P : TemporalPartition) (η : ℝ) (k : ℕ) :
    P.recombinedKernel η 1 (k + 1) = η ^ (k + 1) * P.bdf2Kernel 1 0 := by
  simp [recombinedKernel_def]

theorem recombinedKernel_ge_two_pos (P : TemporalPartition) (η : ℝ) {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) :
    P.recombinedKernel η n k = η ^ (k - 1) * (P.bdf2Kernel n 0 * η + P.bdf2Kernel n 1) := by
  have hk0 : k ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  simp [recombinedKernel_def, hk0, hn1, hn]

/-- Recurrence relation $d^{(n)}_k = \eta d^{(n)}_{k-1}$ (\eqref{Formula:new_ker_2}):
holds for $k \ge 1$ when $n = 1$, and for $k \ge 2$ when $n \ge 2$. -/
theorem recombinedKernel_succ_eq (P : TemporalPartition) (η : ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k ∨ (n = 1 ∧ 1 ≤ k)) :
    P.recombinedKernel η n k = η * P.recombinedKernel η n (k - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hk1 : 1 ≤ k := by omega
    have hk0 : k ≠ 0 := by omega
    simp only [recombinedKernel_def, hk0, ↓reduceIte]
    by_cases hk1_eq : k = 1
    · subst hk1_eq; simp
    · have hk2 : 2 ≤ k := by omega
      have hkm1_ne : k - 1 ≠ 0 := by omega
      simp only [hkm1_ne, ↓reduceIte]
      have hpow : k = (k - 1) + 1 := by omega
      nth_rw 1 [hpow]
      rw [pow_succ']
      ring
  · have hk2 : 2 ≤ k := by omega
    rw [P.recombinedKernel_ge_two_pos η hn2 (by omega),
      P.recombinedKernel_ge_two_pos η hn2 (by omega)]
    have hpow : k - 1 = (k - 1 - 1) + 1 := by omega
    nth_rw 1 [hpow]
    rw [pow_succ']
    ring

theorem recombinedKernel_one_pos (P : TemporalPartition) (η : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    P.recombinedKernel η n 1 = P.bdf2Kernel n 0 * η + P.bdf2Kernel n 1 := by
  rw [P.recombinedKernel_ge_two_pos η hn (le_refl 1), Nat.sub_self, pow_zero, one_mul]

/-- Explicit expansion $d^{(n)}_{j} = \sum_{k=0}^{j} b^{(n)}_k \eta^{j-k}$ needed for
\eqref{Formula:new_BDF2}. -/
theorem recombinedKernel_eq_sum_bdf2Kernel (P : TemporalPartition) (η : ℝ) {n j : ℕ}
    (hn : 1 ≤ n) :
    P.recombinedKernel η n j =
      ∑ k ∈ Finset.Icc 0 j, P.bdf2Kernel n k * η ^ (j - k) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [recombinedKernel_zero]
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [recombinedKernel_def, hj0, ↓reduceIte]
      have hsplit : Finset.Icc 0 j = insert 0 (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hrest : ∑ k ∈ Finset.Icc 1 j, P.bdf2Kernel 1 k * η ^ (j - k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [P.bdf2Kernel_one_of_pos (Finset.mem_Icc.mp hk).1, zero_mul]
      rw [hsplit, Finset.sum_insert (by simp), hrest, add_zero, Nat.sub_zero, mul_comm]
    · have hIcc : Finset.Icc 0 j = insert 0 (insert 1 (Finset.Icc 2 j)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hzero : ∑ k ∈ Finset.Icc 2 j, P.bdf2Kernel n k * η ^ (j - k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [P.bdf2Kernel_ge_two_of_ge_two hn2 hk2, zero_mul]
      rw [hzero, add_zero, Nat.sub_zero, P.recombinedKernel_ge_two_pos η hn2 hj1]
      have hpow : j = (j - 1) + 1 := by omega
      nth_rw 2 [hpow]
      rw [pow_succ']
      ring

theorem recombinedKernel_nonneg_of_eta (P : TemporalPartition) {η : ℝ} (hη0 : 0 ≤ η)
    {n k : ℕ} (hn : 1 ≤ n) (hη_lb : 2 ≤ n → NumericalAnalysis.vBDF2RatioFactor (P.ratio n) ≤ η) :
    0 ≤ P.recombinedKernel η n k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [recombinedKernel_zero]
    exact (P.bdf2Kernel_zero_pos hn).le
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [recombinedKernel_def, hk0, ↓reduceIte]
      exact mul_nonneg (pow_nonneg hη0 k) (P.bdf2Kernel_zero_pos hn).le
    · rw [recombinedKernel_ge_two_pos P η hn2 hk1]
      have hratio := P.bdf2Kernel_ge_two_ratio hn2
      have hb0_pos : 0 < P.bdf2Kernel n 0 := P.bdf2Kernel_zero_pos hn
      have hlin : 0 ≤ P.bdf2Kernel n 0 * η + P.bdf2Kernel n 1 := by
        have hlb : -(P.bdf2Kernel n 1) / P.bdf2Kernel n 0 ≤ η := by
          rw [hratio]; exact hη_lb hn2
        rw [div_le_iff₀ hb0_pos] at hlb
        linarith
      exact mul_nonneg (pow_nonneg hη0 _) hlin

theorem recombinedKernel_antitone_diff (P : TemporalPartition) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hη_lb : 2 ≤ n → NumericalAnalysis.vBDF2RatioFactor (P.ratio n) ≤ η) :
    0 ≤ P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k := by
  by_cases hk2 : 2 ≤ k ∨ (n = 1 ∧ 1 ≤ k)
  · rw [P.recombinedKernel_succ_eq η hn hk2]
    have hnn := P.recombinedKernel_nonneg_of_eta hη0 hn (k := k - 1) hη_lb
    have h1η : 0 ≤ 1 - η := by linarith
    nlinarith
  · have hn2 : 2 ≤ n := by omega
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [Nat.sub_self, recombinedKernel_zero, P.recombinedKernel_one_pos η hn2]
    have hb0 : 0 < P.bdf2Kernel n 0 := P.bdf2Kernel_zero_pos hn
    have hb1 : P.bdf2Kernel n 1 ≤ 0 := by
      rw [P.bdf2Kernel_ge_two_one hn2]
      have hr : 0 < P.ratio n := P.ratio_pos hn2
      have hτ : 0 < P.τ n := P.τ_pos n hn
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    nlinarith

end TemporalPartition

section RecombinedFormula

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Updated variable-step BDF2 formula (\eqref{Formula:new_BDF2})**:
$\mathcal{D}_2 \phi^n = \sum_{k=1}^n d^{(n)}_{n-k} \nabla_\tau \psi^k + d^{(n)}_n \psi^0$
for $n \ge 1$. -/
theorem bdf2Diff_eq_recombined (P : TemporalPartition) (η : ℝ) (ϕ : ℕ → E)
    {n : ℕ} (hn : 1 ≤ n) :
    bdf2Diff P ϕ n =
      (∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • nablaTau (recombinedSeq η ϕ) k) +
        P.recombinedKernel η n n • recombinedSeq η ϕ 0 := by
  rw [bdf2Diff_def]
  have hsub : ∀ m ∈ Finset.Icc 1 n,
      P.bdf2Kernel n (n - m) • nablaTau ϕ m =
        (∑ ℓ ∈ Finset.Icc 1 m,
            (P.bdf2Kernel n (n - m) * η ^ (m - ℓ)) • nablaTau (recombinedSeq η ϕ) ℓ) +
          (P.bdf2Kernel n (n - m) * η ^ m) • recombinedSeq η ϕ 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [nablaTau_eq_sum_recombined η ϕ hm1, smul_add, Finset.smul_sum, recombinedSeq_zero,
      mul_smul]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_smul]
  rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 1
  · have hswap :
        (∑ m ∈ Finset.Icc 1 n, ∑ ℓ ∈ Finset.Icc 1 m,
            (P.bdf2Kernel n (n - m) * η ^ (m - ℓ)) • nablaTau (recombinedSeq η ϕ) ℓ) =
          ∑ ℓ ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc ℓ n,
            (P.bdf2Kernel n (n - m) * η ^ (m - ℓ)) • nablaTau (recombinedSeq η ϕ) ℓ := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx; simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢; omega
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      · intro ⟨ℓ, m⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
        exact ⟨⟨m, ℓ⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
    rw [hswap]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓn : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
    rw [← Finset.sum_smul]
    congr 1
    rw [P.recombinedKernel_eq_sum_bdf2Kernel η hn (j := n - ℓ)]
    refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨n - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro m hm
      have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
      have hℓ_le : ℓ ≤ m := (Finset.mem_Icc.mp hm).1
      rw [show (n - ℓ) - (n - m) = m - ℓ by omega]
  · congr 1
    rw [P.recombinedKernel_eq_sum_bdf2Kernel η hn (j := n)]
    have hsplit : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbn : P.bdf2Kernel n n = 0 := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · exact P.bdf2Kernel_one_of_pos (le_refl 1)
      · exact P.bdf2Kernel_ge_two_of_ge_two hn2 hn2
    rw [hsplit, Finset.sum_insert (by simp; omega), hbn, zero_mul, zero_add]
    refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨n - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro m hm
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      rw [show n - (n - m) = m by omega]

theorem bdf2Diff_eq_recombined_state (P : TemporalPartition) (η : ℝ) (ϕ : ℕ → E)
    {n : ℕ} (hn : 1 ≤ n) :
    bdf2Diff P ϕ n =
      P.recombinedKernel η n 0 • recombinedSeq η ϕ n -
        ∑ k ∈ Finset.Icc 0 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
            recombinedSeq η ϕ k := by
  rw [bdf2Diff_eq_recombined P η ϕ hn]
  have h1 :
      ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • nablaTau (recombinedSeq η ϕ) k =
        (∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • recombinedSeq η ϕ k) -
          ∑ k ∈ Finset.Icc 0 (n - 1),
            P.recombinedKernel η n (n - (k + 1)) • recombinedSeq η ϕ k := by
    have hsub :
        ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • nablaTau (recombinedSeq η ϕ) k =
          (∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • recombinedSeq η ϕ k) -
            ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • recombinedSeq η ϕ (k - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [nablaTau_apply, smul_sub]
    rw [hsub]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨m + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Nat.sub_add_cancel hk1]
  have h2 :
      (∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • recombinedSeq η ϕ k) +
          P.recombinedKernel η n n • recombinedSeq η ϕ 0 =
        P.recombinedKernel η n 0 • recombinedSeq η ϕ n +
          ∑ k ∈ Finset.Icc 0 (n - 1),
            P.recombinedKernel η n (n - k) • recombinedSeq η ϕ k := by
    have hA : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hB : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hA, Finset.sum_insert (by simp; omega), Nat.sub_self, hB,
      Finset.sum_insert (by simp), Nat.sub_zero]
    abel
  have h3 :
      (∑ k ∈ Finset.Icc 0 (n - 1), P.recombinedKernel η n (n - k) • recombinedSeq η ϕ k) -
          (∑ k ∈ Finset.Icc 0 (n - 1),
            P.recombinedKernel η n (n - (k + 1)) • recombinedSeq η ϕ k) =
        -(∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, eq_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n - (k + 1) = n - k - 1 by omega, sub_smul, neg_sub]
  calc
    (∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • nablaTau (recombinedSeq η ϕ) k) +
        P.recombinedKernel η n n • recombinedSeq η ϕ 0
      = (∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) • recombinedSeq η ϕ k) +
          P.recombinedKernel η n n • recombinedSeq η ϕ 0 -
          ∑ k ∈ Finset.Icc 0 (n - 1),
            P.recombinedKernel η n (n - (k + 1)) • recombinedSeq η ϕ k := by
          rw [h1, sub_add_eq_add_sub]
    _ = P.recombinedKernel η n 0 • recombinedSeq η ϕ n +
          ((∑ k ∈ Finset.Icc 0 (n - 1), P.recombinedKernel η n (n - k) • recombinedSeq η ϕ k) -
            ∑ k ∈ Finset.Icc 0 (n - 1),
              P.recombinedKernel η n (n - (k + 1)) • recombinedSeq η ϕ k) := by
          rw [h2, add_sub_assoc]
    _ = P.recombinedKernel η n 0 • recombinedSeq η ϕ n -
          ∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k := by
          rw [h3, sub_eq_add_neg]

end RecombinedFormula

end KernelRecombination

/-! ### 2. Optimal Recombination Parameter $\eta_*$ (Remark \ref{rem:eta}) -/

section OptimalEta

/-- Recommended recombination parameter $\eta_* = \frac{2 r_{\max}^2}{(1 + r_{\max})^2}$
(Remark \ref{rem:eta}). -/
noncomputable def optimalEta (rmax : ℝ) : ℝ :=
  2 * rmax ^ 2 / (1 + rmax) ^ 2

theorem optimalEta_def (rmax : ℝ) : optimalEta rmax = 2 * rmax ^ 2 / (1 + rmax) ^ 2 := rfl

@[simp]
theorem optimalEta_one : optimalEta 1 = 1 / 2 := by
  norm_num [optimalEta_def]

/-- Step-size restriction kernel $\mathcal{K}(s) = \frac{1 - \eta_*}{\eta_*^2}
\frac{(1 + 2s)\eta_* - s^2}{1 + s}$ (Remark \ref{rem:eta}). -/
noncomputable def etaStepBoundCoeff (η s : ℝ) : ℝ :=
  ((1 - η) / η ^ 2) * (((1 + 2 * s) * η - s ^ 2) / (1 + s))

theorem etaStepBoundCoeff_def (η s : ℝ) :
    etaStepBoundCoeff η s = ((1 - η) / η ^ 2) * (((1 + 2 * s) * η - s ^ 2) / (1 + s)) := rfl

theorem etaStepBoundCoeff_half_one : etaStepBoundCoeff (1 / 2) 1 = 1 / 2 := by
  norm_num [etaStepBoundCoeff_def]

theorem optimalEta_pos {rmax : ℝ} (hr : 0 < rmax) : 0 < optimalEta rmax := by
  rw [optimalEta_def]
  positivity

theorem optimalEta_lt_one {rmax : ℝ} (hr0 : 0 ≤ rmax)
    (hr : rmax < NumericalAnalysis.vBDF2ZeroStabBound) :
    optimalEta rmax < 1 := by
  rw [optimalEta_def, div_lt_one (by positivity)]
  have h1 : rmax ^ 2 - 2 * rmax - 1 < 0 := by
    rw [NumericalAnalysis.vBDF2ZeroStabBound_def] at hr
    have hsqrt_gt : 1 < Real.sqrt 2 := by
      have : (1 : ℝ) < 2 := one_lt_two
      simpa using Real.sqrt_lt_sqrt zero_le_one this
    have hlt : |rmax - 1| < Real.sqrt 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : (rmax - 1) ^ 2 < 2 := by
      calc (rmax - 1) ^ 2 = |rmax - 1| ^ 2 := (sq_abs _).symm
        _ < (Real.sqrt 2) ^ 2 := by
            nlinarith [abs_nonneg (rmax - 1), hsqrt_gt]
        _ = 2 := Real.sq_sqrt zero_le_two
    linarith
  nlinarith

theorem ratioFactor_lt_optimalEta {r rmax : ℝ} (hr0 : 0 ≤ r) (hr1 : 1 ≤ rmax) (hrm : r ≤ rmax)
    (hr_stab : rmax < NumericalAnalysis.vBDF2ZeroStabBound) :
    NumericalAnalysis.vBDF2RatioFactor r < optimalEta rmax := by
  have hr_le : NumericalAnalysis.vBDF2RatioFactor r ≤ NumericalAnalysis.vBDF2RatioFactor rmax :=
    NumericalAnalysis.monotoneOn_vBDF2RatioFactor
      (Set.mem_Ici.mpr hr0) (Set.mem_Ici.mpr (by linarith)) hrm
  refine hr_le.trans_lt ?_
  rw [NumericalAnalysis.vBDF2RatioFactor_def, optimalEta_def,
    div_lt_div_iff₀ (by linarith) (by positivity)]
  have hpoly : rmax ^ 2 - 2 * rmax - 1 < 0 := by
    rw [NumericalAnalysis.vBDF2ZeroStabBound_def] at hr_stab
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hlt : |rmax - 1| < Real.sqrt 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : (rmax - 1) ^ 2 < 2 := by
      calc (rmax - 1) ^ 2 = |rmax - 1| ^ 2 := (sq_abs _).symm
        _ < (Real.sqrt 2) ^ 2 := by nlinarith [abs_nonneg (rmax - 1)]
        _ = 2 := Real.sq_sqrt zero_le_two
    linarith
  have hdiff : rmax ^ 2 * (1 + rmax) ^ 2 - 2 * rmax ^ 2 * (1 + 2 * rmax) =
      rmax ^ 2 * (rmax ^ 2 - 2 * rmax - 1) := by ring
  have hneg : rmax ^ 2 * (rmax ^ 2 - 2 * rmax - 1) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith)) hpoly
  linarith

private lemma etaStepBoundCoeff_sub_eq {η s₁ s₂ : ℝ} (hs₁ : 1 + s₁ ≠ 0) (hs₂ : 1 + s₂ ≠ 0) :
    etaStepBoundCoeff η s₂ - etaStepBoundCoeff η s₁ =
      ((1 - η) / η ^ 2) *
        ((s₂ - s₁) * (1 + η - (1 + s₁) * (1 + s₂)) / ((1 + s₁) * (1 + s₂))) := by
  rw [etaStepBoundCoeff_def, etaStepBoundCoeff_def, ← mul_sub]
  congr 1
  field_simp [hs₁, hs₂]
  ring

/-- Monotonicity of $\mathcal{K}(s)$ on $[0, \sqrt{1+\eta} - 1]$ and antitonicity on
$[\sqrt{1+\eta} - 1, \infty)$ for $0 < \eta < 1$ (Remark \ref{rem:eta}). -/
theorem etaStepBoundCoeff_mono_anti {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    StrictMonoOn (etaStepBoundCoeff η) (Set.Icc 0 (Real.sqrt (1 + η) - 1)) ∧
      StrictAntiOn (etaStepBoundCoeff η) (Set.Ici (Real.sqrt (1 + η) - 1)) := by
  have hpre : 0 < (1 - η) / η ^ 2 := div_pos (sub_pos.mpr hη1) (sq_pos_of_pos hη0)
  have hsq : Real.sqrt (1 + η) ^ 2 = 1 + η := Real.sq_sqrt (by linarith)
  have hrt_pos : 0 < Real.sqrt (1 + η) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hlt
    rw [← sub_pos, etaStepBoundCoeff_sub_eq (by linarith [hs₁.1]) (by linarith [hs₂.1])]
    have h1 : 1 + s₁ < Real.sqrt (1 + η) := by linarith [hs₂.2]
    have h2 : 1 + s₂ ≤ Real.sqrt (1 + η) := by linarith [hs₂.2]
    have hprod : (1 + s₁) * (1 + s₂) < 1 + η := by
      rw [← hsq]
      nlinarith [hs₁.1, hs₂.1]
    exact mul_pos hpre (div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hprod))
      (mul_pos (by linarith [hs₁.1]) (by linarith [hs₂.1])))
  · intro s₁ hs₁ s₂ hs₂ hlt
    have hs1_ge : Real.sqrt (1 + η) - 1 ≤ s₁ := hs₁
    have hs2_ge : Real.sqrt (1 + η) - 1 ≤ s₂ := hs₂
    have h1 : Real.sqrt (1 + η) ≤ 1 + s₁ := by linarith
    have h2 : Real.sqrt (1 + η) < 1 + s₂ := by linarith
    have hs1_pos : 0 < 1 + s₁ := lt_of_lt_of_le hrt_pos h1
    have hs2_pos : 0 < 1 + s₂ := lt_trans hrt_pos h2
    rw [← sub_neg, etaStepBoundCoeff_sub_eq hs1_pos.ne' hs2_pos.ne']
    have hprod : 1 + η < (1 + s₁) * (1 + s₂) := by
      rw [← hsq]
      nlinarith [hrt_pos]
    exact mul_neg_of_pos_of_neg hpre
      (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hprod))
        (mul_pos hs1_pos hs2_pos))

/-- Remark \ref{rem:eta}: for $r_{\max} \in [1, 1 + \sqrt{2})$ and
$\eta_* = \frac{2r_{\max}^2}{(1+r_{\max})^2}$,
$\mathcal{K}(0) > \mathcal{K}(1) \ge \mathcal{K}(r_{\max}) > 0$ (strict when $r_{\max} > 1$) and
$\mathcal{K}(r_{\max}) \le \mathcal{K}(s)$ for all $0 \le s \le r_{\max}$. -/
theorem etaStepBoundCoeff_properties {rmax : ℝ} (hr1 : 1 ≤ rmax)
    (hr_stab : rmax < NumericalAnalysis.vBDF2ZeroStabBound) :
    let η := optimalEta rmax
    etaStepBoundCoeff η rmax ≤ etaStepBoundCoeff η 1 ∧
      (rmax = 1 → etaStepBoundCoeff η rmax = etaStepBoundCoeff η 1) ∧
      (1 < rmax → etaStepBoundCoeff η rmax < etaStepBoundCoeff η 1) ∧
      etaStepBoundCoeff η 1 < etaStepBoundCoeff η 0 ∧
      0 < etaStepBoundCoeff η rmax ∧
      ∀ s, 0 ≤ s → s ≤ rmax → etaStepBoundCoeff η rmax ≤ etaStepBoundCoeff η s := by
  intro η
  have hrmax_pos : 0 < rmax := by linarith
  have hη_pos : 0 < η := optimalEta_pos hrmax_pos
  have hη_lt1 : η < 1 := optimalEta_lt_one hrmax_pos.le hr_stab
  have hpoly : rmax ^ 2 - 2 * rmax - 1 < 0 := by
    rw [NumericalAnalysis.vBDF2ZeroStabBound_def] at hr_stab
    have hlt : |rmax - 1| < Real.sqrt 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : (rmax - 1) ^ 2 < 2 := by
      calc (rmax - 1) ^ 2 = |rmax - 1| ^ 2 := (sq_abs _).symm
        _ < (Real.sqrt 2) ^ 2 := by nlinarith [abs_nonneg (rmax - 1)]
        _ = 2 := Real.sq_sqrt zero_le_two
    linarith
  have hη_eq : η = 2 * rmax ^ 2 / (1 + rmax) ^ 2 := rfl
  have hK_pos : 0 < etaStepBoundCoeff η rmax := by
    rw [etaStepBoundCoeff_def, hη_eq]
    have hnum : 0 < 1 - 2 * rmax ^ 2 / (1 + rmax) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have hfac : 0 < (1 + 2 * rmax) * (2 * rmax ^ 2 / (1 + rmax) ^ 2) - rmax ^ 2 := by
      have hid : (1 + 2 * rmax) * (2 * rmax ^ 2 / (1 + rmax) ^ 2) - rmax ^ 2 =
          rmax ^ 2 * (-(rmax ^ 2 - 2 * rmax - 1)) / (1 + rmax) ^ 2 := by
        field_simp [(by linarith : 1 + rmax ≠ 0)]
        ring
      rw [hid]
      have hneg : 0 < -(rmax ^ 2 - 2 * rmax - 1) := by linarith
      positivity
    have hden1 : 0 < (2 * rmax ^ 2 / (1 + rmax) ^ 2) ^ 2 := by positivity
    have hden2 : 0 < 1 + rmax := by linarith
    exact mul_pos (div_pos hnum hden1) (div_pos hfac hden2)
  have hK01 : etaStepBoundCoeff η 1 < etaStepBoundCoeff η 0 := by
    rw [← sub_pos]
    have hdiff : etaStepBoundCoeff η 0 - etaStepBoundCoeff η 1 =
        ((1 - η) / η ^ 2) * ((1 - η) / 2) := by
      rw [etaStepBoundCoeff_def, etaStepBoundCoeff_def]
      field_simp [hη_pos.ne']
      ring
    rw [hdiff]
    have h1η : 0 < 1 - η := sub_pos.mpr hη_lt1
    positivity
  have hKs : ∀ s, 0 ≤ s → s ≤ rmax → etaStepBoundCoeff η rmax ≤ etaStepBoundCoeff η s := by
    intro s hs0 hs_le
    rw [etaStepBoundCoeff_def, etaStepBoundCoeff_def]
    have hpre : 0 < (1 - η) / η ^ 2 := div_pos (sub_pos.mpr hη_lt1) (sq_pos_of_pos hη_pos)
    refine mul_le_mul_of_nonneg_left ?_ hpre.le
    rw [← sub_nonneg]
    have hident :
        ((1 + 2 * s) * η - s ^ 2) / (1 + s) - ((1 + 2 * rmax) * η - rmax ^ 2) / (1 + rmax) =
          (rmax - s) * (s * (1 + rmax) ^ 3 + rmax * (1 + rmax ^ 2)) /
            ((1 + rmax) ^ 3 * (1 + s)) := by
      rw [hη_eq]
      field_simp [(by linarith : 1 + rmax ≠ 0), (by linarith : 1 + s ≠ 0)]
      ring
    rw [hident]
    have hrs : 0 ≤ rmax - s := by linarith
    positivity
  have hK1r_eq : rmax = 1 → etaStepBoundCoeff η rmax = etaStepBoundCoeff η 1 := fun h ↦ by
    subst h; rfl
  have hK1r_lt : 1 < rmax → etaStepBoundCoeff η rmax < etaStepBoundCoeff η 1 := by
    intro hr_gt
    rw [etaStepBoundCoeff_def, etaStepBoundCoeff_def]
    have hpre : 0 < (1 - η) / η ^ 2 := div_pos (sub_pos.mpr hη_lt1) (sq_pos_of_pos hη_pos)
    refine mul_lt_mul_of_pos_left ?_ hpre
    rw [← sub_pos]
    have hident :
        ((1 + 2 * 1) * η - 1 ^ 2) / (1 + 1) - ((1 + 2 * rmax) * η - rmax ^ 2) / (1 + rmax) =
          (rmax - 1) * ((1 + rmax) ^ 3 + rmax * (1 + rmax ^ 2)) /
            (2 * (1 + rmax) ^ 3) := by
      rw [hη_eq]
      field_simp [(by linarith : 1 + rmax ≠ 0)]
      ring
    rw [hident]
    have hr_sub : 0 < rmax - 1 := by linarith
    positivity
  exact ⟨hKs 1 zero_le_one hr1, hK1r_eq, hK1r_lt, hK01, hK_pos, hKs⟩

end OptimalEta

/-! ### 3. Discrete Complementary Convolution Grönwall Lemma (Lemma \ref{lem:Gron}) -/

section DCC_Gronwall

private noncomputable def dccQ (P : TemporalPartition) (η : ℝ) (n : ℕ) : ℕ → ℝ
  | k =>
    if k = 0 then 0
    else if k = n then 1
    else if k < n then
      (1 - η) + (-P.bdf2Kernel (k + 1) 1 / P.bdf2Kernel (k + 1) 0) * dccQ P η n (k + 1)
    else 0
termination_by k => n - k

private lemma dccQ_self (P : TemporalPartition) (η : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    dccQ P η n n = 1 := by
  rw [dccQ]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

private lemma dccQ_step (P : TemporalPartition) (η : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    dccQ P η n k =
      (1 - η) + (-P.bdf2Kernel (k + 1) 1 / P.bdf2Kernel (k + 1) 0) * dccQ P η n (k + 1) := by
  rw [dccQ]
  have hk0 : k ≠ 0 := by omega
  have hkne : k ≠ n := by omega
  simp [hk0, hkne, hkn]

private lemma dccQ_bounds (P : TemporalPartition) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {n : ℕ} (hη_lb : ∀ k, 2 ≤ k → k ≤ n → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ dccQ P η n k ∧ dccQ P η n k ≤ 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
  induction d generalizing k with
  | zero =>
    have hke : k = n := by omega
    subst hke
    rw [dccQ_self P η hk1]
    exact ⟨zero_le_one, le_rfl⟩
  | succ d ih =>
    have hlt : k < n := by omega
    have ih' := ih (k := k + 1) (by omega) (by omega) (by omega)
    rw [dccQ_step P η hk1 hlt, P.bdf2Kernel_ge_two_ratio (by omega)]
    have hratio_nn : 0 ≤ NumericalAnalysis.vBDF2RatioFactor (P.ratio (k + 1)) :=
      NumericalAnalysis.vBDF2RatioFactor_nonneg (P.ratio_nonneg (k + 1))
    have hratio_le : NumericalAnalysis.vBDF2RatioFactor (P.ratio (k + 1)) ≤ η :=
      hη_lb (k + 1) (by omega) (by omega)
    constructor
    · have h1η : 0 ≤ 1 - η := by linarith
      nlinarith [ih'.1]
    · have hmul : NumericalAnalysis.vBDF2RatioFactor (P.ratio (k + 1)) * dccQ P η n (k + 1) ≤
          η * 1 := mul_le_mul hratio_le ih'.2 ih'.1 hη0
      linarith

private lemma sum_Icc_split_bot {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, f m = f a + ∑ m ∈ Finset.Icc (a + 1) b, f m := by
  have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]

private lemma dccP_sum_recombinedKernel_eq_one (P : TemporalPartition) (η : ℝ) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ m ∈ Finset.Icc k n,
        (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - k) = 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
  induction d generalizing k with
  | zero =>
    have hke : k = n := by omega
    subst hke
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, P.recombinedKernel_zero,
      dccQ_self P η hk1]
    have hb0 : P.bdf2Kernel k 0 ≠ 0 := (P.bdf2Kernel_zero_pos hk1).ne'
    field_simp [hb0]
  | succ d ih =>
    have hk_lt : k < n := by omega
    have hS_next := ih (k := k + 1) (by omega) (by omega) (by omega)
    rw [sum_Icc_split_bot _ hkn, Nat.sub_self, P.recombinedKernel_zero]
    have htail :
        ∑ m ∈ Finset.Icc (k + 1) n,
            (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - k) =
          η * ∑ m ∈ Finset.Icc (k + 1) n,
            (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - (k + 1)) +
          (dccQ P η n (k + 1) / P.bdf2Kernel (k + 1) 0) * P.bdf2Kernel (k + 1) 1 := by
      have hsub_first :
          ∑ m ∈ Finset.Icc (k + 1) n,
              (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - k) =
            (dccQ P η n (k + 1) / P.bdf2Kernel (k + 1) 0) * P.recombinedKernel η (k + 1) 1 +
              ∑ m ∈ Finset.Icc (k + 2) n,
                (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - k) := by
        rw [sum_Icc_split_bot _ (by omega : k + 1 ≤ n), show k + 1 - k = 1 by omega,
          show k + 1 + 1 = k + 2 by omega]
      have hsub_second :
          ∑ m ∈ Finset.Icc (k + 1) n,
              (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - (k + 1)) =
            (dccQ P η n (k + 1) / P.bdf2Kernel (k + 1) 0) * P.recombinedKernel η (k + 1) 0 +
              ∑ m ∈ Finset.Icc (k + 2) n,
                (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - (k + 1)) := by
        rw [sum_Icc_split_bot _ (by omega : k + 1 ≤ n), Nat.sub_self,
          show k + 1 + 1 = k + 2 by omega]
      rw [hsub_first, hsub_second, mul_add, P.recombinedKernel_zero,
        P.recombinedKernel_one_pos η (by omega)]
      have hcongr :
          ∑ m ∈ Finset.Icc (k + 2) n,
              (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - k) =
            η * ∑ m ∈ Finset.Icc (k + 2) n,
              (dccQ P η n m / P.bdf2Kernel m 0) * P.recombinedKernel η m (m - (k + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm2 : k + 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : 2 ≤ m - k := by omega
        rw [P.recombinedKernel_succ_eq η (by omega) (Or.inl hmk),
          show m - k - 1 = m - (k + 1) by omega]
        ring
      rw [hcongr]
      ring
    rw [htail, hS_next, mul_one, dccQ_step P η hk1 hk_lt]
    have hbk0 : P.bdf2Kernel k 0 ≠ 0 := (P.bdf2Kernel_zero_pos hk1).ne'
    have hbk10 : P.bdf2Kernel (k + 1) 0 ≠ 0 := (P.bdf2Kernel_zero_pos (by omega)).ne'
    field_simp [hbk0, hbk10]
    ring

private lemma sum_Icc_sub_pred_eq (w : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (w k - w (k - 1)) = w n - w 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp

private lemma dccP_telescope (P : TemporalPartition) (η : ℝ) (w : ℕ → ℝ) {n : ℕ} (_hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) *
        (∑ k ∈ Finset.Icc 1 m, P.recombinedKernel η m (m - k) * (w k - w (k - 1))) =
      w n - w 0 := by
  calc
    ∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) *
        (∑ k ∈ Finset.Icc 1 m, P.recombinedKernel η m (m - k) * (w k - w (k - 1)))
      = ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m,
          (dccQ P η n m / P.bdf2Kernel m 0) *
            P.recombinedKernel η m (m - k) * (w k - w (k - 1)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc k n,
          (dccQ P η n m / P.bdf2Kernel m 0) *
            P.recombinedKernel η m (m - k) * (w k - w (k - 1)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
          omega
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
        · intro ⟨k, m⟩ hy
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
          exact ⟨⟨m, k⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
    _ = ∑ k ∈ Finset.Icc 1 n, (w k - w (k - 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        rw [← Finset.sum_mul, dccP_sum_recombinedKernel_eq_one P η hk1 hkn, one_mul]
    _ = w n - w 0 := sum_Icc_sub_pred_eq w n

private lemma sum_geom_pow_le {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k) ≤ 1 / (1 - lam) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hident : (1 - lam) * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k) = 1 - lam ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
      have hcongr : ∑ k ∈ Finset.Icc 1 m, lam ^ (m + 1 - k) =
          lam * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
      rw [hcongr, mul_add, mul_one]
      have h1 : (1 - lam) * (lam * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k)) =
          lam * ((1 - lam) * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k)) := by ring
      rw [h1, ih]
      ring
  have hle1 : 1 - lam ^ m ≤ 1 := by linarith [pow_nonneg hlam0 m]
  rw [le_div_iff₀ h1lam, mul_comm]
  linarith

private lemma one_add_sum_prod_one_add_eq (a : ℕ → ℝ) (n : ℕ) :
    1 + ∑ m ∈ Finset.Icc 1 n, a m * ∏ i ∈ Finset.Icc 1 (m - 1), (1 + a i) =
      ∏ i ∈ Finset.Icc 1 n, (1 + a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      Nat.add_sub_cancel]
    have hsplit : 1 + (∑ m ∈ Finset.Icc 1 n, a m * ∏ i ∈ Finset.Icc 1 (m - 1), (1 + a i) +
          a (n + 1) * ∏ i ∈ Finset.Icc 1 n, (1 + a i)) =
        (1 + ∑ m ∈ Finset.Icc 1 n, a m * ∏ i ∈ Finset.Icc 1 (m - 1), (1 + a i)) +
          a (n + 1) * ∏ i ∈ Finset.Icc 1 n, (1 + a i) := by ring
    rw [hsplit, ih]
    ring

private lemma prod_one_add_le_exp_sum_Icc {a : ℕ → ℝ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ a i) :
    ∏ i ∈ Finset.Icc 1 n, (1 + a i) ≤ Real.exp (∑ i ∈ Finset.Icc 1 n, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Real.exp_add]
    have h1 : 0 ≤ 1 + a (n + 1) := by linarith [ha (n + 1) (by omega) (le_refl _)]
    exact mul_le_mul
      (ih fun i hi1 hin ↦ ha i hi1 (by omega))
      (Real.add_one_le_exp (a (n + 1)) |>.trans_eq' (add_comm _ _))
      h1
      (Real.exp_pos _).le

/-- **Lemma \ref{lem:Gron}**: Discrete complementary convolution (DCC) Grönwall inequality.
Let $\zeta > 0$, $\lambda \in [0, 1)$, and suppose $0 < r_k < 1 + \sqrt{2}$ with
$\frac{r_k^2}{1 + 2 r_k} \le \eta < 1$. For $v, w : \mathbb{N} \to \mathbb{R}$ non-negative
satisfying
$$\sum_{k=1}^n d^{(n)}_{n-k} \nabla_\tau w^k \le
  \zeta \sum_{k=1}^{n-1} \lambda^{n-k-1} w^k + v^n$$
for $1 \le n \le N$, we have
$$w^n \le \exp\Big(\frac{\zeta t_n}{1 - \lambda}\Big)
  \Big(w^0 + \sum_{k=1}^n \frac{v^k}{b^{(k)}_0}\Big)$$
for all $1 \le n \le N$. -/
theorem recombined_discrete_gronwall (P : TemporalPartition) {η ζ lam : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hζ : 0 < ζ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {N : ℕ}
    (hη_lb : ∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η)
    {v w : ℕ → ℝ} (hv : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ v k) (hw : ∀ k, k ≤ N → 0 ≤ w k)
    (hineq : ∀ n, 1 ≤ n → n ≤ N →
      ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * nablaTau w k ≤
        ζ * (∑ k ∈ Finset.Icc 1 (n - 1), lam ^ (n - k - 1) * w k) + v n) :
    ∀ n, 1 ≤ n → n ≤ N →
      w n ≤ Real.exp (ζ * P.time n / (1 - lam)) *
        (w 0 + ∑ k ∈ Finset.Icc 1 n, v k / P.bdf2Kernel k 0) := by
  let c : ℝ := ζ / (1 - lam)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hc_pos : 0 < c := div_pos hζ h1lam
  let a : ℕ → ℝ := fun k ↦ c * P.τ k
  have ha_nn : ∀ k, 1 ≤ k → 0 ≤ a k := fun k hk ↦ mul_nonneg hc_pos.le (P.τ_pos k hk).le
  let A : ℕ → ℝ := fun n ↦ w 0 + ∑ k ∈ Finset.Icc 1 n, v k / P.bdf2Kernel k 0
  have hA_mono : ∀ i j, i ≤ j → j ≤ N → A i ≤ A j := by
    intro i j hij hjN
    dsimp [A]
    have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 j := Finset.Icc_subset_Icc_right hij
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦
      div_nonneg (hv k (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hjN))
        (P.bdf2Kernel_zero_pos (Finset.mem_Icc.mp hk).1).le]
  let Pprod : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.Icc 1 k, (1 + a i)
  have hP_ge1 : ∀ k, 1 ≤ Pprod k := fun k ↦ by
    induction k with
    | zero => simp [Pprod]
    | succ k ih =>
      dsimp [Pprod] at ih ⊢
      rw [Finset.prod_Icc_succ_top (by omega)]
      have hge1 : 1 ≤ 1 + a (k + 1) := by linarith [ha_nn (k + 1) (by omega)]
      exact one_le_mul_of_one_le_of_one_le ih hge1
  have hP_nn : ∀ k, 0 ≤ Pprod k := fun k ↦ zero_le_one.trans (hP_ge1 k)
  have hP_mono : ∀ i j, i ≤ j → Pprod i ≤ Pprod j := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [← add_assoc, show Pprod (i + d + 1) = Pprod (i + d) * (1 + a (i + d + 1)) by
        dsimp [Pprod]; rw [Finset.prod_Icc_succ_top (by omega)]]
      have hge1 : 1 ≤ 1 + a (i + d + 1) := by linarith [ha_nn (i + d + 1) (by omega)]
      exact (ih (by omega)).trans (le_mul_of_one_le_right (hP_nn (i + d)) hge1)
  have hstrong : ∀ k, k ≤ N → w k ≤ A k * Pprod k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp [A, Pprod]
      have hq_nn : ∀ m ∈ Finset.Icc 1 n, 0 ≤ dccQ P η n m / P.bdf2Kernel m 0 := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
        have hqb := dccQ_bounds P hη0 hη1.le
          (fun k hk2 hkn ↦ hη_lb k hk2 (hkn.trans hnN)) hm1 hmn
        exact div_nonneg hqb.1 (P.bdf2Kernel_zero_pos hm1).le
      have hp_le_tau : ∀ m ∈ Finset.Icc 1 n, dccQ P η n m / P.bdf2Kernel m 0 ≤ P.τ m := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
        have hqb := dccQ_bounds P hη0 hη1.le
          (fun k hk2 hkn ↦ hη_lb k hk2 (hkn.trans hnN)) hm1 hmn
        have hb0_pos : 0 < P.bdf2Kernel m 0 := P.bdf2Kernel_zero_pos hm1
        calc dccQ P η n m / P.bdf2Kernel m 0
            ≤ 1 / P.bdf2Kernel m 0 := div_le_div_of_nonneg_right hqb.2 hb0_pos.le
          _ = (P.bdf2Kernel m 0)⁻¹ := one_div _
          _ ≤ P.τ m := P.inv_bdf2Kernel_zero_le_τ hm1
      have htele : w n - w 0 ≤
          ∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) *
            (ζ * (∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * w k) + v m) := by
        rw [← dccP_telescope P η w hn1]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
        refine mul_le_mul_of_nonneg_left ?_ (hq_nn m hm)
        simpa only [nablaTau_apply] using hineq m hm1 (hmn.trans hnN)
      have hv_sum :
          ∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) * v m ≤
            ∑ m ∈ Finset.Icc 1 n, v m / P.bdf2Kernel m 0 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
        have hqb := dccQ_bounds P hη0 hη1.le
          (fun k hk2 hkn ↦ hη_lb k hk2 (hkn.trans hnN)) hm1 hmn
        have hvm := hv m hm1 (hmn.trans hnN)
        calc (dccQ P η n m / P.bdf2Kernel m 0) * v m
            ≤ (1 / P.bdf2Kernel m 0) * v m :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hqb.2 (P.bdf2Kernel_zero_pos hm1).le) hvm
          _ = v m / P.bdf2Kernel m 0 := by ring
      have hw_sum :
          ∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) *
            (ζ * ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * w k) ≤
            A n * ∑ m ∈ Finset.Icc 1 n, a m * Pprod (m - 1) := by
        have hAn_nn : 0 ≤ A n := by
          have h0 : 0 ≤ A 0 := by simpa [A] using hw 0 (Nat.zero_le N)
          exact h0.trans (hA_mono 0 n (Nat.zero_le n) hnN)
        calc ∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) *
              (ζ * ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * w k)
            ≤ ∑ m ∈ Finset.Icc 1 n, P.τ m *
                (ζ * ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * (A n * Pprod (m - 1))) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
              have hinner_nn :
                  0 ≤ ζ * ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * w k :=
                mul_nonneg hζ.le (Finset.sum_nonneg fun k hk ↦
                  mul_nonneg (pow_nonneg hlam0 _)
                    (hw k ((Finset.mem_Icc.mp hk).2.trans (by omega))))
              have hsum_k :
                  ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * w k ≤
                    ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * (A n * Pprod (m - 1)) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkm : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
                have hkn : k < n := by omega
                have hk_bound := ih k hkn (hkn.le.trans hnN)
                have hAk : A k ≤ A n := hA_mono k n hkn.le hnN
                have hPk : Pprod k ≤ Pprod (m - 1) := hP_mono k (m - 1) hkm
                have hwk : w k ≤ A n * Pprod (m - 1) :=
                  hk_bound.trans (mul_le_mul hAk hPk (hP_nn k) hAn_nn)
                exact mul_le_mul_of_nonneg_left hwk (pow_nonneg hlam0 _)
              exact mul_le_mul (hp_le_tau m hm)
                (mul_le_mul_of_nonneg_left hsum_k hζ.le) hinner_nn
                (P.τ_pos m (Finset.mem_Icc.mp hm).1).le
          _ ≤ ∑ m ∈ Finset.Icc 1 n, P.τ m * (ζ * (1 / (1 - lam) * (A n * Pprod (m - 1)))) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              rw [← Finset.sum_mul]
              have hgeom := sum_geom_pow_le hlam0 hlam1 (m - 1)
              have hgeom' : ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) ≤ 1 / (1 - lam) := by
                refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hgeom
                rw [show m - k - 1 = (m - 1) - k by omega]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hgeom' (mul_nonneg hAn_nn (hP_nn (m - 1))))
                  hζ.le)
                (P.τ_pos m hm1).le
          _ = A n * ∑ m ∈ Finset.Icc 1 n, a m * Pprod (m - 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              dsimp [a, c]
              ring
      have hAn_ge1 : A n ≤ A n * Pprod n := by
        have hAn_nn : 0 ≤ A n :=
          (by simpa [A] using hw 0 (Nat.zero_le N) : 0 ≤ A 0).trans
            (hA_mono 0 n (Nat.zero_le n) hnN)
        exact le_mul_of_one_le_right hAn_nn (hP_ge1 n)
      have hsplit :
          ∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) *
              (ζ * (∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * w k) + v m) =
            (∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) *
              (ζ * ∑ k ∈ Finset.Icc 1 (m - 1), lam ^ (m - k - 1) * w k)) +
            (∑ m ∈ Finset.Icc 1 n, (dccQ P η n m / P.bdf2Kernel m 0) * v m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsplit] at htele
      have hw_le : w n ≤ A n + A n * ∑ m ∈ Finset.Icc 1 n, a m * Pprod (m - 1) := by
        dsimp [A]
        linarith
      calc w n ≤ A n * (1 + ∑ m ∈ Finset.Icc 1 n, a m * Pprod (m - 1)) := by linarith
        _ = A n * Pprod n := by rw [one_add_sum_prod_one_add_eq a n]
  intro n hn1 hnN
  have hAn_nn : 0 ≤ A n :=
    (by simpa [A] using hw 0 (Nat.zero_le N) : 0 ≤ A 0).trans
      (hA_mono 0 n (Nat.zero_le n) hnN)
  have hexp_sum : ∑ i ∈ Finset.Icc 1 n, a i = ζ * P.time n / (1 - lam) := by
    rw [TemporalPartition.time_def]
    dsimp [a, c]
    rw [← Finset.mul_sum]
    ring
  calc w n ≤ A n * Pprod n := hstrong n hnN
    _ ≤ A n * Real.exp (∑ i ∈ Finset.Icc 1 n, a i) :=
        mul_le_mul_of_nonneg_left
          (prod_one_add_le_exp_sum_Icc fun i hi1 _ ↦ ha_nn i hi1) hAn_nn
    _ = Real.exp (ζ * P.time n / (1 - lam)) * A n := by rw [hexp_sum, mul_comm]

end DCC_Gronwall

end Papers.arxiv_2502_04616
