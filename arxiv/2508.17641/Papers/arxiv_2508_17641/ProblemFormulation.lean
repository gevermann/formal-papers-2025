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

public import PaperLib.Optimization.LinearProgramming.EntropicDuality
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Data.Matrix.Scaling.Basic

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Problem Formulation for Entropic Martingale and Super-Martingale Optimal Transport

Formalizes Sections 1–3.1 of Tang–Shavlovsky–Rahmanian–Xiao–Ying, *An efficient algorithm for
entropic optimal transport under martingale-type constraints* (`arXiv:2508.17641`,
`main.tex`), in `namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Matrix norms & top-$k$**: `matrixDot`, `matrixL1Norm`, `matrixSparsity`, `IsApproxSparse`,
  `sparsifyTopK`, `sparsifyPlan`, `sparsifyTopK_nnz_le`, `matrixL1Norm_sub_sparsifyTopK_le`,
  `sparsifyPlan_nnz_le`, `sparsifyPlan_sparsity_le`, `matrixL1Norm_sub_sparsifyPlan_le`.
- **Exact MOT/SMOT & Birkhoff**: `motExactFeasible`, `smotFeasible`,
  `mem_motExactFeasible_pointwise_iff`, `condExp_eq_of_mem_motExactFeasible`,
  `barycenter_eq_of_mem_motExactFeasible`, `motExactFeasible_eq_empty_of_barycenter_ne`,
  `matrixDot_permMatrix`, `exists_stochasticRanking_of_mem_doublyStochastic`.
- **Approximate MOT LP**: `motApproxFeasible`, `motApproxExtFeasible`,
  `mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible`,
  `sInf_motApproxExtFeasible_eq_sInf_motApproxFeasible`, `isMinOn_motApproxFeasible_iff`,
  `isMinOn_motApproxExtFeasible_iff`, `convex_motApproxFeasible`, `isClosed_motApproxFeasible`,
  `isCompact_motApproxFeasible`.
- **Entropic MOT LP & `EntropicDuality` bridge**: `MotVar`, `MotCons`, `MotSlack`, `packMotVar`,
  `unpackMotVar`, `motSlackFeasible`, `motSlackStrictFeasible`, `motConstraintMatrix`, `motRhs`,
  `motCost`, `motEntropicObj`, `motEntropicObj_eq_lpEntropicObj`,
  `mem_entropicLpFeasible_motConstraintMatrix_iff`,
  `mem_entropicLpStrictFeasible_motConstraintMatrix_iff`,
  `exists_entropicLpStrictFeasible_motConstraintMatrix_of_pos`,
  `exists_entropicLpStrictFeasible_motConstraintMatrix_of_nonneg`, `mot_fin_two_witness`.

## Source correspondence (`arXiv:2508.17641`, Sections 1–3.1)
- Lines 153–155, 416, 451: matrix norms, `IsApproxSparse`, `sparsifyTopK`, `sparsifyPlan`.
- `\label{eqn: LP wrong}`,
  `\label{sec: MOT approximate}`: `motExactFeasible`, `smotFeasible`, conditional expectation,
  barycenter obstruction, Birkhoff bridge.
- `\label{eqn: LP correct}`, `\label{eqn: entropic MOT}`:
  approximate MOT LP equivalence, compactness, and standard-form `EntropicDuality` bridge.

## Formalization Notes
None.
-/

@[expose] public section
open Filter Set Topology
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Matrix Inner Product, L1 Norm, Sparsity, and Top-k Truncation -/
section MatrixNormsAndSparsity
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Entry-wise Frobenius inner product `A · B = ∑ i, ∑ j, A i j * B i j`. -/
def matrixDot (A B : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j
theorem matrixDot_def (A B : Matrix m n ℝ) : matrixDot A B = ∑ i, ∑ j, A i j * B i j := rfl
@[simp, grind =] theorem matrixDot_zero_left (B : Matrix m n ℝ) :
    matrixDot 0 B = 0 := by simp [matrixDot_def]
@[simp, grind =] theorem matrixDot_zero_right (A : Matrix m n ℝ) :
    matrixDot A 0 = 0 := by simp [matrixDot_def]
@[simp, grind =] theorem matrixDot_neg_left (A B : Matrix m n ℝ) :
    matrixDot (-A) B = -matrixDot A B := by simp [matrixDot_def, Finset.sum_neg_distrib]
@[simp, grind =] theorem matrixDot_neg_right (A B : Matrix m n ℝ) :
    matrixDot A (-B) = -matrixDot A B := by simp [matrixDot_def, Finset.sum_neg_distrib]
theorem matrixDot_comm (A B : Matrix m n ℝ) : matrixDot A B = matrixDot B A := by
  simp only [matrixDot_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem matrixDot_add_left (A B C : Matrix m n ℝ) : matrixDot (A + B) C =
    matrixDot A C + matrixDot B C := by simp [matrixDot_def, add_mul, Finset.sum_add_distrib]
theorem matrixDot_add_right (A B C : Matrix m n ℝ) : matrixDot A (B + C) =
    matrixDot A B + matrixDot A C := by simp [matrixDot_def, mul_add, Finset.sum_add_distrib]
theorem matrixDot_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    matrixDot (c • A) B = c * matrixDot A B := by simp [matrixDot_def, Finset.mul_sum, mul_assoc]
theorem matrixDot_smul_right (c : ℝ) (A B : Matrix m n ℝ) : matrixDot A (c • B) =
    c * matrixDot A B := by simp [matrixDot_def, Finset.mul_sum, mul_left_comm]
theorem matrixDot_sum_right {α : Type*} (s : Finset α) (A : Matrix m n ℝ) (B : α → Matrix m n ℝ) :
    matrixDot A (∑ a ∈ s, B a) = ∑ a ∈ s, matrixDot A (B a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, matrixDot_add_right, ih, Finset.sum_insert ha]

/-- Entry-wise $\ell_1$ norm `‖M‖₁ = ∑ i, ∑ j, |M i j|`. -/
def matrixL1Norm (M : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, |M i j|
theorem matrixL1Norm_def (M : Matrix m n ℝ) : matrixL1Norm M = ∑ i, ∑ j, |M i j| := rfl
@[simp, grind =] theorem matrixL1Norm_zero :
    matrixL1Norm (0 : Matrix m n ℝ) = 0 := by simp [matrixL1Norm_def]
@[simp, grind =] theorem matrixL1Norm_neg (M : Matrix m n ℝ) :
    matrixL1Norm (-M) = matrixL1Norm M := by simp [matrixL1Norm_def]
@[simp, grind =] theorem matrixL1Norm_smul (c : ℝ) (M : Matrix m n ℝ) :
    matrixL1Norm (c • M) = |c| * matrixL1Norm M := by
  simp only [matrixL1Norm_def, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
@[simp, grind =] theorem matrixL1Norm_eq_zero_iff {M : Matrix m n ℝ} :
    matrixL1Norm M = 0 ↔ M = 0 := by
  rw [matrixL1Norm_def]; refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j)).mp h
  ext i j; exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    abs_nonneg (M i k)).mp (hr i (Finset.mem_univ i)) j (Finset.mem_univ j))
theorem matrixL1Norm_nonneg (M : Matrix m n ℝ) : 0 ≤ matrixL1Norm M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem matrixL1Norm_add_le (A B : Matrix m n ℝ) :
    matrixL1Norm (A + B) ≤ matrixL1Norm A + matrixL1Norm B := by
  simp only [matrixL1Norm_def, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
theorem matrixL1Norm_sub_le (A B : Matrix m n ℝ) : matrixL1Norm (A - B) ≤
    matrixL1Norm A + matrixL1Norm B := by
  simpa [sub_eq_add_neg, matrixL1Norm_neg] using matrixL1Norm_add_le A (-B)
theorem matrixL1Norm_eq_sum_of_nonneg {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    matrixL1Norm M = ∑ i, ∑ j, M i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hM i j)
@[fun_prop] theorem continuous_matrixL1Norm : Continuous (matrixL1Norm : Matrix m n ℝ → ℝ) := by
  simp only [funext matrixL1Norm_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ by fun_prop

/-- Fraction of nonzero entries `τ(M) = M.nnz / (|m| * |n|)` (`0` if `m` or `n` is empty). -/
noncomputable def matrixSparsity (M : Matrix m n ℝ) : ℝ :=
  (M.nnz : ℝ) / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))
theorem matrixSparsity_def (M : Matrix m n ℝ) :
    matrixSparsity M = (M.nnz : ℝ) / ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := rfl
@[simp, grind =] theorem matrixSparsity_zero :
    matrixSparsity (0 : Matrix m n ℝ) = 0 := by simp [matrixSparsity_def]
@[simp, grind =] theorem matrixSparsity_neg (M : Matrix m n ℝ) :
    matrixSparsity (-M) = matrixSparsity M := by simp [matrixSparsity_def]
theorem matrixSparsity_nonneg (M : Matrix m n ℝ) :
    0 ≤ matrixSparsity M := by rw [matrixSparsity_def]; positivity
theorem matrixSparsity_le_one (M : Matrix m n ℝ) : matrixSparsity M ≤ 1 := by
  rw [matrixSparsity_def]; by_cases hpos : (0 : ℝ) < (Fintype.card m : ℝ) * (Fintype.card n : ℝ)
  · rw [div_le_one hpos]; exact_mod_cast M.nnz_le_card_mul
  · simp [le_antisymm (not_lt.mp hpos) (by positivity)]
theorem matrixSparsity_le_iff_nnz_le [Nonempty m] [Nonempty n] {M : Matrix m n ℝ} {lam : ℝ} :
    matrixSparsity M ≤ lam ↔
      (M.nnz : ℝ) ≤ lam * ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
  rw [matrixSparsity_def, div_le_iff₀ (by positivity)]

/-- Approximate `(λ, δ)`-sparsity: `∃ M_tilde, τ(M_tilde) ≤ λ ∧ ‖M - M_tilde‖₁ ≤ δ`. -/
def IsApproxSparse (M : Matrix m n ℝ) (lam delta : ℝ) : Prop :=
  ∃ M_tilde : Matrix m n ℝ, matrixSparsity M_tilde ≤ lam ∧ matrixL1Norm (M - M_tilde) ≤ delta
theorem isApproxSparse_def (M : Matrix m n ℝ) (lam delta : ℝ) : IsApproxSparse M lam delta ↔
    ∃ M_tilde : Matrix m n ℝ, matrixSparsity M_tilde ≤ lam ∧
      matrixL1Norm (M - M_tilde) ≤ delta := Iff.rfl
@[simp, grind =] theorem isApproxSparse_iff {M : Matrix m n ℝ} {lam delta : ℝ} :
    IsApproxSparse M lam delta ↔ ∃ M_tilde : Matrix m n ℝ, matrixSparsity M_tilde ≤ lam ∧
      matrixL1Norm (M - M_tilde) ≤ delta := Iff.rfl
/-- Monotonicity of `IsApproxSparse` in both tolerance parameters. -/
theorem IsApproxSparse.mono {M : Matrix m n ℝ} {lam lam' delta delta' : ℝ}
    (h : IsApproxSparse M lam delta) (hlam : lam ≤ lam') (hdelta : delta ≤ delta') :
    IsApproxSparse M lam' delta' :=
  ⟨h.choose, h.choose_spec.1.trans hlam, h.choose_spec.2.trans hdelta⟩

/-- Top-`k` entrywise truncation of `M`, sorting `m × n` in descending order of `|M i j|` and
retaining the first `min k (Fintype.card (m × n))` entries while zeroing the rest. -/
noncomputable def sparsifyTopK (M : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  let e := Fintype.equivFin (m × n)
  let σ := Tuple.sortDesc fun t ↦ |M (e.symm t).1 (e.symm t).2|
  Matrix.of fun i j ↦
    if (σ.symm (e (i, j)) : ℕ) < min k (Fintype.card (m × n)) then M i j else 0
theorem sparsifyTopK_def (M : Matrix m n ℝ) (k : ℕ) : sparsifyTopK M k =
    let e := Fintype.equivFin (m × n)
    let σ := Tuple.sortDesc fun t ↦ |M (e.symm t).1 (e.symm t).2|
    Matrix.of fun i j ↦
      if (σ.symm (e (i, j)) : ℕ) < min k (Fintype.card (m × n)) then M i j else 0 := rfl
private noncomputable def topKSet (M : Matrix m n ℝ) (k : ℕ) : Finset (m × n) := by
  classical
  let e := Fintype.equivFin (m × n)
  let σ := Tuple.sortDesc fun t ↦ |M (e.symm t).1 (e.symm t).2|
  exact Finset.univ.filter fun p ↦ (σ.symm (e p) : ℕ) < min k (Fintype.card (m × n))

private lemma topKSet_card (M : Matrix m n ℝ) (k : ℕ) :
    (topKSet M k).card = min k (Fintype.card (m × n)) := by
  classical
  let e := Fintype.equivFin (m × n); let σ := Tuple.sortDesc fun t ↦ |M (e.symm t).1 (e.symm t).2|
  let f : Fin (min k (Fintype.card (m × n))) → m × n :=
    fun t ↦ e.symm (σ (Fin.castLE (min_le_right _ _) t))
  have himg : Finset.image f Finset.univ = topKSet M k := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, topKSet, Finset.mem_filter]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ by rw [e.apply_symm_apply, σ.symm_apply_apply]; exact t.isLt,
      fun hp ↦ ⟨⟨(σ.symm (e p) : ℕ), hp⟩, by simp [f]⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦
    Fin.castLE_injective _ (σ.injective (e.symm.injective h))), Finset.card_fin]

private lemma topKSet_antitone (M : Matrix m n ℝ) {k : ℕ} {p q : m × n}
    (hp : p ∈ topKSet M k) (hq : q ∉ topKSet M k) : |M q.1 q.2| ≤ |M p.1 p.2| := by
  classical
  let e := Fintype.equivFin (m × n); let g : Fin (Fintype.card (m × n)) → ℝ :=
    fun t ↦ |M (e.symm t).1 (e.symm t).2|
  let σ := Tuple.sortDesc g; simp only [topKSet, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt] at hp hq
  have hant : g (σ (σ.symm (e q))) ≤ g (σ (σ.symm (e p))) :=
    Tuple.antitone_sortDesc g (Nat.le_of_lt (lt_of_lt_of_le hp hq))
  simpa [g] using hant

/-- `sparsifyTopK M k` has at most `k` nonzero entries. -/
theorem sparsifyTopK_nnz_le (M : Matrix m n ℝ) (k : ℕ) : (sparsifyTopK M k).nnz ≤ k := by
  classical
  have hsub : (sparsifyTopK M k).supportPattern ⊆ (topKSet M k : Set (m × n)) := by
    rintro ⟨i, j⟩ hij; rw [Matrix.mem_supportPattern_iff, sparsifyTopK_def] at hij
    dsimp only [Matrix.of_apply] at hij
    simp only [Finset.mem_coe, topKSet, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at hij with h; exacts [h, absurd rfl hij]
  rw [Matrix.nnz_def]
  calc (sparsifyTopK M k).supportPattern.ncard
      ≤ ((topKSet M k : Set (m × n))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = min k (Fintype.card (m × n)) := by rw [Set.ncard_coe_finset, topKSet_card]
    _ ≤ k := min_le_left _ _

/-- **Optimality of top-`k` sparsification**: among all matrices `A` with `A.nnz ≤ k`,
`sparsifyTopK M k` minimizes `matrixL1Norm (M - A)`. -/
theorem matrixL1Norm_sub_sparsifyTopK_le (M A : Matrix m n ℝ) {k : ℕ} (hA : A.nnz ≤ k) :
    matrixL1Norm (M - sparsifyTopK M k) ≤ matrixL1Norm (M - A) := by
  classical
  let S := topKSet M k; let T := Finset.univ.filter fun p : m × n ↦ A p.1 p.2 ≠ 0
  have hTcard : T.card ≤ S.card := by
    have hTnnz : T.card = A.nnz := by
      rw [Matrix.nnz_def, ← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext ⟨i, j⟩; simp [T, Matrix.mem_supportPattern_iff])
    rw [topKSet_card, hTnnz]; exact le_min hA (by simpa [Fintype.card_prod] using A.nnz_le_card_mul)
  have hdiff_card : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S; have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h1; omega
  have hsum_diff : ∑ q ∈ T \ S, |M q.1 q.2| ≤ ∑ p ∈ S \ T, |M p.1 p.2| := by
    by_cases hne : (T \ S).Nonempty
    · obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := Finset.exists_max_image (T \ S) (fun p ↦ |M p.1 p.2|) hne
      calc ∑ q ∈ T \ S, |M q.1 q.2| ≤ ((T \ S).card : ℝ) * |M q₀.1 q₀.2| := by
            simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (T \ S) _ _ fun q hq ↦ hq₀_max q hq
        _ ≤ ((S \ T).card : ℝ) * |M q₀.1 q₀.2| :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_card) (abs_nonneg _)
        _ ≤ ∑ p ∈ S \ T, |M p.1 p.2| := by
            simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (S \ T) _ _ fun p hp ↦
              topKSet_antitone M (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq₀_mem).2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSc_le : ∑ p ∈ Sᶜ, |M p.1 p.2| ≤ ∑ p ∈ Tᶜ, |M p.1 p.2| := by
    have hS := (Finset.sum_filter_add_sum_filter_not Sᶜ (· ∈ T) (fun p ↦ |M p.1 p.2|)).symm
    have hT := (Finset.sum_filter_add_sum_filter_not Tᶜ (· ∈ S) (fun p ↦ |M p.1 p.2|)).symm
    rw [show Sᶜ.filter (· ∈ T) = T \ S by ext; simp [and_comm],
      show Sᶜ.filter (· ∉ T) = Tᶜ.filter (· ∉ S) by ext; simp [and_comm]] at hS
    rw [show Tᶜ.filter (· ∈ S) = S \ T by ext; simp [and_comm]] at hT; linarith
  have htop : ∀ p : m × n,
      |(M - sparsifyTopK M k) p.1 p.2| = if p ∈ Sᶜ then |M p.1 p.2| else 0 := by
    rintro ⟨i, j⟩; rw [Matrix.sub_apply, sparsifyTopK_def]; dsimp only [Matrix.of_apply]
    by_cases hp : (i, j) ∈ S
    · simp only [Finset.mem_compl, hp, not_true_eq_false, ↓reduceIte]
      have hp' := (Finset.mem_filter.mp hp).2; split_ifs; simp
    · simp only [Finset.mem_compl, hp, not_false_eq_true, ↓reduceIte]
      have hnot : ¬ _ := fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      split_ifs; simp
  have hl1_topK : matrixL1Norm (M - sparsifyTopK M k) = ∑ p ∈ Sᶜ, |M p.1 p.2| := by
    rw [matrixL1Norm_def, ← Fintype.sum_prod_type']; simp_rw [htop]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hl1_A : ∑ p ∈ Tᶜ, |M p.1 p.2| ≤ matrixL1Norm (M - A) := by
    rw [matrixL1Norm_def, ← Fintype.sum_prod_type']
    exact (Finset.sum_congr rfl fun p hp ↦ by
      have hAp : A p.1 p.2 = 0 := by simpa [T] using hp
      simp only [Matrix.sub_apply, hAp, sub_zero]).trans_le
        (Finset.sum_le_univ_sum_of_nonneg fun p ↦ abs_nonneg ((M - A) p.1 p.2))
  exact (hl1_topK.trans_le hSc_le).trans hl1_A
/-- Sparsification of `P` retaining the top `⌈ρ · |m| · |n|⌉` entries. -/
noncomputable def sparsifyPlan (P : Matrix m n ℝ) (ρ : ℝ) : Matrix m n ℝ :=
  sparsifyTopK P (Nat.ceil (ρ * (Fintype.card m * Fintype.card n : ℝ)))
theorem sparsifyPlan_def (P : Matrix m n ℝ) (ρ : ℝ) : sparsifyPlan P ρ =
    sparsifyTopK P (Nat.ceil (ρ * (Fintype.card m * Fintype.card n : ℝ))) := rfl
theorem sparsifyPlan_nnz_le (P : Matrix m n ℝ) (ρ : ℝ) :
    (sparsifyPlan P ρ).nnz ≤ Nat.ceil (ρ * (Fintype.card m * Fintype.card n : ℝ)) :=
  sparsifyTopK_nnz_le P _
/-- Sparsity bound for `sparsifyPlan P ρ` on nonempty dimensions when `0 ≤ ρ`. -/
theorem sparsifyPlan_sparsity_le [Nonempty m] [Nonempty n] (P : Matrix m n ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    matrixSparsity (sparsifyPlan P ρ) ≤ ρ + ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))⁻¹ := by
  have hNpos : (0 : ℝ) < (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by positivity
  rw [matrixSparsity_le_iff_nnz_le]
  have hnnz : ((sparsifyPlan P ρ).nnz : ℝ) ≤
      (Nat.ceil (ρ * (Fintype.card m * Fintype.card n : ℝ)) : ℝ) := by
    exact_mod_cast sparsifyPlan_nnz_le P ρ
  calc ((sparsifyPlan P ρ).nnz : ℝ)
      ≤ ρ * ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) + 1 :=
        hnnz.trans (Nat.ceil_lt_add_one (a := ρ * (Fintype.card m * Fintype.card n : ℝ))
          (by positivity)).le
    _ = (ρ + ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))⁻¹) *
          ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
        rw [add_mul, inv_mul_cancel₀ hNpos.ne']
/-- For any `A` with `matrixSparsity A ≤ ρ`, `sparsifyPlan P ρ` achieves at most the `ℓ₁` error
of `A`. -/
theorem matrixL1Norm_sub_sparsifyPlan_le [Nonempty m] [Nonempty n] (P A : Matrix m n ℝ) {ρ : ℝ}
    (hA : matrixSparsity A ≤ ρ) :
    matrixL1Norm (P - sparsifyPlan P ρ) ≤ matrixL1Norm (P - A) := by
  rw [matrixSparsity_le_iff_nnz_le] at hA
  exact matrixL1Norm_sub_sparsifyTopK_le P A (Nat.cast_le.mp (hA.trans (Nat.le_ceil _)))
end MatrixNormsAndSparsity

/-! ### 2. Exact MOT & SMOT Feasible Polytopes, Barycenter Obstruction, and Birkhoff Bridge -/
section ExactAndSmotPolytopes
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ]

/-- Exact MOT feasible polytope `{P | 0 ≤ P ∧ HasMarginals P r c ∧ P * V = W}`. -/
def motExactFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    Set (Matrix ι κ ℝ) := {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ P * V = W}
theorem motExactFeasible_def (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    motExactFeasible r c V W =
      {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ P * V = W} := rfl
@[simp, grind =] theorem mem_motExactFeasible_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {P : Matrix ι κ ℝ} : P ∈ motExactFeasible r c V W ↔
      (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ P * V = W := Iff.rfl
/-- Super-martingale OT (SMOT) feasible polytope `{P | 0 ≤ P ∧ HasMarginals P r c ∧ W ≤ P * V}`. -/
def smotFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    Set (Matrix ι κ ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ ∀ i k, W i k ≤ (P * V) i k}
theorem smotFeasible_def (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    smotFeasible r c V W =
      {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ ∀ i k, W i k ≤ (P * V) i k} := rfl
@[simp, grind =] theorem mem_smotFeasible_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {P : Matrix ι κ ℝ} : P ∈ smotFeasible r c V W ↔
      (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ ∀ i k, W i k ≤ (P * V) i k := Iff.rfl
theorem motExactFeasible_subset_smotFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) : motExactFeasible r c V W ⊆ smotFeasible r c V W := fun _ hP ↦
  let ⟨hnn, hmarg, hPV⟩ := mem_motExactFeasible_iff.mp hP
  mem_smotFeasible_iff.mpr ⟨hnn, hmarg, fun i k ↦ by rw [hPV]⟩
/-- Pointwise characterization of `motExactFeasible` when `V j k = v j k` and
`W i k = r i * w i k`. -/
theorem mem_motExactFeasible_pointwise_iff {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {v : κ → δ → ℝ} {w : ι → δ → ℝ}
    (hV : ∀ j k, V j k = v j k) (hW : ∀ i k, W i k = r i * w i k) (P : Matrix ι κ ℝ) :
    P ∈ motExactFeasible r c V W ↔ (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧
      ∀ i k, ∑ j, P i j * v j k = r i * w i k := by
  rw [mem_motExactFeasible_iff]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.ext_iff]; simp only [Matrix.mul_apply, hV, hW]
/-- Conditional expectation identity `(∑ j, P i j)⁻¹ * ∑ j, P i j * v j k = w i k` at `r i ≠ 0`. -/
theorem condExp_eq_of_mem_motExactFeasible {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {v : κ → δ → ℝ} {w : ι → δ → ℝ}
    (hV : ∀ j k, V j k = v j k) (hW : ∀ i k, W i k = r i * w i k)
    {P : Matrix ι κ ℝ} (hP : P ∈ motExactFeasible r c V W) {i : ι} (hri : r i ≠ 0) (k : δ) :
    (∑ j, P i j)⁻¹ * ∑ j, P i j * v j k = w i k := by
  obtain ⟨_, hmarg, hpt⟩ := (mem_motExactFeasible_pointwise_iff hV hW P).mp hP
  rw [((Matrix.hasMarginals_def _ _ _).mp hmarg).1 i, hpt i k, ← mul_assoc,
    inv_mul_cancel₀ hri, one_mul]
/-- **Barycenter Conservation**: any `P ∈ motExactFeasible r c V W` enforces
`∑ i, W i k = ∑ j, c j * V j k`. -/
theorem barycenter_eq_of_mem_motExactFeasible {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ motExactFeasible r c V W) (k : δ) : ∑ i, W i k = ∑ j, c j * V j k := by
  obtain ⟨_, hmarg, hPV⟩ := mem_motExactFeasible_iff.mp hP
  have hcol := ((Matrix.hasMarginals_def _ _ _).mp hmarg).2
  calc ∑ i, W i k = ∑ i, (P * V) i k := by rw [hPV]
    _ = ∑ i, ∑ j, P i j * V j k := by simp [Matrix.mul_apply]
    _ = ∑ j, (∑ i, P i j) * V j k := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    _ = ∑ j, c j * V j k := by simp_rw [hcol]
/-- **Barycenter Obstruction**: if `∑ i, r i * w i k ≠ ∑ j, c j * v j k` for some `k`,
then `motExactFeasible r c V W = ∅`. -/
theorem motExactFeasible_eq_empty_of_barycenter_ne {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {v : κ → δ → ℝ} {w : ι → δ → ℝ}
    (hV : ∀ j k, V j k = v j k) (hW : ∀ i k, W i k = r i * w i k)
    (hne : ∃ k : δ, ∑ i, r i * w i k ≠ ∑ j, c j * v j k) : motExactFeasible r c V W = ∅ := by
  ext P; simp only [Set.mem_empty_iff_false, iff_false]; intro hP; obtain ⟨k, hk⟩ := hne
  have hbar := barycenter_eq_of_mem_motExactFeasible hP k; simp only [hW, hV] at hbar; exact hk hbar
/-- `matrixDot` against a permutation matrix extracts the trace along the permutation. -/
theorem matrixDot_permMatrix [DecidableEq ι] (C : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    matrixDot C (σ.permMatrix ℝ) = ∑ i, C i (σ i) := by
  simp only [matrixDot_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]; exact Finset.sum_congr rfl fun i _ ↦ by simp
/-- **SMOT Birkhoff Stochastic Ranking Bridge**: every `P ∈ doublyStochastic ℝ ι` is a convex
combination of permutation matrices with ranking objective `∑ σ, p σ * ∑ i, C i (σ i)`. -/
theorem exists_stochasticRanking_of_mem_doublyStochastic [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) (C : Matrix ι ι ℝ) :
    ∃ p : Equiv.Perm ι → ℝ, (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
      P = ∑ σ, p σ • σ.permMatrix ℝ ∧ matrixDot C P = ∑ σ, p σ * ∑ i, C i (σ i) := by
  obtain ⟨p, hp0, hp1, hPeq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  refine ⟨p, hp0, hp1, hPeq.symm, ?_⟩; rw [← hPeq, matrixDot_sum_right]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [matrixDot_smul_right, matrixDot_permMatrix]
end ExactAndSmotPolytopes

/-! ### 3. Approximate MOT LP & Equivalence (`eqn: LP correct` ↔ `eqn: LP correct equivalent) -/
section ApproximateMotLP
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Approximate MOT feasible polytope `{P | 0 ≤ P ∧ HasMarginals P r c ∧ ‖P * V - W‖₁ ≤ ε}`. -/
def motApproxFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) : Set (Matrix ι κ ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ matrixL1Norm (P * V - W) ≤ ε}
theorem motApproxFeasible_def (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) : motApproxFeasible r c V W ε =
      {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ matrixL1Norm (P * V - W) ≤ ε} := rfl
@[simp, grind =] theorem mem_motApproxFeasible_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} {P : Matrix ι κ ℝ} : P ∈ motApproxFeasible r c V W ε ↔
      (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ matrixL1Norm (P * V - W) ≤ ε := Iff.rfl
/-- Extended LP feasible polytope (`eqn: LP correct equivalent form`) with auxiliary `E ≥ 0`. -/
def motApproxExtFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) : Set (Matrix ι κ ℝ × Matrix ι δ ℝ) :=
  {p | (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2 i k) ∧ Matrix.HasMarginals p.1 r c ∧
    (∑ i, ∑ k, p.2 i k) ≤ ε ∧ (∀ i k, (p.1 * V - W - p.2) i k ≤ 0) ∧
    (∀ i k, 0 ≤ (p.1 * V - W + p.2) i k)}
theorem motApproxExtFeasible_def (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) : motApproxExtFeasible r c V W ε =
      {p | (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2 i k) ∧ Matrix.HasMarginals p.1 r c ∧
        (∑ i, ∑ k, p.2 i k) ≤ ε ∧ (∀ i k, (p.1 * V - W - p.2) i k ≤ 0) ∧
        (∀ i k, 0 ≤ (p.1 * V - W + p.2) i k)} := rfl
@[simp, grind =] theorem mem_motApproxExtFeasible_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} {p : Matrix ι κ ℝ × Matrix ι δ ℝ} :
    p ∈ motApproxExtFeasible r c V W ε ↔
      (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2 i k) ∧ Matrix.HasMarginals p.1 r c ∧
      (∑ i, ∑ k, p.2 i k) ≤ ε ∧ (∀ i k, (p.1 * V - W - p.2) i k ≤ 0) ∧
      (∀ i k, 0 ≤ (p.1 * V - W + p.2) i k) := Iff.rfl
/-- Exact projection equivalence between `motApproxFeasible` and `motApproxExtFeasible`. -/
theorem mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {P : Matrix ι κ ℝ} :
    P ∈ motApproxFeasible r c V W ε ↔
      ∃ E : Matrix ι δ ℝ, (P, E) ∈ motApproxExtFeasible r c V W ε := by
  constructor
  · intro hP; obtain ⟨hnn, hmarg, hl1⟩ := mem_motApproxFeasible_iff.mp hP
    exact ⟨Matrix.of fun i k ↦ |(P * V - W) i k|, mem_motApproxExtFeasible_iff.mpr
      ⟨hnn, fun _ _ ↦ abs_nonneg _, hmarg, by simpa [matrixL1Norm_def] using hl1,
        fun i k ↦ by simp only [Matrix.sub_apply, Matrix.of_apply, sub_nonpos, le_abs_self],
        fun i k ↦ by
          simp only [Matrix.add_apply, Matrix.of_apply]; linarith [neg_abs_le ((P * V - W) i k)]⟩⟩
  · rintro ⟨E, hPE⟩; obtain ⟨hnn, _, hmarg, hsum, hle, hge⟩ := mem_motApproxExtFeasible_iff.mp hPE
    refine mem_motApproxFeasible_iff.mpr ⟨hnn, hmarg, (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun k _ ↦ ?_).trans hsum⟩
    have h1 := hle i k; have h2 := hge i k
    simp only [Matrix.sub_apply, Matrix.add_apply] at h1 h2 ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Optimal LP values of `eqn: LP correct` and `eqn: LP correct equivalent form` coincide. -/
theorem sInf_motApproxExtFeasible_eq_sInf_motApproxFeasible (C : Matrix ι κ ℝ) (r : ι → ℝ)
    (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    sInf ((fun p : Matrix ι κ ℝ × Matrix ι δ ℝ ↦ matrixDot C p.1) ''
        motApproxExtFeasible r c V W ε) =
      sInf (matrixDot C '' motApproxFeasible r c V W ε) := by
  congr 1; ext y; exact ⟨fun ⟨⟨P, E⟩, hPE, hy⟩ ↦
      ⟨P, mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible.mpr ⟨E, hPE⟩, hy⟩,
    fun ⟨P, hP, hy⟩ ↦
      let ⟨E, hPE⟩ := mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible.mp hP
      ⟨(P, E), hPE, hy⟩⟩
/-- Minimizer equivalence between `motApproxExtFeasible` and `motApproxFeasible`. -/
theorem isMinOn_motApproxExtFeasible_iff {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {P : Matrix ι κ ℝ} {E : Matrix ι δ ℝ} :
    IsMinOn (fun p : Matrix ι κ ℝ × Matrix ι δ ℝ ↦ matrixDot C p.1)
        (motApproxExtFeasible r c V W ε) (P, E) ↔
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) P :=
  ⟨fun hmin _ hQ ↦
      (mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible.mp hQ).elim fun _ h ↦ hmin h,
    fun hmin p hp ↦ hmin (mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible.mpr ⟨p.2, hp⟩)⟩
/-- Full minimizer equivalence between `eqn: LP correct` and `eqn: LP correct equivalent form`. -/
theorem isMinOn_motApproxFeasible_iff {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {P : Matrix ι κ ℝ} :
    (P ∈ motApproxFeasible r c V W ε ∧ IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) P) ↔
      ∃ E : Matrix ι δ ℝ, (P, E) ∈ motApproxExtFeasible r c V W ε ∧
        IsMinOn (fun p : Matrix ι κ ℝ × Matrix ι δ ℝ ↦ matrixDot C p.1)
          (motApproxExtFeasible r c V W ε) (P, E) :=
  ⟨fun ⟨hP, hmin⟩ ↦ let ⟨E, hPE⟩ := mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible.mp hP
      ⟨E, hPE, isMinOn_motApproxExtFeasible_iff.mpr hmin⟩,
    fun ⟨E, hPE, hmin⟩ ↦ ⟨mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible.mpr ⟨E, hPE⟩,
      isMinOn_motApproxExtFeasible_iff.mp hmin⟩⟩
/-- Convexity of `motApproxFeasible r c V W ε`. -/
theorem convex_motApproxFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) : Convex ℝ (motApproxFeasible r c V W ε) := by
  intro P hP Q hQ a b ha hb hab
  obtain ⟨hP0, hPm, hPl1⟩ := mem_motApproxFeasible_iff.mp hP
  obtain ⟨hQ0, hQm, hQl1⟩ := mem_motApproxFeasible_iff.mp hQ
  refine mem_motApproxFeasible_iff.mpr ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hP0 i j))
    (mul_nonneg hb (hQ0 i j)),
    by simpa only [Convex.combo_self hab] using (hPm.smul a).add (hQm.smul b), ?_⟩
  have hlin : (a • P + b • Q) * V - W = a • (P * V - W) + b • (Q * V - W) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]; ext i k
    have hw : W i k = (a + b) * W i k := by rw [hab, one_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
  rw [hlin]; calc matrixL1Norm (a • (P * V - W) + b • (Q * V - W))
      ≤ matrixL1Norm (a • (P * V - W)) + matrixL1Norm (b • (Q * V - W)) := matrixL1Norm_add_le _ _
    _ = a * matrixL1Norm (P * V - W) + b * matrixL1Norm (Q * V - W) := by
        rw [matrixL1Norm_smul, matrixL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hPl1 ha)
        (mul_le_mul_of_nonneg_left hQl1 hb)
    _ = ε := by rw [← add_mul, hab, one_mul]
/-- Closedness of `motApproxFeasible r c V W ε`. -/
theorem isClosed_motApproxFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) : IsClosed (motApproxFeasible r c V W ε) := by
  have heq : motApproxFeasible r c V W ε =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c} ∩
        {P : Matrix ι κ ℝ | matrixL1Norm (P * V - W) ≤ ε} := by
    ext P; simp only [mem_motApproxFeasible_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [heq]; refine (Matrix.isCompact_setOf_nonneg_hasMarginals r c).isClosed.inter
    (isClosed_Iic.preimage (continuous_matrixL1Norm.comp (Continuous.sub
      (continuous_pi fun i ↦ continuous_pi fun k ↦ by
        change Continuous fun P : Matrix ι κ ℝ ↦ ∑ j, P i j * V j k; fun_prop) continuous_const)))
/-- Compactness of `motApproxFeasible r c V W ε`. -/
theorem isCompact_motApproxFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) : IsCompact (motApproxFeasible r c V W ε) :=
  (Matrix.isCompact_setOf_nonneg_hasMarginals r c).of_isClosed_subset
    (isClosed_motApproxFeasible r c V W ε) fun _ hP ↦
      ⟨(mem_motApproxFeasible_iff.mp hP).1, (mem_motApproxFeasible_iff.mp hP).2.1⟩
end ApproximateMotLP

/-! ### 4. Entropic MOT Slack Polytope & Bridge to Standard-Form `EntropicDuality` -/
section EntropicMotBridge

/-- Standard-form primal variable index type for `(P, S, T, E, q)`. -/
abbrev MotVar (ι κ δ : Type*) := (ι × κ) ⊕ (ι × δ) ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit
/-- Standard-form linear constraint index type corresponding to
`P *ᵥ 1 = r`, `Pᵀ *ᵥ 1 = c`, `P * V - E + S = W`, `P * V + E - T = W`, `1ᵀ E 1 + q = ε`. -/
abbrev MotCons (ι κ δ : Type*) := ι ⊕ κ ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit
/-- Five-block slack tuple `(P, S, T, E, q)` for entropic MOT (`eqn: entropic MOT`). -/
abbrev MotSlack (ι κ δ : Type*) := Matrix ι κ ℝ × Matrix ι δ ℝ × Matrix ι δ ℝ × Matrix ι δ ℝ × ℝ

/-- Pack `(P, S, T, E, q)` into a coordinate vector `MotVar ι κ δ → ℝ`. -/
def packMotVar {ι κ δ : Type*} (x : MotSlack ι κ δ) : MotVar ι κ δ → ℝ
  | Sum.inl (i, j) => x.1 i j
  | Sum.inr (Sum.inl (i, k)) => x.2.1 i k
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => x.2.2.1 i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => x.2.2.2.1 i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => x.2.2.2.2

/-- Unpack a coordinate vector `z : MotVar ι κ δ → ℝ` into `(P, S, T, E, q)`. -/
def unpackMotVar {ι κ δ : Type*} (z : MotVar ι κ δ → ℝ) : MotSlack ι κ δ :=
  ( Matrix.of fun i j ↦ z (Sum.inl (i, j)), Matrix.of fun i k ↦ z (Sum.inr (Sum.inl (i, k))),
    Matrix.of fun i k ↦ z (Sum.inr (Sum.inr (Sum.inl (i, k)))),
    Matrix.of fun i k ↦ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))),
    z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) )

@[simp, grind =] theorem packMotVar_inl {ι κ δ : Type*} (x : MotSlack ι κ δ) (p : ι × κ) :
    packMotVar x (Sum.inl p) = x.1 p.1 p.2 := rfl
@[simp, grind =] theorem packMotVar_inr_inl {ι κ δ : Type*} (x : MotSlack ι κ δ) (p : ι × δ) :
    packMotVar x (Sum.inr (Sum.inl p)) = x.2.1 p.1 p.2 := rfl
@[simp, grind =] theorem packMotVar_inr_inr_inl {ι κ δ : Type*} (x : MotSlack ι κ δ) (p : ι × δ) :
    packMotVar x (Sum.inr (Sum.inr (Sum.inl p))) = x.2.2.1 p.1 p.2 := rfl
@[simp, grind =] theorem packMotVar_inr_inr_inr_inl {ι κ δ : Type*} (x : MotSlack ι κ δ)
    (p : ι × δ) :
    packMotVar x (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) = x.2.2.2.1 p.1 p.2 := rfl
@[simp, grind =] theorem packMotVar_inr_inr_inr_inr {ι κ δ : Type*} (x : MotSlack ι κ δ)
    (u : Unit) : packMotVar x (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) = x.2.2.2.2 := by
  cases u; rfl
@[simp, grind =] theorem unpackMotVar_packMotVar {ι κ δ : Type*} (x : MotSlack ι κ δ) :
    unpackMotVar (packMotVar x) = x := by rcases x with ⟨_, _, _, _, _⟩; rfl
@[simp, grind =] theorem packMotVar_unpackMotVar {ι κ δ : Type*} (z : MotVar ι κ δ → ℝ) :
    packMotVar (unpackMotVar z) = z := by
  ext v; rcases v with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
private lemma forall_rel_iff_unpack {ι κ δ : Type*} (R : ℝ → Prop) {z : MotVar ι κ δ → ℝ} :
    (∀ v, R (z v)) ↔ (∀ i j, R ((unpackMotVar z).1 i j)) ∧ (∀ i k, R ((unpackMotVar z).2.1 i k)) ∧
      (∀ i k, R ((unpackMotVar z).2.2.1 i k)) ∧ (∀ i k, R ((unpackMotVar z).2.2.2.1 i k)) ∧
      R (unpackMotVar z).2.2.2.2 :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h _, fun _ _ ↦ h _, fun _ _ ↦ h _, fun _ _ ↦ h _, h _⟩,
    fun ⟨hP, hS, hT, hE, hq⟩ v ↦ by rcases v with ⟨i, j⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
                                    exacts [hP i j, hS i k, hT i k, hE i k, hq]⟩
private lemma sum_motVar {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (f : MotVar ι κ δ → ℝ) : ∑ v : MotVar ι κ δ, f v = (∑ i, ∑ j, f (Sum.inl (i, j))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inl (i, k)))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inl (i, k))))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) +
      f (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_unique (ι := Unit)]; ring
private lemma sum_prod_ite_row_mul {ι κ δ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix κ δ ℝ) (z : MotVar ι κ δ → ℝ) (i : ι) (k : δ) :
    ∑ x : ι, ∑ y : κ, (if x = i then V y k else 0) * z (Sum.inl (x, y)) =
      ((unpackMotVar z).1 * V) i k := by
  rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp [Matrix.mul_apply, unpackMotVar, mul_comm]
private lemma sum_prod_ite_eq_mul {ι δ : Type*} [Fintype ι] [Fintype δ] [DecidableEq ι]
    [DecidableEq δ] (c : ℝ) (i : ι) (k : δ) (f : ι → δ → ℝ) :
    ∑ x : ι, ∑ y : δ, (if (x, y) = (i, k) then c else 0) * f x y = c * f i k := by
  rw [Finset.sum_eq_single i (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
    (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single k (fun y _ hy ↦ by simp [hy]) (fun h ↦ (h (Finset.mem_univ k)).elim)]
  simp
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Slack polytope `Q` for entropic MOT (`eqn: entropic MOT`) on `(P, S, T, E, q)`. -/
def motSlackFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    Set (MotSlack ι κ δ) := {x | (∀ i j, 0 ≤ x.1 i j) ∧ (∀ i k, 0 ≤ x.2.1 i k) ∧
  (∀ i k, 0 ≤ x.2.2.1 i k) ∧ (∀ i k, 0 ≤ x.2.2.2.1 i k) ∧ 0 ≤ x.2.2.2.2 ∧
  Matrix.HasMarginals x.1 r c ∧ x.2.1 = W - x.1 * V + x.2.2.2.1 ∧
  x.2.2.1 = x.1 * V - W + x.2.2.2.1 ∧ (∑ i, ∑ k, x.2.2.2.1 i k) + x.2.2.2.2 = ε}
theorem motSlackFeasible_def (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    motSlackFeasible r c V W ε = {x | (∀ i j, 0 ≤ x.1 i j) ∧ (∀ i k, 0 ≤ x.2.1 i k) ∧
      (∀ i k, 0 ≤ x.2.2.1 i k) ∧ (∀ i k, 0 ≤ x.2.2.2.1 i k) ∧ 0 ≤ x.2.2.2.2 ∧
      Matrix.HasMarginals x.1 r c ∧ x.2.1 = W - x.1 * V + x.2.2.2.1 ∧
      x.2.2.1 = x.1 * V - W + x.2.2.2.1 ∧ (∑ i, ∑ k, x.2.2.2.1 i k) + x.2.2.2.2 = ε} := rfl
@[simp, grind =] theorem mem_motSlackFeasible_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} {x : MotSlack ι κ δ} : x ∈ motSlackFeasible r c V W ε ↔
      (∀ i j, 0 ≤ x.1 i j) ∧ (∀ i k, 0 ≤ x.2.1 i k) ∧ (∀ i k, 0 ≤ x.2.2.1 i k) ∧
      (∀ i k, 0 ≤ x.2.2.2.1 i k) ∧ 0 ≤ x.2.2.2.2 ∧ Matrix.HasMarginals x.1 r c ∧
      x.2.1 = W - x.1 * V + x.2.2.2.1 ∧ x.2.2.1 = x.1 * V - W + x.2.2.2.1 ∧
      (∑ i, ∑ k, x.2.2.2.1 i k) + x.2.2.2.2 = ε := Iff.rfl
/-- Strictly positive locus of `motSlackFeasible`. -/
def motSlackStrictFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) : Set (MotSlack ι κ δ) := {x | (∀ i j, 0 < x.1 i j) ∧ (∀ i k, 0 < x.2.1 i k) ∧
  (∀ i k, 0 < x.2.2.1 i k) ∧ (∀ i k, 0 < x.2.2.2.1 i k) ∧ 0 < x.2.2.2.2 ∧
  Matrix.HasMarginals x.1 r c ∧ x.2.1 = W - x.1 * V + x.2.2.2.1 ∧
  x.2.2.1 = x.1 * V - W + x.2.2.2.1 ∧ (∑ i, ∑ k, x.2.2.2.1 i k) + x.2.2.2.2 = ε}
theorem motSlackStrictFeasible_def (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) : motSlackStrictFeasible r c V W ε = {x | (∀ i j, 0 < x.1 i j) ∧
      (∀ i k, 0 < x.2.1 i k) ∧ (∀ i k, 0 < x.2.2.1 i k) ∧ (∀ i k, 0 < x.2.2.2.1 i k) ∧
      0 < x.2.2.2.2 ∧ Matrix.HasMarginals x.1 r c ∧ x.2.1 = W - x.1 * V + x.2.2.2.1 ∧
      x.2.2.1 = x.1 * V - W + x.2.2.2.1 ∧ (∑ i, ∑ k, x.2.2.2.1 i k) + x.2.2.2.2 = ε} := rfl
@[simp, grind =] theorem mem_motSlackStrictFeasible_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} {x : MotSlack ι κ δ} : x ∈ motSlackStrictFeasible r c V W ε ↔
      (∀ i j, 0 < x.1 i j) ∧ (∀ i k, 0 < x.2.1 i k) ∧ (∀ i k, 0 < x.2.2.1 i k) ∧
      (∀ i k, 0 < x.2.2.2.1 i k) ∧ 0 < x.2.2.2.2 ∧ Matrix.HasMarginals x.1 r c ∧
      x.2.1 = W - x.1 * V + x.2.2.2.1 ∧ x.2.2.1 = x.1 * V - W + x.2.2.2.1 ∧
      (∑ i, ∑ k, x.2.2.2.1 i k) + x.2.2.2.2 = ε := Iff.rfl
theorem motSlackStrictFeasible_subset_motSlackFeasible (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    motSlackStrictFeasible r c V W ε ⊆ motSlackFeasible r c V W ε := fun _ hx ↦
  let ⟨hP, hS, hT, hE, hq, hm, h1, h2, h3⟩ := mem_motSlackStrictFeasible_iff.mp hx
  mem_motSlackFeasible_iff.mpr ⟨fun i j ↦ (hP i j).le, fun i k ↦ (hS i k).le,
    fun i k ↦ (hT i k).le, fun i k ↦ (hE i k).le, hq.le, hm, h1, h2, h3⟩
/-- Standard-form LP constraint matrix encoding `P *ᵥ 1 = r`, `Pᵀ *ᵥ 1 = c`,
`P * V - E + S = W`, `P * V + E - T = W`, and `1ᵀ E 1 + q = ε`. -/
noncomputable def motConstraintMatrix (V : Matrix κ δ ℝ) :
    Matrix (MotCons ι κ δ) (MotVar ι κ δ) ℝ := by
  classical
  exact Matrix.of fun row col ↦ match row, col with
    | Sum.inl i, Sum.inl (i', _) => if i' = i then 1 else 0
    | Sum.inr (Sum.inl j), Sum.inl (_, j') => if j' = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl (i, k))), Sum.inl (i', j') => if i' = i then V j' k else 0
    | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inl p') => if p' = p then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inr (Sum.inr (Sum.inl p'))) =>
        if p' = p then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))), Sum.inl (i', j') =>
        if i' = i then V j' k else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), Sum.inr (Sum.inr (Sum.inl p')) =>
        if p' = p then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), Sum.inr (Sum.inr (Sum.inr (Sum.inl p'))) =>
        if p' = p then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 1
    | _, _ => 0
/-- Right-hand side `(r, c, W, W, ε)` for the standard-form entropic MOT LP. -/
def motRhs (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) : MotCons ι κ δ → ℝ
  | Sum.inl i => r i
  | Sum.inr (Sum.inl j) => c j
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => W i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => W i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => ε
/-- Linear objective vector `(C, 0, 0, 0, 0)` on `MotVar ι κ δ`. -/
def motCost (C : Matrix ι κ ℝ) : MotVar ι κ δ → ℝ
  | Sum.inl (i, j) => C i j
  | Sum.inr _ => 0
/-- Entropic MOT objective `C · P + η⁻¹ * H(P, S, T, E, q)` on `z : MotVar ι κ δ → ℝ`. -/
noncomputable def motEntropicObj (C : Matrix ι κ ℝ) (η : ℝ) (z : MotVar ι κ δ → ℝ) : ℝ :=
  matrixDot C (unpackMotVar z).1 + η⁻¹ * LinearProgramming.lpNegEntropy z
theorem motEntropicObj_def (C : Matrix ι κ ℝ) (η : ℝ) (z : MotVar ι κ δ → ℝ) :
    motEntropicObj C η z =
      matrixDot C (unpackMotVar z).1 + η⁻¹ * LinearProgramming.lpNegEntropy z := rfl
/-- `motEntropicObj C η z` equals `LinearProgramming.lpEntropicObj (motCost C) η z`. -/
theorem motEntropicObj_eq_lpEntropicObj (C : Matrix ι κ ℝ) (η : ℝ) (z : MotVar ι κ δ → ℝ) :
    motEntropicObj C η z = LinearProgramming.lpEntropicObj (motCost C) η z := by
  rw [motEntropicObj_def, LinearProgramming.lpEntropicObj_def]; congr 1
  rw [sum_motVar, matrixDot_def]; simp [motCost, unpackMotVar]
/-- Block expansion of `lpNegEntropy` on `packMotVar (P, S, T, E, q)`. -/
theorem lpNegEntropy_packMotVar (P : Matrix ι κ ℝ) (S T E : Matrix ι δ ℝ) (q : ℝ) :
    LinearProgramming.lpNegEntropy (packMotVar (P, S, T, E, q)) =
      (∑ i, ∑ j, P i j * Real.log (P i j)) + (∑ i, ∑ k, S i k * Real.log (S i k)) +
      (∑ i, ∑ k, T i k * Real.log (T i k)) + (∑ i, ∑ k, E i k * Real.log (E i k)) +
      q * Real.log q := by rw [LinearProgramming.lpNegEntropy_def, sum_motVar]; simp
private lemma motConstraintMatrix_mulVec_apply (V : Matrix κ δ ℝ) (z : MotVar ι κ δ → ℝ)
    (row : MotCons ι κ δ) : (motConstraintMatrix V *ᵥ z) row = match row with
  | Sum.inl i => ∑ j, (unpackMotVar z).1 i j
  | Sum.inr (Sum.inl j) => ∑ i, (unpackMotVar z).1 i j
  | Sum.inr (Sum.inr (Sum.inl (i, k))) =>
      ((unpackMotVar z).1 * V - (unpackMotVar z).2.2.2.1 + (unpackMotVar z).2.1) i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) =>
      ((unpackMotVar z).1 * V + (unpackMotVar z).2.2.2.1 - (unpackMotVar z).2.2.1) i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
      (∑ i, ∑ k, (unpackMotVar z).2.2.2.1 i k) + (unpackMotVar z).2.2.2.2 := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_motVar]
  rcases row with i | j | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
  · simp [motConstraintMatrix, unpackMotVar]
  · rw [Finset.sum_comm]; simp [motConstraintMatrix, unpackMotVar]
  · simp only [motConstraintMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [sum_prod_ite_row_mul, sum_prod_ite_eq_mul 1 i k (fun a b ↦ z (Sum.inr (Sum.inl (a, b)))),
      sum_prod_ite_eq_mul (-1) i k (fun a b ↦ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b))))))]
    simp only [Matrix.add_apply, Matrix.sub_apply, unpackMotVar, Matrix.of_apply]; ring
  · simp only [motConstraintMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [sum_prod_ite_row_mul,
      sum_prod_ite_eq_mul (-1) i k (fun a b ↦ z (Sum.inr (Sum.inr (Sum.inl (a, b))))),
      sum_prod_ite_eq_mul 1 i k (fun a b ↦ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b))))))]
    simp only [Matrix.sub_apply, Matrix.add_apply, unpackMotVar, Matrix.of_apply]; ring
  · simp [motConstraintMatrix, unpackMotVar]
private lemma mulVec_eq_motRhs_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} {z : MotVar ι κ δ → ℝ} :
    motConstraintMatrix V *ᵥ z = motRhs r c W ε ↔ Matrix.HasMarginals (unpackMotVar z).1 r c ∧
      (unpackMotVar z).2.1 = W - (unpackMotVar z).1 * V + (unpackMotVar z).2.2.2.1 ∧
      (unpackMotVar z).2.2.1 = (unpackMotVar z).1 * V - W + (unpackMotVar z).2.2.2.1 ∧
      (∑ i, ∑ k, (unpackMotVar z).2.2.2.1 i k) + (unpackMotVar z).2.2.2.2 = ε := by
  constructor
  · intro h
    refine ⟨(Matrix.hasMarginals_def _ _ _).mpr
      ⟨fun i ↦ by simpa [motConstraintMatrix_mulVec_apply, motRhs] using congrFun h (Sum.inl i),
       fun j ↦ by
         simpa [motConstraintMatrix_mulVec_apply, motRhs] using congrFun h (Sum.inr (Sum.inl j))⟩,
      ?_, ?_, ?_⟩
    · ext i k; have h' := congrFun h (Sum.inr (Sum.inr (Sum.inl (i, k))))
      rw [motConstraintMatrix_mulVec_apply] at h'; simp [motRhs] at h' ⊢; linarith
    · ext i k; have h' := congrFun h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
      rw [motConstraintMatrix_mulVec_apply] at h'; simp [motRhs] at h' ⊢; linarith
    · simpa [motConstraintMatrix_mulVec_apply, motRhs] using
        congrFun h (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  · rintro ⟨hmarg, hS, hT, hq⟩; have hm := (Matrix.hasMarginals_def _ _ _).mp hmarg; ext row
    rw [motConstraintMatrix_mulVec_apply]
    rcases row with i | j | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩ <;> simp [hm.1, hm.2, hS, hT, hq, motRhs]

/-- Standard-form LP feasibility for `motConstraintMatrix V` and `motRhs r c W ε` is equivalent
to `unpackMotVar z ∈ motSlackFeasible r c V W ε`. -/
theorem mem_entropicLpFeasible_motConstraintMatrix_iff {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {z : MotVar ι κ δ → ℝ} :
    z ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) ↔
      unpackMotVar z ∈ motSlackFeasible r c V W ε := by
  rw [LinearProgramming.mem_entropicLpFeasible_iff, mem_motSlackFeasible_iff,
    forall_rel_iff_unpack (0 ≤ ·), mulVec_eq_motRhs_iff]; tauto

/-- Standard-form strict LP feasibility for `motConstraintMatrix V` and `motRhs r c W ε` is
equivalent to `unpackMotVar z ∈ motSlackStrictFeasible r c V W ε`. -/
theorem mem_entropicLpStrictFeasible_motConstraintMatrix_iff {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {z : MotVar ι κ δ → ℝ} :
    z ∈ LinearProgramming.entropicLpStrictFeasible (motConstraintMatrix V) (motRhs r c W ε) ↔
      unpackMotVar z ∈ motSlackStrictFeasible r c V W ε := by
  rw [LinearProgramming.mem_entropicLpStrictFeasible_iff, mem_motSlackStrictFeasible_iff,
    forall_rel_iff_unpack (0 < ·), mulVec_eq_motRhs_iff]; tauto

/-- **Strict Feasibility Criterion from a Positive Transport Plan**: if there exists a strictly
positive `P` with marginals `(r, c)` and `‖P * V - W‖₁ < ε`, then
`entropicLpStrictFeasible (motConstraintMatrix V) (motRhs r c W ε)` is nonempty. -/
theorem exists_entropicLpStrictFeasible_motConstraintMatrix_of_pos {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ}
    (hP : ∃ P : Matrix ι κ ℝ, (∀ i j, 0 < P i j) ∧ Matrix.HasMarginals P r c ∧
      matrixL1Norm (P * V - W) < ε) :
    (LinearProgramming.entropicLpStrictFeasible (motConstraintMatrix V)
      (motRhs r c W ε)).Nonempty := by
  obtain ⟨P, hPpos, hPmarg, hPl1⟩ := hP
  let Δ := ε - matrixL1Norm (P * V - W); have hΔ : 0 < Δ := sub_pos.mpr hPl1
  let N : ℝ := (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) + 1; have hN : 0 < N := by positivity
  let η₀ := Δ / (2 * N); have hη₀ : 0 < η₀ := by positivity
  let E : Matrix ι δ ℝ := Matrix.of fun i k ↦ |(P * V - W) i k| + η₀
  have hq : 0 < ε - ∑ i, ∑ k, E i k := by
    have hEsum : ∑ i, ∑ k, E i k =
        matrixL1Norm (P * V - W) + (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) * η₀ := by
      simp only [E, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← matrixL1Norm_def]; ring
    have hNη : N * η₀ = Δ / 2 := by dsimp [η₀]; field_simp [hN.ne']
    linarith [mul_lt_mul_of_pos_right
      (by dsimp [N]; linarith : (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) < N) hη₀]
  refine ⟨packMotVar (P, W - P * V + E, P * V - W + E, E, ε - ∑ i, ∑ k, E i k), ?_⟩
  rw [mem_entropicLpStrictFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar,
    mem_motSlackStrictFeasible_iff]
  refine ⟨hPpos, fun i k ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_, hq, hPmarg, rfl, rfl, by ring⟩
  · have h := le_abs_self ((P * V - W) i k); simp [E, Matrix.sub_apply] at h ⊢; linarith
  · have h := neg_abs_le ((P * V - W) i k); simp [E, Matrix.sub_apply] at h ⊢; linarith
  · simp only [E, Matrix.of_apply]; linarith [abs_nonneg ((P * V - W) i k)]
/-- **Strict Feasibility Criterion from Positive Marginals and a Nonnegative Plan**:
if `r > 0`, `c > 0`, and there exists `P₀ ≥ 0` with marginals `(r, c)` and
`‖P₀ * V - W‖₁ < ε`, then `entropicLpStrictFeasible (motConstraintMatrix V) (motRhs r c W ε)` is
nonempty. -/
theorem exists_entropicLpStrictFeasible_motConstraintMatrix_of_nonneg {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hP₀ : ∃ P₀ : Matrix ι κ ℝ, (∀ i j, 0 ≤ P₀ i j) ∧ Matrix.HasMarginals P₀ r c ∧
      matrixL1Norm (P₀ * V - W) < ε) :
    (LinearProgramming.entropicLpStrictFeasible (motConstraintMatrix V)
      (motRhs r c W ε)).Nonempty := by
  obtain ⟨P₀, hP₀nn, hP₀marg, hP₀l1⟩ := hP₀
  by_cases hι : Nonempty ι
  · have hsum_pos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
    let P₁ : Matrix ι κ ℝ := Matrix.of fun i j ↦ r i * (c j * (∑ k, r k)⁻¹)
    have hP₁marg : Matrix.HasMarginals P₁ r c :=
      Matrix.hasMarginals_mul_mul_inv hP₀marg.sum_eq hsum_pos.ne'
    let Δ := ε - matrixL1Norm (P₀ * V - W); have hΔ : 0 < Δ := sub_pos.mpr hP₀l1
    let D := matrixL1Norm (P₁ * V - W) + 1; have hD : 0 < D := by
      linarith [matrixL1Norm_nonneg (P₁ * V - W)]
    let t := min (1 / 2) (Δ / (2 * D)); have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _; let P := (1 - t) • P₀ + t • P₁
    have hPpos : ∀ i j, 0 < P i j := fun i j ↦ by
      simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hP₀nn i j))
        (mul_pos ht_pos (mul_pos (hr i) (mul_pos (hc j) (inv_pos.mpr hsum_pos))))
    have hPmarg : Matrix.HasMarginals P r c := by
      simpa only [P, Convex.combo_self (sub_add_cancel 1 t)] using
        (hP₀marg.smul (1 - t)).add (hP₁marg.smul t)
    have hPl1 : matrixL1Norm (P * V - W) < ε := by
      have htri : matrixL1Norm (P * V - W) ≤
          (1 - t) * matrixL1Norm (P₀ * V - W) + t * matrixL1Norm (P₁ * V - W) := by
        rw [show P * V - W = (1 - t) • (P₀ * V - W) + t • (P₁ * V - W) by
          simp only [P, Matrix.add_mul, Matrix.smul_mul]; ext i k; simp [Matrix.sub_apply]; ring]
        exact (matrixL1Norm_add_le _ _).trans_eq (by rw [matrixL1Norm_smul, matrixL1Norm_smul,
          abs_of_nonneg (by linarith), abs_of_nonneg ht_pos.le])
      have htD : t * (matrixL1Norm (P₁ * V - W) - matrixL1Norm (P₀ * V - W)) ≤ Δ / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [matrixL1Norm_nonneg (P₀ * V - W)]) ht_pos.le).trans
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans_eq (by field_simp [hD.ne']))
      linarith
    exact exists_entropicLpStrictFeasible_motConstraintMatrix_of_pos ⟨P, hPpos, hPmarg, hPl1⟩
  · exact exists_entropicLpStrictFeasible_motConstraintMatrix_of_pos
      ⟨P₀, fun i _ ↦ ((not_nonempty_iff.mp hι).false i).elim, hP₀marg, hP₀l1⟩
/-- **Non-Vacuity Witness on `Fin 2`**: exhibits exact MOT feasibility at `W`, barycenter
infeasibility at `W'`, strict feasibility of the approximate MOT LP at `ε = 1 / 4`, dual
maximization with primal Gibbs attainment, and top-`2` sparsification. -/
theorem mot_fin_two_witness {η : ℝ} (hη : 0 < η) :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 8 else 3 / 8
    let W' : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 4 else 3 / 8
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 8, 1 / 8], ![1 / 8, 3 / 8]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    P₀ ∈ motExactFeasible r c V W ∧ motExactFeasible r c V W' = ∅ ∧
      P₀ ∈ motApproxFeasible r c V W' (1 / 4) ∧
      (LinearProgramming.entropicLpStrictFeasible
        (motConstraintMatrix V) (motRhs r c W' (1 / 4))).Nonempty ∧
      (∃ lamStar, IsMaxOn (LinearProgramming.entropicLpDual (motConstraintMatrix V)
        (motRhs r c W' (1 / 4)) (motCost C) η) Set.univ lamStar) ∧
      (sparsifyTopK P₀ 2).nnz ≤ 2 ∧ matrixL1Norm (P₀ - sparsifyTopK P₀ 2) ≤ 1 / 4 := by
  intro r c V W W' P₀ C
  have hP₀pos : ∀ i j, 0 < P₀ i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P₀]
  have hP₀marg : Matrix.HasMarginals P₀ r c := (Matrix.hasMarginals_def _ _ _).mpr
    ⟨fun i ↦ by fin_cases i <;> simp [P₀, r, Fin.sum_univ_two] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [P₀, c, Fin.sum_univ_two] <;> norm_num⟩
  have hP₀l1 : matrixL1Norm (P₀ * V - W') = 1 / 8 := by
    simp only [matrixL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.mul_apply, P₀, V, W']; norm_num
  have hstrict : (LinearProgramming.entropicLpStrictFeasible
      (motConstraintMatrix V) (motRhs r c W' (1 / 4))).Nonempty :=
    exists_entropicLpStrictFeasible_motConstraintMatrix_of_pos ⟨P₀, hP₀pos, hP₀marg, by linarith⟩
  obtain ⟨lamStar, hmax, _⟩ := LinearProgramming.exists_isMaxOn_entropicLpDual_and_gibbs_isMinOn
    hstrict (motCost C) hη
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 8, 0], ![0, 3 / 8]]
  have hAnnz : A.nnz ≤ 2 := by
    rw [Matrix.nnz_def]; exact (Set.ncard_le_ncard (show A.supportPattern ⊆ {(0, 0), (1, 1)} by
      rintro ⟨i, j⟩ hij; rw [Matrix.mem_supportPattern_iff] at hij
      fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢) (Set.toFinite _)).trans (by simp)
  exact ⟨mem_motExactFeasible_iff.mpr ⟨fun i j ↦ (hP₀pos i j).le, hP₀marg, by
      ext i k; fin_cases i <;> fin_cases k <;> simp [P₀, V, W, Matrix.mul_apply, Fin.sum_univ_two]⟩,
    motExactFeasible_eq_empty_of_barycenter_ne (v := fun j k ↦ V j k)
      (w := fun i k ↦ (r i)⁻¹ * W' i k) (fun _ _ ↦ rfl)
      (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [r, W'])
      ⟨0, by simp [r, c, V, W', Fin.sum_univ_two]; norm_num⟩,
    mem_motApproxFeasible_iff.mpr ⟨fun i j ↦ (hP₀pos i j).le, hP₀marg, by linarith⟩, hstrict,
    ⟨lamStar, hmax⟩, sparsifyTopK_nnz_le P₀ 2,
    (matrixL1Norm_sub_sparsifyTopK_le P₀ A hAnnz).trans_eq (by
      simp only [matrixL1Norm_def, Fin.sum_univ_two, Matrix.sub_apply, P₀, A]; norm_num)⟩
end EntropicMotBridge
end Papers.arxiv_2508_17641
