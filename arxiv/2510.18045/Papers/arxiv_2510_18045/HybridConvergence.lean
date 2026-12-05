module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Anahita Riahi, "Image
   reconstruction from structured subsampled 2D Fourier data", arXiv:2510.18045,
   https://arxiv.org/abs/2510.18045, DOI: https://doi.org/10.1007/s00041-025-10230-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18045.CenteredDFT

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Hybrid Algorithm Convergence, Smoothing/MTV Properties, and Section 5 Generalizations

Formalization of Sections 4–5 of `arXiv:2510.18045` (*Image reconstruction from structured
subsampled 2D Fourier data*, Gerlind Plonka and Anahita Riahi, *J. Fourier Anal. Appl.*, 2026):

1. Smoothing (`smoothColStep`, `smoothColIter`, `smooth2DStep`): constants, `[a, b]`, sums.
2. Local TV, median, MTV (`localTV`, `multisetMedian`, `mtv`, `mtv2D`), `oddMedian` bridge.
3. Paired weights (`pairHybridWeight`): `[ε, 1 - ε]` (`0 < ε ≤ 2/5`), `[δ, 1 - δ]` (`0 < ε < 1`),
   and counterexamples (`0 / 0`, `ε ∈ (2 / 5, 1 / 2)`, `ε = 1`).
4. Algorithm 4.1 & Theorem 4.2: `(\ref{rj})`, Frobenius contraction,
   `P ⊙ dft2D A_tilde = P ⊙ Ahat`, and reality preservation.
5. Section 5: `\Lambda^{(3)}`, `\Lambda^{(4)}`, `(\ref{set2})` mask, averaged 2D convergence.

## Main declarations

- `smoothColStep_mem_Icc`, `sum_smoothColStep`, `sum_smooth2DStep`.
- `multisetMedian_eq_oddMedian`, `mtv_nonneg`, `mtv2D_nonneg`.
- `pairHybridWeight_mem_Icc`, `pairHybridWeight_mem_Icc_general`,
  `unguardedPairHybridWeight_zero_discrepancy`,
  `pairHybridWeight_exceeds_two_fifths_discrepancy`, `pairHybridWeight_eps_one_discrepancy`.
- `hybridResidual_vec_succ`, `norm_hybridResidual_succ_le`, `theo2_hybridIter_converges`,
  `theo2_hybridIter_converges_rate`, `hybridIter_im_eq_zero`.
- `card_stridedThreeIdx`, `card_stridedFourIdx`, `mask2DMatrix_samplingRowIdx_negModIdx`,
  `theo2_hybrid2D_converges`.

## Source correspondence & errata

`IncompleteFourier_revision.tex` (`L858–996`, `L1259–1323`). See
`README.md#formalization-notes` (`0 / 0` at `L907`; `0 < ε ≤ 2/5` vs `0 < ε < 1` at `L928`).
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius Kronecker

namespace Papers.arxiv_2510_18045

/-! ### 1. Section 4 Linear Smoothing Filter -/

section Smoothing

private lemma smoothColStep_apply_of_two_le {N M : ℕ} (hN : 2 ≤ N)
    (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    let prev : Fin N := if _h : (i : ℕ) = 0 then i else ⟨(i : ℕ) - 1, by omega⟩
    let next : Fin N := if _h : (i : ℕ) + 1 = N then i else
      ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
    smoothColStep A i j = (A prev j + 2 * A i j + A next j) / 4 := by
  dsimp only; rw [smoothColStep_def, Matrix.of_apply]
  have hi := i.isLt; have hN1 : ¬ N ≤ 1 := by omega
  by_cases h0 : (i : ℕ) = 0
  · have hlast : (i : ℕ) + 1 ≠ N := by omega
    split_ifs; rw [show (⟨(i : ℕ) + 1, by omega⟩ : Fin N) = ⟨1, by omega⟩ from by ext; simp [h0]]
    ring
  · by_cases hlast : (i : ℕ) + 1 = N
    · split_ifs; ring
    · split_ifs; rfl

/-- One columnwise smoothing step preserves constant matrices. -/
theorem smoothColStep_const {N M : ℕ} (c : ℝ) :
    smoothColStep (Matrix.of fun (_ : Fin N) (_ : Fin M) ↦ c) = Matrix.of fun _ _ ↦ c := by
  ext i j; rw [smoothColStep_def, Matrix.of_apply, Matrix.of_apply]; split_ifs <;> simp <;> ring

/-- Iterated columnwise smoothing preserves constant matrices. -/
theorem smoothColIter_const {N M : ℕ} (Ns : ℕ) (c : ℝ) :
    smoothColIter Ns (Matrix.of fun (_ : Fin N) (_ : Fin M) ↦ c) = Matrix.of fun _ _ ↦ c := by
  rw [smoothColIter_def]
  induction Ns with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', ih, smoothColStep_const]

/-- One 2D smoothing step preserves constant matrices. -/
theorem smooth2DStep_const {N M : ℕ} (c : ℝ) :
    smooth2DStep (Matrix.of fun (_ : Fin N) (_ : Fin M) ↦ c) = Matrix.of fun _ _ ↦ c := by
  rw [smooth2DStep_def, smoothColStep_const, show (Matrix.of fun (_ : Fin N) (_ : Fin M) ↦ c)ᵀ =
    Matrix.of fun (_ : Fin M) (_ : Fin N) ↦ c from by ext j i; rfl, smoothColStep_const]
  ext i j; rfl

/-- Columnwise smoothing preserves any interval `[a, b]`. -/
theorem smoothColStep_mem_Icc {N M : ℕ} {a b : ℝ} {A : Matrix (Fin N) (Fin M) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc a b) (i : Fin N) (j : Fin M) :
    smoothColStep A i j ∈ Set.Icc a b := by
  rw [smoothColStep_def, Matrix.of_apply]
  split_ifs
  · exact hA i j
  · exact ⟨by linarith [(hA i j).1, (hA ⟨1, by omega⟩ j).1],
      by linarith [(hA i j).2, (hA ⟨1, by omega⟩ j).2]⟩
  · exact ⟨by linarith [(hA ⟨(i : ℕ) - 1, by omega⟩ j).1, (hA i j).1],
      by linarith [(hA ⟨(i : ℕ) - 1, by omega⟩ j).2, (hA i j).2]⟩
  · exact ⟨by linarith [(hA ⟨(i : ℕ) - 1, by omega⟩ j).1, (hA i j).1,
        (hA ⟨(i : ℕ) + 1, by omega⟩ j).1],
      by linarith [(hA ⟨(i : ℕ) - 1, by omega⟩ j).2, (hA i j).2,
        (hA ⟨(i : ℕ) + 1, by omega⟩ j).2]⟩

/-- Columnwise smoothing preserves nonnegativity. -/
theorem smoothColStep_nonneg {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i : Fin N) (j : Fin M) :
    0 ≤ smoothColStep A i j := by
  rw [smoothColStep_def, Matrix.of_apply]
  split_ifs
  · exact hA i j
  · linarith [hA i j, hA ⟨1, by omega⟩ j]
  · linarith [hA ⟨(i : ℕ) - 1, by omega⟩ j, hA i j]
  · linarith [hA ⟨(i : ℕ) - 1, by omega⟩ j, hA i j, hA ⟨(i : ℕ) + 1, by omega⟩ j]

/-- Iterated columnwise smoothing preserves any interval `[a, b]`. -/
theorem smoothColIter_mem_Icc {N M : ℕ} {a b : ℝ} (Ns : ℕ) {A : Matrix (Fin N) (Fin M) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc a b) (i : Fin N) (j : Fin M) :
    smoothColIter Ns A i j ∈ Set.Icc a b := by
  rw [smoothColIter_def]
  induction Ns generalizing i j with | zero => exact hA i j | succ k ih =>
    rw [Function.iterate_succ_apply']; exact smoothColStep_mem_Icc ih i j

/-- Iterated columnwise smoothing preserves nonnegativity. -/
theorem smoothColIter_nonneg {N M : ℕ} (Ns : ℕ) {A : Matrix (Fin N) (Fin M) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i : Fin N) (j : Fin M) :
    0 ≤ smoothColIter Ns A i j := by
  rw [smoothColIter_def]
  induction Ns generalizing i j with | zero => exact hA i j | succ k ih =>
    rw [Function.iterate_succ_apply']; exact smoothColStep_nonneg ih i j

/-- Symmetric 2D smoothing preserves any interval `[a, b]`. -/
theorem smooth2DStep_mem_Icc {N M : ℕ} {a b : ℝ} {A : Matrix (Fin N) (Fin M) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc a b) (i : Fin N) (j : Fin M) :
    smooth2DStep A i j ∈ Set.Icc a b := by
  rw [smooth2DStep_def, Matrix.transpose_apply]
  exact smoothColStep_mem_Icc
    (fun r s ↦ by rw [Matrix.transpose_apply]; exact smoothColStep_mem_Icc hA s r) j i

/-- Symmetric 2D smoothing preserves nonnegativity. -/
theorem smooth2DStep_nonneg {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i : Fin N) (j : Fin M) :
    0 ≤ smooth2DStep A i j := by
  rw [smooth2DStep_def, Matrix.transpose_apply]
  exact smoothColStep_nonneg
    (fun r s ↦ by rw [Matrix.transpose_apply]; exact smoothColStep_nonneg hA s r) j i

/-- Columnwise smoothing preserves the sum of every column. -/
theorem sum_smoothColStep {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (j : Fin M) :
    ∑ i : Fin N, smoothColStep A i j = ∑ i : Fin N, A i j := by
  by_cases hN : N ≤ 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smoothColStep_def, Matrix.of_apply]; split_ifs; rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    simp_rw [smoothColStep_apply_of_two_le (by omega : 2 ≤ n + 1) A, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hprev :
        (∑ i : Fin (n + 1), A (if _h : (i : ℕ) = 0 then i else ⟨(i : ℕ) - 1, by omega⟩) j) =
          A 0 j + ∑ k : Fin n, A k.castSucc j := by rw [Fin.sum_univ_succ]; congr 1
    have hnext :
        (∑ i : Fin (n + 1), A (if _h : (i : ℕ) + 1 = n + 1 then i else
            ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) j) =
          (∑ k : Fin n, A k.succ j) + A (Fin.last n) j := by
      rw [Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hc
        · exact False.elim (by simp only [Fin.val_castSucc] at hc; omega)
        · congr 1
      · simp
    linarith [(Fin.sum_univ_castSucc fun i : Fin (n + 1) ↦ A i j).symm,
      (Fin.sum_univ_succ fun i : Fin (n + 1) ↦ A i j).symm]

/-- Iterated columnwise smoothing preserves the sum of every column. -/
theorem sum_smoothColIter {N M : ℕ} (Ns : ℕ) (A : Matrix (Fin N) (Fin M) ℝ) (j : Fin M) :
    ∑ i : Fin N, smoothColIter Ns A i j = ∑ i : Fin N, A i j := by
  rw [smoothColIter_def]
  induction Ns with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', sum_smoothColStep, ih]

/-- Symmetric 2D smoothing preserves the total sum of matrix entries. -/
theorem sum_smooth2DStep {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ∑ i : Fin N, ∑ j : Fin M, smooth2DStep A i j = ∑ i : Fin N, ∑ j : Fin M, A i j := by
  rw [smooth2DStep_def]; simp_rw [Matrix.transpose_apply]
  calc ∑ i : Fin N, ∑ j : Fin M, smoothColStep (smoothColStep A)ᵀ j i
      = ∑ i : Fin N, ∑ j : Fin M, (smoothColStep A)ᵀ j i :=
        Finset.sum_congr rfl fun i _ ↦ sum_smoothColStep (smoothColStep A)ᵀ i
    _ = ∑ j : Fin M, ∑ i : Fin N, smoothColStep A i j := by rw [Finset.sum_comm]; rfl
    _ = ∑ j : Fin M, ∑ i : Fin N, A i j := Finset.sum_congr rfl fun j _ ↦ sum_smoothColStep A j
    _ = ∑ i : Fin N, ∑ j : Fin M, A i j := Finset.sum_comm

end Smoothing

/-! ### 2. Local TV, Sample Median, and MTV -/

section LocalTVAndMedian

/-- `localTV` is always nonnegative. -/
theorem localTV_nonneg {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    0 ≤ localTV A i j := by
  rw [localTV_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- `localTV2D` is always nonnegative. -/
theorem localTV2D_nonneg {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    0 ≤ localTV2D A i j := by
  rw [localTV2D_def]; exact add_nonneg (localTV_nonneg A i j) (localTV_nonneg Aᵀ j i)

/-- The sample median of a nonempty multiset with entries in `[a, b]` lies in `[a, b]`. -/
theorem multisetMedian_mem_Icc {a b : ℝ} {m : Multiset ℝ} (hm : m ≠ 0)
    (hab : ∀ x ∈ m, x ∈ Set.Icc a b) : multisetMedian m ∈ Set.Icc a b := by
  rw [multisetMedian_def]; dsimp only
  have hpos : 0 < m.card := Multiset.card_pos.mpr hm
  have hs_len : (m.sort (· ≤ ·)).length ≠ 0 := by rw [Multiset.length_sort]; omega
  split_ifs with h0
  · exact False.elim (hs_len h0)
  · have h1 := hab ((m.sort (· ≤ ·))[((m.sort (· ≤ ·)).length - 1) / 2]'(by omega))
      ((Multiset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _))
    have h2 := hab ((m.sort (· ≤ ·))[(m.sort (· ≤ ·)).length / 2]'(by omega))
      ((Multiset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _))
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- The sample median of any multiset of nonnegative reals is nonnegative. -/
theorem multisetMedian_nonneg {m : Multiset ℝ} (hm : ∀ x ∈ m, 0 ≤ x) :
    0 ≤ multisetMedian m := by
  by_cases h0 : m = 0
  · subst h0; rw [multisetMedian_def]; simp
  · refine (multisetMedian_mem_Icc (a := 0) (b := m.fold max 0) h0 fun x hx ↦ ⟨hm x hx, ?_⟩).1
    clear h0 hm
    induction m using Multiset.induction_on with
    | empty => simp at hx
    | cons y s ih =>
      rw [Multiset.mem_cons] at hx; rw [Multiset.fold_cons_left]
      exact hx.elim (fun h ↦ h ▸ le_max_left _ _) fun h ↦ (ih h).trans (le_max_right _ _)

/-- On any odd-length vector `v : Fin (2 * r + 1) → ℝ`, `multisetMedian` coincides with
`NumericalAnalysis.oddMedian v`. -/
theorem multisetMedian_eq_oddMedian {r : ℕ} (v : Fin (2 * r + 1) → ℝ) :
    multisetMedian (Multiset.ofList (List.ofFn v)) = NumericalAnalysis.oddMedian v := by
  rw [multisetMedian_def, NumericalAnalysis.oddMedian_def]; dsimp only
  set m : Multiset ℝ := Multiset.ofList (List.ofFn v)
  set s : List ℝ := m.sort (· ≤ ·); set w : List ℝ := List.ofFn (v ∘ Tuple.sort v)
  have hperm : s.Perm w := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; dsimp [m, w]
    have hfn (f : Fin (2 * r + 1) → ℝ) :
        (↑(List.ofFn f) : Multiset ℝ) = Finset.univ.val.map f := by
      rw [List.ofFn_eq_map,
        show Finset.univ.val = (↑(List.finRange (2 * r + 1)) : Multiset (Fin (2 * r + 1))) from
          congrArg Finset.val (Fin.univ_def (2 * r + 1)), Multiset.map_coe]
    rw [hfn, hfn, ← Multiset.map_map]
    change Multiset.map v Finset.univ.val =
      Multiset.map v (Finset.univ.map (Tuple.sort v).toEmbedding).val
    rw [Finset.map_univ_equiv]
  have heq : s = w := hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba)
    (Multiset.pairwise_sort m (· ≤ ·))
    (by dsimp [w]; rw [List.pairwise_ofFn]; exact fun i j hij ↦ Tuple.monotone_sort v hij.le)
  have hs_len : s.length = 2 * r + 1 := by rw [heq]; simp [w]
  have hne : s.length ≠ 0 := by omega
  split_ifs with h0
  · exact False.elim (hne h0)
  · have hget {idx : ℕ} (hidx : idx < s.length) (hr : idx = r) :
        s[idx]'hidx = v (Tuple.sort v ⟨r, by omega⟩) := by
      subst hr; simp only [heq]; dsimp [w]; rw [List.getElem_ofFn]; rfl
    rw [hget _ (by omega : (s.length - 1) / 2 = r), hget _ (by omega : s.length / 2 = r)]; ring

/-- The center pixel `(i, j)` always belongs to `clippedWindow N M γ₁ γ₂ i j`. -/
theorem mem_clippedWindow_self (N M γ₁ γ₂ : ℕ) (i : Fin N) (j : Fin M) :
    (i, j) ∈ clippedWindow N M γ₁ γ₂ i j := by
  rw [clippedWindow_def, Finset.mem_filter]; simp

/-- `clippedWindow N M γ₁ γ₂ i j` is always nonempty. -/
theorem clippedWindow_nonempty (N M γ₁ γ₂ : ℕ) (i : Fin N) (j : Fin M) :
    (clippedWindow N M γ₁ γ₂ i j).Nonempty := ⟨(i, j), mem_clippedWindow_self N M γ₁ γ₂ i j⟩

/-- `mtv` is always nonnegative. -/
theorem mtv_nonneg {N M : ℕ} (γ₁ γ₂ : ℕ) (A : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin M) : 0 ≤ mtv γ₁ γ₂ A i j := by
  rw [mtv_def]
  exact multisetMedian_nonneg fun x hx ↦ by
    rw [Multiset.mem_map] at hx; rcases hx with ⟨q, _, rfl⟩; exact localTV_nonneg A q.1 q.2

/-- `mtv2D` is always nonnegative. -/
theorem mtv2D_nonneg {N M : ℕ} (γ₁ γ₂ : ℕ) (A : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin M) : 0 ≤ mtv2D γ₁ γ₂ A i j := by
  rw [mtv2D_def]
  exact multisetMedian_nonneg fun x hx ↦ by
    rw [Multiset.mem_map] at hx; rcases hx with ⟨q, _, rfl⟩; exact localTV2D_nonneg A q.1 q.2

end LocalTVAndMedian

/-! ### 3. Hybrid Weight Bounds and Discrepancy Refutations -/

section HybridWeights

private lemma pairHybridWeight_mem_Icc_of_le {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M)
    {ε α : ℝ} (hαe : α ≤ ε) (hα1e : α ≤ 1 - ε) (hα25 : α ≤ 2 / 5)
    {Mval : Matrix (Fin N) (Fin M) ℝ} (hM : ∀ i j, 0 ≤ Mval i j) (i : Fin N) (j : Fin M) :
    pairHybridWeight partner ε Mval i j ∈ Set.Icc α (1 - α) := by
  rw [pairHybridWeight_apply]; dsimp only
  set a := Mval i j; set b := Mval (partner (i, j)).1 (partner (i, j)).2
  have ha : 0 ≤ a := hM i j; have hb : 0 ≤ b := hM _ _
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  split_ifs with h1 h2 h3
  · exact ⟨hα1e, by linarith⟩
  · exact ⟨hαe, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h3)
    have hlo : (2 / 5 : ℝ) ≤ a / (a + b) := (le_div_iff₀ hpos).mpr (by linarith [le_of_not_gt h2])
    have hhi : a / (a + b) ≤ 3 / 5 := (div_le_iff₀ hpos).mpr (by linarith [le_of_not_gt h1])
    exact ⟨by linarith, by linarith⟩

/-- When `Mval ≥ 0` and `0 < ε ≤ 2 / 5`, every weight in `pairHybridWeight` lies in
`[ε, 1 - ε]` (Section 4, `(\ref{ww})`). -/
theorem pairHybridWeight_mem_Icc {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M)
    {ε : ℝ} (_hε0 : 0 < ε) (hε : ε ≤ 2 / 5) {Mval : Matrix (Fin N) (Fin M) ℝ}
    (hM : ∀ i j, 0 ≤ Mval i j) (i : Fin N) (j : Fin M) :
    pairHybridWeight partner ε Mval i j ∈ Set.Icc ε (1 - ε) :=
  pairHybridWeight_mem_Icc_of_le partner le_rfl (by linarith) hε hM i j

/-- For any `0 < ε < 1` and `Mval ≥ 0`, `pairHybridWeight` lies in `[δ, 1 - δ]` for
`δ = min ε (min (1 - ε) (2 / 5)) > 0`. -/
theorem pairHybridWeight_mem_Icc_general {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Mval : Matrix (Fin N) (Fin M) ℝ}
    (hM : ∀ i j, 0 ≤ Mval i j) (i : Fin N) (j : Fin M) :
    let δ := min ε (min (1 - ε) (2 / 5))
    0 < δ ∧ δ ≤ 1 / 2 ∧ pairHybridWeight partner ε Mval i j ∈ Set.Icc δ (1 - δ) := by
  intro δ
  have hδ25 : δ ≤ 2 / 5 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨lt_min hε0 (lt_min (sub_pos.mpr hε1) (by norm_num)), hδ25.trans (by norm_num),
    pairHybridWeight_mem_Icc_of_le partner (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) hδ25 hM i j⟩

/-- Discrepancy witness for `(\ref{ww})` at L907: on constant-zero `MTV`, the unguarded
division formula returns `0 / 0 = 0 ∉ [ε, 1 - ε]` for `ε = 1 / 10`. -/
theorem unguardedPairHybridWeight_zero_discrepancy :
    let Mval : Matrix (Fin 2) (Fin 1) ℝ := 0
    let ε : ℝ := 1 / 10
    (0 < ε ∧ ε ≤ 2 / 5) ∧ (∀ i j, 0 ≤ Mval i j) ∧
      unguardedPairHybridWeight (halfRowPartner 1 1) ε Mval 0 0 = 0 ∧
      unguardedPairHybridWeight (halfRowPartner 1 1) ε Mval 0 0 ∉ Set.Icc ε (1 - ε) := by
  dsimp only
  have hval : unguardedPairHybridWeight (halfRowPartner 1 1) (1 / 10)
      (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 = 0 := by
    rw [unguardedPairHybridWeight_def, Matrix.of_apply]; norm_num
  refine ⟨by norm_num, fun _ _ ↦ le_rfl, hval, fun h ↦ by rw [hval] at h; linarith [h.1]⟩

/-- Discrepancy witness for `ε ∈ (2 / 5, 1 / 2)` vs `[\varepsilon, 1 - \varepsilon]` at
L928/L991: for `ε = 9 / 20` and `Mval = ![2, 3]`, the weight is `2 / 5 < 9 / 20`. -/
theorem pairHybridWeight_exceeds_two_fifths_discrepancy :
    let Mval : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(2 : ℝ), 3] i
    let ε : ℝ := 9 / 20
    (0 < ε ∧ ε < 1 / 2) ∧ (∀ i j, 0 ≤ Mval i j) ∧
      pairHybridWeight (halfRowPartner 1 1) ε Mval 0 0 = 2 / 5 ∧
      pairHybridWeight (halfRowPartner 1 1) ε Mval 0 0 ∉ Set.Icc ε (1 - ε) := by
  dsimp only
  have hval : pairHybridWeight (halfRowPartner 1 1) (9 / 20)
      (Matrix.of fun i _ ↦ ![(2 : ℝ), 3] i) 0 0 = 2 / 5 := by
    rw [pairHybridWeight_apply, halfRowPartner_def]; norm_num
  refine ⟨by norm_num, fun i _ ↦ by fin_cases i <;> norm_num, hval,
    fun h ↦ by rw [hval] at h; linarith [h.1]⟩

/-- Discrepancy witness for bare `ε > 0` (L928) at `ε = 1`: `pairHybridWeight` exits
`[ε, 1 - ε]` and `hybridResidual` fails both contraction and convergence to `0`. -/
theorem pairHybridWeight_eps_one_discrepancy :
    let Mval : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(2 : ℝ), 0] i
    let W := pairHybridWeight (halfRowPartner 1 1) 1 Mval
    let P : Matrix (Fin 2) (Fin 1) ℝ := rowMaskMatrix (centeredIdx 2)
    let Ahat : Matrix (Fin 2) (Fin 1) ℂ := 0
    let X₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ ![(1 : ℂ), 0] i
    (0 : ℝ) < 1 ∧ (∀ i j, 0 ≤ Mval i j) ∧ (1 : ℝ) ∈ Set.Ico 1 2 ∧
      W 0 0 = 0 ∧ W 0 0 ∉ Set.Icc (1 : ℝ) (1 - 1) ∧ W 1 0 = 1 ∧
      0 < ‖hybridResidual P Ahat X₀‖ ∧
      (∀ k, hybridResidual P Ahat (hybridIter P W 1 Ahat X₀ k) = hybridResidual P Ahat X₀) ∧
      ¬ Filter.Tendsto (fun k ↦ hybridResidual P Ahat (hybridIter P W 1 Ahat X₀ k))
        Filter.atTop (nhds 0) := by
  dsimp only
  set Mval : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(2 : ℝ), 0] i
  set W := pairHybridWeight (halfRowPartner 1 1) 1 Mval
  set P : Matrix (Fin 2) (Fin 1) ℝ := rowMaskMatrix (centeredIdx 2)
  set Ahat : Matrix (Fin 2) (Fin 1) ℂ := 0
  set X₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ ![(1 : ℂ), 0] i
  have hW0 : W 0 0 = 0 := by
    dsimp [W]; rw [pairHybridWeight_apply, halfRowPartner_def]; norm_num [Mval]
  have hW1 : W 1 0 = 1 := by
    dsimp [W]; rw [pairHybridWeight_apply, halfRowPartner_def]; norm_num [Mval]
  have hP1 : ofRealMatrix P = Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℂ) := by
    ext i j; rw [ofRealMatrix_apply, Matrix.of_apply, show P i j = 1 from by
      dsimp [P]
      rw [rowMaskMatrix_apply, rowMaskVec_apply, ite_eq_left (centerShift_mem_centeredIdx i)]]
    simp
  have hR0 : hybridResidual P Ahat X₀ = -X₀ := by
    rw [hybridResidual_def, hP1, show (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℂ)) ⊙
        (Ahat - dft2D X₀) = -dft2D X₀ by ext i j; simp [Matrix.hadamard_apply, Ahat],
      show -dft2D X₀ = (-1 : ℂ) • dft2D X₀ by ext i j; simp, idft2D_smul, idft2D_dft2D]
    ext i j; simp
  have hpos : 0 < ‖hybridResidual P Ahat X₀‖ := by
    rw [hR0, norm_neg, norm_pos_iff]; intro h0
    simpa [X₀] using congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ M 0 0) h0
  have hstep : hybridStep P W 1 Ahat X₀ = X₀ := by
    rw [hybridStep_def, hR0, show ofRealMatrix W ⊙ (-X₀) = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.hadamard_apply, hW0, X₀],
      smul_zero, add_zero]
  have hres : ∀ k, hybridResidual P Ahat (hybridIter P W 1 Ahat X₀ k) =
      hybridResidual P Ahat X₀ := fun k ↦ by
    congr 1; induction k with
    | zero => exact hybridIter_zero P W 1 Ahat X₀
    | succ k ih => rw [hybridIter_succ, ih, hstep]
  refine ⟨by norm_num, fun i _ ↦ by fin_cases i <;> norm_num [Mval], by norm_num,
    hW0, fun h ↦ by rw [hW0] at h; linarith [h.1], hW1, hpos, hres, fun htend ↦ ?_⟩
  simp_rw [hres] at htend
  have heq := tendsto_nhds_unique htend (tendsto_const_nhds :
    Filter.Tendsto (fun _ : ℕ ↦ hybridResidual P Ahat X₀) Filter.atTop (nhds _))
  rw [← heq, norm_zero] at hpos; exact lt_irrefl 0 hpos

end HybridWeights

/-! ### 4. Algorithm 4.1, Residual Contraction, Theorem 4.2, and Reality Preservation -/

section HybridConvergence

private lemma norm_ofRealMatrix_hadamard_le {N M : ℕ} {Q : Matrix (Fin N) (Fin M) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hQ : ∀ i j, |Q i j| ≤ c) (Z : Matrix (Fin N) (Fin M) ℂ) :
    ‖ofRealMatrix Q ⊙ Z‖ ≤ c * ‖Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, mul_pow,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.hadamard_apply, ofRealMatrix_apply, map_mul, Complex.normSq_ofReal, ← sq]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by rw [abs_of_nonneg hc]; exact hQ i j)) (Complex.normSq_nonneg _)

private lemma diagonal_vec_mulVec_vec {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℂ) :
    Matrix.diagonal A.vec *ᵥ B.vec = (A ⊙ B).vec := by
  ext ⟨c, r⟩; rw [Matrix.mulVec_diagonal]; rfl

/-- Matrix-form residual recurrence for one step of Algorithm 4.1 when `P` is `{0, 1}`-valued. -/
theorem hybridResidual_hybridStep_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ) (Ahat X : Matrix (Fin N) (Fin M) ℂ) :
    hybridResidual P Ahat (hybridStep P W μ Ahat X) =
      idft2D (ofRealMatrix P ⊙
        dft2D (hybridResidual P Ahat X -
          (μ : ℂ) • (ofRealMatrix W ⊙ hybridResidual P Ahat X))) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩; have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  set R := hybridResidual P Ahat X
  have hdftR : ofRealMatrix P ⊙ dft2D R = ofRealMatrix P ⊙ (Ahat - dft2D X) := by
    dsimp [R]; rw [hybridResidual_def, dft2D_idft2D]
    ext i j; simp only [Matrix.hadamard_apply, ofRealMatrix_apply]
    rcases hP i j with h | h <;> simp [h]
  rw [hybridResidual_def, hybridStep_def, dft2D_add, dft2D_smul, dft2D_sub, dft2D_smul]
  congr 1; ext i j
  have hij := congrArg (fun Z : Matrix (Fin N) (Fin M) ℂ ↦ Z i j) hdftR
  simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at hij ⊢
  change ofRealMatrix P i j *
      (Ahat i j - (dft2D X i j + (μ : ℂ) * dft2D (ofRealMatrix W ⊙ R) i j)) =
    ofRealMatrix P i j * (dft2D R i j - (μ : ℂ) * dft2D (ofRealMatrix W ⊙ R) i j)
  linear_combination -hij

/-- Vectorized residual recursion `(\ref{rj})` in the proof of Theorem 4.2. -/
theorem hybridResidual_vec_succ {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ) (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (j : ℕ) :
    (hybridResidual P Ahat (hybridIter P W μ Ahat X₀ (j + 1))).vec =
      ((centeredDFT M ⊗ₖ centeredDFT N)ᴴ * Matrix.diagonal (ofRealMatrix P).vec *
        (centeredDFT M ⊗ₖ centeredDFT N) *
        (1 - (μ : ℂ) • Matrix.diagonal (ofRealMatrix W).vec)) *ᵥ
        (hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j)).vec := by
  set X := hybridIter P W μ Ahat X₀ j; set R := hybridResidual P Ahat X
  rw [hybridIter_succ, hybridResidual_hybridStep_eq hN hM hP W μ Ahat X]
  have h1 : (1 - (μ : ℂ) • Matrix.diagonal (ofRealMatrix W).vec) *ᵥ R.vec =
      (R - (μ : ℂ) • (ofRealMatrix W ⊙ R)).vec := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, diagonal_vec_mulVec_vec,
      Matrix.vec_sub, Matrix.vec_smul]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, dft2D_vec,
    diagonal_vec_mulVec_vec, idft2D_vec]

/-- One-step Frobenius norm contraction of `hybridResidual` under `[δ, 1 - δ]` weights. -/
theorem norm_hybridResidual_succ_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hμ : μ ∈ Set.Ico 1 2)
    {P W : Matrix (Fin N) (Fin M) ℝ} (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc δ (1 - δ))
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (j : ℕ) :
    ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ (j + 1))‖ ≤
      (1 - δ) * ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j)‖ := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩; have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  set R := hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j)
  have hstep1 : ‖ofRealMatrix P ⊙ dft2D (R - (μ : ℂ) • (ofRealMatrix W ⊙ R))‖ ≤
      ‖R - (μ : ℂ) • (ofRealMatrix W ⊙ R)‖ :=
    (norm_ofRealMatrix_hadamard_le zero_le_one
      (fun i j ↦ by rcases hP i j with h | h <;> simp [h]) _).trans_eq
      (by rw [one_mul, frobenius_norm_dft2D])
  set Q : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ 1 - μ * W i j
  have hQeq : R - (μ : ℂ) • (ofRealMatrix W ⊙ R) = ofRealMatrix Q ⊙ R := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply,
      ofRealMatrix_apply, Matrix.of_apply, Q, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul]; ring
  have hQabs : ∀ i j, |Q i j| ≤ 1 - δ := fun i j ↦ by
    dsimp only [Q]; rw [Matrix.of_apply, abs_le]; have hij := hW i j
    have hlo : δ ≤ μ * W i j := by nlinarith [hμ.1, hij.1]
    have hhi : μ * W i j ≤ 2 * (1 - δ) := by nlinarith [hμ.1, hμ.2, hδ0, hij.1, hij.2]
    exact ⟨by linarith, by linarith⟩
  rw [hybridIter_succ, hybridResidual_hybridStep_eq hN hM hP W μ Ahat _, frobenius_norm_idft2D]
  exact hstep1.trans (hQeq ▸ norm_ofRealMatrix_hadamard_le (by linarith) hQabs R)

/-- Geometric Frobenius norm decay of `hybridResidual` at step `j`. -/
theorem norm_hybridResidual_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hμ : μ ∈ Set.Ico 1 2)
    {P W : Matrix (Fin N) (Fin M) ℝ} (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc δ (1 - δ))
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (j : ℕ) :
    ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j)‖ ≤
      (1 - δ) ^ j * ‖hybridResidual P Ahat X₀‖ := by
  induction j with
  | zero => simp [hybridIter_zero]
  | succ k ih =>
    calc ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ (k + 1))‖
        ≤ (1 - δ) * ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ k)‖ :=
          norm_hybridResidual_succ_le hN hM hδ0 hδ1 hμ hP hW Ahat X₀ k
      _ ≤ (1 - δ) * ((1 - δ) ^ k * ‖hybridResidual P Ahat X₀‖) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - δ) ^ (k + 1) * ‖hybridResidual P Ahat X₀‖ := by ring

/-- The residual sequence `hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j)` converges
to `0` as `j → ∞`. -/
theorem tendsto_hybridResidual_zero {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hμ : μ ∈ Set.Ico 1 2)
    {P W : Matrix (Fin N) (Fin M) ℝ} (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc δ (1 - δ))
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) :
    Filter.Tendsto (fun j ↦ hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j))
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun j : ℕ ↦ (1 - δ) ^ j * ‖hybridResidual P Ahat X₀‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
      ‖hybridResidual P Ahat X₀‖
  have hnorm := squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_hybridResidual_le hN hM hδ0 hδ1 hμ hP hW Ahat X₀) hpow
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ Matrix.norm_apply_le_frobenius_norm _ i j) hnorm)

private lemma tendsto_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (h : ∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto (fun n ↦ ∑ x ∈ s, f x n) Filter.atTop (nhds (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma tendsto_hybridResidual_of_tendsto {N M : ℕ}
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ)
    {seq : ℕ → Matrix (Fin N) (Fin M) ℂ} {A_tilde : Matrix (Fin N) (Fin M) ℂ}
    (hseq : Filter.Tendsto seq Filter.atTop (nhds A_tilde)) :
    Filter.Tendsto (fun j ↦ hybridResidual P Ahat (seq j)) Filter.atTop
      (nhds (hybridResidual P Ahat A_tilde)) := by
  have hdft a b :
      Filter.Tendsto (fun j ↦ dft2D (seq j) a b) Filter.atTop (nhds (dft2D A_tilde a b)) := by
    simp_rw [dft2D_def, Matrix.mul_apply, Finset.sum_mul]
    exact tendsto_sum _ _ _ fun s _ ↦ tendsto_sum _ _ _ fun r _ ↦
      ((tendsto_const_nhds (x := centeredDFT N a r)).mul
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hseq) r)) s)).mul
        (tendsto_const_nhds (x := centeredDFT M s b))
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp_rw [hybridResidual_def, idft2D_def, Matrix.mul_apply, Finset.sum_mul,
    Matrix.hadamard_apply, Matrix.sub_apply, ofRealMatrix_apply]
  exact tendsto_sum _ _ _ fun s _ ↦ tendsto_sum _ _ _ fun r _ ↦
    ((tendsto_const_nhds (x := (centeredDFT N)ᴴ i r)).mul ((tendsto_const_nhds (x :=
      (P r s : ℂ))).mul ((tendsto_const_nhds (x := Ahat r s)).sub (hdft r s)))).mul
      (tendsto_const_nhds (x := (centeredDFT M)ᴴ s j))

/-- Convergence of `hybridIter` for arbitrary `[δ, 1 - δ]` weights, establishing both
existence of the limit `A_tilde` and the Fourier fidelity constraint `P ⊙ dft2D A_tilde =
P ⊙ Ahat`. -/
theorem hybridIter_converges_of_weight {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hμ : μ ∈ Set.Ico 1 2)
    {P W : Matrix (Fin N) (Fin M) ℝ} (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hW : ∀ i j, W i j ∈ Set.Icc δ (1 - δ))
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) :
    ∃ A_tilde : Matrix (Fin N) (Fin M) ℂ,
      Filter.Tendsto (hybridIter P W μ Ahat X₀) Filter.atTop (nhds A_tilde) ∧
        ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩; have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hstep_le (j : ℕ) :
      dist (hybridIter P W μ Ahat X₀ j) (hybridIter P W μ Ahat X₀ (j + 1)) ≤
        (2 * (1 - δ) * ‖hybridResidual P Ahat X₀‖) * (1 - δ) ^ j := by
    rw [dist_eq_norm, hybridIter_succ, hybridStep_def, sub_add_cancel_left, norm_neg,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hμ.1])]
    have h3 := (norm_ofRealMatrix_hadamard_le (by linarith)
      (fun a b ↦ abs_le.mpr ⟨by linarith [(hW a b).1], (hW a b).2⟩)
      (hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j))).trans (mul_le_mul_of_nonneg_left
        (norm_hybridResidual_le hN hM hδ0 hδ1 hμ hP hW Ahat X₀ j) (by linarith))
    nlinarith [hμ.2, norm_nonneg (ofRealMatrix W ⊙
      hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j))]
  have : CompleteSpace (Matrix (Fin N) (Fin M) ℂ) :=
    FiniteDimensional.completeSpace ℂ (Matrix (Fin N) (Fin M) ℂ)
  obtain ⟨A_tilde, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 - δ)
    (2 * (1 - δ) * ‖hybridResidual P Ahat X₀‖) (by linarith) hstep_le)
  refine ⟨A_tilde, hlim, ?_⟩
  have hres_eq := tendsto_nhds_unique (tendsto_hybridResidual_of_tendsto P Ahat hlim)
    (tendsto_hybridResidual_zero hN hM hδ0 hδ1 hμ hP hW Ahat X₀)
  rw [hybridResidual_def] at hres_eq
  have hdft_eq := congrArg dft2D hres_eq; rw [dft2D_idft2D, dft2D_zero] at hdft_eq
  ext i j; have hij := congrArg (fun Z : Matrix (Fin N) (Fin M) ℂ ↦ Z i j) hdft_eq
  simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
  linear_combination -hij

/-- **Theorem 4.2 (`\label{theo2}`, general `0 < ε < 1`)**: for `W = pairHybridWeight partner ε
Mval` with `Mval ≥ 0`, `0 < ε < 1`, `μ ∈ [1, 2)`, and `{0, 1}` mask `P`, Algorithm 4.1 converges
to `A_tilde` satisfying `ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat`. -/
theorem theo2_hybridIter_converges {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (partner : Fin N × Fin M → Fin N × Fin M) {Mval : Matrix (Fin N) (Fin M) ℝ}
    (hMval : ∀ i j, 0 ≤ Mval i j) {ε μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ1 : 1 ≤ μ) (hμ2 : μ < 2) {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : ∀ i j, P i j = 0 ∨ P i j = 1) (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) :
    let W := pairHybridWeight partner ε Mval
    ∃ A_tilde : Matrix (Fin N) (Fin M) ℂ,
      Filter.Tendsto (hybridIter P W μ Ahat X₀) Filter.atTop (nhds A_tilde) ∧
        ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat := by
  intro W
  exact hybridIter_converges_of_weight hN hM
    (lt_min hε0 (lt_min (sub_pos.mpr hε1) (by norm_num)))
    (((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num))
    ⟨hμ1, hμ2⟩ hP (fun i j ↦ (pairHybridWeight_mem_Icc_general partner hε0 hε1 hMval i j).2.2)
    Ahat X₀

/-- **Theorem 4.2 with explicit `(1 - ε)` contraction rate**: when `0 < ε ≤ 2 / 5`, the
residual contracts at factor `1 - ε` at every step and `hybridIter` converges to `A_tilde`
satisfying `ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat`. -/
theorem theo2_hybridIter_converges_rate {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (partner : Fin N × Fin M → Fin N × Fin M) {Mval : Matrix (Fin N) (Fin M) ℝ}
    (hMval : ∀ i j, 0 ≤ Mval i j) {ε μ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 2 / 5)
    (hμ1 : 1 ≤ μ) (hμ2 : μ < 2) {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : ∀ i j, P i j = 0 ∨ P i j = 1) (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) :
    let W := pairHybridWeight partner ε Mval
    (∀ j, ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ (j + 1))‖ ≤
      (1 - ε) * ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j)‖) ∧
    (∀ j, ‖hybridResidual P Ahat (hybridIter P W μ Ahat X₀ j)‖ ≤
      (1 - ε) ^ j * ‖hybridResidual P Ahat X₀‖) ∧
    ∃ A_tilde : Matrix (Fin N) (Fin M) ℂ,
      Filter.Tendsto (hybridIter P W μ Ahat X₀) Filter.atTop (nhds A_tilde) ∧
        ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat := by
  intro W; have hε_half : ε ≤ 1 / 2 := hε.trans (by norm_num)
  have hW : ∀ i j, W i j ∈ Set.Icc ε (1 - ε) := pairHybridWeight_mem_Icc partner hε0 hε hMval
  exact ⟨norm_hybridResidual_succ_le hN hM hε0 hε_half ⟨hμ1, hμ2⟩ hP hW Ahat X₀,
    norm_hybridResidual_le hN hM hε0 hε_half ⟨hμ1, hμ2⟩ hP hW Ahat X₀,
    hybridIter_converges_of_weight hN hM hε0 hε_half ⟨hμ1, hμ2⟩ hP hW Ahat X₀⟩

/-- Reality preservation of `hybridResidual` for symmetric masks and Hermitian-symmetric
spectra. -/
theorem hybridResidual_im_eq_zero {N M : ℕ} [NeZero N] [NeZero M]
    {P : Matrix (Fin N) (Fin M) ℝ}
    (hPsymm : ∀ j k, P (negModIdx N j) (negModIdx M k) = P j k)
    {Ahat : Matrix (Fin N) (Fin M) ℂ}
    (hAhat : ∀ j k, Ahat (negModIdx N j) (negModIdx M k) = star (Ahat j k))
    {X : Matrix (Fin N) (Fin M) ℂ} (hX : ∀ i j, (X i j).im = 0)
    (i : Fin N) (j : Fin M) : (hybridResidual P Ahat X i j).im = 0 := by
  have hXreal : X = ofRealMatrix (rePartMatrix X) := by
    ext a b; apply Complex.ext <;> simp [hX a b]
  rw [hybridResidual_def]
  refine idft2D_im_eq_zero_of_hermitianSymm (fun a b ↦ ?_) i j
  simp only [Matrix.hadamard_apply, Matrix.sub_apply, ofRealMatrix_apply]
  rw [hPsymm a b, hAhat a b, hXreal, dft2D_ofRealMatrix_negModIdx (rePartMatrix X) a b]
  simp only [RCLike.star_def, star_sub, star_mul, Complex.conj_ofReal]; ring

/-- Reality preservation of one `hybridStep` for symmetric masks and Hermitian-symmetric
spectra. -/
theorem hybridStep_im_eq_zero {N M : ℕ} [NeZero N] [NeZero M]
    {P : Matrix (Fin N) (Fin M) ℝ}
    (hPsymm : ∀ j k, P (negModIdx N j) (negModIdx M k) = P j k)
    (W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    {Ahat : Matrix (Fin N) (Fin M) ℂ}
    (hAhat : ∀ j k, Ahat (negModIdx N j) (negModIdx M k) = star (Ahat j k))
    {X : Matrix (Fin N) (Fin M) ℂ} (hX : ∀ i j, (X i j).im = 0)
    (i : Fin N) (j : Fin M) : (hybridStep P W μ Ahat X i j).im = 0 := by
  rw [hybridStep_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.hadamard_apply, ofRealMatrix_apply,
    smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [hX i j, hybridResidual_im_eq_zero hPsymm hAhat hX i j]; ring

/-- Reality preservation along all iterates `hybridIter P W μ Ahat (ofRealMatrix X₀) k`. -/
theorem hybridIter_im_eq_zero {N M : ℕ} [NeZero N] [NeZero M]
    {P : Matrix (Fin N) (Fin M) ℝ}
    (hPsymm : ∀ j k, P (negModIdx N j) (negModIdx M k) = P j k)
    (W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    {Ahat : Matrix (Fin N) (Fin M) ℂ}
    (hAhat : ∀ j k, Ahat (negModIdx N j) (negModIdx M k) = star (Ahat j k))
    (X₀ : Matrix (Fin N) (Fin M) ℝ) (k : ℕ) (i : Fin N) (j : Fin M) :
    (hybridIter P W μ Ahat (ofRealMatrix X₀) k i j).im = 0 := by
  induction k generalizing i j with
  | zero => simp [hybridIter_zero]
  | succ n ih => rw [hybridIter_succ]; exact hybridStep_im_eq_zero hPsymm W μ hAhat ih i j

/-- Any limit of entrywise real matrices has zero imaginary part everywhere. -/
theorem limit_im_eq_zero_of_tendsto {N M : ℕ}
    {seq : ℕ → Matrix (Fin N) (Fin M) ℂ} {A_tilde : Matrix (Fin N) (Fin M) ℂ}
    (hreal : ∀ k i j, (seq k i j).im = 0)
    (htend : Filter.Tendsto seq Filter.atTop (nhds A_tilde))
    (i : Fin N) (j : Fin M) : (A_tilde i j).im = 0 := by
  have him : Filter.Tendsto (fun k ↦ (seq k i j).im) Filter.atTop (nhds (A_tilde i j).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htend) i)) j)
  exact tendsto_nhds_unique him (by simp [hreal])

private lemma negModIdx_centerShift_mem_iff {N : ℕ} [NeZero N] {S : Finset ℤ}
    (hS : ∀ k : ℤ, k ∈ S ↔ -k ∈ S) (i : Fin N) :
    centerShift N (negModIdx N i) ∈ S ↔ centerShift N i ∈ S := by
  by_cases hmem : -centerShift N i ∈ centeredIdx N
  · rw [negModIdx_def, centerShift_uncenterIdx_of_mem hmem]; exact (hS (centerShift N i)).symm
  · have hi_mem := centerShift_mem_centeredIdx i
    rw [mem_centeredIdx_iff (NeZero.ne N)] at hi_mem hmem
    have hpos := NeZero.pos N; have hdiv : N / 2 + (N - 1) / 2 + 1 = N := by omega
    have hi0 : i = 0 := centerShift_injective N (by
      rw [show centerShift N i = -((N / 2 : ℕ) : ℤ) by omega, centerShift_apply]; simp)
    subst hi0
    rw [show negModIdx N 0 = 0 from by
      ext; rw [negModIdx_def, uncenterIdx_def, centerShift_apply]
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, neg_neg]
      rw [show ((N / 2 : ℕ) : ℤ) + ((N / 2 : ℕ) : ℤ) = (N : ℤ) by omega,
        Int.emod_self, Int.toNat_zero]]

private lemma samplingRowIdx_neg_mem_iff {L : ℕ} (hL : Odd L) (K : ℕ) (k : ℤ) :
    k ∈ samplingRowIdx L K ↔ -k ∈ samplingRowIdx L K := by
  obtain ⟨l, rfl⟩ := hL; have hne : 2 * l + 1 ≠ 0 := by omega
  have hcent : k ∈ centeredIdx (2 * l + 1) ↔ -k ∈ centeredIdx (2 * l + 1) := by
    rw [mem_centeredIdx_iff hne, mem_centeredIdx_iff hne,
      show (2 * l + 1) / 2 = l by omega, show (2 * l + 1 - 1) / 2 = l by omega]; omega
  have hstr (x : ℤ) (hx : x ∈ stridedTwoIdx K) : -x ∈ stridedTwoIdx K := by
    rw [stridedTwoIdx_def, Finset.mem_image] at hx ⊢
    rcases hx with ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi
    exact ⟨K - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
  rw [mem_samplingRowIdx_iff, mem_samplingRowIdx_iff]
  exact or_congr hcent ⟨hstr k, fun hk ↦ by simpa using hstr (-k) hk⟩

/-- Every entry of `rowMaskMatrix S` belongs to `{0, 1}`. -/
theorem rowMaskMatrix_isBinary {N M : ℕ} (S : Finset ℤ) (i : Fin N) (j : Fin M) :
    rowMaskMatrix S i j = 0 ∨ rowMaskMatrix S i j = 1 := by
  rw [rowMaskMatrix_apply, rowMaskVec_apply]; split_ifs <;> simp

/-- For odd `L`, `rowMaskMatrix (samplingRowIdx L K)` is symmetric under
`(negModIdx N, negModIdx M)`. -/
theorem rowMaskMatrix_samplingRowIdx_negModIdx {N M : ℕ} [NeZero N] [NeZero M]
    {L : ℕ} (hL : Odd L) (K : ℕ) (i : Fin N) (j : Fin M) :
    rowMaskMatrix (samplingRowIdx L K) (negModIdx N i) (negModIdx M j) =
      rowMaskMatrix (samplingRowIdx L K) i j := by
  simp only [rowMaskMatrix_apply, rowMaskVec_apply]
  have h := negModIdx_centerShift_mem_iff (samplingRowIdx_neg_mem_iff hL K) i
  by_cases hi : centerShift N i ∈ samplingRowIdx L K <;> simp [hi, h]

/-- Reality-preserving Theorem 4.2: for `X₀ = ofRealMatrix X₀_real`,
Hermitian-symmetric `Ahat`, and symmetric binary mask `P`, every iterate and the convergent
limit `A_tilde` have zero imaginary part everywhere. -/
theorem theo2_hybridIter_converges_real {N M : ℕ} [NeZero N] [NeZero M]
    (partner : Fin N × Fin M → Fin N × Fin M) {Mval : Matrix (Fin N) (Fin M) ℝ}
    (hMval : ∀ i j, 0 ≤ Mval i j) {ε μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ1 : 1 ≤ μ) (hμ2 : μ < 2) {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hPsymm : ∀ j k, P (negModIdx N j) (negModIdx M k) = P j k)
    {Ahat : Matrix (Fin N) (Fin M) ℂ}
    (hAhat : ∀ j k, Ahat (negModIdx N j) (negModIdx M k) = star (Ahat j k))
    (X₀ : Matrix (Fin N) (Fin M) ℝ) :
    let W := pairHybridWeight partner ε Mval
    (∀ k i j, (hybridIter P W μ Ahat (ofRealMatrix X₀) k i j).im = 0) ∧
    ∃ A_tilde : Matrix (Fin N) (Fin M) ℂ,
      Filter.Tendsto (hybridIter P W μ Ahat (ofRealMatrix X₀)) Filter.atTop (nhds A_tilde) ∧
        ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat ∧
        (∀ i j, (A_tilde i j).im = 0) := by
  intro W
  have him := hybridIter_im_eq_zero hPsymm W μ hAhat X₀
  obtain ⟨A_tilde, htend, hfit⟩ := theo2_hybridIter_converges (NeZero.pos N) (NeZero.pos M)
    partner hMval hε0 hε1 hμ1 hμ2 hP Ahat (ofRealMatrix X₀)
  exact ⟨him, A_tilde, htend, hfit, fun i j ↦ limit_im_eq_zero_of_tendsto him htend i j⟩

end HybridConvergence

/-! ### 5. Section 5 Generalizations -/

section Section5Generalizations

/-- Cardinality of the every-third strided index set `\Lambda_K^(3)` with `K = 2κ`. -/
theorem card_stridedThreeIdx (κ : ℕ) : (stridedThreeIdx κ).card = 2 * κ := by
  rw [stridedThreeIdx_def, Finset.card_image_of_injective _ (fun a b hab ↦ by omega),
    Int.card_Ico]; omega

/-- Cardinality of the every-fourth strided index set `\Lambda_K^(4)` with `K = 2κ + 1`. -/
theorem card_stridedFourIdx (κ : ℕ) : (stridedFourIdx κ).card = 2 * κ + 1 := by
  rw [stridedFourIdx_def, Finset.card_image_of_injective _ (fun a b hab ↦ by omega),
    Int.card_Ico]; omega

/-- Every entry of the separable 2D sampling mask `mask2DMatrix S₁ S₂` belongs to `{0, 1}`. -/
theorem mask2DMatrix_isBinary {N M : ℕ} (S₁ S₂ : Finset ℤ) (i : Fin N) (j : Fin M) :
    mask2DMatrix S₁ S₂ i j = 0 ∨ mask2DMatrix S₁ S₂ i j = 1 := by
  rw [mask2DMatrix_apply]; split_ifs <;> simp

/-- For odd `L₁, L₂` (in particular for odd `L₁, L₂` and even `K₁, K₂`), the 2D separable mask
`(\ref{set2})` is symmetric under `(negModIdx N, negModIdx M)`. -/
theorem mask2DMatrix_samplingRowIdx_negModIdx {N M : ℕ} [NeZero N] [NeZero M]
    {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (K₁ K₂ : ℕ) (i : Fin N) (j : Fin M) :
    mask2DMatrix (samplingRowIdx L₁ K₁) (samplingRowIdx L₂ K₂) (negModIdx N i) (negModIdx M j) =
      mask2DMatrix (samplingRowIdx L₁ K₁) (samplingRowIdx L₂ K₂) i j := by
  rw [mask2DMatrix_apply, mask2DMatrix_apply]
  have h1 := negModIdx_centerShift_mem_iff (samplingRowIdx_neg_mem_iff hL₁ K₁) i
  have h2 := negModIdx_centerShift_mem_iff (samplingRowIdx_neg_mem_iff hL₂ K₂) j
  by_cases hmem : centerShift N i ∈ samplingRowIdx L₁ K₁ ∧
      centerShift M j ∈ samplingRowIdx L₂ K₂
  · rw [ite_eq_left ⟨h1.mpr hmem.1, h2.mpr hmem.2⟩, ite_eq_left hmem]
  · rw [ite_eq_right (by rwa [h1, h2]), ite_eq_right hmem]

/-- Averaging the two updates from weight matrices `W₁` and `W₂` equals a single `hybridStep`
with averaged weight `(1 / 2 : ℝ) • (W₁ + W₂)` (Section 5, L1316). -/
theorem half_hybridStep_add_hybridStep_eq {N M : ℕ} (P W₁ W₂ : Matrix (Fin N) (Fin M) ℝ)
    (μ : ℝ) (Ahat X : Matrix (Fin N) (Fin M) ℂ) :
    (1 / 2 : ℂ) • (hybridStep P W₁ μ Ahat X + hybridStep P W₂ μ Ahat X) =
      hybridStep P ((1 / 2 : ℝ) • (W₁ + W₂)) μ Ahat X := by
  rw [hybridStep_def, hybridStep_def, hybridStep_def]; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.hadamard_apply, ofRealMatrix_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]; ring

/-- The 2D averaged hybrid weight `(1 / 2 : ℝ) • (W₁ + W₂)` from `halfRowPartner` and
`halfColPartner` lies in `[δ, 1 - δ]` for `δ = min ε (min (1 - ε) (2 / 5)) > 0`. -/
theorem pairHybridWeight_avg_mem_Icc_general {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Mval : Matrix (Fin (2 * n)) (Fin (2 * m)) ℝ} (hMval : ∀ i j, 0 ≤ Mval i j)
    (i : Fin (2 * n)) (j : Fin (2 * m)) :
    let W₁ := pairHybridWeight (halfRowPartner n (2 * m)) ε Mval
    let W₂ := pairHybridWeight (halfColPartner (2 * n) m) ε Mval
    let W_avg := (1 / 2 : ℝ) • (W₁ + W₂)
    let δ := min ε (min (1 - ε) (2 / 5))
    0 < δ ∧ δ ≤ 1 / 2 ∧ W_avg i j ∈ Set.Icc δ (1 - δ) := by
  dsimp only
  have h1 := pairHybridWeight_mem_Icc_general (halfRowPartner n (2 * m)) hε0 hε1 hMval i j
  have h2 := pairHybridWeight_mem_Icc_general (halfColPartner (2 * n) m) hε0 hε1 hMval i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact ⟨h1.1, h1.2.1, by linarith [h1.2.2.1, h2.2.2.1], by linarith [h1.2.2.2, h2.2.2.2]⟩

/-- Convergence of the 2D averaged-weight hybrid algorithm for the separable mask `(\ref{set2})`
and averaged weights `W_avg = (1 / 2 : ℝ) • (W₁ + W₂)`. -/
theorem theo2_hybrid2D_converges {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (S₁ S₂ : Finset ℤ) {Mval : Matrix (Fin (2 * n)) (Fin (2 * m)) ℝ}
    (hMval : ∀ i j, 0 ≤ Mval i j) {ε μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ1 : 1 ≤ μ) (hμ2 : μ < 2) (Ahat X₀ : Matrix (Fin (2 * n)) (Fin (2 * m)) ℂ) :
    let W₁ := pairHybridWeight (halfRowPartner n (2 * m)) ε Mval
    let W₂ := pairHybridWeight (halfColPartner (2 * n) m) ε Mval
    let W_avg := (1 / 2 : ℝ) • (W₁ + W₂)
    let P := mask2DMatrix (N := 2 * n) (M := 2 * m) S₁ S₂
    ∃ A_tilde : Matrix (Fin (2 * n)) (Fin (2 * m)) ℂ,
      Filter.Tendsto (hybridIter P W_avg μ Ahat X₀) Filter.atTop (nhds A_tilde) ∧
        ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat := by
  dsimp only
  exact hybridIter_converges_of_weight (by omega) (by omega)
    (lt_min hε0 (lt_min (sub_pos.mpr hε1) (by norm_num)))
    (((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num))
    ⟨hμ1, hμ2⟩ (mask2DMatrix_isBinary S₁ S₂)
    (fun i j ↦ (pairHybridWeight_avg_mem_Icc_general hε0 hε1 hMval i j).2.2) Ahat X₀

/-- Reality-preserving convergence of the 2D averaged-weight hybrid algorithm for the
symmetric separable mask `(\ref{set2})` with odd `L₁, L₂`. -/
theorem theo2_hybrid2D_converges_real {n m : ℕ} [NeZero n] [NeZero m]
    {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (K₁ K₂ : ℕ)
    {Mval : Matrix (Fin (2 * n)) (Fin (2 * m)) ℝ} (hMval : ∀ i j, 0 ≤ Mval i j)
    {ε μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hμ1 : 1 ≤ μ) (hμ2 : μ < 2)
    {Ahat : Matrix (Fin (2 * n)) (Fin (2 * m)) ℂ}
    (hAhat : ∀ j k, Ahat (negModIdx (2 * n) j) (negModIdx (2 * m) k) = star (Ahat j k))
    (X₀ : Matrix (Fin (2 * n)) (Fin (2 * m)) ℝ) :
    let W₁ := pairHybridWeight (halfRowPartner n (2 * m)) ε Mval
    let W₂ := pairHybridWeight (halfColPartner (2 * n) m) ε Mval
    let W_avg := (1 / 2 : ℝ) • (W₁ + W₂)
    let P := mask2DMatrix (N := 2 * n) (M := 2 * m)
      (samplingRowIdx L₁ K₁) (samplingRowIdx L₂ K₂)
    (∀ k i j, (hybridIter P W_avg μ Ahat (ofRealMatrix X₀) k i j).im = 0) ∧
    ∃ A_tilde : Matrix (Fin (2 * n)) (Fin (2 * m)) ℂ,
      Filter.Tendsto (hybridIter P W_avg μ Ahat (ofRealMatrix X₀)) Filter.atTop (nhds A_tilde) ∧
        ofRealMatrix P ⊙ dft2D A_tilde = ofRealMatrix P ⊙ Ahat ∧
        (∀ i j, (A_tilde i j).im = 0) := by
  dsimp only
  have him := hybridIter_im_eq_zero (mask2DMatrix_samplingRowIdx_negModIdx hL₁ hL₂ K₁ K₂)
    ((1 / 2 : ℝ) • (pairHybridWeight (halfRowPartner n (2 * m)) ε Mval +
      pairHybridWeight (halfColPartner (2 * n) m) ε Mval)) μ hAhat X₀
  obtain ⟨A_tilde, htend, hfit⟩ := theo2_hybrid2D_converges (NeZero.pos n) (NeZero.pos m)
    (samplingRowIdx L₁ K₁) (samplingRowIdx L₂ K₂) hMval hε0 hε1 hμ1 hμ2 Ahat (ofRealMatrix X₀)
  exact ⟨him, A_tilde, htend, hfit, fun i j ↦ limit_im_eq_zero_of_tendsto him htend i j⟩

end Section5Generalizations

end Papers.arxiv_2510_18045
