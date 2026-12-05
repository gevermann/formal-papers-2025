module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08121.Preliminaries

import Papers.arxiv_2509_08121.PermanentalInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity

/-!
# Permanental Schur Inequality and Schur-Step Preservation for Positive Semidefinite Matrices

This module formalizes the permanental inequality for real positive semidefinite block matrices
and the preservation of positive semidefiniteness under one step of the permanent process from
`arXiv:2509.08121v1`:

1. **Permanental Schur inequality for PSD matrices** (`permanent_fromBlocks_psd_le`,
   `permanent_fromBlocks_topLeft_psd_le`, and the division forms for `0 < a`): for any real
   positive semidefinite block matrix `A = [B, x; xᵀ, a]` (or top-left pivot `[a, xᵀ; x, B]`),
   `A.permanent ≤ a * (B + a⁻¹ • Matrix.vecMulVec x x).permanent`.
   The proof decomposes `(d!) * (a • B + x xᵀ).permanent` into symmetric permutation sums indexed
   by subsets `S ⊆ Fin d`: the `|S| = 0` and `|S| = 1` terms combine via the rank-one border
   expansion (`permanent_rankOneBorder_eq_cleared`) to `(d!) * a ^ (d - 1) * A.permanent`, while
   each `|S| ≥ 2` term is a sum of squares using the Gram factorization `B = Vᵀ * V`
   (`posSemidef_exists_transpose_mul_self`). The singular case `a = 0` forces `x = 0`, so both
   sides vanish.
2. **Schur-step PSD preservation** (`posSemidef_schur_step`, `posSemidef_schur_step_bottomRight`,
   `posSemidef_schur_step_fin_succ`): the permanent-process update `B + a⁻¹ • x xᵀ` remains positive
   semidefinite unconditionally whenever the bordered matrix is positive semidefinite.
3. **Pivoted `Fin (d + 1)` forms** (`permanent_fin_succ_psd_le`,
   `permanent_fin_succ_psd_div_le`) matching the indexing of the permanent process iteration.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `permanent_fromBlocks_psd_le`, `permanent_fromBlocks_psd_div_le`,
  `permanent_fromBlocks_psd_le_witness`, `permanent_fromBlocks_psd_le_singular_witness`
* `permanent_fromBlocks_topLeft_psd_le`, `permanent_fromBlocks_topLeft_psd_div_le`
* `posSemidef_schur_step`, `posSemidef_schur_step_bottomRight`, `posSemidef_schur_step_fin_succ`
* `permanent_fin_succ_psd_le`, `permanent_fin_succ_psd_div_le`

## Source correspondence

* Section 4.1 (`\label{subsec:psd}`), `\label{lem:psd-ineq}` -> `permanent_fromBlocks_psd_le`,
  `permanent_fromBlocks_topLeft_psd_le`, `permanent_fromBlocks_topLeft_psd_div_le`,
  `permanent_fin_succ_psd_le`, `permanent_fin_succ_psd_div_le`
* Section 4 (`\label{sec:perm-process}`, `\label{thm:perm_process-invar}` PSD preservation) ->
  `posSemidef_schur_step`, `posSemidef_schur_step_bottomRight`, `posSemidef_schur_step_fin_succ`
-/

public section

namespace Papers.arxiv_2509_08121

open scoped Matrix

/-! ### 1. Block Equivalence and Singular Pivot Helpers -/

section Helpers

private lemma permanent_submatrix_equiv {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (e : m ≃ n) (M : Matrix n n R) :
    (M.submatrix e e).permanent = M.permanent := by
  rw [Matrix.permanent, Matrix.permanent]
  refine Fintype.sum_equiv e.permCongr _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

private lemma fromBlocks_topLeft_submatrix_sumComm {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (a : ℝ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a)
      (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B).submatrix
      (Equiv.sumComm (Fin d) (Fin 1)) (Equiv.sumComm (Fin d) (Fin 1)) =
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a) := by
  ext (i | i) (j | j) <;> simp

private lemma eq_zero_of_fromBlocks_psd_diag_zero {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (hA : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ (0 : ℝ))).PosSemidef) :
    x = 0 := by
  let A := Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
    (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ (0 : ℝ))
  let v : Fin d ⊕ Fin 1 → ℝ := Sum.elim 0 (fun _ ↦ 1)
  have hquad : star v ⬝ᵥ A *ᵥ v = 0 := by
    have hmulVec : ∀ i, (A *ᵥ v) i = A i (Sum.inr 0) := by
      intro i
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp [v]
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp [v, hmulVec, A]
  have hAv : A *ᵥ v = 0 := hA.dotProduct_mulVec_zero_iff.mp hquad
  ext i
  have hi := congrFun hAv (Sum.inl i)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one] at hi
  simpa [v, A] using hi

private lemma permanent_fromBlocks_psd_of_diag_zero {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (hA : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ (0 : ℝ))).PosSemidef) :
    (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ (0 : ℝ))).permanent = 0 := by
  have hx : x = 0 := eq_zero_of_fromBlocks_psd_diag_zero B x hA
  rw [Matrix.permanent]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.prod_eq_zero (Finset.mem_univ (Sum.inr 0)) ?_
  rcases hσ : σ (Sum.inr 0) with i | z
  · simp [hx]
  · obtain rfl := Fin.eq_zero z
    simp

end Helpers

/-! ### 2. Subset-Permutational Expansion and Positivity Helpers -/

section Expansion

private lemma factorial_mul_permanent_add_vecMulVec {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (a : ℝ) :
    (Nat.factorial d : ℝ) * (a • B + Matrix.vecMulVec x x).permanent =
      ∑ S : Finset (Fin d), a ^ Sᶜ.card *
        ∑ τ : Equiv.Perm (Fin d), ∑ σ : Equiv.Perm (Fin d),
          (∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i)) := by
  have hconst : (Nat.factorial d : ℝ) * (a • B + Matrix.vecMulVec x x).permanent =
      ∑ _τ : Equiv.Perm (Fin d), (a • B + Matrix.vecMulVec x x).permanent := by
    simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst]
  have hτ : ∀ τ : Equiv.Perm (Fin d),
      (a • B + Matrix.vecMulVec x x).permanent =
        ∑ S : Finset (Fin d), a ^ Sᶜ.card *
          ∑ σ : Equiv.Perm (Fin d),
            (∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i)) := by
    intro τ
    rw [Matrix.permanent]
    have hreindex :
        (∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, (a • B + Matrix.vecMulVec x x) (σ i) i) =
          ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, (x (σ i) * x (τ i) + a * B (σ i) (τ i)) := by
      refine (Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ ?_).symm
      refine Fintype.prod_equiv τ _ _ fun i ↦ ?_
      simp [Equiv.Perm.mul_apply, Matrix.vecMulVec_apply, add_comm]
    rw [hreindex]
    have hexpand : ∀ σ : Equiv.Perm (Fin d),
        (∏ i : Fin d, (x (σ i) * x (τ i) + a * B (σ i) (τ i))) =
          ∑ S : Finset (Fin d), a ^ Sᶜ.card *
            ((∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i))) := by
      intro σ
      rw [Finset.prod_add, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.compl_eq_univ_sdiff]
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.mul_sum]
  calc
    (∑ _τ : Equiv.Perm (Fin d), (a • B + Matrix.vecMulVec x x).permanent)
        = ∑ τ : Equiv.Perm (Fin d), ∑ S : Finset (Fin d), a ^ Sᶜ.card *
            ∑ σ : Equiv.Perm (Fin d),
              (∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i)) :=
          Finset.sum_congr rfl fun τ _ ↦ hτ τ
    _ = ∑ S : Finset (Fin d), ∑ τ : Equiv.Perm (Fin d), a ^ Sᶜ.card *
            ∑ σ : Equiv.Perm (Fin d),
              (∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i)) :=
          Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun S _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_perm_prod_compl_nonneg {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) (x : Fin d → ℝ) (S : Finset (Fin d)) :
    0 ≤ ∑ τ : Equiv.Perm (Fin d), ∑ σ : Equiv.Perm (Fin d),
      (∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i)) := by
  obtain ⟨V, hV⟩ := posSemidef_exists_transpose_mul_self hB
  have hB_eq : ∀ u v : Fin d, B u v = ∑ r : Fin d, V r u * V r v := by
    intro u v
    rw [← hV, Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  let g : (↥Sᶜ → Fin d) → Equiv.Perm (Fin d) → ℝ := fun f π ↦
    (∏ i : ↥Sᶜ, V (f i) (π i.1)) * (∏ i ∈ S, x (π i))
  have hfactor : ∀ τ σ : Equiv.Perm (Fin d),
      (∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i)) =
        ∑ f : ↥Sᶜ → Fin d, g f σ * g f τ := by
    intro τ σ
    have hprodB :
        (∏ i ∈ Sᶜ, B (σ i) (τ i)) =
          ∑ f : ↥Sᶜ → Fin d,
            (∏ i : ↥Sᶜ, V (f i) (σ i.1)) * (∏ i : ↥Sᶜ, V (f i) (τ i.1)) := by
      have h1 : (∏ i ∈ Sᶜ, B (σ i) (τ i)) = ∏ i : ↥Sᶜ, ∑ r : Fin d, V r (σ i.1) * V r (τ i.1) := by
        rw [← Finset.prod_coe_sort Sᶜ (fun i ↦ B (σ i) (τ i))]
        refine Finset.prod_congr rfl fun i _ ↦ hB_eq (σ i.1) (τ i.1)
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      exact Finset.prod_mul_distrib
    have hprodx :
        (∏ i ∈ S, x (σ i) * x (τ i)) = (∏ i ∈ S, x (σ i)) * (∏ i ∈ S, x (τ i)) :=
      Finset.prod_mul_distrib
    rw [hprodB, hprodx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [g]
    ring
  simp_rw [hfactor]
  have hswap :
      (∑ τ : Equiv.Perm (Fin d), ∑ σ : Equiv.Perm (Fin d), ∑ f : ↥Sᶜ → Fin d, g f σ * g f τ) =
        ∑ f : ↥Sᶜ → Fin d, (∑ τ : Equiv.Perm (Fin d), g f τ) ^ 2 := by
    have h1 : ∀ τ : Equiv.Perm (Fin d),
        (∑ σ : Equiv.Perm (Fin d), ∑ f : ↥Sᶜ → Fin d, g f σ * g f τ) =
          ∑ f : ↥Sᶜ → Fin d, ∑ σ : Equiv.Perm (Fin d), g f σ * g f τ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  exact Finset.sum_nonneg fun f _ ↦ sq_nonneg _

private lemma sum_perm_prod_empty_eq {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    ∑ τ : Equiv.Perm (Fin d), ∑ σ : Equiv.Perm (Fin d),
      (∏ i ∈ (∅ : Finset (Fin d))ᶜ, B (σ i) (τ i)) *
        (∏ i ∈ (∅ : Finset (Fin d)), x (σ i) * x (τ i)) =
      (Nat.factorial d : ℝ) * B.permanent := by
  simp only [Finset.compl_empty, Finset.prod_empty, mul_one]
  have hinner : ∀ τ : Equiv.Perm (Fin d),
      (∑ σ : Equiv.Perm (Fin d), ∏ i ∈ Finset.univ, B (σ i) (τ i)) = B.permanent := by
    intro τ
    rw [Matrix.permanent]
    refine (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_).symm
    refine (Fintype.prod_equiv τ _ _ fun i ↦ ?_).symm
    simp [Equiv.Perm.mul_apply]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma sum_singleton_perm_prod_eq {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    ∑ k : Fin d, ∑ τ : Equiv.Perm (Fin d), ∑ σ : Equiv.Perm (Fin d),
      (∏ i ∈ ({k} : Finset (Fin d))ᶜ, B (σ i) (τ i)) *
        (∏ i ∈ ({k} : Finset (Fin d)), x (σ i) * x (τ i)) =
      (Nat.factorial d : ℝ) * dotProduct x (B.permAdj *ᵥ x) := by
  rw [Finset.sum_comm]
  have hτ : ∀ τ : Equiv.Perm (Fin d),
      (∑ k : Fin d, ∑ σ : Equiv.Perm (Fin d),
        (∏ i ∈ ({k} : Finset (Fin d))ᶜ, B (σ i) (τ i)) *
          (∏ i ∈ ({k} : Finset (Fin d)), x (σ i) * x (τ i))) =
        dotProduct x (B.permAdj *ᵥ x) := by
    intro τ
    have hk : ∀ k : Fin d,
        (∑ σ : Equiv.Perm (Fin d),
          (∏ i ∈ ({k} : Finset (Fin d))ᶜ, B (σ i) (τ i)) *
            (∏ i ∈ ({k} : Finset (Fin d)), x (σ i) * x (τ i))) =
          ∑ σ : Equiv.Perm (Fin d),
            (∏ j ∈ Finset.univ.erase (τ k), B (σ j) j) * (x (σ (τ k)) * x (τ k)) := by
      intro k
      refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ ?_
      rw [Finset.prod_singleton]
      congr 1
      · refine Finset.prod_bij (fun i _ ↦ τ i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_compl, Finset.mem_singleton] at hi
          exact Finset.mem_erase.mpr ⟨τ.injective.ne hi, Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h
          exact τ.injective h
        · intro j hj
          refine ⟨τ⁻¹ j, ?_, by simp⟩
          rw [Finset.mem_compl, Finset.mem_singleton]
          intro h
          have hj' := (Finset.mem_erase.mp hj).1
          apply hj'
          calc
            j = τ (τ⁻¹ j) := (τ.apply_symm_apply j).symm
            _ = τ k := congrArg τ h
        · intro i _
          simp [Equiv.Perm.mul_apply]
      · simp [Equiv.Perm.mul_apply]
    simp_rw [hk]
    rw [Fintype.sum_equiv τ _ (fun i₀ ↦
      ∑ σ : Equiv.Perm (Fin d),
        (∏ j ∈ Finset.univ.erase i₀, B (σ j) j) * (x (σ i₀) * x i₀)) (fun _ ↦ rfl)]
    have hi₀ : ∀ i₀ : Fin d,
        (∑ σ : Equiv.Perm (Fin d),
          (∏ j ∈ Finset.univ.erase i₀, B (σ j) j) * (x (σ i₀) * x i₀)) =
          x i₀ * ∑ m : Fin d, B.permAdj i₀ m * x m := by
      intro i₀
      rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin d) ↦ σ i₀)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcongr :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i₀ = m),
            (∏ j ∈ Finset.univ.erase i₀, B (σ j) j) * (x (σ i₀) * x i₀)) =
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i₀ = m),
              (∏ j ∈ Finset.univ.erase i₀, B (σ j) j) * (x m * x i₀) :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      rw [hcongr, ← Finset.sum_mul]
      have hadj :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i₀ = m),
            ∏ j ∈ Finset.univ.erase i₀, B (σ j) j) = B.permAdj i₀ m := by
        have ht : B.permAdj i₀ m = (Bᵀ).permAdj m i₀ := by
          rw [Matrix.permAdj_transpose, Matrix.transpose_apply]
        rw [ht, Matrix.permAdj_apply_eq_sum_filter]
        rfl
      rw [hadj]
      ring
    simp_rw [hi₀]
    rfl
  simp_rw [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma sum_finset_split_card_two {d : ℕ} (F : Finset (Fin d) → ℝ) :
    ∑ S : Finset (Fin d), F S =
      F ∅ + (∑ k : Fin d, F {k}) +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ 2 ≤ S.card), F S := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) ↦ 2 ≤ S.card)]
  have hlt2 :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ 2 ≤ S.card), F S =
        F ∅ + ∑ k : Fin d, F {k} := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ 2 ≤ S.card)) (fun S ↦ S = ∅)]
    congr 1
    · have hflt : (Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ 2 ≤ S.card)).filter
          (fun S ↦ S = ∅) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨by simp, rfl⟩
      rw [hflt, Finset.sum_singleton]
    · refine (Finset.sum_bij (fun k _ ↦ ({k} : Finset (Fin d))) ?_ ?_ ?_ ?_).symm
      · intro k _
        simp
      · intro k₁ _ k₂ _ h
        exact Finset.singleton_injective h
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
        have hcard1 : S.card = 1 := by
          have hne : S ≠ ∅ := hS.2
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          omega
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard1
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro k _
        rfl
  rw [hlt2]
  ring

end Expansion

/-! ### 3. Permanental Schur Inequality for PSD Matrices -/

section PsdInequality

/-- **Permanental Schur inequality for positive semidefinite matrices.** For any `d × d` real
matrix `B`, vector `x : Fin d → ℝ`, and scalar `a : ℝ`, if the bordered block matrix
`[B, x; xᵀ, a]` is positive semidefinite, then
`per([B, x; xᵀ, a]) ≤ a * per(B + a⁻¹ • (x xᵀ))`.
In the boundary case `a = 0`, positive semidefiniteness forces `x = 0`, so both sides vanish. -/
theorem permanent_fromBlocks_psd_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (a : ℝ)
    (hA : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).PosSemidef) :
    (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).permanent ≤
      a * (B + a⁻¹ • Matrix.vecMulVec x x).permanent := by
  have ha_nonneg : 0 ≤ a := by
    simpa using hA.diag_nonneg (i := Sum.inr 0)
  rcases eq_or_lt_of_le ha_nonneg with rfl | ha_pos
  · rw [permanent_fromBlocks_psd_of_diag_zero B x hA, zero_mul]
  · rcases d with _ | m
    · let A := Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)
      have hlhs : A.permanent = a := by
        rw [Matrix.permanent_eq_elem_of_subsingleton A (Sum.inr 0)]
        simp [A]
      have hrhs : (B + a⁻¹ • Matrix.vecMulVec x x).permanent = 1 :=
        Matrix.permanent_isEmpty
      rw [show (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)) = A from rfl,
        hlhs, hrhs, mul_one]
    · have hB : B.PosSemidef := hA.submatrix Sum.inl
      have hfac : ((Nat.factorial (m + 1) : ℝ) * a ^ m) *
          (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
            (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).permanent ≤
          ((Nat.factorial (m + 1) : ℝ) * a ^ m) *
            (a * (B + a⁻¹ • Matrix.vecMulVec x x).permanent) := by
        have hscale :
            a • (B + a⁻¹ • Matrix.vecMulVec x x) = a • B + Matrix.vecMulVec x x := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
        have hrhs_eq :
            ((Nat.factorial (m + 1) : ℝ) * a ^ m) *
              (a * (B + a⁻¹ • Matrix.vecMulVec x x).permanent) =
              (Nat.factorial (m + 1) : ℝ) * (a • B + Matrix.vecMulVec x x).permanent := by
          have hpow : a ^ m * a = a ^ Fintype.card (Fin (m + 1)) := by
            rw [Fintype.card_fin, pow_succ]
          calc
            ((Nat.factorial (m + 1) : ℝ) * a ^ m) *
                (a * (B + a⁻¹ • Matrix.vecMulVec x x).permanent)
                = (Nat.factorial (m + 1) : ℝ) *
                    ((a ^ Fintype.card (Fin (m + 1))) *
                      (B + a⁻¹ • Matrix.vecMulVec x x).permanent) := by
                  rw [← hpow]; ring
            _ = (Nat.factorial (m + 1) : ℝ) *
                  (a • (B + a⁻¹ • Matrix.vecMulVec x x)).permanent := by
                rw [Matrix.permanent_smul]
            _ = (Nat.factorial (m + 1) : ℝ) * (a • B + Matrix.vecMulVec x x).permanent := by
                rw [hscale]
        rw [hrhs_eq, factorial_mul_permanent_add_vecMulVec]
        let term : Finset (Fin (m + 1)) → ℝ := fun S ↦
          ∑ τ : Equiv.Perm (Fin (m + 1)), ∑ σ : Equiv.Perm (Fin (m + 1)),
            (∏ i ∈ Sᶜ, B (σ i) (τ i)) * (∏ i ∈ S, x (σ i) * x (τ i))
        rw [sum_finset_split_card_two (fun S ↦ a ^ Sᶜ.card * term S)]
        have h0 : a ^ (∅ : Finset (Fin (m + 1)))ᶜ.card * term ∅ =
            (Nat.factorial (m + 1) : ℝ) * a ^ m * (a * B.permanent) := by
          have hcard : (∅ : Finset (Fin (m + 1)))ᶜ.card = m + 1 := by simp
          rw [hcard, pow_succ]
          dsimp only [term]
          rw [sum_perm_prod_empty_eq]
          ring
        have h1 :
            (∑ k : Fin (m + 1), a ^ ({k} : Finset (Fin (m + 1)))ᶜ.card * term {k}) =
              (Nat.factorial (m + 1) : ℝ) * a ^ m * dotProduct x (B.permAdj *ᵥ x) := by
          have hcard : ∀ k : Fin (m + 1), ({k} : Finset (Fin (m + 1)))ᶜ.card = m := by
            intro k
            simp [Finset.card_compl, Fintype.card_fin]
          simp_rw [hcard, ← Finset.mul_sum]
          dsimp only [term]
          rw [sum_singleton_perm_prod_eq]
          ring
        have hge2 :
            0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) ↦ 2 ≤ S.card),
              a ^ Sᶜ.card * term S := by
          refine Finset.sum_nonneg fun S _ ↦ ?_
          exact mul_nonneg (pow_nonneg ha_pos.le _) (sum_perm_prod_compl_nonneg B hB x S)
        have hcomb :
            a ^ (∅ : Finset (Fin (m + 1)))ᶜ.card * term ∅ +
              (∑ k : Fin (m + 1), a ^ ({k} : Finset (Fin (m + 1)))ᶜ.card * term {k}) =
              ((Nat.factorial (m + 1) : ℝ) * a ^ m) *
                (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
                  (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).permanent := by
          rw [h0, h1, permanent_rankOneBorder_eq_cleared]
          ring
        linarith
      have hpos_fac : 0 < (Nat.factorial (m + 1) : ℝ) * a ^ m :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))) (pow_pos ha_pos m)
      exact le_of_mul_le_mul_left hfac hpos_fac

/-- Division form of `permanent_fromBlocks_psd_le` when the corner entry `a` is strictly
positive. -/
theorem permanent_fromBlocks_psd_div_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (a : ℝ)
    (hA : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).PosSemidef)
    (ha : 0 < a) :
    (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).permanent / a ≤
      (B + a⁻¹ • Matrix.vecMulVec x x).permanent :=
  (div_le_iff₀ ha).mpr (by
    simpa [mul_comm a] using permanent_fromBlocks_psd_le B x a hA)

/-- **Top-left pivot permanental Schur inequality for PSD matrices.** For any `d × d` real matrix
`B`, vector `x : Fin d → ℝ`, and scalar `a : ℝ`, if `[a, xᵀ; x, B]` is positive semidefinite, then
`per([a, xᵀ; x, B]) ≤ a * per(B + a⁻¹ • (x xᵀ))`. -/
theorem permanent_fromBlocks_topLeft_psd_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (a : ℝ)
    (hA : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a)
      (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B).PosSemidef) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a)
      (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B).permanent ≤
      a * (B + a⁻¹ • Matrix.vecMulVec x x).permanent := by
  have hA' : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).PosSemidef := by
    rw [← fromBlocks_topLeft_submatrix_sumComm]
    exact hA.submatrix (Equiv.sumComm (Fin d) (Fin 1))
  have hperm :
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a)
        (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B).permanent =
        (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
          (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ a)).permanent := by
    rw [← fromBlocks_topLeft_submatrix_sumComm]
    exact (permanent_submatrix_equiv (Equiv.sumComm (Fin d) (Fin 1)) _).symm
  rw [hperm]
  exact permanent_fromBlocks_psd_le B x a hA'

/-- Division form of `permanent_fromBlocks_topLeft_psd_le` when the top-left pivot `a` is
strictly positive. -/
theorem permanent_fromBlocks_topLeft_psd_div_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (a : ℝ)
    (hA : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a)
      (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B).PosSemidef)
    (ha : 0 < a) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a)
      (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B).permanent / a ≤
      (B + a⁻¹ • Matrix.vecMulVec x x).permanent :=
  (div_le_iff₀ ha).mpr (by
    simpa [mul_comm a] using permanent_fromBlocks_topLeft_psd_le B x a hA)

/-- Concrete non-vacuity witness for `permanent_fromBlocks_psd_le` with positive pivot `a = 3`,
nonzero coupling vector `x = (1, 2)`, and non-diagonal `2 × 2` Gram block `B = [[1, 1], [1, 2]]`. -/
theorem permanent_fromBlocks_psd_le_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 2 else 1
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ 3)
    A.PosSemidef ∧
      A.permanent = 19 ∧
      3 * (B + (3 : ℝ)⁻¹ • Matrix.vecMulVec x x).permanent = 65 / 3 ∧
      A.permanent ≤ 3 * (B + (3 : ℝ)⁻¹ • Matrix.vecMulVec x x).permanent := by
  intro B x A
  let V : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.of fun r c ↦ match c with
      | Sum.inl 0 => if r = 0 then 1 else 0
      | Sum.inl 1 => if r = 2 then 0 else 1
      | Sum.inr _ => 1
  have hA_eq : Vᴴ * V = A := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [V, A, B, x, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hA_psd : A.PosSemidef := hA_eq ▸ Matrix.posSemidef_conjTranspose_mul_self V
  have hB_perm : B.permanent = 3 := by
    rw [Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp [B]
    norm_num
  have hadj_x : dotProduct x (B.permAdj *ᵥ x) = 10 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.permAdj_fin_succ_apply,
      Matrix.permanent_unique, Matrix.submatrix_apply, Fin.default_eq_zero]
    have h0 : (0 : Fin 2).succAbove 0 = 1 := rfl
    have h1 : (1 : Fin 2).succAbove 0 = 0 := rfl
    simp [h0, h1, B, x]
    norm_num
  have hA_perm : A.permanent = 19 := by
    dsimp only [A]
    rw [permanent_rankOneBorder_eq_cleared, hB_perm, hadj_x]
    norm_num
  have hschur_perm : 3 * (B + (3 : ℝ)⁻¹ • Matrix.vecMulVec x x).permanent = 65 / 3 := by
    rw [Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp [B, x, Matrix.vecMulVec_apply]
    norm_num
  exact ⟨hA_psd, hA_perm, hschur_perm, permanent_fromBlocks_psd_le B x 3 hA_psd⟩

/-- Concrete singular non-vacuity witness for `permanent_fromBlocks_psd_le` with zero corner pivot
`a = 0`, nonzero `2 × 2` Gram block `B = [[2, 3], [3, 5]]`, and forced zero coupling `x = 0`. -/
theorem permanent_fromBlocks_psd_le_singular_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2
        | 0, 1 => 3
        | 1, 0 => 3
        | 1, 1 => 5
    let x : Fin 2 → ℝ := 0
    let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ 0)
    A.PosSemidef ∧
      B.permanent = 19 ∧
      A.permanent = 0 ∧
      0 * (B + (0 : ℝ)⁻¹ • Matrix.vecMulVec x x).permanent = 0 ∧
      A.permanent ≤ 0 * (B + (0 : ℝ)⁻¹ • Matrix.vecMulVec x x).permanent := by
  intro B x A
  let V : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.of fun r c ↦ match c with
      | Sum.inl 0 => 1
      | Sum.inl 1 => if r = 0 then 1 else 2
      | Sum.inr _ => 0
  have hA_eq : Vᴴ * V = A := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [V, A, B, x, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hA_psd : A.PosSemidef := hA_eq ▸ Matrix.posSemidef_conjTranspose_mul_self V
  have hB_perm : B.permanent = 19 := by
    rw [Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp [B]
    norm_num
  have hA_perm : A.permanent = 0 := by
    dsimp only [A]
    rw [permanent_rankOneBorder_eq_cleared]
    simp [x]
  exact ⟨hA_psd, hB_perm, hA_perm, by simp, permanent_fromBlocks_psd_le B x 0 hA_psd⟩

end PsdInequality

/-! ### 4. Schur-Step Positivity Preservation and `Fin (d + 1)` Pivoted Forms -/

section SchurStep

/-- **Schur-step PSD preservation (top-left pivot).** If `[a, xᵀ; x, B]` is positive
semidefinite, then the permanent-process update `B + a⁻¹ • (x xᵀ)` is positive semidefinite.
This holds unconditionally (even when `a = 0`, where `a⁻¹ = 0`). -/
theorem posSemidef_schur_step {n : Type*} [Finite n]
    (B : Matrix n n ℝ) (x : n → ℝ) (a : ℝ)
    (hA : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a)
      (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B).PosSemidef) :
    (B + a⁻¹ • Matrix.vecMulVec x x).PosSemidef := by
  have hB : B.PosSemidef := hA.submatrix Sum.inr
  have ha : 0 ≤ a := by
    simpa using hA.diag_nonneg (i := Sum.inl 0)
  have hxx : (Matrix.vecMulVec x x).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  exact hB.add (hxx.smul (inv_nonneg.mpr ha))

/-- **Schur-step PSD preservation (bottom-right pivot).** If `[B, x; xᵀ, a]` is positive
semidefinite, then `B + a⁻¹ • (x xᵀ)` is positive semidefinite. -/
theorem posSemidef_schur_step_bottomRight {n : Type*} [Finite n]
    (B : Matrix n n ℝ) (x : n → ℝ) (a : ℝ)
    (hA : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ : Fin 1 ↦ a)).PosSemidef) :
    (B + a⁻¹ • Matrix.vecMulVec x x).PosSemidef := by
  have hB : B.PosSemidef := hA.submatrix Sum.inl
  have ha : 0 ≤ a := by
    simpa using hA.diag_nonneg (i := Sum.inr 0)
  have hxx : (Matrix.vecMulVec x x).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  exact hB.add (hxx.smul (inv_nonneg.mpr ha))

private def finSuccSumEquiv (d : ℕ) : Fin 1 ⊕ Fin d ≃ Fin (d + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with z | i
    · obtain rfl := Fin.eq_zero z
      rfl
    · rfl
  right_inv k := by
    cases k using Fin.cases with
    | zero => rfl
    | succ i => rfl

private lemma submatrix_finSuccSumEquiv_eq {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hM : M.IsHermitian) :
    M.submatrix (finSuccSumEquiv d) (finSuccSumEquiv d) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ M 0 0)
        (Matrix.replicateRow (Fin 1) (fun i ↦ M i.succ 0))
        (Matrix.replicateCol (Fin 1) (fun i ↦ M i.succ 0))
        (M.submatrix Fin.succ Fin.succ) := by
  ext (i | i) (j | j)
  · obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    rfl
  · obtain rfl := Fin.eq_zero i
    have hsym : M 0 j.succ = M j.succ 0 := by
      simpa using congrFun (congrFun hM.eq j.succ) 0
    simp [finSuccSumEquiv, hsym]
  · obtain rfl := Fin.eq_zero j
    rfl
  · rfl

private lemma schur_step_matrix_eq_add_vecMulVec {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hM : M.IsHermitian) :
    (Matrix.of fun i j : Fin d ↦ M i.succ j.succ + (M i.succ 0 * M 0 j.succ) / M 0 0) =
      M.submatrix Fin.succ Fin.succ +
        (M 0 0)⁻¹ • Matrix.vecMulVec (fun i ↦ M i.succ 0) (fun i ↦ M i.succ 0) := by
  ext i j
  have hsym : M 0 j.succ = M j.succ 0 := by
    simpa using congrFun (congrFun hM.eq j.succ) 0
  simp [hsym, Matrix.vecMulVec_apply, div_eq_inv_mul]

/-- **Schur-step PSD preservation on `Fin (d + 1)`.** For any real positive semidefinite
`(d + 1) × (d + 1)` matrix `M`, the `d × d` permanent-process update
`M_{i+1, j+1} + M_{i+1, 0} * M_{0, j+1} / M_{0, 0}` is positive semidefinite. -/
theorem posSemidef_schur_step_fin_succ {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hM : M.PosSemidef) :
    (Matrix.of fun i j : Fin d ↦
      M i.succ j.succ + (M i.succ 0 * M 0 j.succ) / M 0 0).PosSemidef := by
  rw [schur_step_matrix_eq_add_vecMulVec M hM.isHermitian]
  refine posSemidef_schur_step (M.submatrix Fin.succ Fin.succ) (fun i ↦ M i.succ 0) (M 0 0) ?_
  rw [← submatrix_finSuccSumEquiv_eq M hM.isHermitian]
  exact hM.submatrix (finSuccSumEquiv d)

/-- **Permanental Schur inequality on `Fin (d + 1)`.** For any real positive semidefinite
`(d + 1) × (d + 1)` matrix `M`, `M.permanent` is bounded above by `M 0 0` times the permanent of
its `d × d` permanent-process Schur update. -/
theorem permanent_fin_succ_psd_le {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hM : M.PosSemidef) :
    M.permanent ≤ M 0 0 *
      (Matrix.of fun i j : Fin d ↦
        M i.succ j.succ + (M i.succ 0 * M 0 j.succ) / M 0 0).permanent := by
  rw [schur_step_matrix_eq_add_vecMulVec M hM.isHermitian,
    ← permanent_submatrix_equiv (finSuccSumEquiv d) M,
    submatrix_finSuccSumEquiv_eq M hM.isHermitian]
  refine permanent_fromBlocks_topLeft_psd_le (M.submatrix Fin.succ Fin.succ)
    (fun i ↦ M i.succ 0) (M 0 0) ?_
  rw [← submatrix_finSuccSumEquiv_eq M hM.isHermitian]
  exact hM.submatrix (finSuccSumEquiv d)

/-- Division form of `permanent_fin_succ_psd_le` when `0 < M 0 0`. -/
theorem permanent_fin_succ_psd_div_le {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hM : M.PosSemidef) (h0 : 0 < M 0 0) :
    M.permanent / M 0 0 ≤
      (Matrix.of fun i j : Fin d ↦
        M i.succ j.succ + (M i.succ 0 * M 0 j.succ) / M 0 0).permanent :=
  (div_le_iff₀ h0).mpr (by
    simpa [mul_comm (M 0 0)] using permanent_fin_succ_psd_le M hM)

end SchurStep

end Papers.arxiv_2509_08121
