module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu Gongopadhyay and Rahul Mondal, "Conjugate Reversibility in Complex Special Linear
Groups", arXiv:2506.15336, https://arxiv.org/abs/2506.15336. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2506_15336.SL4NormalForms

import PaperLib.LinearAlgebra.JordanNormalForm.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Degree-3 Minimal Polynomial Classification and Trace Criterion in `SL(4, ℂ)`

This module completes the formalization of Theorem `\label{CT}` (`main.tex` lines 169–201 and
685–855) of Krishnendu Gongopadhyay and Rahul Mondal, *Conjugate Reversibility in Complex Special
Linear Groups* (`arXiv:2506.15336`, `main.tex`) on top of
`Papers.arxiv_2506_15336.SL4NormalForms`. All declarations are isolated inside
`namespace Papers.arxiv_2506_15336`.

## Main declarations

- **Degree-`3` minimal polynomial normal-form classification (`A₁`, `A₂`, `A₃`)**:
  - `sl4_deg3_jordanBlocks_dichotomy`.
- **Theorem `\label{CT}` Part (3): Complete `c`-reversibility criterion (`deg(minpoly ℂ A) = 3`)**:
  - `sl4_isCReversible_of_minpoly_natDegree_eq_three_of_re_im_ne_zero` (part 3a: minimal
    polynomial degree `3` and trace neither real nor purely imaginary),
  - `sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_im_eq_zero` and
    `sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_re_eq_zero` (part 3b:
    unbounded trace sequence, minimal polynomial degree `3`, and real or purely imaginary trace),
  - `sl4_characterization_witnesses` (concrete `SL(4, ℂ)` witnesses).

## Source correspondence

- Section 1 & Section 4, Theorem `\label{CT}` (`lines 189–201, 738–855`):
  - Normal-form families `A₁`, `A₂`, `A₃` (`lines 738–766`): `sl4_deg3_jordanBlocks_dichotomy`.
  - Part (3)(a) (`lines 189, 738–766`):
    `sl4_isCReversible_of_minpoly_natDegree_eq_three_of_re_im_ne_zero`.
  - Part (3)(b) (`lines 191–199, 768–855`):
    `sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_im_eq_zero`,
    `sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_re_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_15336

open Polynomial Complex Matrix.SpecialLinearGroup
open scoped MatrixGroups Polynomial

/-! ### 1. Degree-3 minimal polynomial classification (`A₁`, `A₂`, `A₃`) -/

private lemma norm_eq_one_of_star_inv_eq_self' {z : ℂ} (hz : z ≠ 0) (h : (star z)⁻¹ = z) :
    ‖z‖ = 1 := by
  have h1 : z * star z = 1 := by nth_rw 1 [← h]; exact inv_mul_cancel₀ (star_ne_zero.mpr hz)
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have hsq : (‖z‖ : ℝ) ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg z]

private lemma star_inv_eq_self_of_norm_eq_one' {z : ℂ} (hn : ‖z‖ = 1) :
    (star z)⁻¹ = z := by
  have h1 : star z * z = 1 := by
    rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  exact (eq_inv_of_mul_eq_one_right h1).symm

private lemma star_inv_invol' (z : ℂ) : (star (star z)⁻¹)⁻¹ = z := by simp [star_inv₀]

private lemma fold_max_mem_of_ne_zero'' {s : Multiset ℕ} (hs : s ≠ 0) : s.fold max 0 ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.fold_cons_left]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · rcases le_total a (s.fold max 0) with h | h
      · rw [max_eq_right h]; exact Multiset.mem_cons_of_mem (ih hs0)
      · rw [max_eq_left h]; exact Multiset.mem_cons_self a s

private lemma le_fold_max_of_mem'' {s : Multiset ℕ} {m : ℕ} (hm : m ∈ s) : m ≤ s.fold max 0 := by
  induction s using Multiset.induction_on with
  | empty => simp at hm
  | cons a s ih =>
    rw [Multiset.fold_cons_left]
    rcases Multiset.mem_cons.mp hm with rfl | hms
    · exact le_max_left m _
    · exact (ih hms).trans (le_max_right a _)

private lemma multiset_eq_pair_one_of_sum_eq_two' {s : Multiset ℕ}
    (hpos : ∀ m ∈ s, 0 < m) (hmax : ∀ m ∈ s, m ≤ 1) (hsum : s.sum = 2) :
    s = {1, 1} := by
  induction s using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s₁ _ =>
    have ha : a = 1 := by
      have := hpos a (Multiset.mem_cons_self a s₁)
      have := hmax a (Multiset.mem_cons_self a s₁); omega
    rw [Multiset.sum_cons, ha] at hsum
    induction s₁ using Multiset.induction_on with
    | empty => simp at hsum
    | cons b s₂ _ =>
      have hb : b = 1 := by
        have := hpos b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b s₂))
        have := hmax b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b s₂)); omega
      rw [Multiset.sum_cons, hb] at hsum
      have hs₂0 : s₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        have := hpos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
        have := Multiset.le_sum_of_mem hx; omega
      rw [ha, hb, hs₂0, Multiset.cons_zero]; rfl

private lemma jordanPartitionAt_eq_singleton_of_fold_max_eq_sum' {f : Module.End ℂ (Fin 4 → ℂ)}
    {μ : ℂ} (hμ : f.HasEigenvalue μ)
    (heq : (Module.End.jordanPartitionAt f μ).fold max 0 = (Module.End.jordanPartitionAt f μ).sum) :
    Module.End.jordanPartitionAt f μ = {(Module.End.jordanPartitionAt f μ).fold max 0} := by
  have hne : Module.End.jordanPartitionAt f μ ≠ 0 := by
    rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]; exact hμ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (fold_max_mem_of_ne_zero'' hne)
  have heq' : (Module.End.jordanPartitionAt f μ).fold max 0 =
      (Module.End.jordanPartitionAt f μ).fold max 0 + t.sum := by
    calc (Module.End.jordanPartitionAt f μ).fold max 0 =
          (Module.End.jordanPartitionAt f μ).sum := heq
      _ = ((Module.End.jordanPartitionAt f μ).fold max 0 ::ₘ t).sum := by rw [← ht]
      _ = (Module.End.jordanPartitionAt f μ).fold max 0 + t.sum := Multiset.sum_cons _ _
  have ht0 : t = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
    have := Module.End.jordanPartitionAt_pos (ht ▸ Multiset.mem_cons_of_mem hx)
    have := Multiset.le_sum_of_mem hx; omega
  calc Module.End.jordanPartitionAt f μ = (Module.End.jordanPartitionAt f μ).fold max 0 ::ₘ t := ht
    _ = {(Module.End.jordanPartitionAt f μ).fold max 0} := by rw [ht0, Multiset.cons_zero]

private lemma mem_hasEigenvalue_finset_of_mem_roots' {M : Matrix (Fin 4) (Fin 4) ℂ} {μ : ℂ}
    (hμ : μ ∈ M.charpoly.roots) :
    μ ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset := by
  rw [(Module.End.finite_hasEigenvalue _).mem_toFinset, Set.mem_ofPred_eq,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  exact (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hμ

private lemma star_inv_mem_hasEigenvalue_finset' {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hrec : IsCReciprocal M.charpoly) {μ : ℂ}
    (hpos : 0 < M.charpoly.rootMultiplicity μ) :
    (star μ)⁻¹ ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset := by
  rw [(Module.End.finite_hasEigenvalue _).mem_toFinset, Set.mem_ofPred_eq,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  have hpos' : 0 < M.charpoly.rootMultiplicity (star μ)⁻¹ := by
    rw [← ((isCReciprocal_def M.charpoly).mp hrec).2.2 μ]; exact hpos
  exact (Polynomial.rootMultiplicity_pos'.mp hpos').2

private lemma charpoly_coeff_zero_sl4' (A : SL(4, ℂ)) :
    (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 0 = 1 := by
  have hdet := Matrix.det_eq_sign_charpoly_coeff (A : Matrix (Fin 4) (Fin 4) ℂ)
  rw [A.det_coe, Fintype.card_fin] at hdet
  norm_num at hdet
  exact hdet.symm

private lemma roots_X_sub_C_pow'' (a : ℂ) (m : ℕ) :
    ((X - C a) ^ m).roots = Multiset.replicate m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',
      Polynomial.roots_mul (((monic_X_sub_C a).mul ((monic_X_sub_C a).pow m)).ne_zero),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add, Multiset.replicate_succ]

private lemma coeff3_coeff2_of_charpoly_eq_four_roots {A : SL(4, ℂ)} {a b c d : ℂ}
    (h : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly =
      (X - C a) * (X - C b) * (X - C c) * (X - C d)) :
    charpolyCoeff3 A = a + b + c + d ∧
      charpolyCoeff2 A = a * b + a * c + a * d + b * c + b * d + c * d := by
  have hexp :
      (X - C a) * (X - C b) * (X - C c) * (X - C d) =
        X ^ 4 - C (a + b + c + d) * X ^ 3 +
          C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 -
          C (a * b * c + a * b * d + a * c * d + b * c * d) * X + C (a * b * c * d) := by
    simp only [map_add, map_mul]; ring
  rw [← h] at hexp
  refine ⟨?_, ?_⟩
  · have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 3) hexp
    rw [charpolyCoeff3_def]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc ⊢
    norm_num at hc; rw [hc]; ring
  · have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hexp
    rw [charpolyCoeff2_def]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc ⊢
    norm_num at hc; exact hc

/-- Any `A : SL(4, ℂ)` with `c`-reciprocal characteristic polynomial, unbounded trace sequence,
and degree-`3` minimal polynomial belongs to one of the three normal-form families `A₁`, `A₂`, or
`A₃`. -/
theorem sl4_deg3_jordanBlocks_dichotomy (A : SL(4, ℂ))
    (hrec : IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly)
    (hunb : ¬ HasBoundedTraceSeq A)
    (hdeg : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree = 3) :
    (∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) =
          {((r : ℂ), 2), (((r⁻¹ : ℝ) : ℂ), 1), (((r⁻¹ : ℝ) : ℂ), 1)}) ∨
      (∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) =
          {((r : ℂ) * Complex.I, 2), (((r⁻¹ : ℝ) : ℂ) * Complex.I, 1),
            (((r⁻¹ : ℝ) : ℂ) * Complex.I, 1)}) ∨
      (∃ (α : ℂ) (r : ℝ), ‖α‖ = 1 ∧ r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) =
          {(α, 1), (α, 1), ((r : ℂ) * star α, 1), (((r⁻¹ : ℝ) : ℂ) * star α, 1)}) := by
  classical
  let M : Matrix (Fin 4) (Fin 4) ℂ := (A : Matrix (Fin 4) (Fin 4) ℂ)
  let f : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' M
  let S := (Module.End.finite_hasEigenvalue f).toFinset
  have hsum_max : ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).fold max 0 = 3 := by
    change ∑ μ ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset,
      (Module.End.jordanPartitionAt (Matrix.toLin' M) μ).fold max 0 = 3
    rw [← minpoly_natDegree_eq_sum_fold_max M, hdeg]
  have hsum_tot : ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).sum = 4 :=
    sum_jordanPartitionAt_eq_four M
  have hpos_max : ∀ μ ∈ S, 1 ≤ (Module.End.jordanPartitionAt f μ).fold max 0 := fun μ hμ ↦
    Module.End.jordanPartitionAt_pos (fold_max_mem_of_ne_zero'' (by
      rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]
      exact (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hμ))
  have hcard_le3 : S.card ≤ 3 := by
    calc S.card = ∑ _μ ∈ S, 1 := by simp
      _ ≤ ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).fold max 0 := Finset.sum_le_sum hpos_max
      _ = 3 := hsum_max
  have hcard_ge2 : 2 ≤ S.card := by
    by_contra! hlt2
    have hcard1 : S.card = 1 := by
      have : 0 < S.card := by
        by_contra h0
        simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)] at hsum_tot
      omega
    obtain ⟨μ, hμS⟩ := Finset.card_eq_one.mp hcard1
    have hmult4 : M.charpoly.rootMultiplicity μ = 4 := by
      rw [hμS, Finset.sum_singleton,
        ← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt] at hsum_tot
      exact hsum_tot
    have hrtμ : M.charpoly.IsRoot μ :=
      (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).mp (by omega)
    have hμ_ne : μ ≠ 0 :=
      fun h0 ↦ ((isCReciprocal_def M.charpoly).mp hrec).2.1 (by rwa [h0] at hrtμ)
    have hinv_eq : (star μ)⁻¹ = μ := by
      by_contra hne
      have hmult_inv : M.charpoly.rootMultiplicity (star μ)⁻¹ = 4 := by
        rw [← ((isCReciprocal_def M.charpoly).mp hrec).2.2 μ, hmult4]
      have hsub : Multiset.replicate 4 μ + Multiset.replicate 4 (star μ)⁻¹ ≤ M.charpoly.roots := by
        rw [Multiset.le_iff_count]; intro x
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        rcases eq_or_ne x μ with rfl | hx1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Polynomial.count_roots, hmult4]
        · rcases eq_or_ne x (star μ)⁻¹ with rfl | hx2
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Polynomial.count_roots, hmult_inv]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hx1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hx2)]
            exact Nat.zero_le _
      have hc := Multiset.card_le_card hsub; simp at hc
      have hdeg4 : M.charpoly.roots.card ≤ 4 := (Polynomial.card_roots' M.charpoly).trans
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      omega
    refine hunb ((hasBoundedTraceSeq_iff_forall_root_norm_eq_one A).mpr fun ν hν ↦ ?_)
    have hνS : ν ∈ S := mem_hasEigenvalue_finset_of_mem_roots' hν
    rw [hμS, Finset.mem_singleton] at hνS; subst hνS
    exact norm_eq_one_of_star_inv_eq_self' hμ_ne hinv_eq
  rcases (by omega : S.card = 2 ∨ S.card = 3) with hcard2 | hcard3
  · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hcard2
    have := hpos_max x (hSxy ▸ Finset.mem_insert_self x {y})
    have := hpos_max y (hSxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [hSxy, Finset.sum_pair hxy] at hsum_max hsum_tot
    have hpair : ∃ α β : ℂ, α ≠ β ∧ S = {α, β} ∧
        (Module.End.jordanPartitionAt f α).fold max 0 = 2 ∧
        (Module.End.jordanPartitionAt f β).fold max 0 = 1 := by
      rcases (by omega :
          ((Module.End.jordanPartitionAt f x).fold max 0 = 2 ∧
            (Module.End.jordanPartitionAt f y).fold max 0 = 1) ∨
          ((Module.End.jordanPartitionAt f x).fold max 0 = 1 ∧
            (Module.End.jordanPartitionAt f y).fold max 0 = 2)) with ⟨hx2, hy1⟩ | ⟨hx1, hy2⟩
      · exact ⟨x, y, hxy, hSxy, hx2, hy1⟩
      · exact ⟨y, x, hxy.symm, by rw [hSxy, Finset.pair_comm], hy2, hx1⟩
    obtain ⟨α, β, hαβ, hSαβ, hmα, hmβ⟩ := hpair
    have hαS : α ∈ S := by rw [hSαβ]; simp
    have hβS : β ∈ S := by rw [hSαβ]; simp
    have hα_eig : Module.End.HasEigenvalue f α :=
      (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hαS
    have hβ_eig : Module.End.HasEigenvalue f β :=
      (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hβS
    have hsumα_ge2 : 2 ≤ (Module.End.jordanPartitionAt f α).sum := by
      rw [← hmα]; exact Multiset.le_sum_of_mem (fold_max_mem_of_ne_zero'' (by
        rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]; exact hα_eig))
    have hsumβ_ge1 : 1 ≤ (Module.End.jordanPartitionAt f β).sum := by
      rw [← hmβ]; exact Multiset.le_sum_of_mem (fold_max_mem_of_ne_zero'' (by
        rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]; exact hβ_eig))
    have hsumαβ : (Module.End.jordanPartitionAt f α).sum +
        (Module.End.jordanPartitionAt f β).sum = 4 := by
      have hsum_tot' : ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).sum = 4 :=
        sum_jordanPartitionAt_eq_four M
      rw [hSαβ, Finset.sum_pair hαβ] at hsum_tot'; exact hsum_tot'
    have hmultα : M.charpoly.rootMultiplicity α = (Module.End.jordanPartitionAt f α).sum :=
      rootMultiplicity_charpoly_eq_sum_jordanPartitionAt M α
    have hmultβ : M.charpoly.rootMultiplicity β = (Module.End.jordanPartitionAt f β).sum :=
      rootMultiplicity_charpoly_eq_sum_jordanPartitionAt M β
    have hposα : 0 < M.charpoly.rootMultiplicity α := by omega
    have hposβ : 0 < M.charpoly.rootMultiplicity β := by omega
    have hrtα : M.charpoly.IsRoot α :=
      (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).mp hposα
    have hrtβ : M.charpoly.IsRoot β :=
      (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).mp hposβ
    have hα_ne : α ≠ 0 :=
      fun h0 ↦ ((isCReciprocal_def M.charpoly).mp hrec).2.1 (by rwa [h0] at hrtα)
    have hβ_ne : β ≠ 0 :=
      fun h0 ↦ ((isCReciprocal_def M.charpoly).mp hrec).2.1 (by rwa [h0] at hrtβ)
    have hinv_α_mem : (star α)⁻¹ ∈ S := star_inv_mem_hasEigenvalue_finset' hrec hposα
    have hinv_β_mem : (star β)⁻¹ ∈ S := star_inv_mem_hasEigenvalue_finset' hrec hposβ
    have hsum_eq2 : (Module.End.jordanPartitionAt f α).sum = 2 ∧
        (Module.End.jordanPartitionAt f β).sum = 2 := by
      by_contra hne2
      have hne_mult : M.charpoly.rootMultiplicity α ≠ M.charpoly.rootMultiplicity β := by omega
      have hinvα : (star α)⁻¹ = α := by
        rw [hSαβ, Finset.mem_insert, Finset.mem_singleton] at hinv_α_mem
        rcases hinv_α_mem with h1 | h2
        · exact h1
        · exfalso; have hm := ((isCReciprocal_def M.charpoly).mp hrec).2.2 α
          rw [h2] at hm; exact hne_mult hm
      have hinvβ : (star β)⁻¹ = β := by
        rw [hSαβ, Finset.mem_insert, Finset.mem_singleton] at hinv_β_mem
        rcases hinv_β_mem with h1 | h2
        · exfalso; have hm := ((isCReciprocal_def M.charpoly).mp hrec).2.2 β
          rw [h1] at hm; exact hne_mult hm.symm
        · exact h2
      refine hunb ((hasBoundedTraceSeq_iff_forall_root_norm_eq_one A).mpr fun ν hν ↦ ?_)
      have hνS : ν ∈ S := mem_hasEigenvalue_finset_of_mem_roots' hν
      rw [hSαβ, Finset.mem_insert, Finset.mem_singleton] at hνS
      rcases hνS with rfl | rfl
      exacts [norm_eq_one_of_star_inv_eq_self' hα_ne hinvα,
        norm_eq_one_of_star_inv_eq_self' hβ_ne hinvβ]
    obtain ⟨hsumα2, hsumβ2⟩ := hsum_eq2
    have hpartα : Module.End.jordanPartitionAt f α = {2} := by
      have h := jordanPartitionAt_eq_singleton_of_fold_max_eq_sum' hα_eig (hmα.trans hsumα2.symm)
      rwa [hmα] at h
    have hpartβ : Module.End.jordanPartitionAt f β = {1, 1} :=
      multiset_eq_pair_one_of_sum_eq_two' (fun _ hm ↦ Module.End.jordanPartitionAt_pos hm)
        (fun m hm ↦ hmβ ▸ le_fold_max_of_mem'' hm) hsumβ2
    have hjb : Module.End.jordanBlocks f = {(α, 2), (β, 1), (β, 1)} := by
      rw [Module.End.jordanBlocks_def]
      change ∑ μ ∈ S, (f.jordanPartitionAt μ).map (μ, ·) = _
      rw [hSαβ, Finset.sum_pair hαβ, hpartα, hpartβ]
      simp only [Multiset.map_singleton, Multiset.map_cons,
        Multiset.singleton_add, Multiset.insert_eq_cons]
    have hinvα_eq_β : (star α)⁻¹ = β := by
      rw [hSαβ, Finset.mem_insert, Finset.mem_singleton] at hinv_α_mem
      rcases hinv_α_mem with h1 | h2
      · exfalso
        have hinvβ : (star β)⁻¹ = β := by
          rw [hSαβ, Finset.mem_insert, Finset.mem_singleton] at hinv_β_mem
          rcases hinv_β_mem with hb1 | hb2
          · exfalso; have hstar := congrArg (fun z : ℂ ↦ (star z)⁻¹) hb1
            rw [star_inv_invol', h1] at hstar; exact hαβ hstar.symm
          · exact hb2
        refine hunb ((hasBoundedTraceSeq_iff_forall_root_norm_eq_one A).mpr fun ν hν ↦ ?_)
        have hνS : ν ∈ S := mem_hasEigenvalue_finset_of_mem_roots' hν
        rw [hSαβ, Finset.mem_insert, Finset.mem_singleton] at hνS
        rcases hνS with rfl | rfl
        exacts [norm_eq_one_of_star_inv_eq_self' hα_ne h1,
          norm_eq_one_of_star_inv_eq_self' hβ_ne hinvβ]
      · exact h2
    have hdet1 : (α * β) ^ 2 = 1 := by
      have hchar : M.charpoly = (X - C α) ^ 2 * (X - C β) ^ 2 := by
        rw [← Matrix.charpoly_toLin',
          Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top f),
          hjb]
        simp [Multiset.insert_eq_cons, pow_two]
      have hev0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) hchar
      rw [← Polynomial.coeff_zero_eq_eval_zero, charpoly_coeff_zero_sl4' A] at hev0
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub] at hev0
      linear_combination -hev0
    rcases sq_eq_one_iff.mp hdet1 with hαβ1 | hαβ_neg1
    · left
      have h1 : α = star α := by
        have h2 := congrArg (· * star α) (hinvα_eq_β ▸ hαβ1 : α * (star α)⁻¹ = 1)
        rw [mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hα_ne), mul_one, one_mul] at h2
        exact h2
      have hα_im : α.im = 0 := Complex.conj_eq_iff_im.mp h1.symm
      let r : ℝ := α.re
      have hα_eq : α = (r : ℂ) := Complex.ext rfl (by simp [r, hα_im])
      have hr0 : r ≠ 0 := fun h0 ↦ hα_ne (by simp [hα_eq, h0])
      have hβ_eq : β = ((r⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_right (hα_eq ▸ hαβ1)
      refine ⟨r, hr0, fun hr1 ↦ hαβ (by simp [hα_eq, hβ_eq, hr1]),
        fun hrn1 ↦ hαβ (by simp [hα_eq, hβ_eq, hrn1]), ?_⟩
      simpa [hα_eq, hβ_eq] using hjb
    · right; left
      have hstarα : star α = -α := by
        have h2 := congrArg (· * star α) (hinvα_eq_β ▸ hαβ_neg1 : α * (star α)⁻¹ = -1)
        rw [mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hα_ne), mul_one, neg_one_mul] at h2
        exact neg_eq_iff_eq_neg.mp h2.symm
      have hα_re : α.re = 0 := by have hre := congrArg Complex.re hstarα; simp at hre; linarith
      let r : ℝ := α.im
      have hα_eq : α = (r : ℂ) * Complex.I := by apply Complex.ext <;> simp [hα_re, r]
      have hr0 : r ≠ 0 := fun h0 ↦ hα_ne (by simp [hα_eq, h0])
      have hβ_eq : β = ((r⁻¹ : ℝ) : ℂ) * Complex.I := by
        have h1 : ((r : ℂ) * Complex.I) * β = -1 := hα_eq ▸ hαβ_neg1
        have h2 := congrArg (fun z : ℂ ↦ (((r⁻¹ : ℝ) : ℂ) * Complex.I) * z) h1
        have hrr : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr0, Complex.ofReal_one]
        have hlhs : (((r⁻¹ : ℝ) : ℂ) * Complex.I) * (((r : ℂ) * Complex.I) * β) = -β := by
          calc (((r⁻¹ : ℝ) : ℂ) * Complex.I) * (((r : ℂ) * Complex.I) * β) =
                (((r⁻¹ : ℝ) : ℂ) * (r : ℂ)) * (Complex.I * Complex.I) * β := by ring
            _ = -β := by rw [hrr, Complex.I_mul_I]; ring
        rw [hlhs] at h2
        exact neg_inj.mp (by linear_combination h2)
      refine ⟨r, hr0, fun hr1 ↦ hαβ (by simp [hα_eq, hβ_eq, hr1]),
        fun hrn1 ↦ hαβ (by simp [hα_eq, hβ_eq, hrn1]), ?_⟩
      simpa [hα_eq, hβ_eq] using hjb
  · right; right
    obtain ⟨x, y, z, hxy, hxz, hyz, hSxyz⟩ := Finset.card_eq_three.mp hcard3
    have hxS : x ∈ S := by rw [hSxyz]; simp
    have hyS : y ∈ S := by rw [hSxyz]; simp
    have hzS : z ∈ S := by rw [hSxyz]; simp
    have := hpos_max x hxS; have := hpos_max y hyS; have := hpos_max z hzS
    rw [hSxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hsum_max hsum_tot
    have hmx1 : (Module.End.jordanPartitionAt f x).fold max 0 = 1 := by omega
    have hmy1 : (Module.End.jordanPartitionAt f y).fold max 0 = 1 := by omega
    have hmz1 : (Module.End.jordanPartitionAt f z).fold max 0 = 1 := by omega
    have hsx_ge : 1 ≤ (Module.End.jordanPartitionAt f x).sum := by
      rw [← hmx1]; exact Multiset.le_sum_of_mem (fold_max_mem_of_ne_zero'' (by
        rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]
        exact (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hxS))
    have hsy_ge : 1 ≤ (Module.End.jordanPartitionAt f y).sum := by
      rw [← hmy1]; exact Multiset.le_sum_of_mem (fold_max_mem_of_ne_zero'' (by
        rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]
        exact (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hyS))
    have hsz_ge : 1 ≤ (Module.End.jordanPartitionAt f z).sum := by
      rw [← hmz1]; exact Multiset.le_sum_of_mem (fold_max_mem_of_ne_zero'' (by
        rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]
        exact (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hzS))
    have htriple : ∃ α β γ : ℂ, α ≠ β ∧ α ≠ γ ∧ β ≠ γ ∧ S = {α, β, γ} ∧
        (Module.End.jordanPartitionAt f α).fold max 0 = 1 ∧
        (Module.End.jordanPartitionAt f α).sum = 2 ∧
        (Module.End.jordanPartitionAt f β).fold max 0 = 1 ∧
        (Module.End.jordanPartitionAt f β).sum = 1 ∧
        (Module.End.jordanPartitionAt f γ).fold max 0 = 1 ∧
        (Module.End.jordanPartitionAt f γ).sum = 1 := by
      rcases (by omega :
          ((Module.End.jordanPartitionAt f x).sum = 2 ∧
            (Module.End.jordanPartitionAt f y).sum = 1 ∧
            (Module.End.jordanPartitionAt f z).sum = 1) ∨
          ((Module.End.jordanPartitionAt f x).sum = 1 ∧
            (Module.End.jordanPartitionAt f y).sum = 2 ∧
            (Module.End.jordanPartitionAt f z).sum = 1) ∨
          ((Module.End.jordanPartitionAt f x).sum = 1 ∧
            (Module.End.jordanPartitionAt f y).sum = 1 ∧
            (Module.End.jordanPartitionAt f z).sum = 2)) with
        ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩
      · exact ⟨x, y, z, hxy, hxz, hyz, hSxyz, hmx1, hs1, hmy1, hs2, hmz1, hs3⟩
      · exact ⟨y, x, z, hxy.symm, hyz, hxz, by
          rw [hSxyz]; ext w; simp; tauto, hmy1, hs2, hmx1, hs1, hmz1, hs3⟩
      · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, by
          rw [hSxyz]; ext w; simp; tauto, hmz1, hs3, hmx1, hs1, hmy1, hs2⟩
    obtain ⟨α, β, γ, hαβ, hαγ, hβγ, hSαβγ, hmα, hsα, hmβ, hsβ, hmγ, hsγ⟩ := htriple
    have hαS : α ∈ S := by rw [hSαβγ]; simp
    have hβS : β ∈ S := by rw [hSαβγ]; simp
    have hγS : γ ∈ S := by rw [hSαβγ]; simp
    have hα_eig : Module.End.HasEigenvalue f α :=
      (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hαS
    have hβ_eig : Module.End.HasEigenvalue f β :=
      (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hβS
    have hγ_eig : Module.End.HasEigenvalue f γ :=
      (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hγS
    have hpartα : Module.End.jordanPartitionAt f α = {1, 1} :=
      multiset_eq_pair_one_of_sum_eq_two' (fun _ hm ↦ Module.End.jordanPartitionAt_pos hm)
        (fun m hm ↦ hmα ▸ le_fold_max_of_mem'' hm) hsα
    have hpartβ : Module.End.jordanPartitionAt f β = {1} := by
      have h := jordanPartitionAt_eq_singleton_of_fold_max_eq_sum' hβ_eig (hmβ.trans hsβ.symm)
      rwa [hmβ] at h
    have hpartγ : Module.End.jordanPartitionAt f γ = {1} := by
      have h := jordanPartitionAt_eq_singleton_of_fold_max_eq_sum' hγ_eig (hmγ.trans hsγ.symm)
      rwa [hmγ] at h
    have hjb : Module.End.jordanBlocks f = {(α, 1), (α, 1), (β, 1), (γ, 1)} := by
      rw [Module.End.jordanBlocks_def]
      change ∑ μ ∈ S, (f.jordanPartitionAt μ).map (μ, ·) = _
      rw [hSαβγ, Finset.sum_insert (by simp [hαβ, hαγ]),
        Finset.sum_pair hβγ, hpartα, hpartβ, hpartγ]
      simp only [Multiset.map_singleton, Multiset.map_cons,
        Multiset.singleton_add, Multiset.cons_add, Multiset.insert_eq_cons]
    have hmultα : M.charpoly.rootMultiplicity α = 2 := by
      rw [rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]; exact hsα
    have hmultβ : M.charpoly.rootMultiplicity β = 1 := by
      rw [rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]; exact hsβ
    have hmultγ : M.charpoly.rootMultiplicity γ = 1 := by
      rw [rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]; exact hsγ
    have hposα : 0 < M.charpoly.rootMultiplicity α := by omega
    have hposβ : 0 < M.charpoly.rootMultiplicity β := by omega
    have hposγ : 0 < M.charpoly.rootMultiplicity γ := by omega
    have hrtα : M.charpoly.IsRoot α :=
      (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).mp hposα
    have hrtβ : M.charpoly.IsRoot β :=
      (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).mp hposβ
    have hrtγ : M.charpoly.IsRoot γ :=
      (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).mp hposγ
    have hα_ne : α ≠ 0 :=
      fun h0 ↦ ((isCReciprocal_def M.charpoly).mp hrec).2.1 (by rwa [h0] at hrtα)
    have hβ_ne : β ≠ 0 :=
      fun h0 ↦ ((isCReciprocal_def M.charpoly).mp hrec).2.1 (by rwa [h0] at hrtβ)
    have hγ_ne : γ ≠ 0 :=
      fun h0 ↦ ((isCReciprocal_def M.charpoly).mp hrec).2.1 (by rwa [h0] at hrtγ)
    have hinvα_mem : (star α)⁻¹ ∈ S := star_inv_mem_hasEigenvalue_finset' hrec hposα
    have hinvα : (star α)⁻¹ = α := by
      rw [hSαβγ, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hinvα_mem
      have hm := ((isCReciprocal_def M.charpoly).mp hrec).2.2 α
      rcases hinvα_mem with h1 | h2 | h3
      · exact h1
      · rw [h2, hmultα, hmultβ] at hm; omega
      · rw [h3, hmultα, hmultγ] at hm; omega
    have hα_norm : ‖α‖ = 1 := norm_eq_one_of_star_inv_eq_self' hα_ne hinvα
    have hinvβ_mem : (star β)⁻¹ ∈ S := star_inv_mem_hasEigenvalue_finset' hrec hposβ
    have hinvγ_mem : (star γ)⁻¹ ∈ S := star_inv_mem_hasEigenvalue_finset' hrec hposγ
    have hinvβ_eq_γ : (star β)⁻¹ = γ := by
      rw [hSαβγ, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hinvβ_mem
      have hm := ((isCReciprocal_def M.charpoly).mp hrec).2.2 β
      rcases hinvβ_mem with h1 | h2 | h3
      · rw [h1, hmultβ, hmultα] at hm; omega
      · exfalso
        have hβ_norm : ‖β‖ = 1 := norm_eq_one_of_star_inv_eq_self' hβ_ne h2
        have hinvγ : (star γ)⁻¹ = γ := by
          rw [hSαβγ, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hinvγ_mem
          have hmγ' := ((isCReciprocal_def M.charpoly).mp hrec).2.2 γ
          rcases hinvγ_mem with hg1 | hg2 | hg3
          · rw [hg1, hmultγ, hmultα] at hmγ'; omega
          · exfalso; have hstar := congrArg (fun w : ℂ ↦ (star w)⁻¹) hg2
            rw [star_inv_invol', h2] at hstar; exact hβγ hstar.symm
          · exact hg3
        refine hunb ((hasBoundedTraceSeq_iff_forall_root_norm_eq_one A).mpr fun ν hν ↦ ?_)
        have hνS : ν ∈ S := mem_hasEigenvalue_finset_of_mem_roots' hν
        rw [hSαβγ, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hνS
        rcases hνS with rfl | rfl | rfl
        exacts [hα_norm, hβ_norm, norm_eq_one_of_star_inv_eq_self' hγ_ne hinvγ]
      · exact h3
    have hdet1 : α ^ 2 * β * γ = 1 := by
      have hchar : M.charpoly = (X - C α) ^ 2 * (X - C β) * (X - C γ) := by
        rw [← Matrix.charpoly_toLin',
          Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top f),
          hjb]
        simp [Multiset.insert_eq_cons, pow_two]; ring
      have hev0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) hchar
      rw [← Polynomial.coeff_zero_eq_eval_zero, charpoly_coeff_zero_sl4' A] at hev0
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub] at hev0
      linear_combination -hev0
    have hα_star : α * star α = 1 := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; simp
    have hreal_prod : star (β * α) = β * α := by
      have h1 : α ^ 2 * β = star β := by
        have h2 := congrArg (· * star β) hdet1
        rw [hinvβ_eq_γ.symm, mul_assoc (α ^ 2 * β), inv_mul_cancel₀ (star_ne_zero.mpr hβ_ne),
          mul_one, one_mul] at h2; exact h2
      have h3 := congrArg (· * star α) h1
      have hlhs3 : (α ^ 2 * β) * star α = β * α := by
        calc (α ^ 2 * β) * star α = (α * star α) * (β * α) := by ring
          _ = β * α := by rw [hα_star, one_mul]
      rw [hlhs3, ← star_mul, mul_comm α β] at h3; exact h3.symm
    have him_prod : (β * α).im = 0 := Complex.conj_eq_iff_im.mp hreal_prod
    let r : ℝ := (β * α).re
    have hβα_eq : β * α = (r : ℂ) := Complex.ext rfl (by simpa using him_prod)
    have hβ_eq : β = (r : ℂ) * star α := by
      calc β = (β * α) * star α := by rw [mul_assoc, hα_star, mul_one]
        _ = (r : ℂ) * star α := by rw [hβα_eq]
    have hr0 : r ≠ 0 := fun h0 ↦ hβ_ne (by simp [hβ_eq, h0])
    have hα_inv : α⁻¹ = star α := calc
      α⁻¹ = ((star α)⁻¹)⁻¹ := by rw [hinvα]
      _ = star α := inv_inv _
    have hγ_eq : γ = ((r⁻¹ : ℝ) : ℂ) * star α := by
      calc γ = (star β)⁻¹ := hinvβ_eq_γ.symm
        _ = (star ((r : ℂ) * star α))⁻¹ := by rw [hβ_eq]
        _ = (α * star (r : ℂ))⁻¹ := by rw [star_mul, star_star]
        _ = α⁻¹ * (star (r : ℂ))⁻¹ := mul_inv _ _
        _ = ((r⁻¹ : ℝ) : ℂ) * star α := by
          rw [hα_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv, mul_comm]
    refine ⟨α, r, hα_norm, hr0,
      fun hr1 ↦ hβγ (by simp [hβ_eq, hγ_eq, hr1]),
      fun hrn1 ↦ hβγ (by simp [hβ_eq, hγ_eq, hrn1]), ?_⟩
    simpa [hβ_eq, hγ_eq] using hjb

private lemma familyA1_properties {A : SL(4, ℂ)} {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hjb : Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) =
      {((r : ℂ), 2), (((r⁻¹ : ℝ) : ℂ), 1), (((r⁻¹ : ℝ) : ℂ), 1)}) :
    ¬ IsCReversible A ∧
      (A : Matrix (Fin 4) (Fin 4) ℂ).trace.im = 0 ∧
      (A : Matrix (Fin 4) (Fin 4) ℂ).trace.re ≠ 0 ∧
      charpolyCoeff2 A = charpolyCoeff3 A ^ 2 / 4 + 2 := by
  have hne_inv : (r : ℂ) ≠ ((r⁻¹ : ℝ) : ℂ) := fun heq ↦ by
    have hreq : r = r⁻¹ := Complex.ofReal_injective heq
    have hsq : r ^ 2 = 1 := by calc r ^ 2 = r * r := sq r
      _ = r * r⁻¹ := by nth_rw 2 [hreq]
      _ = 1 := mul_inv_cancel₀ hr0
    rcases sq_eq_one_iff.mp hsq with h1 | hn1; exacts [hr1 h1, hrn1 hn1]
  have hstar_r : (star (r : ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]
  have hstar_rinv : (star (((r⁻¹ : ℝ) : ℂ)))⁻¹ = (r : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv, inv_inv]
  have hnrev : ¬ IsCReversible A := by
    rw [isCReversible_iff_jordanBlocks_map]
    change (Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ))).map
        (fun p : ℂ × ℕ ↦ ((star p.1)⁻¹, p.2)) ≠
      Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ))
    rw [hjb]; intro heq
    have hc := congrArg (fun m : Multiset (ℂ × ℕ) ↦ m.count ((r : ℂ), 2)) heq
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_singleton, hstar_r, hstar_rinv] at hc
    simp only [Multiset.count_cons, Multiset.count_singleton, Prod.mk.injEq, and_true,
      ↓reduceIte, hne_inv] at hc; omega
  have hchar : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly =
      (X - C (r : ℂ)) * (X - C (r : ℂ)) * (X - C ((r⁻¹ : ℝ) : ℂ)) *
        (X - C ((r⁻¹ : ℝ) : ℂ)) := by
    rw [← Matrix.charpoly_toLin',
      Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top _), hjb]
    simp [Multiset.insert_eq_cons, pow_two]; ring
  obtain ⟨hc3, hc2⟩ := coeff3_coeff2_of_charpoly_eq_four_roots hchar
  have hc3_tr : (A : Matrix (Fin 4) (Fin 4) ℂ).trace = (2 * (r + r⁻¹) : ℝ) := by
    rw [← charpolyCoeff3_eq_trace, hc3]; push_cast; ring
  refine ⟨hnrev, by rw [hc3_tr]; simp, ?_, ?_⟩
  · rw [hc3_tr, Complex.ofReal_re]; intro h0
    have hmul := congrArg (· * r) (show r + r⁻¹ = 0 by linarith)
    simp only [add_mul, zero_mul, inv_mul_cancel₀ hr0] at hmul; nlinarith [sq_nonneg r]
  · rw [hc2, hc3, Complex.ofReal_inv]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    field_simp [hrC]; ring

private lemma familyA2_properties {A : SL(4, ℂ)} {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hjb : Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) =
      {((r : ℂ) * Complex.I, 2), (((r⁻¹ : ℝ) : ℂ) * Complex.I, 1),
        (((r⁻¹ : ℝ) : ℂ) * Complex.I, 1)}) :
    ¬ IsCReversible A ∧
      (A : Matrix (Fin 4) (Fin 4) ℂ).trace.re = 0 ∧
      (A : Matrix (Fin 4) (Fin 4) ℂ).trace.im ≠ 0 ∧
      charpolyCoeff2 A = charpolyCoeff3 A ^ 2 / 4 - 2 := by
  have hne_inv : (r : ℂ) * Complex.I ≠ ((r⁻¹ : ℝ) : ℂ) * Complex.I := fun heq ↦ by
    have hreq : r = r⁻¹ := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero heq)
    have hsq : r ^ 2 = 1 := by calc r ^ 2 = r * r := sq r
      _ = r * r⁻¹ := by nth_rw 2 [hreq]
      _ = 1 := mul_inv_cancel₀ hr0
    rcases sq_eq_one_iff.mp hsq with h1 | hn1; exacts [hr1 h1, hrn1 hn1]
  have hstar_rI : (star ((r : ℂ) * Complex.I))⁻¹ = ((r⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, mul_inv,
      ← Complex.ofReal_inv, inv_neg, inv_I, neg_neg, mul_comm]
  have hstar_rinvI : (star (((r⁻¹ : ℝ) : ℂ) * Complex.I))⁻¹ = (r : ℂ) * Complex.I := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, mul_inv,
      ← Complex.ofReal_inv, inv_inv, inv_neg, inv_I, neg_neg, mul_comm]
  have hnrev : ¬ IsCReversible A := by
    rw [isCReversible_iff_jordanBlocks_map]
    change (Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ))).map
        (fun p : ℂ × ℕ ↦ ((star p.1)⁻¹, p.2)) ≠
      Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ))
    rw [hjb]; intro heq
    have hc := congrArg (fun m : Multiset (ℂ × ℕ) ↦ m.count ((r : ℂ) * Complex.I, 2)) heq
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_singleton, hstar_rI, hstar_rinvI] at hc
    simp only [Multiset.count_cons, Multiset.count_singleton, Prod.mk.injEq, and_true,
      ↓reduceIte, hne_inv] at hc; omega
  have hchar : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly =
      (X - C ((r : ℂ) * Complex.I)) * (X - C ((r : ℂ) * Complex.I)) *
        (X - C (((r⁻¹ : ℝ) : ℂ) * Complex.I)) * (X - C (((r⁻¹ : ℝ) : ℂ) * Complex.I)) := by
    rw [← Matrix.charpoly_toLin',
      Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top _), hjb]
    simp [Multiset.insert_eq_cons, pow_two]; ring
  obtain ⟨hc3, hc2⟩ := coeff3_coeff2_of_charpoly_eq_four_roots hchar
  have hc3_tr : (A : Matrix (Fin 4) (Fin 4) ℂ).trace = ((2 * (r + r⁻¹) : ℝ) : ℂ) * Complex.I := by
    rw [← charpolyCoeff3_eq_trace, hc3]; push_cast; ring
  refine ⟨hnrev, by rw [hc3_tr]; simp, ?_, ?_⟩
  · rw [hc3_tr]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]; intro h0
    have hmul := congrArg (· * r) (show r + r⁻¹ = 0 by linarith)
    simp only [add_mul, zero_mul, inv_mul_cancel₀ hr0] at hmul; nlinarith [sq_nonneg r]
  · rw [hc2, hc3, Complex.ofReal_inv]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    field_simp [hrC]
    rw [Complex.I_sq]; ring

private lemma familyA3_properties {A : SL(4, ℂ)} {α : ℂ} {r : ℝ}
    (hα : ‖α‖ = 1) (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hjb : Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) =
      {(α, 1), (α, 1), ((r : ℂ) * star α, 1), (((r⁻¹ : ℝ) : ℂ) * star α, 1)}) :
    IsCReversible A ∧
      ((A : Matrix (Fin 4) (Fin 4) ℂ).trace.im = 0 →
        charpolyCoeff2 A ≠ charpolyCoeff3 A ^ 2 / 4 + 2) ∧
      ((A : Matrix (Fin 4) (Fin 4) ℂ).trace.re = 0 →
        charpolyCoeff2 A ≠ charpolyCoeff3 A ^ 2 / 4 - 2) := by
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hα; norm_num at hα
  have hinvα : (star α)⁻¹ = α := star_inv_eq_self_of_norm_eq_one' hα
  have hα_inv : α⁻¹ = star α := calc
    α⁻¹ = ((star α)⁻¹)⁻¹ := by rw [hinvα]
    _ = star α := inv_inv _
  have hrev : IsCReversible A := by
    rw [isCReversible_iff_jordanBlocks_map]
    have hinv1 : (star ((r : ℂ) * star α))⁻¹ = ((r⁻¹ : ℝ) : ℂ) * star α := by
      rw [star_mul, star_star, mul_inv, hα_inv, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_inv, mul_comm]
    have hinv2 : (star (((r⁻¹ : ℝ) : ℂ) * star α))⁻¹ = (r : ℂ) * star α := by
      rw [star_mul, star_star, mul_inv, hα_inv, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_inv, inv_inv, mul_comm]
    rw [hjb, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
      hinvα, hinv1, hinv2]
    dsimp only
    congr 2
    exact Multiset.pair_comm _ _
  have hchar : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly =
      (X - C α) * (X - C α) * (X - C ((r : ℂ) * star α)) *
        (X - C (((r⁻¹ : ℝ) : ℂ) * star α)) := by
    rw [← Matrix.charpoly_toLin',
      Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top _), hjb]
    simp [Multiset.insert_eq_cons]; ring
  obtain ⟨hc3, hc2⟩ := coeff3_coeff2_of_charpoly_eq_four_roots hchar
  let s : ℝ := r + r⁻¹
  have hs_ne2 : s ≠ 2 := fun hs2 ↦ by
    have hmul := congrArg (· * r) hs2; simp only [s, add_mul, inv_mul_cancel₀ hr0] at hmul
    exact hr1 (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hmul : (r - 1) ^ 2 = 0)))
  have hs_nen2 : s ≠ -2 := fun hsn2 ↦ by
    have hmul := congrArg (· * r) hsn2; simp only [s, add_mul, inv_mul_cancel₀ hr0] at hmul
    exact hrn1 (eq_neg_of_add_eq_zero_left
      (sq_eq_zero_iff.mp (by linear_combination hmul : (r + 1) ^ 2 = 0)))
  have hα_star : α * star α = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]; simp
  have hrr : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr0, Complex.ofReal_one]
  have hc3_s : charpolyCoeff3 A = 2 * α + (s : ℂ) * star α := by
    rw [hc3]; simp only [s, Complex.ofReal_add]; ring
  have hc2_s : charpolyCoeff2 A = α ^ 2 + 2 * (s : ℂ) + (star α) ^ 2 := by
    rw [hc2]; have h1 : (r : ℂ) + ((r⁻¹ : ℝ) : ℂ) = (s : ℂ) := by simp [s]
    linear_combination 2 * α * star α * h1 + 2 * (s : ℂ) * hα_star + (star α) ^ 2 * hrr
  have hα_sq_norm : α.re ^ 2 + α.im ^ 2 = 1 := by
    have h1 := congrArg Complex.re hα_star; simp [Complex.mul_re] at h1
    nlinarith [sq α.re, sq α.im]
  refine ⟨hrev, fun him ↦ ?_, fun hre ↦ ?_⟩
  · have him_eq : (2 - s) * α.im = 0 := by
      have h1 := congrArg Complex.im hc3_s; rw [charpolyCoeff3_eq_trace, him] at h1; simp at h1
      linarith
    have hα_im : α.im = 0 := (mul_eq_zero.mp him_eq).resolve_left (sub_ne_zero.mpr (Ne.symm hs_ne2))
    rcases sq_eq_one_iff.mp (by nlinarith : α.re ^ 2 = 1) with hre1 | hren1
    · have hα_eq : α = 1 := Complex.ext hre1 (by simpa using hα_im)
      intro hbad; rw [hc2_s, hc3_s, hα_eq, star_one] at hbad
      have hs_eq : ((s - 2 : ℝ) : ℂ) ^ 2 = 0 := by push_cast; linear_combination -4 * hbad
      exact hs_ne2 (sub_eq_zero.mp (Complex.ofReal_injective (sq_eq_zero_iff.mp hs_eq)))
    · have hα_eq : α = -1 := Complex.ext hren1 (by simpa using hα_im)
      intro hbad; rw [hc2_s, hc3_s, hα_eq, star_neg, star_one] at hbad
      have hs_eq : ((s - 2 : ℝ) : ℂ) ^ 2 = 0 := by push_cast; linear_combination -4 * hbad
      exact hs_ne2 (sub_eq_zero.mp (Complex.ofReal_injective (sq_eq_zero_iff.mp hs_eq)))
  · have hre_eq : (2 + s) * α.re = 0 := by
      have h1 := congrArg Complex.re hc3_s; rw [charpolyCoeff3_eq_trace, hre] at h1; simp at h1
      linarith
    have hα_re : α.re = 0 := (mul_eq_zero.mp hre_eq).resolve_left (fun h0 ↦ hs_nen2 (by linarith))
    rcases sq_eq_one_iff.mp (by nlinarith : α.im ^ 2 = 1) with him1 | himn1
    · have hα_eq : α = Complex.I := Complex.ext (by simpa using hα_re) him1
      intro hbad; rw [hc2_s, hc3_s, hα_eq, Complex.star_def, Complex.conj_I] at hbad
      have hs_eq : ((s + 2 : ℝ) : ℂ) ^ 2 = 0 := by
        push_cast
        linear_combination 4 * hbad + (-4 - 4 * (s : ℂ) + (s : ℂ) ^ 2) * Complex.I_sq
      exact hs_nen2
        (eq_neg_of_add_eq_zero_left (Complex.ofReal_injective (sq_eq_zero_iff.mp hs_eq)))
    · have hα_eq : α = -Complex.I := Complex.ext (by simpa using hα_re) himn1
      intro hbad
      rw [hc2_s, hc3_s, hα_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at hbad
      have hs_eq : ((s + 2 : ℝ) : ℂ) ^ 2 = 0 := by
        push_cast
        linear_combination 4 * hbad + (-4 - 4 * (s : ℂ) + (s : ℂ) ^ 2) * Complex.I_sq
      exact hs_nen2
        (eq_neg_of_add_eq_zero_left (Complex.ofReal_injective (sq_eq_zero_iff.mp hs_eq)))

/-! ### 2. Theorem `\label{CT}` (3)(a) and (3)(b) -/

/-- **Theorem `\label{CT}` (3)(a)** (`main.tex` lines 189, 738–766): if `c₃ = star c₁`,
`c₂ ∈ ℝ`, `deg(minpoly ℂ A) = 3`, and `tr(A) = x + i y` with `x ≠ 0` and `y ≠ 0`, then
`A : SL(4, ℂ)` is `c`-reversible. -/
theorem sl4_isCReversible_of_minpoly_natDegree_eq_three_of_re_im_ne_zero (A : SL(4, ℂ))
    (hc31 : charpolyCoeff3 A = star (charpolyCoeff1 A))
    (hc2 : (charpolyCoeff2 A).im = 0)
    (hdeg : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree = 3)
    (hre : (A : Matrix (Fin 4) (Fin 4) ℂ).trace.re ≠ 0)
    (him : (A : Matrix (Fin 4) (Fin 4) ℂ).trace.im ≠ 0) :
    IsCReversible A := by
  by_cases hbdd : HasBoundedTraceSeq A
  · exact sl4_isCReversible_of_hasBoundedTraceSeq A hc31 hc2 hbdd
  · have hrec : IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly :=
      (sl4_charpoly_isCReciprocal_iff A).mpr ⟨hc31, hc2⟩
    rcases sl4_deg3_jordanBlocks_dichotomy A hrec hbdd hdeg with
      ⟨r, hr0, hr1, hrn1, hjb1⟩ | ⟨r, hr0, hr1, hrn1, hjb2⟩ | ⟨α, r, hα, hr0, hr1, hrn1, hjb3⟩
    · exact absurd (familyA1_properties hr0 hr1 hrn1 hjb1).2.1 him
    · exact absurd (familyA2_properties hr0 hr1 hrn1 hjb2).2.1 hre
    · exact (familyA3_properties hα hr0 hr1 hrn1 hjb3).1

/-- **Theorem `\label{CT}` (3)(b), real-trace case** (`main.tex` lines 191–194, 768–834):
if `c₃ = star c₁`, `c₂ ∈ ℝ`, the trace sequence is unbounded, `deg(minpoly ℂ A) = 3`, and
`tr(A) ∈ ℝ`, then `A : SL(4, ℂ)` is `c`-reversible if and only if `c₂ ≠ c₃ ^ 2 / 4 + 2`. -/
theorem sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_im_eq_zero (A : SL(4, ℂ))
    (hc31 : charpolyCoeff3 A = star (charpolyCoeff1 A))
    (hc2 : (charpolyCoeff2 A).im = 0)
    (hunb : ¬ HasBoundedTraceSeq A)
    (hdeg : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree = 3)
    (him : (A : Matrix (Fin 4) (Fin 4) ℂ).trace.im = 0) :
    IsCReversible A ↔ charpolyCoeff2 A ≠ charpolyCoeff3 A ^ 2 / 4 + 2 := by
  have hrec : IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly :=
    (sl4_charpoly_isCReciprocal_iff A).mpr ⟨hc31, hc2⟩
  rcases sl4_deg3_jordanBlocks_dichotomy A hrec hunb hdeg with
    ⟨r, hr0, hr1, hrn1, hjb1⟩ | ⟨r, hr0, hr1, hrn1, hjb2⟩ | ⟨α, r, hα, hr0, hr1, hrn1, hjb3⟩
  · obtain ⟨hnrev, -, -, hc2_eq⟩ := familyA1_properties hr0 hr1 hrn1 hjb1
    exact ⟨fun h ↦ absurd h hnrev, fun hne ↦ absurd hc2_eq hne⟩
  · exact absurd him (familyA2_properties hr0 hr1 hrn1 hjb2).2.2.1
  · obtain ⟨hrev, hne_c2, -⟩ := familyA3_properties hα hr0 hr1 hrn1 hjb3
    exact ⟨fun _ ↦ hne_c2 him, fun _ ↦ hrev⟩

/-- **Theorem `\label{CT}` (3)(b), purely-imaginary-trace case** (`main.tex` lines 195–198,
768–854): if `c₃ = star c₁`, `c₂ ∈ ℝ`, the trace sequence is unbounded,
`deg(minpoly ℂ A) = 3`, and `tr(A) ∈ iℝ`, then `A : SL(4, ℂ)` is `c`-reversible if and only if
`c₂ ≠ c₃ ^ 2 / 4 - 2`. -/
theorem sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_re_eq_zero (A : SL(4, ℂ))
    (hc31 : charpolyCoeff3 A = star (charpolyCoeff1 A))
    (hc2 : (charpolyCoeff2 A).im = 0)
    (hunb : ¬ HasBoundedTraceSeq A)
    (hdeg : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree = 3)
    (hre : (A : Matrix (Fin 4) (Fin 4) ℂ).trace.re = 0) :
    IsCReversible A ↔ charpolyCoeff2 A ≠ charpolyCoeff3 A ^ 2 / 4 - 2 := by
  have hrec : IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly :=
    (sl4_charpoly_isCReciprocal_iff A).mpr ⟨hc31, hc2⟩
  rcases sl4_deg3_jordanBlocks_dichotomy A hrec hunb hdeg with
    ⟨r, hr0, hr1, hrn1, hjb1⟩ | ⟨r, hr0, hr1, hrn1, hjb2⟩ | ⟨α, r, hα, hr0, hr1, hrn1, hjb3⟩
  · exact absurd hre (familyA1_properties hr0 hr1 hrn1 hjb1).2.2.1
  · obtain ⟨hnrev, -, -, hc2_eq⟩ := familyA2_properties hr0 hr1 hrn1 hjb2
    exact ⟨fun h ↦ absurd h hnrev, fun hne ↦ absurd hc2_eq hne⟩
  · obtain ⟨hrev, -, hne_c2⟩ := familyA3_properties hα hr0 hr1 hrn1 hjb3
    exact ⟨fun _ ↦ hne_c2 hre, fun _ ↦ hrev⟩

/-! ### 3. Concrete `SL(4, ℂ)` witnesses for Theorem `\label{CT}` -/

/-- Concrete `SL(4, ℂ)` witnesses realizing `A₁` (non-`c`-reversible with real trace),
`A₂` (non-`c`-reversible with purely imaginary trace), `A₃` (`c`-reversible with real trace and
degree-3 minimal polynomial), and the bounded-trace parabolic `J₃(1) ⊕ J₁(1)`. -/
theorem sl4_characterization_witnesses :
    let A₁ : SL(4, ℂ) := sl4FromBlocks [((2 : ℂ), 2), (2⁻¹, 1), (2⁻¹, 1)] (by decide) (by norm_num)
    let A₂ : SL(4, ℂ) :=
      sl4FromBlocks [((2 : ℂ) * Complex.I, 2), ((2⁻¹ : ℂ) * Complex.I, 1),
        ((2⁻¹ : ℂ) * Complex.I, 1)] (by decide) (by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
          have hI4 : Complex.I ^ 2 * (Complex.I * Complex.I) = 1 := by
            rw [Complex.I_sq, Complex.I_mul_I]; norm_num
          linear_combination (1 : ℂ) * hI4)
    let A₃ : SL(4, ℂ) := sl4FromBlocks [(1, 1), (1, 1), (2, 1), (2⁻¹, 1)] (by decide) (by norm_num)
    let P : SL(4, ℂ) := sl4FromBlocks [(1, 3), (1, 1)] (by decide) (by norm_num)
    ¬ IsCReversible A₁ ∧ charpolyCoeff2 A₁ = charpolyCoeff3 A₁ ^ 2 / 4 + 2 ∧
      ¬ IsCReversible A₂ ∧ charpolyCoeff2 A₂ = charpolyCoeff3 A₂ ^ 2 / 4 - 2 ∧
      IsCReversible A₃ ∧ charpolyCoeff2 A₃ ≠ charpolyCoeff3 A₃ ^ 2 / 4 + 2 ∧
      HasBoundedTraceSeq P ∧ IsCReversible P ∧ charpolyCoeff2 P = charpolyCoeff3 P ^ 2 / 4 + 2 := by
  intro A₁ A₂ A₃ P
  have hjb₁ : Module.End.jordanBlocks (Matrix.toLin' (A₁ : Matrix (Fin 4) (Fin 4) ℂ)) =
      {((2 : ℂ), 2), (2⁻¹, 1), (2⁻¹, 1)} :=
    jordanBlocks_sl4FromBlocks [((2 : ℂ), 2), (2⁻¹, 1), (2⁻¹, 1)]
      (by decide) (by norm_num) (by decide)
  have hjb₂ : Module.End.jordanBlocks (Matrix.toLin' (A₂ : Matrix (Fin 4) (Fin 4) ℂ)) =
      {((2 : ℂ) * Complex.I, 2), ((2⁻¹ : ℂ) * Complex.I, 1), ((2⁻¹ : ℂ) * Complex.I, 1)} :=
    jordanBlocks_sl4FromBlocks
      [((2 : ℂ) * Complex.I, 2), ((2⁻¹ : ℂ) * Complex.I, 1), ((2⁻¹ : ℂ) * Complex.I, 1)]
      (by decide) (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        have hI4 : Complex.I ^ 2 * (Complex.I * Complex.I) = 1 := by
          rw [Complex.I_sq, Complex.I_mul_I]; norm_num
        linear_combination (1 : ℂ) * hI4) (by decide)
  have hjb₃ : Module.End.jordanBlocks (Matrix.toLin' (A₃ : Matrix (Fin 4) (Fin 4) ℂ)) =
      {(1, 1), (1, 1), (2, 1), (2⁻¹, 1)} :=
    jordanBlocks_sl4FromBlocks [(1, 1), (1, 1), (2, 1), (2⁻¹, 1)]
      (by decide) (by norm_num) (by decide)
  have hjbP : Module.End.jordanBlocks (Matrix.toLin' (P : Matrix (Fin 4) (Fin 4) ℂ)) =
      {(1, 3), (1, 1)} :=
    jordanBlocks_sl4FromBlocks [(1, 3), (1, 1)] (by decide) (by norm_num) (by decide)
  obtain ⟨hnrev₁, -, -, hc2₁⟩ := familyA1_properties (A := A₁) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by simpa [Complex.ofReal_inv] using hjb₁)
  obtain ⟨hnrev₂, -, -, hc2₂⟩ := familyA2_properties (A := A₂) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by simpa [Complex.ofReal_inv] using hjb₂)
  obtain ⟨hrev₃, hne₃, -⟩ := familyA3_properties (A := A₃) (α := 1) (r := 2) (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by simpa [Complex.ofReal_inv] using hjb₃)
  have him₃ : (A₃ : Matrix (Fin 4) (Fin 4) ℂ).trace.im = 0 := by
    have hchar₃ : (A₃ : Matrix (Fin 4) (Fin 4) ℂ).charpoly =
        (X - C (1 : ℂ)) * (X - C (1 : ℂ)) * (X - C (2 : ℂ)) * (X - C (2⁻¹ : ℂ)) := by
      rw [← Matrix.charpoly_toLin',
        Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top _), hjb₃]
      simp [Multiset.insert_eq_cons]; ring
    have hc3 := (coeff3_coeff2_of_charpoly_eq_four_roots hchar₃).1
    rw [charpolyCoeff3_eq_trace] at hc3; rw [hc3]; simp
  have hcharP : (P : Matrix (Fin 4) (Fin 4) ℂ).charpoly = (X - C (1 : ℂ)) ^ 4 := by
    rw [← Matrix.charpoly_toLin',
      Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top _), hjbP]
    simp [Multiset.insert_eq_cons]; ring
  have hbddP : HasBoundedTraceSeq P := by
    rw [hasBoundedTraceSeq_iff_forall_root_norm_eq_one]
    intro μ hμ
    rw [hcharP, roots_X_sub_C_pow'', Multiset.mem_replicate] at hμ; rw [hμ.2, norm_one]
  have hrevP : IsCReversible P := by
    rw [isCReversible_iff_jordanBlocks_map, hjbP]; simp
  have hc2P : charpolyCoeff2 P = charpolyCoeff3 P ^ 2 / 4 + 2 := by
    have hcharP' : (P : Matrix (Fin 4) (Fin 4) ℂ).charpoly =
        (X - C (1 : ℂ)) * (X - C (1 : ℂ)) * (X - C (1 : ℂ)) * (X - C (1 : ℂ)) := by
      rw [hcharP]; ring
    obtain ⟨hc3, hc2⟩ := coeff3_coeff2_of_charpoly_eq_four_roots hcharP'
    rw [hc3, hc2]; norm_num
  exact ⟨hnrev₁, hc2₁, hnrev₂, hc2₂, hrev₃, hne₃ him₃, hbddP, hrevP, hc2P⟩

end Papers.arxiv_2506_15336
