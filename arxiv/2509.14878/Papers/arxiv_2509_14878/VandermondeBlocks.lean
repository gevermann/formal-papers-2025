module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Four classes
   of LCD codes from (*)-(L,P)-twisted generalized Reed-Solomon codes", arXiv:2509.14878 (v1),
   https://arxiv.org/abs/2509.14878. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AlmostMDS
public import Papers.arxiv_2509_14878.BinomialRoots

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.InformationTheory.Coding.Duality

/-!
# Vandermonde Blocks, Binomial-Root Symmetric Evaluations, and MDS/NMDS Criteria

This module establishes four algebraic and coding-theoretic building blocks for
$(*)$-$(\mathcal{L},\mathcal{P})$-twisted generalized Reed--Solomon codes (`arXiv:2509.14878`):

1. **Coordinate-permutation invariance and binomial-root factorization equivalence**:
   reindexing invariance of `Submodule.IsLCD`, coordinate-permutation transport of
   `starLPTGRSCode`, permutation symmetry of `completeSymmPoly`, `starLPTGRSOmega`, and
   `starLPTGRSPhi`, and the equivalence between `X ^ n - C (lam : F) = ∏ i, (X - C (α i))` and
   injectivity plus `n`-th power evaluations `α i ^ n = lam` when `n ∣ Fintype.card F - 1`.
2. **Closed-form symmetric evaluations on roots of `X ^ n - C (lam : F)`**:
   vanishing of power sums `∑ i, α i ^ d = 0` (`1 ≤ d < n`), the universal power-sum identity
   `completeSymmPoly α d = (∑ i, α i ^ d) / n`, vanishing of `completeSymmPoly α d` (`1 ≤ d < n`),
   and the resulting closed forms `starLPTGRSOmega α η j = η (j - 1)`,
   `starLPTGRSPhi α η j = lam * η (j - 1)`, and bilinear twist sums.
3. **Block Vandermonde determinants**:
   determinants, product expansions, and nonvanishing criteria for row-scaled shifted Vandermonde
   blocks `w i * β i ^ (j + 1)` and first-column-constant column-shifted Vandermonde blocks.
4. **Minor MDS characterization and rank-`2` ratio criteria for `TauCeti.IsMDS` and
   `TauCeti.IsNMDS`**:
   using canonical `TauCeti.IsAMDS` and `TauCeti.IsNMDS` from
   `PaperLib.InformationTheory.Coding.AlmostMDS`, the `k × k` minor determinant characterization
   of `IsMDS (starLPTGRSCode α v η k)` and ratio-collision criteria for `k = 2` yielding `IsMDS`
   or `IsNMDS` with exact primal and dual minimum Hamming distances.

## Main declarations

* `Papers.arxiv_2509_14878.isLCD_reindex_iff`,
  `Papers.arxiv_2509_14878.starLPTGRSCode_comp_equiv`,
  `Papers.arxiv_2509_14878.isLCD_starLPTGRSCode_comp_equiv`,
  `Papers.arxiv_2509_14878.completeSymmPoly_comp_equiv`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_comp_equiv`,
  `Papers.arxiv_2509_14878.starLPTGRSPhi_comp_equiv`,
  `Papers.arxiv_2509_14878.prod_X_sub_C_comp_equiv`,
  `Papers.arxiv_2509_14878.X_pow_sub_C_eq_prod_iff_injective_and_pow_eq`.
* `Papers.arxiv_2509_14878.sum_pow_eq_zero_of_X_pow_sub_C_eq_prod`,
  `Papers.arxiv_2509_14878.completeSymmPoly_natCast_of_X_pow_sub_C_eq_prod`,
  `Papers.arxiv_2509_14878.completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_of_X_pow_sub_C_eq_prod`,
  `Papers.arxiv_2509_14878.starLPTGRSPhi_eq_mul_eta_of_X_pow_sub_C_eq_prod`,
  `Papers.arxiv_2509_14878.sum_eta_mul_starLPTGRSPhi_of_X_pow_sub_C_eq_prod`.
* `Papers.arxiv_2509_14878.det_mul_pow_succ`,
  `Papers.arxiv_2509_14878.det_mul_pow_succ_eq_prod`,
  `Papers.arxiv_2509_14878.det_mul_pow_succ_ne_zero`,
  `Papers.arxiv_2509_14878.det_firstCol_const_pow_sub`,
  `Papers.arxiv_2509_14878.det_firstCol_const_pow_sub_ne_zero`.
* `Papers.arxiv_2509_14878.isMDS_starLPTGRSCode_iff_det_submatrix_ne_zero`,
  `Papers.arxiv_2509_14878.isMDS_and_hammingMinDist_starLPTGRSCode_two_of_injective`,
  `Papers.arxiv_2509_14878.isNMDS_and_hammingMinDist_starLPTGRSCode_two_of_card_filter_le_two`
  (with canonical `TauCeti.IsAMDS` and `TauCeti.IsNMDS`).

## Source correspondence

* `LCD__L,P_TGRS.tex`:
  * `\label{mxroot}`:
    `Papers.arxiv_2509_14878.X_pow_sub_C_eq_prod_iff_injective_and_pow_eq`,
    `Papers.arxiv_2509_14878.sum_pow_eq_zero_of_X_pow_sub_C_eq_prod`,
    `Papers.arxiv_2509_14878.completeSymmPoly_natCast_of_X_pow_sub_C_eq_prod`,
    `Papers.arxiv_2509_14878.completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_of_X_pow_sub_C_eq_prod`,
    `Papers.arxiv_2509_14878.starLPTGRSPhi_eq_mul_eta_of_X_pow_sub_C_eq_prod`,
    `Papers.arxiv_2509_14878.sum_eta_mul_starLPTGRSPhi_of_X_pow_sub_C_eq_prod`.
  * `\label{LCD1detK1}`:
    `Papers.arxiv_2509_14878.det_mul_pow_succ`,
    `Papers.arxiv_2509_14878.det_mul_pow_succ_eq_prod`,
    `Papers.arxiv_2509_14878.det_mul_pow_succ_ne_zero`,
    `Papers.arxiv_2509_14878.det_firstCol_const_pow_sub`,
    `Papers.arxiv_2509_14878.det_firstCol_const_pow_sub_ne_zero`.
  * `\label{K2det}`:
    `Papers.arxiv_2509_14878.det_mul_pow_succ`,
    `Papers.arxiv_2509_14878.det_mul_pow_succ_eq_prod`,
    `Papers.arxiv_2509_14878.det_mul_pow_succ_ne_zero`.
  * Section 1 MDS/AMDS/NMDS definitions & Section 4.3 Examples 4.1–4.8:
    `Papers.arxiv_2509_14878.isMDS_starLPTGRSCode_iff_det_submatrix_ne_zero`,
    `Papers.arxiv_2509_14878.isMDS_and_hammingMinDist_starLPTGRSCode_two_of_injective`,
    `Papers.arxiv_2509_14878.isNMDS_and_hammingMinDist_starLPTGRSCode_two_of_card_filter_le_two`
    (with canonical `TauCeti.IsAMDS` and `TauCeti.IsNMDS`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Polynomial Module TauCeti
open scoped BigOperators Matrix

/-! ### 1. Coordinate-Permutation Invariance and Binomial-Root Equivalence -/

section PermutationAndRoots

/-- Reindexing the coordinates of a linear code along an equivalence preserves `Submodule.IsLCD`. -/
theorem isLCD_reindex_iff {F ι ι' : Type*} [Field F] [Fintype ι] [Fintype ι']
    (C : LinearCode F ι) (e : ι' ≃ ι) :
    (reindex C e).IsLCD ↔ C.IsLCD := by
  rw [Submodule.isLCD_iff_inf_eq_bot, Submodule.isLCD_iff_inf_eq_bot,
    euclideanDual_reindex, ← reindex_inf]
  constructor
  · intro h
    simpa using congr_arg (fun D ↦ reindex D e.symm) h
  · intro h
    rw [h, reindex_bot]

/-- Permuting evaluation points `α` and multipliers `v` simultaneously by `σ : Fin n ≃ Fin n`
transports `starLPTGRSCode α v η k` via `reindex · σ`. -/
theorem starLPTGRSCode_comp_equiv {F : Type*} [Field F] {n ℓ : ℕ}
    (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ) (σ : Fin n ≃ Fin n) :
    starLPTGRSCode (α ∘ σ) (v ∘ σ) η k = reindex (starLPTGRSCode α v η k) σ := by
  ext y
  rw [mem_starLPTGRSCode, mem_reindex]
  constructor
  · rintro ⟨f, hf, hfy⟩
    refine ⟨fun s ↦ v s * f.eval (α s), mem_starLPTGRSCode.mpr ⟨f, hf, fun _ ↦ rfl⟩, ?_⟩
    intro j
    exact hfy j
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨f, hf, hfx⟩ := mem_starLPTGRSCode.mp hx
    refine ⟨f, hf, fun j ↦ ?_⟩
    simpa only [Function.comp_apply, ← hxy j] using hfx (σ j)

/-- Simultaneous coordinate permutation of `α` and `v` preserves the LCD property of
`starLPTGRSCode α v η k`. -/
theorem isLCD_starLPTGRSCode_comp_equiv {F : Type*} [Field F] {n ℓ : ℕ}
    (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (k : ℕ) (σ : Fin n ≃ Fin n) :
    (starLPTGRSCode (α ∘ σ) (v ∘ σ) η k).IsLCD ↔ (starLPTGRSCode α v η k).IsLCD := by
  rw [starLPTGRSCode_comp_equiv, isLCD_reindex_iff]

/-- The complete homogeneous symmetric polynomial `completeSymmPoly` is invariant under reindexing
its variables along a bijection `σ : ι ≃ ι'`. -/
theorem completeSymmPoly_comp_equiv {R ι ι' : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (σ : ι ≃ ι') (x : ι' → R) (t : ℤ) :
    completeSymmPoly (x ∘ σ) t = completeSymmPoly x t := by
  by_cases ht : t < 0
  · rw [completeSymmPoly_of_neg _ ht, completeSymmPoly_of_neg _ ht]
  · have hge : 0 ≤ t := not_lt.mp ht
    rw [completeSymmPoly_of_nonneg _ hge, completeSymmPoly_of_nonneg _ hge]
    have huniv : (Finset.univ : Finset ι).map σ.toEmbedding = Finset.univ := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, iff_true]
      exact ⟨σ.symm j, σ.apply_symm_apply j⟩
    rw [← huniv, Finset.completeHomog_map]
    rfl

/-- Permuting the evaluation tuple `α` by `σ : Fin n ≃ Fin n` leaves `starLPTGRSOmega` unchanged. -/
theorem starLPTGRSOmega_comp_equiv {F : Type*} [Field F] {n ℓ : ℕ}
    (σ : Fin n ≃ Fin n) (α : Fin n → F) (η : Fin (ℓ + 1) → F) (r : ℕ) :
    starLPTGRSOmega (α ∘ σ) η r = starLPTGRSOmega α η r := by
  rw [starLPTGRSOmega_apply, starLPTGRSOmega_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [completeSymmPoly_comp_equiv]

/-- Permuting the evaluation tuple `α` by `σ : Fin n ≃ Fin n` leaves `starLPTGRSPhi` unchanged. -/
theorem starLPTGRSPhi_comp_equiv {F : Type*} [Field F] {n ℓ : ℕ}
    (σ : Fin n ≃ Fin n) (α : Fin n → F) (η : Fin (ℓ + 1) → F) (r : ℕ) :
    starLPTGRSPhi (α ∘ σ) η r = starLPTGRSPhi α η r := by
  rw [starLPTGRSPhi_apply, starLPTGRSPhi_apply, starLPTGRSOmega_comp_equiv]
  congr 2
  exact Equiv.prod_comp σ α

/-- Permuting roots `α` by `σ : Fin n ≃ Fin n` preserves the linear-factor product
`∏ i, (X - C (α i))`. -/
theorem prod_X_sub_C_comp_equiv {R : Type*} [CommRing R] {n : ℕ}
    (σ : Fin n ≃ Fin n) (α : Fin n → R) :
    (∏ i : Fin n, (X - C (α (σ i)))) = ∏ i : Fin n, (X - C (α i)) :=
  Equiv.prod_comp σ fun i ↦ X - C (α i)

/-- Over a finite field `F` with `n ∣ Fintype.card F - 1` and `lam : Fˣ`, the binomial
`X ^ n - C (lam : F)` factors as `∏ i : Fin n, (X - C (α i))` if and only if `α` is injective and
every `α i` satisfies `α i ^ n = (lam : F)`. -/
theorem X_pow_sub_C_eq_prod_iff_injective_and_pow_eq {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α : Fin n → F} :
    X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)) ↔
      Function.Injective α ∧ ∀ i : Fin n, α i ^ n = (lam : F) := by
  constructor
  · intro hpoly
    exact ⟨injective_of_X_pow_sub_C_eq_prod hn hpoly, pow_eq_of_X_pow_sub_C_eq_prod hpoly⟩
  · rintro ⟨hα, hpow⟩
    have hn1 : 1 ≤ n := one_le_of_dvd_card_sub_one hn
    have hmonic_l : (X ^ n - C (lam : F)).Monic := monic_X_pow_sub_C (lam : F) (by omega)
    have hmonic_r : (∏ i : Fin n, (X - C (α i))).Monic :=
      monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)
    have hdeg_l : (X ^ n - C (lam : F)).degree = (n : WithBot ℕ) :=
      degree_X_pow_sub_C (by omega) (lam : F)
    have hdeg_r : (∏ i : Fin n, (X - C (α i))).degree = (n : WithBot ℕ) := by
      rw [degree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]
      simp [degree_X_sub_C]
    refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hα.injOn
      (by rw [hdeg_l, Finset.card_fin]) (hdeg_l.trans hdeg_r.symm)
      (hmonic_l.leadingCoeff.trans hmonic_r.leadingCoeff.symm) ?_
    intro i _
    have hl : (X ^ n - C (lam : F)).eval (α i) = 0 := by
      rw [eval_sub, eval_pow, eval_X, eval_C, hpow i, sub_self]
    have hr : (∏ j : Fin n, (X - C (α j))).eval (α i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hl, hr]

end PermutationAndRoots

/-! ### 2. Closed-Form Symmetric Evaluations on Roots of `X ^ n - C (lam : F)` -/

section BinomialRootSymmEval

variable {F : Type*} [Field F] [Fintype F]

/-- When `n ∣ Fintype.card F - 1` and `X ^ n - C (lam : F) = ∏ i, (X - C (α i))`, every power sum
`∑ i, α i ^ d` with `1 ≤ d < n` vanishes. -/
theorem sum_pow_eq_zero_of_X_pow_sub_C_eq_prod {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    ∑ i : Fin n, α i ^ d = 0 := by
  have hα : Function.Injective α := injective_of_X_pow_sub_C_eq_prod hn hpoly
  have hsum := sum_nodalWeight_mul_pow_eq_zero hα (h := d - 1) (by omega)
  have hterm :
      (∑ i : Fin n, α i ^ d) / ((n : F) * (lam : F)) =
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * α i ^ (d - 1) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nodalWeight_of_X_pow_sub_C_eq_prod hn hpoly i, div_mul_eq_mul_div, div_eq_mul_inv]
    congr 1
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  rw [← hterm] at hsum
  have hdenom : (n : F) * (lam : F) ≠ 0 :=
    mul_ne_zero (natCast_ne_zero_of_dvd_card_sub_one hn) lam.ne_zero
  exact (div_eq_zero_iff.mp hsum).resolve_right hdenom

/-- When `n ∣ Fintype.card F - 1` and `X ^ n - C (lam : F) = ∏ i, (X - C (α i))`, the complete
symmetric polynomial of any natural degree `d` equals the normalized power sum
`(∑ i, α i ^ d) / (n : F)`. -/
theorem completeSymmPoly_natCast_of_X_pow_sub_C_eq_prod {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))) (d : ℕ) :
    completeSymmPoly α (d : ℤ) = (∑ i : Fin n, α i ^ d) / (n : F) := by
  have hn1 : 1 ≤ n := one_le_of_dvd_card_sub_one hn
  have : NeZero n := ⟨by omega⟩
  have hα : Function.Injective α := injective_of_X_pow_sub_C_eq_prod hn hpoly
  have hbary := sum_nodalWeight_mul_pow hα (d + n - 1)
  have hidx : ((d + n - 1 : ℕ) : ℤ) - (n : ℤ) + 1 = (d : ℤ) := by omega
  rw [hidx] at hbary
  rw [← hbary, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodalWeight_of_X_pow_sub_C_eq_prod hn hpoly i, div_mul_eq_mul_div]
  have hpow : α i * α i ^ (d + n - 1) = α i ^ d * (lam : F) := by
    calc
      α i * α i ^ (d + n - 1) = α i ^ (d + n - 1 + 1) := (pow_succ' (α i) (d + n - 1)).symm
      _ = α i ^ (d + n) := by congr 1; omega
      _ = α i ^ d * α i ^ n := pow_add (α i) d n
      _ = α i ^ d * (lam : F) := by rw [pow_eq_of_X_pow_sub_C_eq_prod hpoly i]
  rw [hpow, mul_div_mul_right _ _ lam.ne_zero, div_eq_mul_inv]

/-- When `n ∣ Fintype.card F - 1` and `X ^ n - C (lam : F) = ∏ i, (X - C (α i))`, the complete
symmetric polynomial `completeSymmPoly α d` vanishes for every `1 ≤ d < n`. -/
theorem completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    completeSymmPoly α (d : ℤ) = 0 := by
  rw [completeSymmPoly_natCast_of_X_pow_sub_C_eq_prod hn hpoly d,
    sum_pow_eq_zero_of_X_pow_sub_C_eq_prod hn hpoly hd1 hdn, zero_div]

/-- For roots `α` of `X ^ n - C (lam : F)` with `n ∣ Fintype.card F - 1`, `ℓ < n`, and
`1 ≤ j ≤ ℓ + 1`, the parity-check parameter `starLPTGRSOmega α η j` collapses to `η (j - 1)`. -/
theorem starLPTGRSOmega_of_X_pow_sub_C_eq_prod {n ℓ j : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hℓ : ℓ < n) (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ + 1) :
    starLPTGRSOmega α η j = η ⟨j - 1, by omega⟩ := by
  let t₀ : Fin (ℓ + 1) := ⟨j - 1, by omega⟩
  rw [starLPTGRSOmega_apply, Finset.sum_eq_single t₀]
  · have ht₀ : ((t₀ : ℕ) : ℤ) + 1 - (j : ℤ) = 0 := by
      change ((j - 1 : ℕ) : ℤ) + 1 - (j : ℤ) = 0
      omega
    rw [ht₀, completeSymmPoly_zero, mul_one]
  · intro t _ hne
    have hval_ne : (t : ℕ) ≠ j - 1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · rw [completeSymmPoly_of_neg α (by omega), mul_zero]
    · set d : ℕ := (t : ℕ) + 1 - j
      have hd_eq : (t : ℤ) + 1 - (j : ℤ) = (d : ℤ) := by omega
      rw [hd_eq, completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod hn hpoly (by omega) (by omega),
        mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ t₀)).elim

/-- For roots `α` of `X ^ n - C (lam : F)` with `n ∣ Fintype.card F - 1`, `ℓ < n`, and
`1 ≤ j ≤ ℓ + 1`, the scaled symmetric parameter `starLPTGRSPhi α η j` equals
`(lam : F) * η (j - 1)`. -/
theorem starLPTGRSPhi_eq_mul_eta_of_X_pow_sub_C_eq_prod {n ℓ j : ℕ}
    (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hℓ : ℓ < n) (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ + 1) :
    starLPTGRSPhi α η j = (lam : F) * η ⟨j - 1, by omega⟩ := by
  rw [starLPTGRSPhi_of_X_pow_sub_C_eq_prod hn hpoly η j,
    starLPTGRSOmega_of_X_pow_sub_C_eq_prod hn hpoly η hℓ hj1 hj2]

/-- Closed-form quadratic evaluation of the sum `∑_{t ≥ r} η_t * Φ_{ℓ + 1 + r - t}` on roots of
`X ^ n - C (lam : F)` when `n ∣ Fintype.card F - 1`, `ℓ < n`, and `r ≤ ℓ`. -/
theorem sum_eta_mul_starLPTGRSPhi_of_X_pow_sub_C_eq_prod {n ℓ r : ℕ}
    (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (hℓ : ℓ < n) (hr : r ≤ ℓ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ r ≤ (t : ℕ)),
        η t * starLPTGRSPhi α η (ℓ + 1 + r - (t : ℕ))) =
      (lam : F) *
        ∑ j : Fin (ℓ - r + 1), η ⟨r + (j : ℕ), by omega⟩ * η ⟨ℓ - (j : ℕ), by omega⟩ := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun (j : Fin (ℓ - r + 1)) _ ↦ (⟨r + (j : ℕ), by omega⟩ : Fin (ℓ + 1)))
    ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j₁ _ j₂ _ heq
    have hval : r + (j₁ : ℕ) = r + (j₂ : ℕ) := congr_arg Fin.val heq
    exact Fin.ext (by omega)
  · intro t ht
    have hrt : r ≤ (t : ℕ) := (Finset.mem_filter.mp ht).2
    refine ⟨⟨(t : ℕ) - r, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    omega
  · intro j _
    change (lam : F) * (η ⟨r + (j : ℕ), by omega⟩ * η ⟨ℓ - (j : ℕ), by omega⟩) =
      η ⟨r + (j : ℕ), by omega⟩ * starLPTGRSPhi α η (ℓ + 1 + r - (r + (j : ℕ)))
    rw [starLPTGRSPhi_eq_mul_eta_of_X_pow_sub_C_eq_prod hn hpoly η hℓ (by omega) (by omega)]
    have hidx :
        (⟨ℓ + 1 + r - (r + (j : ℕ)) - 1, by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ - (j : ℕ), by omega⟩ := by
      ext
      dsimp only
      omega
    rw [hidx]
    ring

end BinomialRootSymmEval

/-! ### 3. Block Vandermonde Determinants -/

section VandermondeBlocks

/-- Over any commutative ring `R`, the determinant of `(w i * β i ^ (j + 1))_{i, j : Fin m}` equals
`(∏ i, w i) * (∏ i, β i) * (Matrix.vandermonde β).det`. -/
theorem det_mul_pow_succ {R : Type*} [CommRing R] {m : ℕ} (w β : Fin m → R) :
    (Matrix.of fun i j : Fin m ↦ w i * β i ^ ((j : ℕ) + 1)).det =
      (∏ i : Fin m, w i) * (∏ i : Fin m, β i) * (Matrix.vandermonde β).det := by
  have hfac :
      Matrix.of (fun i j : Fin m ↦ w i * β i ^ ((j : ℕ) + 1)) =
        Matrix.diagonal (fun i ↦ w i * β i) * Matrix.vandermonde β := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ']
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_mul_distrib]

/-- Over any commutative ring `R`, the determinant of `(w i * β i ^ (j + 1))_{i, j : Fin m}`
equals `(∏ i, w i) * (∏ i, β i) * ∏ i, ∏ j ∈ Finset.Ioi i, (β j - β i)`. -/
theorem det_mul_pow_succ_eq_prod {R : Type*} [CommRing R] {m : ℕ} (w β : Fin m → R) :
    (Matrix.of fun i j : Fin m ↦ w i * β i ^ ((j : ℕ) + 1)).det =
      (∏ i : Fin m, w i) * (∏ i : Fin m, β i) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (β j - β i) := by
  rw [det_mul_pow_succ, Matrix.det_vandermonde]

/-- Over a field `F`, if all weights `w i` and nodes `β i` are nonzero and `β` is injective, then
`(Matrix.of fun i j : Fin m ↦ w i * β i ^ (j + 1)).det ≠ 0`. -/
theorem det_mul_pow_succ_ne_zero {F : Type*} [Field F] {m : ℕ} {w β : Fin m → F}
    (hw : ∀ i, w i ≠ 0) (hβ0 : ∀ i, β i ≠ 0) (hβ : Function.Injective β) :
    (Matrix.of fun i j : Fin m ↦ w i * β i ^ ((j : ℕ) + 1)).det ≠ 0 := by
  rw [det_mul_pow_succ]
  exact mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hβ0 i))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hβ)

/-- Over any commutative ring `R`, replacing column `0` of `Matrix.vandermonde β` on `Fin (m + 1)`
by a constant `c` and subtracting column-dependent constants `δ j` from each column `j ≠ 0`
yields determinant `c * (Matrix.vandermonde β).det`. -/
theorem det_firstCol_const_pow_sub {R : Type*} [CommRing R] {m : ℕ}
    (β : Fin (m + 1) → R) (c : R) (δ : Fin (m + 1) → R) :
    (Matrix.of fun i j : Fin (m + 1) ↦ if (j : ℕ) = 0 then c else β i ^ (j : ℕ) - δ j).det =
      c * (Matrix.vandermonde β).det := by
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun k j ↦
      if k = 0 then
        if j = 0 then c else -δ j
      else
        if k = j then 1 else 0
  have hmul :
      (Matrix.of fun i j : Fin (m + 1) ↦ if (j : ℕ) = 0 then c else β i ^ (j : ℕ) - δ j) =
        Matrix.vandermonde β * U := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    by_cases hj0 : (j : ℕ) = 0
    · have hj : j = 0 := Fin.ext hj0
      subst hj
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [U]
      · intro k _ hk0
        simp [U, hk0]
      · intro h0
        exact (h0 (Finset.mem_univ 0)).elim
    · have hj_ne : j ≠ 0 := fun h ↦ hj0 (by subst h; rfl)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
        Finset.sum_eq_single j]
      · simp only [hj0, ↓reduceIte, Matrix.vandermonde_apply, Fin.val_zero, pow_zero, one_mul, U,
          Matrix.of_apply, hj_ne]
        ring
      · intro k hk hkj
        have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp [U, hk_ne, hkj]
      · intro hj_mem
        exact (hj_mem (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)).elim
  have htri : U.BlockTriangular id := by
    intro k j hjk
    change j < k at hjk
    have hk_ne : k ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hjk)
    have hkj : k ≠ j := ne_of_gt hjk
    simp [U, hk_ne, hkj]
  have hUdet : U.det = c := by
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
    have htail : (∏ x : Fin m, U x.succ x.succ) = 1 := by
      refine Finset.prod_eq_one fun x _ ↦ ?_
      simp [U]
    rw [htail, mul_one]
    simp [U]
  rw [hmul, Matrix.det_mul, hUdet, mul_comm]

/-- Over a field `F`, if `c ≠ 0` and `β : Fin (m + 1) → F` is injective, then the shifted
Vandermonde matrix with constant initial column `c` and subsequent columns `β i ^ j - δ j` is
nonsingular. -/
theorem det_firstCol_const_pow_sub_ne_zero {F : Type*} [Field F] {m : ℕ}
    {β : Fin (m + 1) → F} {c : F} (δ : Fin (m + 1) → F)
    (hc : c ≠ 0) (hβ : Function.Injective β) :
    (Matrix.of fun i j : Fin (m + 1) ↦ if (j : ℕ) = 0 then c else β i ^ (j : ℕ) - δ j).det ≠ 0 := by
  rw [det_firstCol_const_pow_sub]
  exact mul_ne_zero hc (Matrix.det_vandermonde_ne_zero_iff.mpr hβ)

end VandermondeBlocks

/-! ### 4. Minor MDS Criterion and `2`-Row Ratio Criteria -/

section StarLPTGRSMDSNMDS

private lemma det_submatrix_ne_zero_iff_linearIndependent_col {F : Type*} [Field F] {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (e : Fin k ↪ Fin n) :
    (G.submatrix id e).det ≠ 0 ↔ LinearIndependent F (fun j : Fin k ↦ G.col (e j)) := by
  let M : Matrix (Fin k) (Fin k) F := G.submatrix id e
  have hrow : Mᵀ.row = fun j : Fin k ↦ G.col (e j) := rfl
  have hvec : Mᵀ.vecMul = M.mulVec := funext fun x ↦ (Matrix.mulVec_transpose Mᵀ x).symm
  rw [← hrow, ← Matrix.vecMul_injective_iff, hvec, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

private lemma det_submatrix_starLPTGRSGenMatrix_two {F : Type*} [Field F] {n ℓ : ℕ}
    {α v : Fin n → F} (η : Fin (ℓ + 1) → F) (hα0 : ∀ s, α s ≠ 0) (e : Fin 2 ↪ Fin n) :
    ((starLPTGRSGenMatrix α v η 2).submatrix id e).det =
      (v (e 0) * v (e 1) * α (e 0) * α (e 1)) *
        ((1 + ∑ t : Fin (ℓ + 1), η t * α (e 0) ^ (2 + (t : ℕ))) / α (e 0) -
          (1 + ∑ t : Fin (ℓ + 1), η t * α (e 1) ^ (2 + (t : ℕ))) / α (e 1)) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, starLPTGRSGenMatrix_apply, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, pow_one]
  have h0 : α (e 0) ≠ 0 := hα0 (e 0)
  have h1 : α (e 1) ≠ 0 := hα0 (e 1)
  field_simp

variable {F : Type*} [Field F] [DecidableEq F]

/-- Minor determinant criterion for `starLPTGRSCode α v η k` to be MDS: when `α` is injective,
all `v s ≠ 0`, `1 ≤ k`, and `k + ℓ < n`, `starLPTGRSCode α v η k` is Maximum Distance Separable if
and only if every `k × k` column minor of `starLPTGRSGenMatrix α v η k` has nonzero determinant. -/
theorem isMDS_starLPTGRSCode_iff_det_submatrix_ne_zero {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    IsMDS (starLPTGRSCode α v η k) ↔
      ∀ e : Fin k ↪ Fin n, ((starLPTGRSGenMatrix α v η k).submatrix id e).det ≠ 0 := by
  have hdim : finrank F (starLPTGRSCode α v η k) = k := finrank_starLPTGRSCode hα hv η hkℓ
  have hne_bot : starLPTGRSCode α v η k ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hG := isGeneratorMatrix_starLPTGRSGenMatrix α v η k
  have hli := linearIndependent_row_starLPTGRSGenMatrix hα hv η hkℓ
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne_bot hG hli, hdim]
  constructor
  · intro h e
    rw [det_submatrix_ne_zero_iff_linearIndependent_col]
    have hcard : (Set.range e).ncard = k := by
      rw [Set.ncard_range_of_injective e.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hli_s : LinearIndepOn F (starLPTGRSGenMatrix α v η k).col (Set.range e) :=
      h (Set.range e) hcard
    exact (hli_s : LinearIndependent F fun x : Set.range e ↦
      (starLPTGRSGenMatrix α v η k).col x.1).comp
      (fun j ↦ ⟨e j, j, rfl⟩) fun a b hab ↦ e.injective (congr_arg Subtype.val hab)
  · intro h s hs
    classical
    let _ := Fintype.ofFinite s
    have hscard : Fintype.card s = Fintype.card (Fin k) := by
      rw [Set.fintypeCard_eq_ncard, hs, Fintype.card_fin]
    let e₀ : Fin k ≃ s := (Fintype.equivOfCardEq hscard).symm
    let e : Fin k ↪ Fin n := e₀.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
    have hli_e := (det_submatrix_ne_zero_iff_linearIndependent_col
      (starLPTGRSGenMatrix α v η k) e).mp (h e)
    simpa [LinearIndepOn, e, Function.comp_def] using hli_e.comp e₀.symm e₀.symm.injective

/-- Two-row ratio injectivity criterion for `k = 2`: when `2 + ℓ < n`, `α` is injective with all
`α s ≠ 0`, all `v s ≠ 0`, and the coordinate ratio
`s ↦ (1 + ∑ t, η t * α s ^ (2 + t)) / α s` is injective on `Fin n`, `starLPTGRSCode α v η 2` is
MDS with minimum Hamming distance `n - 1`. -/
theorem isMDS_and_hammingMinDist_starLPTGRSCode_two_of_injective
    {n ℓ : ℕ} {α v : Fin n → F} {η : Fin (ℓ + 1) → F}
    (hkℓ : 2 + ℓ < n) (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (hα0 : ∀ s, α s ≠ 0)
    (hq : Function.Injective
      (fun s : Fin n ↦ (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) / α s)) :
    IsMDS (starLPTGRSCode α v η 2) ∧
      (starLPTGRSCode α v η 2 : Set (Fin n → F)).hammingMinDist = n - 1 := by
  have hMDS : IsMDS (starLPTGRSCode α v η 2) := by
    rw [isMDS_starLPTGRSCode_iff_det_submatrix_ne_zero hα hv η (by omega) hkℓ]
    intro e
    rw [det_submatrix_starLPTGRSGenMatrix_two η hα0 e]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr ?_)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hv _) (hv _)) (hα0 _)) (hα0 _)
    · exact fun heq ↦ Fin.zero_ne_one (e.injective (hq heq))
  refine ⟨hMDS, ?_⟩
  rw [hMDS.hammingMinDist_eq, Fintype.card_fin, finrank_starLPTGRSCode hα hv η hkℓ]
  omega

private lemma card_filter_vecMul_starLPTGRSGenMatrix_two_eq_zero_le
    {n ℓ : ℕ} {α v : Fin n → F} {η : Fin (ℓ + 1) → F}
    (hv : ∀ s, v s ≠ 0) (hα0 : ∀ s, α s ≠ 0)
    (hcard : ∀ a : Fin n,
      (Finset.univ.filter fun s : Fin n ↦
        (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) / α s =
          (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) / α a).card ≤ 2)
    {c : Fin 2 → F} (hc0 : c ≠ 0) :
    (Finset.univ.filter fun s : Fin n ↦
      (c ᵥ* starLPTGRSGenMatrix α v η 2) s = 0).card ≤ 2 := by
  set q : Fin n → F := fun s ↦ (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) / α s
  set G : Matrix (Fin 2) (Fin n) F := starLPTGRSGenMatrix α v η 2
  have hpoint : ∀ s : Fin n, (c ᵥ* G) s = (v s * α s) * (c 0 * q s + c 1) := by
    intro s
    rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.col_apply]
    simp only [G, starLPTGRSGenMatrix_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      pow_one]
    have hs0 : α s ≠ 0 := hα0 s
    have hqs : 1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ)) = α s * q s := by
      dsimp [q]; field_simp
    rw [hqs]
    ring
  by_cases hc00 : c 0 = 0
  · have hc10 : c 1 ≠ 0 := by
      intro hc10
      apply hc0
      ext i
      fin_cases i <;> assumption
    have hemp : (Finset.univ.filter fun s : Fin n ↦ (c ᵥ* G) s = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s _
      rw [hpoint s, hc00, zero_mul, zero_add]
      exact mul_ne_zero (mul_ne_zero (hv s) (hα0 s)) hc10
    rw [hemp, Finset.card_empty]
    omega
  · by_cases hne : (Finset.univ.filter fun s : Fin n ↦ (c ᵥ* G) s = 0).Nonempty
    · obtain ⟨a, ha⟩ := hne
      have ha_eq : (c ᵥ* G) a = 0 := (Finset.mem_filter.mp ha).2
      rw [hpoint a] at ha_eq
      have hqa : c 0 * q a + c 1 = 0 :=
        (mul_eq_zero.mp ha_eq).resolve_left (mul_ne_zero (hv a) (hα0 a))
      have hsub :
          (Finset.univ.filter fun s : Fin n ↦ (c ᵥ* G) s = 0) ⊆
            Finset.univ.filter fun s : Fin n ↦ q s = q a := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_univ s, ?_⟩
        have hs_eq := hs.2
        rw [hpoint s] at hs_eq
        have hqs : c 0 * q s + c 1 = 0 :=
          (mul_eq_zero.mp hs_eq).resolve_left (mul_ne_zero (hv s) (hα0 s))
        have hmul_eq : c 0 * q s = c 0 * q a := by
          calc
            c 0 * q s = (c 0 * q s + c 1) - c 1 := by ring
            _ = (c 0 * q a + c 1) - c 1 := by rw [hqs, hqa]
            _ = c 0 * q a := by ring
        exact mul_left_cancel₀ hc00 hmul_eq
      exact (Finset.card_le_card hsub).trans (hcard a)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega

/-- Two-row ratio collision criterion for `k = 2`: when `2 + ℓ < n`, `α` is injective with all
`α s ≠ 0`, all `v s ≠ 0`, the ratio `s ↦ (1 + ∑ t, η t * α s ^ (2 + t)) / α s` has at least one
collision on `Fin n`, and every fiber of that ratio has size at most `2`, `starLPTGRSCode α v η 2`
is near MDS (`IsNMDS`) with primal minimum distance `n - 2` and dual minimum distance `2`. -/
theorem isNMDS_and_hammingMinDist_starLPTGRSCode_two_of_card_filter_le_two
    {n ℓ : ℕ} {α v : Fin n → F} {η : Fin (ℓ + 1) → F}
    (hkℓ : 2 + ℓ < n) (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (hα0 : ∀ s, α s ≠ 0)
    (hex : ∃ a b : Fin n, a ≠ b ∧
      (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) / α a =
        (1 + ∑ t : Fin (ℓ + 1), η t * α b ^ (2 + (t : ℕ))) / α b)
    (hcard : ∀ a : Fin n,
      (Finset.univ.filter fun s : Fin n ↦
        (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) / α s =
          (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) / α a).card ≤ 2) :
    IsNMDS (starLPTGRSCode α v η 2) ∧
      (starLPTGRSCode α v η 2 : Set (Fin n → F)).hammingMinDist = n - 2 ∧
      ((starLPTGRSCode α v η 2).euclideanDual : Set (Fin n → F)).hammingMinDist = 2 := by
  set q : Fin n → F := fun s ↦ (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) / α s
  set C : LinearCode F (Fin n) := starLPTGRSCode α v η 2
  set G : Matrix (Fin 2) (Fin n) F := starLPTGRSGenMatrix α v η 2
  have hdim : finrank F C = 2 := finrank_starLPTGRSCode hα hv η hkℓ
  have hC_bot : C ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  have hdim_dual : finrank F C.euclideanDual = n - 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [Fintype.card_fin, hdim] at hsum
    omega
  have hdual_bot : C.euclideanDual ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim_dual; omega
  have hH_dual : LinearCode.IsParityCheckMatrix C.euclideanDual G :=
    LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp
      (isGeneratorMatrix_starLPTGRSGenMatrix α v η 2)
  have hcol_ne : ∀ s : Fin n, G.col s ≠ 0 := by
    intro s hs0
    have h1 := congr_fun hs0 1
    simp only [G, Matrix.col_apply, starLPTGRSGenMatrix_apply, Fin.val_one, one_ne_zero, ↓reduceIte,
      pow_one, Pi.zero_apply] at h1
    exact mul_ne_zero (hv s) (hα0 s) h1
  have hd_dual_ge : 2 ≤ (C.euclideanDual : Set (Fin n → F)).hammingMinDist :=
    (LinearCode.two_le_hammingMinDist_iff_col_ne_zero hdual_bot hH_dual).mpr hcol_ne
  have hd_dual_not_ge : ¬ 3 ≤ (C.euclideanDual : Set (Fin n → F)).hammingMinDist := by
    rw [LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hdual_bot hH_dual]
    rintro ⟨-, hnp⟩
    obtain ⟨a, b, hab, hqab⟩ := hex
    refine hnp a b hab ⟨(v b * α b) / (v a * α a), ?_⟩
    ext i
    fin_cases i
    · simp only [G, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, starLPTGRSGenMatrix_apply,
        ↓reduceIte]
      have ha0 : α a ≠ 0 := hα0 a
      have hb0 : α b ≠ 0 := hα0 b
      have hva : v a ≠ 0 := hv a
      have hqab' : q a = q b := hqab
      have hqa_eq : 1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ)) = α a * q a := by
        dsimp [q]; field_simp
      have hqb_eq : 1 + ∑ t : Fin (ℓ + 1), η t * α b ^ (2 + (t : ℕ)) = α b * q b := by
        dsimp [q]; field_simp
      rw [hqa_eq, hqb_eq, hqab']
      field_simp
    · simp only [G, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, starLPTGRSGenMatrix_apply,
        one_ne_zero, ↓reduceIte, pow_one]
      have hva : v a * α a ≠ 0 := mul_ne_zero (hv a) (hα0 a)
      exact div_mul_cancel₀ _ hva
  have hd_dual : (C.euclideanDual : Set (Fin n → F)).hammingMinDist = 2 := by omega
  have hAMDS_dual : IsAMDS C.euclideanDual := by
    rw [isAMDS_iff_of_ne_bot hdual_bot, Fintype.card_fin, hdim_dual, hd_dual]
    omega
  have hnot_MDS : ¬ IsMDS C := by
    rw [isMDS_starLPTGRSCode_iff_det_submatrix_ne_zero hα hv η (by omega) hkℓ]
    intro hall
    obtain ⟨a, b, hab, hqab⟩ := hex
    let e : Fin 2 ↪ Fin n :=
      ⟨![a, b], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩
    have hdet := hall e
    rw [det_submatrix_starLPTGRSGenMatrix_two η hα0 e] at hdet
    have he0 : e 0 = a := rfl
    have he1 : e 1 = b := rfl
    rw [he0, he1, hqab, sub_self, mul_zero] at hdet
    exact hdet rfl
  have hd_le : (C : Set (Fin n → F)).hammingMinDist ≤ n - 2 := by
    have hsing := finrank_add_hammingMinDist_le_card_add_one hC_bot
    rw [Fintype.card_fin, hdim] at hsing
    have hne : 2 + (C : Set (Fin n → F)).hammingMinDist ≠ n + 1 := by
      intro heq
      exact hnot_MDS ((isMDS_iff_of_ne_bot hC_bot).mpr (by rw [Fintype.card_fin, hdim]; exact heq))
    omega
  have hd_ge : n - 2 ≤ (C : Set (Fin n → F)).hammingMinDist := by
    have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_bot (Submodule.toAddSubgroup_injective h)
    rw [show (C : Set (Fin n → F)) = (C.toAddSubgroup : Set (Fin n → F)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hC']
    intro x hx hx0
    have hxC : x ∈ starLPTGRSCode α v η 2 := hx
    rw [← generatedBy_starLPTGRSGenMatrix, Matrix.mem_generatedBy_iff] at hxC
    obtain ⟨c, rfl⟩ := hxC
    have hc0 : c ≠ 0 := fun h ↦ hx0 (by rw [h, Matrix.zero_vecMul])
    have hzeros_le := card_filter_vecMul_starLPTGRSGenMatrix_two_eq_zero_le hv hα0 hcard hc0
    have hpart :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun s : Fin n ↦ (c ᵥ* starLPTGRSGenMatrix α v η 2) s ≠ 0)
    have hflt :
        (Finset.univ.filter fun a : Fin n ↦ ¬ (c ᵥ* starLPTGRSGenMatrix α v η 2) a ≠ 0) =
          Finset.univ.filter fun s : Fin n ↦ (c ᵥ* starLPTGRSGenMatrix α v η 2) s = 0 :=
      Finset.filter_congr fun _ _ ↦ not_ne_iff
    rw [hflt, Finset.card_fin] at hpart
    change n - 2 ≤
      (Finset.univ.filter fun s : Fin n ↦ (c ᵥ* starLPTGRSGenMatrix α v η 2) s ≠ 0).card
    omega
  have hd_C : (C : Set (Fin n → F)).hammingMinDist = n - 2 := le_antisymm hd_le hd_ge
  have hAMDS_C : IsAMDS C := by
    rw [isAMDS_iff_of_ne_bot hC_bot, Fintype.card_fin, hdim, hd_C]
    omega
  exact ⟨(isNMDS_def C).mpr ⟨hAMDS_C, hAMDS_dual⟩, hd_C, hd_dual⟩

end StarLPTGRSMDSNMDS

end Papers.arxiv_2509_14878
