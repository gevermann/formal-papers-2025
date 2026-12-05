module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.SpectralMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Equivalence of Wreath Decompositions and Kernel Vectors

This module formalizes Proposition `\label{prop:tfae}` (`main.tex:143-153` and `250-262`) of
Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`), together with Case-1 boundary
counterexamples demonstrating the necessity of excluding `2 * k = n` and `k = n - 1`.

## Main declarations

* `wreathConjectureAt_tfae_of_two_le_two_mul_lt`: equivalence of conditions `(a)`–`(d)` of
  `\label{prop:tfae}` for `2 ≤ k` and `2 * k < n`.
* `wreathConjectureAt_tfae`: repaired `\label{prop:tfae}` across the full non-empty-edge regime
  `1 < k`, `k < n - 1`, and `2 * k ≠ n` (covering both `k < n / 2` and `k > n / 2`).
* `prop_tfae_counterexample_four_two`: Case-1 counterexample at `(n, k) = (4, 2)` (`2 * k = n`).
* `prop_tfae_counterexample_five_four`: Case-1 counterexample at `(n, k) = (5, 4)` (`k = n - 1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 1
(`\label{prop:tfae}`, lines 143–153) and Section 2 (lines 250–262).

## Formalization Notes

Proposition `\label{prop:tfae}` (`main.tex:143-153`) is stated for all positive `k ≤ n`, yet
fails at boundary parameters where `wreathGraph n k = ⊥` (such as `(4, 2)` and `(5, 4)`). The
repaired theorem holds for all `1 < k`, `k < n - 1`, `2 * k ≠ n`, and explicit counterexamples at
`(4, 2)` and `(5, 4)` are proven here and documented in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2501_07269

private lemma tfae_of_cycle {a b c d : Prop} (hab : a → b) (hbc : b → c)
    (hcd : c → d) (hda : d → a) : [a, b, c, d].TFAE := by
  have hac : a → c := hbc.comp hab
  have had : a → d := hcd.comp hac
  have hbd : b → d := hcd.comp hbc
  have hba : b → a := hda.comp hbd
  have hca : c → a := hda.comp hcd
  have hcb : c → b := hab.comp hca
  have hdb : d → b := hab.comp hda
  have hdc : d → c := hbc.comp hdb
  intro x hx y hy
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨hab, hba⟩
  · exact ⟨hac, hca⟩
  · exact ⟨had, hda⟩
  · exact ⟨hba, hab⟩
  · exact Iff.rfl
  · exact ⟨hbc, hcb⟩
  · exact ⟨hbd, hdb⟩
  · exact ⟨hca, hac⟩
  · exact ⟨hcb, hbc⟩
  · exact Iff.rfl
  · exact ⟨hcd, hdc⟩
  · exact ⟨hda, had⟩
  · exact ⟨hdb, hbd⟩
  · exact ⟨hdc, hcd⟩
  · exact Iff.rfl

private lemma card_wreath_containing_const {n k : ℕ} [NeZero n]
    (T₁ T₂ : Johnson.Slice (ZMod n) k) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ T₁.1 ∈ ℱ.val) =
      #(Finset.univ.filter fun ℱ : Wreath n k ↦ T₂.1 ∈ ℱ.val) := by
  obtain ⟨π, hπ⟩ := permSlice_transitive T₁ T₂
  refine Finset.card_bij (fun ℱ _ ↦ π • ℱ) ?_ (fun _ _ _ _ h ↦ MulAction.injective π h) ?_
  · intro ℱ hℱ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℱ ⊢
    rw [← hπ]
    exact (permSlice_mem_smul_wreath_iff π ℱ T₁).mpr hℱ
  · intro 𝒢 h𝒢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h𝒢
    refine ⟨π⁻¹ • 𝒢, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, smul_inv_smul π 𝒢⟩
    have h1 : permSlice π⁻¹ T₂ = T₁ := by
      rw [← hπ, ← permSlice_mul, inv_mul_cancel, permSlice_one]
    rw [← h1]
    exact (permSlice_mem_smul_wreath_iff π⁻¹ 𝒢 T₂).mpr h𝒢

private lemma card_wreath_mul_eq_choose_mul_containing {n k : ℕ} [NeZero n]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (T₀ : Johnson.Slice (ZMod n) k) :
    Fintype.card (Wreath n k) * (n / Nat.gcd n k) =
      n.choose k * #(Finset.univ.filter fun ℱ : Wreath n k ↦ T₀.1 ∈ ℱ.val) := by
  have h1 : ∑ ℱ : Wreath n k, #ℱ.val =
      ∑ T : Johnson.Slice (ZMod n) k,
        #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) := by
    have hsum : ∀ ℱ : Wreath n k, #ℱ.val =
        ∑ T : Johnson.Slice (ZMod n) k, if T.1 ∈ ℱ.val then 1 else 0 := fun ℱ ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      symm
      refine Finset.card_bij (fun (T : Johnson.Slice (ZMod n) k) _ ↦ (T.1 : Finset (ZMod n)))
        (fun T hT ↦ (Finset.mem_filter.mp hT).2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ ⟨⟨S, card_mem_wreath_val hkn hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩)
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hL : ∑ ℱ : Wreath n k, #ℱ.val = Fintype.card (Wreath n k) * (n / Nat.gcd n k) := by
    rw [Finset.sum_congr rfl fun ℱ _ ↦ card_wreath_val hk1 hkn ℱ, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hR : ∑ T : Johnson.Slice (ZMod n) k,
        #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
      n.choose k * #(Finset.univ.filter fun ℱ : Wreath n k ↦ T₀.1 ∈ ℱ.val) := by
    rw [Finset.sum_congr rfl fun T _ ↦ card_wreath_containing_const T T₀, Finset.sum_const,
      Finset.card_univ, Johnson.card_slice, ZMod.card, smul_eq_mul]
  rw [← hL, ← hR, h1]

private lemma card_wreath_decomp_eq_div {n k : ℕ} [NeZero n] :
    Nat.gcd n k * n.choose k / n = n.choose k / (n / Nat.gcd n k) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgd : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hq : Nat.gcd n k * (n / Nat.gcd n k) = n := Nat.mul_div_cancel' hgd
  calc
    Nat.gcd n k * n.choose k / n
        = Nat.gcd n k * n.choose k / (Nat.gcd n k * (n / Nat.gcd n k)) := by rw [hq]
    _ = n.choose k / (n / Nat.gcd n k) :=
        Nat.mul_div_mul_left _ _ (Nat.gcd_pos_of_pos_left k hn)

private lemma dvd_choose_div_gcd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n / Nat.gcd n k) ∣ n.choose k := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgd : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hch : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel (hk1.trans hkn)] at h
    linarith
  have hdvd_rhs : (n : ℤ) ∣ ((Nat.gcd n k : ℤ) * (n.choose k : ℤ)) := by
    rw [Nat.gcd_eq_gcd_ab n k, add_mul]
    refine dvd_add ⟨n.gcdA k * (n.choose k : ℤ), by ring⟩ ?_
    have hk_int : (k : ℤ) * (n.choose k : ℤ) = (n : ℤ) * ((n - 1).choose (k - 1) : ℤ) := by
      exact_mod_cast hch.symm
    exact ⟨n.gcdB k * ((n - 1).choose (k - 1) : ℤ), by linear_combination n.gcdB k * hk_int⟩
  have hdvd_nat : n ∣ Nat.gcd n k * n.choose k := by exact_mod_cast hdvd_rhs
  obtain ⟨q, hq⟩ := hdvd_nat
  refine ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left k hn) ?_⟩
  calc
    Nat.gcd n k * n.choose k = n * q := hq
    _ = Nat.gcd n k * (n / Nat.gcd n k) * q := by rw [Nat.mul_div_cancel' hgd]
    _ = Nat.gcd n k * (n / Nat.gcd n k * q) := mul_assoc _ _ _

private lemma prop_tfae_ab_bc_da_of_pos_edge {n k : ℕ} [NeZero n]
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hpe : IsPseudoadjacency (wreathGraph n k) (pseudoWreathMatrix n k)) :
    (Finset.WreathConjectureAt n k →
      ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
        ∃ a b : ℝ, a ≠ b ∧ (∀ ℱ, v ℱ = a ∨ v ℱ = b) ∧
          (∃ ℱ, v ℱ = a) ∧ (∃ ℱ, v ℱ = b) ∧
          #(Finset.univ.filter fun ℱ ↦ v ℱ = a) = Nat.gcd n k * n.choose k / n) ∧
    ((∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
        ∃ a b : ℝ, a ≠ b ∧ (∀ ℱ, v ℱ = a ∨ v ℱ = b) ∧
          (∃ ℱ, v ℱ = a) ∧ (∃ ℱ, v ℱ = b) ∧
          #(Finset.univ.filter fun ℱ ↦ v ℱ = a) = Nat.gcd n k * n.choose k / n) →
      ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
        #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd n k * n.choose k / n ∧
        #(Finset.univ.filter fun ℱ ↦ v ℱ = 0) = 0) ∧
    ((∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
        #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd n k * n.choose k / n ∧
        ∀ T : Johnson.Slice (ZMod n) k, ∃ ℱ : Wreath n k, T.1 ∈ ℱ.val ∧ v ℱ < 0) →
      Finset.WreathConjectureAt n k) := by
  have hN_pos : (0 : ℝ) < Fintype.card (Wreath n k) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_div := dvd_choose_div_gcd hk1 hkn
  have hc_mul : (Nat.gcd n k * n.choose k / n) * (n / Nat.gcd n k) = n.choose k := by
    rw [card_wreath_decomp_eq_div]
    exact Nat.div_mul_cancel hc_div
  have hc_pos : 0 < Nat.gcd n k * n.choose k / n := by
    by_contra h0
    have h0' : Nat.gcd n k * n.choose k / n = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hc_mul
    exact (Nat.choose_pos hkn).ne' hc_mul.symm
  have hdiv_pos_nat : 0 < n / Nat.gcd n k := div_pos_of_dvd (Nat.gcd_dvd_left n k)
  have hdiv_pos : (0 : ℝ) < (n / Nat.gcd n k : ℕ) := Nat.cast_pos.mpr hdiv_pos_nat
  refine ⟨?_, ?_, ?_⟩
  · intro hW
    obtain ⟨S, hS, hScard⟩ := (wreathConjectureAt_iff_exists_isIndepSet hk1 hkn).mp hW
    obtain ⟨lam₁, hlam₁, hrow⟩ := hpe.exists_pos_rowSum
    let lmin := hpe.isSymm.isHermitian.eigenvalues₀
      ⟨Fintype.card (Wreath n k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hlmin_ge : -((n / Nat.gcd n k : ℕ) : ℝ) ≤ lmin := by
      have hpsd := wreathMatrix_posSemidef (n := n) hkn
      let e : Fin (Fintype.card (Wreath n k)) ≃ Wreath n k :=
        Fintype.equivOfCardEq (Fintype.card_fin _)
      let k0 : Fin (Fintype.card (Wreath n k)) :=
        ⟨Fintype.card (Wreath n k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let u : Wreath n k → ℝ := (hpe.isSymm.isHermitian.eigenvectorBasis (e k0)).ofLp
      have hu_dot : u ⬝ᵥ u = 1 := by
        have hsq := congrArg (· ^ 2) (hpe.isSymm.isHermitian.eigenvectorBasis.norm_eq_one (e k0))
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          one_pow] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        simpa only [u, dotProduct, sq] using hsq
      have hu_eig : pseudoWreathMatrix n k *ᵥ u = lmin • u := by
        have h := hpe.isSymm.isHermitian.mulVec_eigenvectorBasis (e k0)
        rwa [hpe.isSymm.isHermitian.eigenvalues_apply_equivOfCardEq] at h
      have hq : 0 ≤ u ⬝ᵥ (wreathMatrix n k *ᵥ u) := by
        simpa using Matrix.PosSemidef.dotProduct_mulVec_nonneg hpsd u
      have hdiff : u ⬝ᵥ (pseudoWreathMatrix n k *ᵥ u) =
          u ⬝ᵥ (wreathMatrix n k *ᵥ u) - ((n / Nat.gcd n k : ℕ) : ℝ) * (u ⬝ᵥ u) := by
        simp [pseudoWreathMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one] at hdiff
      linarith
    have hchoose_pos : 0 < ((Finset.univ : Finset (ZMod n)).powersetCard k).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
      exact Nat.choose_pos hkn
    obtain ⟨T0_s, hT0_s⟩ := Finset.card_pos.mp hchoose_pos
    let T₀ : Johnson.Slice (ZMod n) k := ⟨T0_s, (Finset.mem_powersetCard.mp hT0_s).2⟩
    let mT := #(Finset.univ.filter fun ℱ : Wreath n k ↦ T₀.1 ∈ ℱ.val)
    have hrowM : ∑ ℱ' : Wreath n k, wreathMatrix n k (wreathId n k) ℱ' =
        ((n / Nat.gcd n k : ℕ) : ℝ) * (mT : ℝ) := by
      have h1 : ∀ ℱ' : Wreath n k,
          #((wreathId n k).val ∩ ℱ'.val) =
            ∑ T ∈ (wreathId n k).val, if T ∈ ℱ'.val then 1 else 0 := fun ℱ' ↦ by
        rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_comm]
      rw [← Nat.cast_mul]
      simp only [wreathMatrix_apply]
      rw [← Nat.cast_sum]
      congr 1
      calc
        ∑ ℱ' : Wreath n k, #((wreathId n k).val ∩ ℱ'.val)
            = ∑ ℱ' : Wreath n k, ∑ T ∈ (wreathId n k).val, if T ∈ ℱ'.val then 1 else 0 :=
              Finset.sum_congr rfl fun ℱ' _ ↦ h1 ℱ'
        _ = ∑ T ∈ (wreathId n k).val, ∑ ℱ' : Wreath n k, if T ∈ ℱ'.val then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ T ∈ (wreathId n k).val, mT := by
              refine Finset.sum_congr rfl fun T hT ↦ ?_
              rw [Finset.sum_boole, Nat.cast_id]
              exact card_wreath_containing_const ⟨T, card_mem_wreath_val hkn hT⟩ T₀
        _ = (n / Nat.gcd n k) * mT := by
              rw [Finset.sum_const, card_wreath_val hk1 hkn, smul_eq_mul]
    have hrow_rel : lam₁ + ((n / Nat.gcd n k : ℕ) : ℝ) =
        ((n / Nat.gcd n k : ℕ) : ℝ) * (mT : ℝ) := by
      have hr := hrow (wreathId n k)
      simp only [pseudoWreathMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib] at hr
      have h1 : ∑ v : Wreath n k, ((n / Nat.gcd n k : ℕ) : ℝ) *
          (1 : Matrix (Wreath n k) (Wreath n k) ℝ) (wreathId n k) v =
          ((n / Nat.gcd n k : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]; simp [Matrix.one_apply]
      rw [h1, hrowM] at hr
      linarith
    have hmT_pos : (0 : ℝ) < mT := by nlinarith
    have hN_mul : (Fintype.card (Wreath n k) : ℝ) * ((n / Nat.gcd n k : ℕ) : ℝ) =
        (n.choose k : ℝ) * (mT : ℝ) := by
      exact_mod_cast card_wreath_mul_eq_choose_mul_containing hk1 hkn T₀
    have hc_real : (S.card : ℝ) = (n.choose k : ℝ) / ((n / Nat.gcd n k : ℕ) : ℝ) := by
      rw [hScard]
      have hc' : ((Nat.gcd n k * n.choose k / n : ℕ) : ℝ) * ((n / Nat.gcd n k : ℕ) : ℝ) =
          (n.choose k : ℝ) := by exact_mod_cast hc_mul
      exact (eq_div_iff hdiv_pos.ne').mpr hc'
    have hdh := delsarteHoffman_bound hpe hlam₁ hrow hS
    change (S.card : ℝ) ≤ (-lmin / (lam₁ - lmin)) * (Fintype.card (Wreath n k) : ℝ) at hdh
    have hlmin_neg : lmin < 0 := isPseudoadjacency_eigenvalues₀_last_lt_zero hpe hlam₁ hrow
    have hden_pos : 0 < lam₁ - lmin := by linarith
    have hlmin_eq : lmin = -((n / Nat.gcd n k : ℕ) : ℝ) := by
      by_contra hne
      have hlmin_gt : -((n / Nat.gcd n k : ℕ) : ℝ) < lmin := lt_of_le_of_ne hlmin_ge (Ne.symm hne)
      have hnum_lt : -lmin < ((n / Nat.gcd n k : ℕ) : ℝ) := by linarith
      have hsum_pos : 0 < lam₁ + ((n / Nat.gcd n k : ℕ) : ℝ) := by linarith
      have hupp : (-lmin / (lam₁ - lmin)) * (Fintype.card (Wreath n k) : ℝ) <
          (((n / Nat.gcd n k : ℕ) : ℝ) / (lam₁ + ((n / Nat.gcd n k : ℕ) : ℝ))) *
            (Fintype.card (Wreath n k) : ℝ) := by
        refine mul_lt_mul_of_pos_right ?_ hN_pos
        rw [div_lt_div_iff₀ hden_pos hsum_pos]
        have hmlt : -lmin * lam₁ < ((n / Nat.gcd n k : ℕ) : ℝ) * lam₁ :=
          mul_lt_mul_of_pos_right hnum_lt hlam₁
        linarith
      have hrhs_eq : (((n / Nat.gcd n k : ℕ) : ℝ) / (lam₁ + ((n / Nat.gcd n k : ℕ) : ℝ))) *
          (Fintype.card (Wreath n k) : ℝ) = (S.card : ℝ) := by
        rw [hrow_rel, hc_real]
        have hmT_ne : (mT : ℝ) ≠ 0 := hmT_pos.ne'
        have hdiv_ne : ((n / Nat.gcd n k : ℕ) : ℝ) ≠ 0 := hdiv_pos.ne'
        rw [div_mul_eq_div_div, div_self hdiv_ne, one_div, inv_mul_eq_div,
          div_eq_div_iff hmT_ne hdiv_ne]
        exact hN_mul
      linarith
    have hdh_eq : (S.card : ℝ) = (-lmin / (lam₁ - lmin)) * (Fintype.card (Wreath n k) : ℝ) := by
      rw [hlmin_eq, sub_neg_eq_add, neg_neg, hrow_rel, hc_real]
      have hmT_ne : (mT : ℝ) ≠ 0 := hmT_pos.ne'
      have hdiv_ne : ((n / Nat.gcd n k : ℕ) : ℝ) ≠ 0 := hdiv_pos.ne'
      rw [div_mul_eq_div_div, div_self hdiv_ne, one_div, inv_mul_eq_div,
        div_eq_div_iff hdiv_ne hmT_ne]
      exact hN_mul.symm
    obtain ⟨hyne, heig⟩ := (delsarteHoffman_eq_iff hpe hlam₁ hrow hS).mp hdh_eq
    let y : Wreath n k → ℝ :=
      (fun ℱ ↦ if ℱ ∈ S then 1 else 0) -
        ((S.card : ℝ) / (Fintype.card (Wreath n k) : ℝ)) • (fun _ ↦ 1)
    have hMy : wreathMatrix n k *ᵥ y = 0 := by
      change pseudoWreathMatrix n k *ᵥ y = lmin • y at heig
      rw [hlmin_eq] at heig
      simp only [pseudoWreathMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        neg_smul] at heig
      exact sub_eq_zero.mp (by linear_combination heig)
    let a : ℝ := 1 - (S.card : ℝ) / (Fintype.card (Wreath n k) : ℝ)
    let b : ℝ := -((S.card : ℝ) / (Fintype.card (Wreath n k) : ℝ))
    have hab : a ≠ b := by simp [a, b]
    have hvals : ∀ ℱ : Wreath n k, y ℱ = a ∨ y ℱ = b := fun ℱ ↦ by
      by_cases hℱ : ℱ ∈ S
      · left; simp [y, a, hℱ]
      · right; simp [y, b, hℱ]
    have hex_a : ∃ ℱ, y ℱ = a := by
      obtain ⟨ℱ, hℱ⟩ := Finset.card_pos.mp (hScard ▸ hc_pos)
      exact ⟨ℱ, by simp [y, a, hℱ]⟩
    have hex_b : ∃ ℱ, y ℱ = b := by
      have hltN : (S.card : ℝ) < Fintype.card (Wreath n k) := by
        rw [hdh_eq]
        have hratio : -lmin / (lam₁ - lmin) < 1 := (div_lt_one hden_pos).mpr (by linarith)
        nlinarith
      have hlt_nat : S.card < Fintype.card (Wreath n k) := by exact_mod_cast hltN
      have hne_sdiff : (Finset.univ \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega
      obtain ⟨ℱ, hℱ⟩ := hne_sdiff
      have hnot : ℱ ∉ S := (Finset.mem_sdiff.mp hℱ).2
      exact ⟨ℱ, by simp [y, b, hnot]⟩
    have hcnt : #(Finset.univ.filter fun ℱ ↦ y ℱ = a) = Nat.gcd n k * n.choose k / n := by
      have hfilt : (Finset.univ.filter fun ℱ ↦ y ℱ = a) = S := by
        ext ℱ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hℱ : ℱ ∈ S
        · simp [y, a, hℱ]
        · have hb' : y ℱ = b := by simp [y, b, hℱ]
          rw [hb']
          exact ⟨fun h ↦ absurd h hab.symm, fun h ↦ absurd h hℱ⟩
      rw [hfilt, hScard]
    exact ⟨y, hMy, a, b, hab, hvals, hex_a, hex_b, hcnt⟩
  · rintro ⟨v, hv, a, b, hab, hvals, ⟨ℱa, haℱ⟩, ⟨ℱb, hbℱ⟩, hcnt⟩
    have hsum : ∑ ℱ : Wreath n k, v ℱ = 0 :=
      sum_eq_zero_of_wreathMatrix_mulVec_eq_zero hk1 hkn hv
    let Sa := Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = a
    let Sb := Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = b
    have hpart : Sa ∪ Sb = Finset.univ := by
      ext ℱ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sa, Sb]
      exact ⟨fun _ ↦ trivial, fun _ ↦ hvals ℱ⟩
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro ℱ h1 h2
      simp only [Finset.mem_filter, Sa, Sb] at h1 h2
      exact hab (h1.2.symm.trans h2.2)
    have hSb_pos : 0 < Sb.card :=
      Finset.card_pos.mpr ⟨ℱb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbℱ⟩⟩
    have hsum_eq : (Sa.card : ℝ) * a + (Sb.card : ℝ) * b = 0 := by
      have h1 : ∑ ℱ ∈ Sa, v ℱ = (Sa.card : ℝ) * a := by
        rw [Finset.sum_congr rfl fun ℱ hℱ ↦ (Finset.mem_filter.mp hℱ).2, Finset.sum_const,
          nsmul_eq_mul]
      have h2 : ∑ ℱ ∈ Sb, v ℱ = (Sb.card : ℝ) * b := by
        rw [Finset.sum_congr rfl fun ℱ hℱ ↦ (Finset.mem_filter.mp hℱ).2, Finset.sum_const,
          nsmul_eq_mul]
      rw [← h1, ← h2, ← Finset.sum_union hdisj, hpart]
      exact hsum
    have ha0 : a ≠ 0 := by
      intro ha
      rw [ha, mul_zero, zero_add] at hsum_eq
      have hb0 : b = 0 := (mul_eq_zero.mp hsum_eq).resolve_left (Nat.cast_ne_zero.mpr hSb_pos.ne')
      exact hab (ha.trans hb0.symm)
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, mul_zero, add_zero] at hsum_eq
      have ha' : a = 0 :=
        (mul_eq_zero.mp hsum_eq).resolve_left (Nat.cast_ne_zero.mpr (hcnt ▸ hc_pos).ne')
      exact hab (ha'.trans hb.symm)
    have hSa_pos : (0 : ℝ) < Sa.card := Nat.cast_pos.mpr (hcnt ▸ hc_pos)
    have hSb_posR : (0 : ℝ) < Sb.card := Nat.cast_pos.mpr hSb_pos
    rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · have hbpos : 0 < b := by nlinarith
      refine ⟨-v, by rw [Matrix.mulVec_neg, hv, neg_zero], ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun ℱ : Wreath n k ↦ 0 < (-v) ℱ) = Sa := by
          ext ℱ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_pos, Sa]
          rcases hvals ℱ with h | h <;> rw [h]
          · exact ⟨fun _ ↦ rfl, fun _ ↦ haneg⟩
          · exact ⟨fun h' ↦ absurd h' (not_lt.mpr hbpos.le), fun h' ↦ absurd h' hab.symm⟩
        rw [hfilt, hcnt]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ℱ _
        simp only [Pi.neg_apply, neg_eq_zero]
        rcases hvals ℱ with h | h <;> rw [h] <;> [exact ha0; exact hb0]
    · have hbneg : b < 0 := by nlinarith
      refine ⟨v, hv, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun ℱ : Wreath n k ↦ 0 < v ℱ) = Sa := by
          ext ℱ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sa]
          rcases hvals ℱ with h | h <;> rw [h]
          · exact ⟨fun _ ↦ rfl, fun _ ↦ hapos⟩
          · exact ⟨fun h' ↦ absurd h' (not_lt.mpr hbneg.le), fun h' ↦ absurd h' hab.symm⟩
        rw [hfilt, hcnt]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ℱ _
        rcases hvals ℱ with h | h <;> rw [h] <;> [exact ha0; exact hb0]
  · rintro ⟨v, hv, hpos_le, hcov⟩
    rw [wreathConjectureAt_iff_exists_isIndepSet hk1 hkn]
    let P := Finset.univ.filter fun ℱ : Wreath n k ↦ 0 < v ℱ
    have hcov_P : ∀ T : Johnson.Slice (ZMod n) k, ∃ ℱ ∈ P, T.1 ∈ ℱ.val := by
      intro T
      obtain ⟨ℱ₀, hT0, hv0⟩ := hcov T
      have horth := (wreathMatrix_mulVec_eq_zero_iff hkn v).mp hv T
      have hsum0 : ∑ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ = 0 := by
        simpa [dotProduct, wVec_apply, Finset.sum_filter] using horth
      by_contra hno
      push Not at hno
      have hle0 : ∀ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ ≤ 0 := by
        intro ℱ hℱ
        by_contra! hgt
        exact hno ℱ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) (Finset.mem_filter.mp hℱ).2
      have h0_mem : ℱ₀ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩
      have hsum_le :
          ∑ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ ≤ v ℱ₀ := by
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have hrest : ∑ ℱ ∈ (Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val).erase ℱ₀,
            v ℱ ≤ 0 :=
          Finset.sum_nonpos fun ℱ hℱ ↦ hle0 ℱ (Finset.mem_of_mem_erase hℱ)
        linarith
      linarith
    have hP_union : P.biUnion Wreath.val = (Finset.univ : Finset (ZMod n)).powersetCard k := by
      refine Finset.Subset.antisymm (fun S hS ↦ ?_) (fun S hS ↦ ?_)
      · obtain ⟨ℱ, _, hSℱ⟩ := Finset.mem_biUnion.mp hS
        exact ℱ.isWreath.subset_powersetCard hkn hSℱ
      · rw [Finset.mem_powersetCard] at hS
        obtain ⟨ℱ, hℱP, hSℱ⟩ := hcov_P ⟨S, hS.2⟩
        exact Finset.mem_biUnion.mpr ⟨ℱ, hℱP, hSℱ⟩
    have hcard_chain : n.choose k ≤ #(P.biUnion Wreath.val) := by
      rw [hP_union, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
    have hbi_le : #(P.biUnion Wreath.val) ≤ ∑ ℱ ∈ P, #ℱ.val := Finset.card_biUnion_le
    have hsum_val : ∑ ℱ ∈ P, #ℱ.val = P.card * (n / Nat.gcd n k) := by
      rw [Finset.sum_congr rfl fun ℱ _ ↦ card_wreath_val hk1 hkn ℱ, Finset.sum_const, smul_eq_mul]
    have hP_mul_le : P.card * (n / Nat.gcd n k) ≤ n.choose k := by
      calc P.card * (n / Nat.gcd n k)
          ≤ (Nat.gcd n k * n.choose k / n) * (n / Nat.gcd n k) :=
            Nat.mul_le_mul_right _ hpos_le
        _ = n.choose k := hc_mul
    have hcard_eq : P.card = Nat.gcd n k * n.choose k / n :=
      le_antisymm hpos_le (Nat.le_of_mul_le_mul_right (by omega) hdiv_pos_nat)
    have hbi_eq : #(P.biUnion Wreath.val) = ∑ ℱ ∈ P, #ℱ.val := by omega
    have hpd : (P : Set (Wreath n k)).PairwiseDisjoint Wreath.val :=
      pairwiseDisjoint_of_card_biUnion_eq_sum_card hbi_eq
    refine ⟨P, ?_, hcard_eq⟩
    intro ℱ₁ h₁ ℱ₂ h₂ hne hadj
    rw [wreathGraph_adj] at hadj
    exact hadj.2 (hpd h₁ h₂ hne)

/-- **Proposition `prop:tfae` (`2 ≤ k`, `2 * k < n`)** (`main.tex:143-153` and `250-262`):
for `2 ≤ k` and `2 * k < n`, all four conditions (a)–(d) of Proposition `prop:tfae` are equivalent
using the exact stabilizer/containment formulas from `CountingContain`. -/
theorem wreathConjectureAt_tfae_of_two_le_two_mul_lt {n k : ℕ} [NeZero n]
    (hk2 : 2 ≤ k) (h2k : 2 * k < n) :
    List.TFAE
      [Finset.WreathConjectureAt n k,
       ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
         ∃ a b : ℝ, a ≠ b ∧ (∀ ℱ, v ℱ = a ∨ v ℱ = b) ∧
           (∃ ℱ, v ℱ = a) ∧ (∃ ℱ, v ℱ = b) ∧
           #(Finset.univ.filter fun ℱ ↦ v ℱ = a) = Nat.gcd n k * n.choose k / n,
       if k ∣ n then
         ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
           #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ (n - 1).choose (k - 1) ∧
           (#(Finset.univ.filter fun ℱ ↦ v ℱ = 0) : ℝ) <
             ((n : ℝ) * ((n - k).factorial : ℝ)) /
               ((k : ℝ) * (k.factorial : ℝ) ^ (n / k - 1) * ((n / k).factorial : ℝ))
       else
         ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
           #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd n k * n.choose k / n ∧
           (#(Finset.univ.filter fun ℱ ↦ v ℱ = 0) : ℝ) <
             ((n - k).factorial : ℝ) * (k.factorial : ℝ) /
               (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)),
       ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
         #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd n k * n.choose k / n ∧
         ∀ T : Johnson.Slice (ZMod n) k, ∃ ℱ : Wreath n k, T.1 ∈ ℱ.val ∧ v ℱ < 0] := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hpe := pseudoWreathMatrix_isPseudoadjacency hk2 (by omega) h2k.ne
  obtain ⟨hab, hbc, hda⟩ := prop_tfae_ab_bc_da_of_pos_edge hk1 hkn hpe
  have hgcd_pos : ∀ hdvd : k ∣ n, Nat.gcd n k * n.choose k / n = (n - 1).choose (k - 1) := by
    intro hdvd
    rw [Nat.gcd_eq_right hdvd]
    have hch : n * (n - 1).choose (k - 1) = k * n.choose k := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel (hk1.trans hkn)] at h
      linarith
    rw [← hch, Nat.mul_div_right _ (Nat.pos_of_ne_zero (NeZero.ne n))]
  refine tfae_of_cycle hab ?_ ?_ hda
  · intro hb
    obtain ⟨v, hv, hpos, hzero⟩ := hbc hb
    by_cases hdvd : k ∣ n
    · rw [ite_eq_left hdvd]
      refine ⟨v, hv, by rwa [← hgcd_pos hdvd], ?_⟩
      rw [hzero, Nat.cast_zero]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hfac_pos : (0 : ℝ) < (n - k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hkf_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hmf_pos : (0 : ℝ) < (n / k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      positivity
    · rw [ite_eq_right hdvd]
      refine ⟨v, hv, hpos, ?_⟩
      rw [hzero, Nat.cast_zero]
      have h1 : (0 : ℝ) < (n - k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h2 : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h3 : (0 : ℝ) < (Nat.gcd n k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
  · intro hc
    by_cases hdvd : k ∣ n
    · rw [ite_eq_left hdvd] at hc
      obtain ⟨v, hv, hpos, hzero⟩ := hc
      refine ⟨v, hv, by rwa [hgcd_pos hdvd], fun T ↦ ?_⟩
      have horth := (wreathMatrix_mulVec_eq_zero_iff hkn v).mp hv T
      have hsum0 : ∑ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ = 0 := by
        simpa [dotProduct, wVec_apply, Finset.sum_filter] using horth
      by_contra hnoneg
      push Not at hnoneg
      have hall0 : ∀ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ℱ hℱ ↦
          hnoneg ℱ (Finset.mem_filter.mp hℱ).2).mp hsum0
      have hsub : (Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) ⊆
          (Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = 0) := fun ℱ hℱ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall0 ℱ hℱ⟩
      have hle := Finset.card_le_card hsub
      have hm_eq : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) =
          ((n : ℝ) * ((n - k).factorial : ℝ)) /
            ((k : ℝ) * (k.factorial : ℝ) ^ (n / k - 1) * ((n / k).factorial : ℝ)) := by
        have hm1 : 1 ≤ n / k := div_pos_of_dvd hdvd
        have hmul := card_wreath_containing_mul_of_dvd' hk1 hkn hdvd T
        have hm_mul : (k : ℝ) * ((n / k : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        have hfac_m : ((n / k).factorial : ℝ) =
            ((n / k : ℕ) : ℝ) * ((n / k - 1).factorial : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : n / k ≠ 0)).symm
        have hmulR : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) *
            ((k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ)) =
            ((n - k).factorial : ℝ) := by exact_mod_cast hmul
        have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
        have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hden_ne : (k : ℝ) * (k.factorial : ℝ) ^ (n / k - 1) * ((n / k).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hk_ne (pow_ne_zero _ hkf_ne))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [eq_div_iff hden_ne, hfac_m]
        calc
          (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) *
              ((k : ℝ) * (k.factorial : ℝ) ^ (n / k - 1) *
                (((n / k : ℕ) : ℝ) * ((n / k - 1).factorial : ℝ)))
              = ((k : ℝ) * ((n / k : ℕ) : ℝ)) *
                  ((#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) *
                    ((k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ))) := by ring
          _ = (n : ℝ) * ((n - k).factorial : ℝ) := by rw [hm_mul, hmulR]
      have hleR : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) ≤
          (#(Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = 0) : ℝ) := by exact_mod_cast hle
      linarith
    · rw [ite_eq_right hdvd] at hc
      obtain ⟨v, hv, hpos, hzero⟩ := hc
      refine ⟨v, hv, hpos, fun T ↦ ?_⟩
      have horth := (wreathMatrix_mulVec_eq_zero_iff hkn v).mp hv T
      have hsum0 : ∑ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ = 0 := by
        simpa [dotProduct, wVec_apply, Finset.sum_filter] using horth
      by_contra hnoneg
      push Not at hnoneg
      have hall0 : ∀ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ℱ hℱ ↦
          hnoneg ℱ (Finset.mem_filter.mp hℱ).2).mp hsum0
      have hsub : (Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) ⊆
          (Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = 0) := fun ℱ hℱ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall0 ℱ hℱ⟩
      have hle := Finset.card_le_card hsub
      have hm_eq : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) =
          ((n - k).factorial : ℝ) * (k.factorial : ℝ) /
            (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) := by
        have hmulR : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) *
            (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) =
            ((n - k).factorial : ℝ) * (k.factorial : ℝ) := by
          exact_mod_cast card_wreath_containing_mul_of_not_dvd hk1 h2k.le hdvd T
        have hden_ne : (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        exact (eq_div_iff hden_ne).mpr hmulR
      have hleR : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) ≤
          (#(Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = 0) : ℝ) := by exact_mod_cast hle
      linarith

/-- **Repaired Proposition `prop:tfae`** (`main.tex:143-153`): equivalence of (a)–(d) across
the full non-empty-edge regime `1 < k`, `k < n - 1`, `2 * k ≠ n` (covering both `k < n / 2` and
`k > n / 2`). -/
theorem wreathConjectureAt_tfae {n k : ℕ} [NeZero n] (hk1 : 1 < k) (hkn : k < n - 1)
    (h2k : 2 * k ≠ n) :
    List.TFAE
      [Finset.WreathConjectureAt n k,
       ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
         ∃ a b : ℝ, a ≠ b ∧ (∀ ℱ, v ℱ = a ∨ v ℱ = b) ∧
           (∃ ℱ, v ℱ = a) ∧ (∃ ℱ, v ℱ = b) ∧
           #(Finset.univ.filter fun ℱ ↦ v ℱ = a) = Nat.gcd n k * n.choose k / n,
       if k ∣ n then
         ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
           #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ (n - 1).choose (k - 1) ∧
           (#(Finset.univ.filter fun ℱ ↦ v ℱ = 0) : ℝ) <
             ((n : ℝ) * ((n - k).factorial : ℝ)) /
               ((k : ℝ) * (k.factorial : ℝ) ^ (n / k - 1) * ((n / k).factorial : ℝ))
       else
         ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
           #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd n k * n.choose k / n ∧
           (#(Finset.univ.filter fun ℱ ↦ v ℱ = 0) : ℝ) <
             ((n - k).factorial : ℝ) * (k.factorial : ℝ) /
               (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)),
       ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
         #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd n k * n.choose k / n ∧
         ∀ T : Johnson.Slice (ZMod n) k, ∃ ℱ : Wreath n k, T.1 ∈ ℱ.val ∧ v ℱ < 0] := by
  by_cases hlt : 2 * k < n
  · exact wreathConjectureAt_tfae_of_two_le_two_mul_lt hk1 hlt
  · have hgt : 2 * (n - k) < n := by omega
    have hr2 : 2 ≤ n - k := by omega
    have hk_le : k ≤ n := by omega
    have hndvd : ¬ k ∣ n := fun h ↦ by
      have h2le : 2 ≤ n / k := Nat.le_of_not_lt fun hlt2 ↦ by
        have hq1 : n / k = 1 := by
          have : 0 < n / k := div_pos_of_dvd h
          omega
        have := Nat.div_mul_cancel h
        rw [hq1, one_mul] at this
        omega
      have hmul_div := Nat.div_mul_cancel h
      have hle2k : 2 * k ≤ n / k * k := Nat.mul_le_mul_right k h2le
      omega
    have hpe := pseudoWreathMatrix_isPseudoadjacency hk1 hkn h2k
    obtain ⟨hab, hbc, hda⟩ := prop_tfae_ab_bc_da_of_pos_edge hk1.le hk_le hpe
    by_cases hdvd_sub : (n - k) ∣ n
    · have ha_true : Finset.WreathConjectureAt n k := by
        have hk_lt : k < n := by omega
        rw [← Finset.wreathConjectureAt_sub_iff hk1.le hk_lt]
        exact wreathConjectureAt_of_dvd (by omega) (by omega) hdvd_sub
      have hb_true := hab ha_true
      obtain ⟨v, hv, hpos, hzero⟩ := hbc hb_true
      have hd_true : ∃ v : Wreath n k → ℝ, wreathMatrix n k *ᵥ v = 0 ∧
          #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd n k * n.choose k / n ∧
          ∀ T : Johnson.Slice (ZMod n) k, ∃ ℱ : Wreath n k, T.1 ∈ ℱ.val ∧ v ℱ < 0 := by
        obtain ⟨vb, hvb, a, b, hab', hvals, ⟨ℱa, haℱ⟩, ⟨ℱb, hbℱ⟩, hcnt⟩ := hb_true
        have hsum := sum_eq_zero_of_wreathMatrix_mulVec_eq_zero hk1.le hk_le hvb
        have hSa_pos : 0 < Nat.gcd n k * n.choose k / n := by
          have := dvd_choose_div_gcd hk1.le hk_le
          have hm : (Nat.gcd n k * n.choose k / n) * (n / Nat.gcd n k) = n.choose k := by
            rw [card_wreath_decomp_eq_div]
            exact Nat.div_mul_cancel this
          by_contra h0
          have h0' : Nat.gcd n k * n.choose k / n = 0 := Nat.eq_zero_of_not_pos h0
          rw [h0', zero_mul] at hm
          exact (Nat.choose_pos hk_le).ne' hm.symm
        let Sa := Finset.univ.filter fun ℱ : Wreath n k ↦ vb ℱ = a
        let Sb := Finset.univ.filter fun ℱ : Wreath n k ↦ vb ℱ = b
        have hpart : Sa ∪ Sb = Finset.univ := by
          ext ℱ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sa, Sb]
          exact ⟨fun _ ↦ trivial, fun _ ↦ hvals ℱ⟩
        have hdisj : Disjoint Sa Sb := by
          rw [Finset.disjoint_left]; intro ℱ h1 h2
          simp only [Finset.mem_filter, Sa, Sb] at h1 h2; exact hab' (h1.2.symm.trans h2.2)
        have hSb_pos : 0 < Sb.card :=
          Finset.card_pos.mpr ⟨ℱb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbℱ⟩⟩
        have hsum_eq : (Sa.card : ℝ) * a + (Sb.card : ℝ) * b = 0 := by
          have h1 : ∑ ℱ ∈ Sa, vb ℱ = (Sa.card : ℝ) * a := by
            rw [Finset.sum_congr rfl fun ℱ hℱ ↦ (Finset.mem_filter.mp hℱ).2, Finset.sum_const,
              nsmul_eq_mul]
          have h2 : ∑ ℱ ∈ Sb, vb ℱ = (Sb.card : ℝ) * b := by
            rw [Finset.sum_congr rfl fun ℱ hℱ ↦ (Finset.mem_filter.mp hℱ).2, Finset.sum_const,
              nsmul_eq_mul]
          rw [← h1, ← h2, ← Finset.sum_union hdisj, hpart]
          exact hsum
        have hzero_val : ∀ ℱ : Wreath n k, vb ℱ ≠ 0 := fun ℱ ↦ by
          rcases hvals ℱ with h | h <;> rw [h]
          · intro ha; rw [ha, mul_zero, zero_add] at hsum_eq
            have hb0 : b = 0 := (mul_eq_zero.mp hsum_eq).resolve_left
              (Nat.cast_ne_zero.mpr hSb_pos.ne')
            exact hab' (ha.trans hb0.symm)
          · intro hb0; rw [hb0, mul_zero, add_zero] at hsum_eq
            have ha0 : a = 0 := (mul_eq_zero.mp hsum_eq).resolve_left
              (Nat.cast_ne_zero.mpr (hcnt ▸ hSa_pos).ne')
            exact hab' (ha0.trans hb0.symm)
        have hcov_of : ∀ w : Wreath n k → ℝ, wreathMatrix n k *ᵥ w = 0 →
            (∀ ℱ, w ℱ ≠ 0) → ∀ T : Johnson.Slice (ZMod n) k,
              ∃ ℱ : Wreath n k, T.1 ∈ ℱ.val ∧ w ℱ < 0 := by
          intro w hw hnz T
          have horth := (wreathMatrix_mulVec_eq_zero_iff hk_le w).mp hw T
          have hsum0 : ∑ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), w ℱ = 0 := by
            simpa [dotProduct, wVec_apply, Finset.sum_filter] using horth
          by_contra hnoneg
          push Not at hnoneg
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun ℱ hℱ ↦
            hnoneg ℱ (Finset.mem_filter.mp hℱ).2).mp hsum0
          obtain ⟨ℱ₀, hT0⟩ : ∃ ℱ : Wreath n k, T.1 ∈ ℱ.val := by
            obtain ⟨π, hπ⟩ := permSlice_transitive ⟨(Finset.cyclicShiftBlock n k 0), by
              rw [Finset.card_cyclicShiftBlock]; omega⟩ T
            refine ⟨π • wreathId n k, ?_⟩
            rw [← hπ, permSlice_mem_smul_wreath_iff]
            exact (mem_wreathId_iff _).mpr ⟨0, by simp⟩
          exact hnz ℱ₀ (hall0 ℱ₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩))
        have hSa_posR : (0 : ℝ) < Sa.card := Nat.cast_pos.mpr (hcnt ▸ hSa_pos)
        have hSb_posR : (0 : ℝ) < Sb.card := Nat.cast_pos.mpr hSb_pos
        have ha_ne0 : a ≠ 0 := haℱ ▸ hzero_val ℱa
        rcases lt_or_gt_of_ne ha_ne0 with haneg | hapos
        · refine ⟨-vb, by rw [Matrix.mulVec_neg, hvb, neg_zero], ?_,
            hcov_of (-vb) (by rw [Matrix.mulVec_neg, hvb, neg_zero])
              (fun ℱ ↦ by simp [hzero_val ℱ])⟩
          have hbpos : 0 < b := by nlinarith
          have hfilt : (Finset.univ.filter fun ℱ : Wreath n k ↦ 0 < (-vb) ℱ) = Sa := by
            ext ℱ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_pos, Sa]
            rcases hvals ℱ with h | h <;> rw [h]
            · exact ⟨fun _ ↦ rfl, fun _ ↦ haneg⟩
            · exact ⟨fun h' ↦ absurd h' (not_lt.mpr hbpos.le), fun h' ↦ absurd h' hab'.symm⟩
          rw [hfilt, hcnt]
        · refine ⟨vb, hvb, ?_, hcov_of vb hvb hzero_val⟩
          have hbneg : b < 0 := by nlinarith
          have hfilt : (Finset.univ.filter fun ℱ : Wreath n k ↦ 0 < vb ℱ) = Sa := by
            ext ℱ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sa]
            rcases hvals ℱ with h | h <;> rw [h]
            · exact ⟨fun _ ↦ rfl, fun _ ↦ hapos⟩
            · exact ⟨fun h' ↦ absurd h' (not_lt.mpr hbneg.le), fun h' ↦ absurd h' hab'.symm⟩
          rw [hfilt, hcnt]
      refine tfae_of_cycle (fun _ ↦ hb_true) (fun _ ↦ ?_) (fun _ ↦ hd_true) (fun _ ↦ ha_true)
      rw [ite_eq_right hndvd]
      refine ⟨v, hv, hpos, ?_⟩
      rw [hzero, Nat.cast_zero]
      have h1 : (0 : ℝ) < (n - k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h2 : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h3 : (0 : ℝ) < (Nat.gcd n k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    · refine tfae_of_cycle hab ?_ ?_ hda
      · intro hb
        obtain ⟨v, hv, hpos, hzero⟩ := hbc hb
        rw [ite_eq_right hndvd]
        refine ⟨v, hv, hpos, ?_⟩
        rw [hzero, Nat.cast_zero]
        have h1 : (0 : ℝ) < (n - k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h2 : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h3 : (0 : ℝ) < (Nat.gcd n k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        positivity
      · intro hc
        rw [ite_eq_right hndvd] at hc
        obtain ⟨v, hv, hpos, hzero⟩ := hc
        refine ⟨v, hv, hpos, fun T ↦ ?_⟩
        have horth := (wreathMatrix_mulVec_eq_zero_iff hk_le v).mp hv T
        have hsum0 : ∑ ℱ ∈ Finset.univ.filter (fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val), v ℱ = 0 := by
          simpa [dotProduct, wVec_apply, Finset.sum_filter] using horth
        by_contra hnoneg
        push Not at hnoneg
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun ℱ hℱ ↦
          hnoneg ℱ (Finset.mem_filter.mp hℱ).2).mp hsum0
        have hsub : (Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) ⊆
            (Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = 0) := fun ℱ hℱ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall0 ℱ hℱ⟩
        have hle := Finset.card_le_card hsub
        let Tc : Johnson.Slice (ZMod n) (n - k) := ⟨T.1ᶜ, by
          rw [Finset.card_compl, ZMod.card, T.2]⟩
        have hcard_c : #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
            #(Finset.univ.filter fun 𝒢 : Wreath n (n - k) ↦ Tc.1 ∈ 𝒢.val) := by
          let toC (ℱ : Wreath n k) : Wreath n (n - k) :=
            ⟨ℱ.val.image compl, by
              obtain ⟨π, hπ⟩ := ℱ.isWreath
              exact ⟨π, by rw [hπ, Finset.image_compl_wreath hk_le π]⟩⟩
          let ofC (𝒢 : Wreath n (n - k)) : Wreath n k :=
            ⟨𝒢.val.image compl, by
              obtain ⟨π, hπ⟩ := 𝒢.isWreath
              refine ⟨π, ?_⟩
              rw [hπ, Finset.image_compl_wreath (Nat.sub_le n k) π, Nat.sub_sub_self hk_le]⟩
          refine Finset.card_bij (fun ℱ _ ↦ toC ℱ) ?_ ?_ ?_
          · intro ℱ hℱ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, toC] at hℱ ⊢
            exact Finset.mem_image.mpr ⟨T.1, hℱ, rfl⟩
          · intro ℱ₁ _ ℱ₂ _ hEq
            apply Wreath.ext
            ext S
            have hmem : Sᶜ ∈ (toC ℱ₁).val ↔ Sᶜ ∈ (toC ℱ₂).val := by rw [hEq]
            simp only [toC, Finset.mem_image] at hmem
            constructor
            · intro hS
              obtain ⟨U, hU, hEqU⟩ := hmem.mp ⟨S, hS, rfl⟩
              exact (compl_injective hEqU) ▸ hU
            · intro hS
              obtain ⟨U, hU, hEqU⟩ := hmem.mpr ⟨S, hS, rfl⟩
              exact (compl_injective hEqU) ▸ hU
          · intro 𝒢 h𝒢
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h𝒢
            refine ⟨ofC 𝒢, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · exact Finset.mem_image.mpr ⟨T.1ᶜ, h𝒢, compl_compl T.1⟩
            · apply Wreath.ext
              ext S
              simp [toC, ofC, Finset.mem_image]
        have hm_eq : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) =
            ((n - k).factorial : ℝ) * (k.factorial : ℝ) /
              (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) := by
          rw [hcard_c]
          have hmulR : (#(Finset.univ.filter fun 𝒢 : Wreath n (n - k) ↦ Tc.1 ∈ 𝒢.val) : ℝ) *
              (2 * ((Nat.gcd n (n - k)).factorial : ℝ) ^ (n / Nat.gcd n (n - k))) =
              ((n - (n - k)).factorial : ℝ) * ((n - k).factorial : ℝ) := by
            exact_mod_cast card_wreath_containing_mul_of_not_dvd (by omega) hgt.le hdvd_sub Tc
          have hgcd_sub : Nat.gcd n (n - k) = Nat.gcd n k := by
            refine Nat.dvd_antisymm
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
                (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
            have hk_eq : k = n - (n - k) := (Nat.sub_sub_self hk_le).symm
            conv_rhs => rw [hk_eq]
            exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          rw [hgcd_sub, Nat.sub_sub_self hk_le] at hmulR
          have hden_ne : (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) ≠ 0 :=
            mul_ne_zero (by norm_num)
              (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
          rw [mul_comm (k.factorial : ℝ)] at hmulR
          exact (eq_div_iff hden_ne).mpr hmulR
        have hleR : (#(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) : ℝ) ≤
            (#(Finset.univ.filter fun ℱ : Wreath n k ↦ v ℱ = 0) : ℝ) := by exact_mod_cast hle
        linarith

/-! ### 5. Boundary Counterexamples for Literal `\label{prop:tfae}` (`main.tex:143-153`) -/

/-- **Case-1 erratum witness (`(n, k) = (4, 2)`)**: `Finset.WreathConjectureAt 4 2` holds,
while `ker M(4, 2) = {0}` (`M(4, 2) = 2 I`), so condition `(b)`, condition `(c)`, and condition
`(d)` of literal `\label{prop:tfae}` all fail. -/
theorem prop_tfae_counterexample_four_two :
    Finset.WreathConjectureAt 4 2 ∧
      (∀ v : Wreath 4 2 → ℝ, wreathMatrix 4 2 *ᵥ v = 0 → v = 0) ∧
      ¬ (∃ v : Wreath 4 2 → ℝ, wreathMatrix 4 2 *ᵥ v = 0 ∧
          ∃ a b : ℝ, a ≠ b ∧ (∀ ℱ, v ℱ = a ∨ v ℱ = b) ∧
            (∃ ℱ, v ℱ = a) ∧ (∃ ℱ, v ℱ = b) ∧
            #(Finset.univ.filter fun ℱ ↦ v ℱ = a) = Nat.gcd 4 2 * (4 : ℕ).choose 2 / 4) ∧
      ¬ (∃ v : Wreath 4 2 → ℝ, wreathMatrix 4 2 *ᵥ v = 0 ∧
          #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ (4 - 1).choose (2 - 1) ∧
          (#(Finset.univ.filter fun ℱ ↦ v ℱ = 0) : ℝ) <
            ((4 : ℝ) * ((4 - 2).factorial : ℝ)) /
              ((2 : ℝ) * ((2 : ℕ).factorial : ℝ) ^ (4 / 2 - 1) * ((4 / 2).factorial : ℝ))) ∧
      ¬ (∃ v : Wreath 4 2 → ℝ, wreathMatrix 4 2 *ᵥ v = 0 ∧
          #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd 4 2 * (4 : ℕ).choose 2 / 4 ∧
          ∀ T : Johnson.Slice (ZMod 4) 2, ∃ ℱ : Wreath 4 2, T.1 ∈ ℱ.val ∧ v ℱ < 0) := by
  have hker : ∀ v : Wreath 4 2 → ℝ, wreathMatrix 4 2 *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [wreathMatrix_half_eq_two_smul_one (by decide : 1 ≤ 2) (by decide : 4 = 2 * 2),
      Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
  have hcard42 : Fintype.card (Wreath 4 2) = 3 := by
    rw [card_wreath_of_dvd (by decide) (by decide) (by decide)]
    norm_num [Nat.factorial]
  refine ⟨Finset.wreathConjectureAt_four_two, hker, ?_, ?_, ?_⟩
  · rintro ⟨v, hv, a, b, hab, hvals, ⟨ℱa, ha⟩, ⟨ℱb, hb⟩, -⟩
    have hv0 := hker v hv
    simp only [hv0, Pi.zero_apply] at ha hb
    exact hab (ha.symm.trans hb)
  · rintro ⟨v, hv, -, hlt⟩
    have hv0 := hker v hv
    have hzeros : (#(Finset.univ.filter fun ℱ : Wreath 4 2 ↦ v ℱ = 0) : ℝ) = 3 := by
      simp [hv0, hcard42]
    rw [hzeros] at hlt
    norm_num [Nat.factorial] at hlt
  · rintro ⟨v, hv, -, hcov⟩
    have hv0 := hker v hv
    obtain ⟨ℱ, -, hneg⟩ := hcov ⟨Finset.cyclicShiftBlock 4 2 0, by
      rw [Finset.card_cyclicShiftBlock]; decide⟩
    simp [hv0] at hneg

/-- **Case-1 erratum witness (`(n, k) = (5, 4)`)**: both condition `(a)` (`WreathConjectureAt 5 4`)
and condition `(c)` (`v = 0` has `0 ≤ 1` positive entries and `1 < 12` zeros) hold, while
`ker M(5, 4) = {0}` (`M(5, 4) = (5)`), so conditions `(b)` and `(d)` both fail. -/
theorem prop_tfae_counterexample_five_four :
    Finset.WreathConjectureAt 5 4 ∧
      (∃ v : Wreath 5 4 → ℝ, wreathMatrix 5 4 *ᵥ v = 0 ∧
        #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd 5 4 * (5 : ℕ).choose 4 / 5 ∧
        (#(Finset.univ.filter fun ℱ ↦ v ℱ = 0) : ℝ) <
          ((5 - 4).factorial : ℝ) * ((4 : ℕ).factorial : ℝ) /
            (2 * ((Nat.gcd 5 4).factorial : ℝ) ^ (5 / Nat.gcd 5 4))) ∧
      ¬ (∃ v : Wreath 5 4 → ℝ, wreathMatrix 5 4 *ᵥ v = 0 ∧
          ∃ a b : ℝ, a ≠ b ∧ (∀ ℱ, v ℱ = a ∨ v ℱ = b) ∧
            (∃ ℱ, v ℱ = a) ∧ (∃ ℱ, v ℱ = b) ∧
            #(Finset.univ.filter fun ℱ ↦ v ℱ = a) = Nat.gcd 5 4 * (5 : ℕ).choose 4 / 5) ∧
      ¬ (∃ v : Wreath 5 4 → ℝ, wreathMatrix 5 4 *ᵥ v = 0 ∧
          #(Finset.univ.filter fun ℱ ↦ 0 < v ℱ) ≤ Nat.gcd 5 4 * (5 : ℕ).choose 4 / 5 ∧
          ∀ T : Johnson.Slice (ZMod 5) 4, ∃ ℱ : Wreath 5 4, T.1 ∈ ℱ.val ∧ v ℱ < 0) := by
  have ha54 : Finset.WreathConjectureAt 5 4 :=
    (Finset.wreathConjectureAt_sub_iff (n := 5) (k := 1) (by decide) (by decide)).mpr
      (Finset.wreathConjectureAt_one 5)
  have hcard54 : Fintype.card (Wreath 5 4) = 1 := by
    rw [← card_wreath_compl_eq (n := 5) (k := 4) (by decide), show 5 - 4 = 1 by decide,
      card_wreath_of_dvd (by decide) (by decide) (one_dvd 5)]
    norm_num [Nat.factorial]
  have hmat54 : wreathMatrix 5 4 = Matrix.of (fun _ _ ↦ (5 : ℝ)) := by
    let _ : Subsingleton (Wreath 5 4) := Fintype.card_le_one_iff_subsingleton.mp hcard54.le
    ext ℱ₁ ℱ₂
    rw [Subsingleton.elim ℱ₁ ℱ₂, Matrix.of_apply, wreathMatrix_diag (by decide) (by decide) ℱ₂]
    norm_num [show Nat.gcd 5 4 = 1 by decide]
  have hker : ∀ v : Wreath 5 4 → ℝ, wreathMatrix 5 4 *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    ext ℱ
    have h0 := congrFun hv ℱ
    simp only [hmat54, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply] at h0 ⊢
    let _ : Subsingleton (Wreath 5 4) := Fintype.card_le_one_iff_subsingleton.mp hcard54.le
    have hconst : ∑ x : Wreath 5 4, (5 : ℝ) * v x = 5 * v ℱ := by
      rw [Finset.sum_eq_single ℱ (fun x _ hx ↦ absurd (Subsingleton.elim x ℱ) hx) (by simp)]
    rw [hconst] at h0
    linarith
  refine ⟨ha54, ⟨0, by simp, by simp, ?_⟩, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun ℱ : Wreath 5 4 ↦ (0 : Wreath 5 4 → ℝ) ℱ = 0) =
        Finset.univ := by
      ext ℱ; simp
    rw [hfilt, Finset.card_univ, hcard54]
    norm_num [show Nat.gcd 5 4 = 1 by decide, Nat.factorial]
  · rintro ⟨v, hv, a, b, hab, -, ⟨ℱa, ha⟩, ⟨ℱb, hb⟩, -⟩
    have hv0 := hker v hv
    simp only [hv0, Pi.zero_apply] at ha hb
    exact hab (ha.symm.trans hb)
  · rintro ⟨v, hv, -, hcov⟩
    have hv0 := hker v hv
    obtain ⟨ℱ, -, hneg⟩ := hcov ⟨Finset.cyclicShiftBlock 5 4 0, by
      rw [Finset.card_cyclicShiftBlock]; decide⟩
    simp [hv0] at hneg

end Papers.arxiv_2501_07269
