module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuhui Zhang, Jian Zhou, "A Formula for
   Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy", arXiv:2506.00451 (v1),
   https://arxiv.org/abs/2506.00451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_00451.CombinatorialInst

/-!
# Generating Series Relations and Kernel Identifications for BKP $n$-Point Equivalence

This module formalizes:
1. The generating series relation `genSeriesBKP_eq_quarter_sub` between $A^{KP}$ and $A^{BKP}$
   (`Zhang_Type_B.tex` Theorem `\ref{CNPFBKP}` (2), `\eqref{GSKPBKP}`, `\eqref{GSKPBKPi}`), its
   1-point specialization (`Zhang_Type_B.tex` line 572), its skew-split representation
   (`\eqref{affBKP}` lines 396--400), and its skew-symmetry under coordinate swap.
2. Explicit kernel identifications connecting `xiBKP` and `hatAKP` to `fKernelLSeries` and
   `gKernelLSeries` on `LSeries K n` (`neg_four_smul_xiBKP_eq_fKernelLSeries` and
   `zVar_mul_hatAKP_eq_gKernelLSeries`).

## Main declarations

* `Papers.«arxiv-2506.00451».genSeriesBKP_eq_quarter_sub`,
  `Papers.«arxiv-2506.00451».genSeriesBKP_one_point`,
  `Papers.«arxiv-2506.00451».genSeriesBKP_swap`,
  `Papers.«arxiv-2506.00451».genSeriesBKP_eq_skew_split`:
  generating series relations `\eqref{GSKPBKP}` and `\eqref{affBKP}`, and 1-point specialization.
* `Papers.«arxiv-2506.00451».neg_four_smul_xiBKP_eq_fKernelLSeries`,
  `Papers.«arxiv-2506.00451».zVar_mul_hatAKP_eq_gKernelLSeries`:
  exact identifications between $\xi$, $v z_j \hat{A}^{KP}(u z_i, v z_j)$ and the combinatorial
  kernels `fKernelLSeries`, `gKernelLSeries` on `LSeries K n`.

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Theorem
  `\ref{CNPFBKP}` (2) (lines 180, 396--400, 513, 528--542) and Section 4 `\label{EFBKP}`
  (lines 570--673).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open HahnSeries Equiv

/-! ### Section 1: Generating Series Relation Between $A^{KP}$ and $A^{BKP}$ -/

section GeneratingSeriesRelation

private lemma inv_neg_unit_pow {K : Type*} [Field K] (u : Kˣ) (m : ℕ) :
    ((((-u : Kˣ)⁻¹ : Kˣ) : K)) ^ m = (-1 : K) ^ m * ((u⁻¹ : Kˣ) : K) ^ m := by
  rw [Units.val_inv_eq_inv_val, Units.val_neg, inv_neg, neg_eq_neg_one_mul, mul_pow,
    Units.val_inv_eq_inv_val]

private lemma neg_one_pow_sq {K : Type*} [Ring K] (r : ℕ) : ((-1 : K) ^ r) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num

private lemma negOnePow_add_two_cast {K : Type*} [Ring K] (m : ℕ) :
    (((m : ℤ) + 1 + 1).negOnePow : K) = (-1 : K) ^ m := by
  rw [show (m : ℤ) + 1 + 1 = ((m + 2 : ℕ) : ℤ) by omega, Int.cast_negOnePow_natCast, pow_add]
  norm_num

private lemma two_mul_LSeries_eq_smul {K : Type*} [CommRing K] {n : ℕ} (f : LSeries K n) :
    (2 : LSeries K n) * f = (2 : K) • f := by
  rw [← one_add_one_eq_two, add_mul, one_mul, two_smul]

private lemma singleAddExp_le_of_eq {n : ℕ} {i j : Fin n} {m p : ℕ} {g : Lex (Fin n →₀ ℤ)}
    (h : toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g) :
    m ≤ (ofLex g i).toNat ∧ p ≤ (ofLex g j).toNat ∧ ∀ k, 0 ≤ ofLex g k := by
  subst h
  refine ⟨?_, ?_, fun k ↦ ?_⟩ <;>
  · simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega

private lemma bivNonnegSeries_add {K : Type*} [CommRing K] {n : ℕ} (c₁ c₂ : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) :
    bivNonnegSeries K c₁ i j u v + bivNonnegSeries K c₂ i j u v =
      bivNonnegSeries K (fun m p ↦ c₁ m p + c₂ m p) i j u v := by
  ext g
  rw [HahnSeries.coeff_add, coeff_bivNonnegSeries, coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  · rw [ite_eq_right hg, ite_eq_right hg, ite_eq_right hg, add_zero]

private lemma bivNonnegSeries_sub {K : Type*} [CommRing K] {n : ℕ} (c₁ c₂ : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) :
    bivNonnegSeries K c₁ i j u v - bivNonnegSeries K c₂ i j u v =
      bivNonnegSeries K (fun m p ↦ c₁ m p - c₂ m p) i j u v := by
  ext g
  rw [HahnSeries.coeff_sub, coeff_bivNonnegSeries, coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  · rw [ite_eq_right hg, ite_eq_right hg, ite_eq_right hg, sub_zero]

private lemma bivNonnegSeries_smul {K : Type*} [CommRing K] {n : ℕ} (k : K) (c : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) :
    k • bivNonnegSeries K c i j u v = bivNonnegSeries K (fun m p ↦ k * c m p) i j u v := by
  ext g
  rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ r, 0 ≤ ofLex g r
  · rw [ite_eq_left hg, ite_eq_left hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]

private lemma bivNonnegSeries_swap {K : Type*} [CommRing K] {n : ℕ} (c : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) :
    bivNonnegSeries K c j i v u = bivNonnegSeries K (fun m p ↦ c p m) i j u v := by
  ext g
  rw [coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg, ite_eq_left hg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [add_comm (Finsupp.single j (p : ℤ))]
    split_ifs <;> [ring; rfl]
  · rw [ite_eq_right hg, ite_eq_right hg]

private lemma bivNonnegSeries_neg_right {K : Type*} [CommRing K] {n : ℕ} (c : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) :
    bivNonnegSeries K c i j u (-v) =
      bivNonnegSeries K (fun m p ↦ (-1 : K) ^ p * c m p) i j u v := by
  ext g
  rw [coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg, ite_eq_left hg]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · rw [neg_eq_neg_one_mul v, mul_pow]; ring
    · rfl
  · rw [ite_eq_right hg, ite_eq_right hg]

private lemma bivNonnegSeries_congr {K : Type*} [CommRing K] {n : ℕ} {c₁ c₂ : ℕ → ℕ → K}
    (hc : ∀ m p, c₁ m p = c₂ m p) (i j : Fin n) (u v : K) :
    bivNonnegSeries K c₁ i j u v = bivNonnegSeries K c₂ i j u v := by
  have h : c₁ = c₂ := funext fun m ↦ funext fun p ↦ hc m p
  rw [h]

private lemma zVar_mul_smul_zInv_pos (K : Type*) [Field K] {n : ℕ} (j : Fin n) (v : Kˣ) :
    (v : K) • zVar K n j * (((v⁻¹ : Kˣ) : K) • zInv K n j) = 1 := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, zVar_mul_zInv,
    Units.val_inv_eq_inv_val, mul_inv_cancel₀ v.ne_zero, one_smul]

private lemma smul_zInv_mul_bivNonneg (K : Type*) [Field K] {n : ℕ} (c : ℕ → ℕ → K)
    (i j : Fin n) (u w : Kˣ) :
    (((u⁻¹ : Kˣ) : K) • zInv K n i) *
        bivNonnegSeries K c i j ((u⁻¹ : Kˣ) : K) ((w⁻¹ : Kˣ) : K) =
      bivNonnegSeries K (fun m p ↦ if m = 0 then 0 else c (m - 1) p) i j
        ((u⁻¹ : Kˣ) : K) ((w⁻¹ : Kˣ) : K) := by
  ext g
  set gi : Lex (Fin n →₀ ℤ) := toLex (Finsupp.single i (1 : ℤ))
  have hsingle : ((u⁻¹ : Kˣ) : K) • zInv K n i = HahnSeries.single gi ((u⁻¹ : Kˣ) : K) := by
    ext h; rw [zInv_def, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single,
      HahnSeries.coeff_single]; split_ifs <;> simp
  have hsub_iff : (∀ k, 0 ≤ ofLex (g - gi) k) ↔ (∀ k, 0 ≤ ofLex g k) ∧ 1 ≤ ofLex g i := by
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk := h k
        simp only [gi, ofLex_sub, ofLex_toLex, Finsupp.sub_apply, Finsupp.single_apply] at hk
        rcases eq_or_ne i k with rfl | hne
        · simp only [↓reduceIte] at hk; omega
        · simp only [hne, ↓reduceIte, sub_zero] at hk; exact hk
      · have hi := h i
        simp only [gi, ofLex_sub, ofLex_toLex, Finsupp.sub_apply, Finsupp.single_eq_same] at hi
        omega
    · rintro ⟨hg, hi⟩ k
      have hk := hg k
      simp only [gi, ofLex_sub, ofLex_toLex, Finsupp.sub_apply, Finsupp.single_apply]
      rcases eq_or_ne i k with rfl | hne
      · simp only [↓reduceIte]; omega
      · simp only [hne, ↓reduceIte, sub_zero]; exact hk
  have hcond (m p : ℕ) :
      toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g - gi ↔
        toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g := by
    rw [eq_sub_iff_add_eq]
    constructor <;> intro h <;> apply ofLex.injective <;> ext r <;>
    · have hr := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x r) h
      simp only [gi, ofLex_add, ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply,
        Nat.cast_add, Nat.cast_one] at hr ⊢
      omega
  rw [hsingle, HahnSeries.coeff_single_mul, coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg]
    by_cases hi : 1 ≤ ofLex g i
    · have hsub_nn : ∀ k, 0 ≤ ofLex (g - gi) k := hsub_iff.mpr ⟨hg, hi⟩
      rw [ite_eq_left hsub_nn]
      have hgi_i : (ofLex (g - gi) i).toNat + 1 ≤ (ofLex g i).toNat := by
        simp only [gi, ofLex_sub, ofLex_toLex, Finsupp.sub_apply, Finsupp.single_eq_same]; omega
      have hgi_j : (ofLex (g - gi) j).toNat + 1 ≤ (ofLex g j).toNat + 1 := by
        simp only [gi, ofLex_sub, ofLex_toLex, Finsupp.sub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have hL : (∑ m ∈ Finset.range ((ofLex (g - gi) i).toNat + 1),
            ∑ p ∈ Finset.range ((ofLex (g - gi) j).toNat + 1),
              if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g - gi then
                c m p * ((u⁻¹ : Kˣ) : K) ^ m * ((w⁻¹ : Kˣ) : K) ^ p
              else 0) =
          ∑ m ∈ Finset.range (ofLex g i).toNat,
            ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
              if toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g then
                c m p * ((u⁻¹ : Kˣ) : K) ^ m * ((w⁻¹ : Kˣ) : K) ^ p
              else 0 := by
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hgi_i) ?_ ?_
        · intro m hm
          have hm' := Finset.mem_sdiff.mp hm
          refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun heq ↦ ?_
          have hle := (singleAddExp_le_of_eq ((hcond m p).mpr heq)).1
          exact hm'.2 (Finset.mem_range.mpr (by omega))
        · intro m _
          refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hgi_j) ?_ ?_
          · intro p hp
            have hp' := Finset.mem_sdiff.mp hp
            refine ite_eq_right fun heq ↦ ?_
            have hle := (singleAddExp_le_of_eq ((hcond m p).mpr heq)).2.1
            exact hp'.2 (Finset.mem_range.mpr (by omega))
          · intro p _
            by_cases hc : toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g - gi
            · rw [ite_eq_left hc, ite_eq_left ((hcond m p).mp hc)]
            · rw [ite_eq_right hc, ite_eq_right (mt (hcond m p).mpr hc)]
      have hR : (∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
            ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
              if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
                (if m = 0 then 0 else c (m - 1) p) * ((u⁻¹ : Kˣ) : K) ^ m *
                  ((w⁻¹ : Kˣ) : K) ^ p
              else 0) =
          ∑ m ∈ Finset.range (ofLex g i).toNat,
            ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
              if toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g then
                c m p * ((u⁻¹ : Kˣ) : K) ^ (m + 1) * ((w⁻¹ : Kˣ) : K) ^ p
              else 0 := by
        rw [Finset.sum_range_succ' (fun m ↦ ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
          if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
            (if m = 0 then 0 else c (m - 1) p) * ((u⁻¹ : Kˣ) : K) ^ m * ((w⁻¹ : Kˣ) : K) ^ p
          else 0)]
        have hz0 : (∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
            if toLex (Finsupp.single i ((0 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g then
              (if (0 : ℕ) = 0 then 0 else c (0 - 1) p) * ((u⁻¹ : Kˣ) : K) ^ 0 *
                ((w⁻¹ : Kˣ) : K) ^ p
            else 0) = 0 := Finset.sum_eq_zero fun p _ ↦ by simp
        rw [hz0, add_zero]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hL, hR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> [rw [pow_succ']; rw [mul_zero]]; ring
    · have hnot : ¬ ∀ k, 0 ≤ ofLex (g - gi) k := fun h ↦ hi (hsub_iff.mp h).2
      have h0 : (ofLex g i).toNat = 0 := by omega
      rw [ite_eq_right hnot, mul_zero, h0, Finset.range_one, Finset.sum_singleton]
      exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  · have hnot : ¬ ∀ k, 0 ≤ ofLex (g - gi) k := fun h ↦ hg (hsub_iff.mp h).1
    rw [ite_eq_right hnot, mul_zero, ite_eq_right hg]

private lemma zVar_mul_genSeriesKP_eq_biv (K : Type*) [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    (v : K) • zVar K n j * genSeriesKP K aKP i j u v =
      bivNonnegSeries K (fun m p ↦ if m = 0 then 0 else aKP (m - 1) p) i j
        ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
  rw [genSeriesKP_def, mul_left_comm ((v : K) • zVar K n j) (((u⁻¹ : Kˣ) : K) • zInv K n i),
    ← mul_assoc ((v : K) • zVar K n j), zVar_mul_smul_zInv_pos, one_mul, smul_zInv_mul_bivNonneg]

private lemma zVar_mul_genSeriesKP_neg_eq_biv (K : Type*) [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    (v : K) • zVar K n j * genSeriesKP K aKP i j u (-v) =
      bivNonnegSeries K (fun m p ↦ if m = 0 then 0 else -((-1 : K) ^ p * aKP (m - 1) p)) i j
        ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
  have hneg : (v : K) • zVar K n j * genSeriesKP K aKP i j u (-v) =
      -(((-v : Kˣ) : K) • zVar K n j * genSeriesKP K aKP i j u (-v)) := by simp
  have hneg_v : ((((-v : Kˣ)⁻¹ : Kˣ) : K)) = -((v⁻¹ : Kˣ) : K) := by
    rw [inv_neg, Units.val_neg, Units.val_inv_eq_inv_val]
  rw [hneg, zVar_mul_genSeriesKP_eq_biv, hneg_v, bivNonnegSeries_neg_right, ← neg_one_smul K,
    bivNonnegSeries_smul]
  refine bivNonnegSeries_congr (fun m p ↦ ?_) i j _ _
  rcases m with _ | m' <;> simp

/-- Relationship `\eqref{GSKPBKP}` / `\eqref{GSKPBKPi}` (`Zhang_Type_B.tex` Theorem
`\ref{CNPFBKP}` (2), lines 180, 513, 528--542) between $A^{KP}$ and $A^{BKP}$ for all
`i j : Fin n` and `u v : Kˣ`. -/
theorem genSeriesBKP_eq_quarter_sub (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p)
    (i j : Fin n) (u v : Kˣ) :
    genSeriesBKP K aBKP i j u v =
      (4⁻¹ : K) •
        ((v : K) • zVar K n j * genSeriesKP K (affKPOfBKP K aBKP) i j u (-v) -
          (u : K) • zVar K n i * genSeriesKP K (affKPOfBKP K aBKP) j i v (-u)) := by
  rw [genSeriesBKP_def, zVar_mul_genSeriesKP_neg_eq_biv, zVar_mul_genSeriesKP_neg_eq_biv]
  nth_rw 3 [bivNonnegSeries_swap]
  rw [bivNonnegSeries_sub, bivNonnegSeries_smul]
  refine bivNonnegSeries_congr (K := K) (fun m p ↦ ?_) i j _ _
  rcases m with _ | m' <;> rcases p with _ | p'
  · simp [coeffBKPSeries_def]
  · simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, affKPOfBKP_zero,
      coeffBKPSeries_def, Nat.cast_add, Nat.cast_one, and_false, hskew 0 (p' + 1),
      negOnePow_add_two_cast]
    have hp1 : ((((p' : ℤ) + 1).negOnePow : K)) = -(-1 : K) ^ p' := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast, pow_succ]
      ring
    rw [hp1]
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, affKPOfBKP_zero,
      coeffBKPSeries_def, Nat.cast_add, Nat.cast_one, false_and, sub_zero, pow_zero, one_mul,
      negOnePow_add_two_cast]
    have hm1 : ((((m' : ℤ) + 1).negOnePow : K)) = -(-1 : K) ^ m' := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast, pow_succ]
      ring
    rw [hm1]
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, affKPOfBKP_succ,
      coeffBKPSeries_def, and_self, hskew (m' + 1) (p' + 1), hskew 0 (p' + 1), hskew 0 (m' + 1)]
    have hpow_z : ((((m' + 1 : ℕ) : ℤ) + ((p' + 1 : ℕ) : ℤ) + 1).negOnePow : K) =
        -((-1 : K) ^ m' * (-1 : K) ^ p') := by
      rw [show ((m' + 1 : ℕ) : ℤ) + ((p' + 1 : ℕ) : ℤ) + 1 = ((m' + p' + 3 : ℕ) : ℤ) by omega,
        Int.cast_negOnePow_natCast, show m' + p' + 3 = (m' + p') + 3 by omega, pow_add, pow_add]
      norm_num
    have hm1 : (((m' : ℤ) + 1).negOnePow : K) = -(-1 : K) ^ m' := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast, pow_succ, mul_neg_one]
    have hp1 : (((p' : ℤ) + 1).negOnePow : K) = -(-1 : K) ^ p' := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast, pow_succ, mul_neg_one]
    have hm1_p : (-1 : K) ^ (m' + 1) = -(-1 : K) ^ m' := by rw [pow_succ]; ring
    have hp1_p : (-1 : K) ^ (p' + 1) = -(-1 : K) ^ p' := by rw [pow_succ]; ring
    rw [hpow_z, hm1, hp1, hm1_p, hp1_p]
    ring

/-- 1-point specialization of `genSeriesBKP_eq_quarter_sub` (`Zhang_Type_B.tex` line 572):
$A^{BKP}(-z_i, z_i) = \frac{1}{4}\bigl(z_i A^{KP}(-z_i, -z_i) + z_i A^{KP}(z_i, z_i)\bigr)$. -/
theorem genSeriesBKP_one_point (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p)
    (i : Fin n) (u : Kˣ) :
    genSeriesBKP K aBKP i i (-u) u =
      (4⁻¹ : K) •
        ((u : K) • zVar K n i * genSeriesKP K (affKPOfBKP K aBKP) i i (-u) (-u) +
          (u : K) • zVar K n i * genSeriesKP K (affKPOfBKP K aBKP) i i u u) := by
  have h := genSeriesBKP_eq_quarter_sub K aBKP hskew i i (-u) u
  simpa [Units.val_neg, neg_smul, sub_neg_eq_add] using h

end GeneratingSeriesRelation

/-! ### Section 2: Kernel Identifications -/

section KernelIdentifications

private lemma neg_smul_zVar_eq_unit (K : Type*) [Field K] {n : ℕ} (i : Fin n) (u : Kˣ) :
    -((u : K) • zVar K n i) = ((-u : Kˣ) : K) • zVar K n i := by simp

private lemma bivNonnegSeries_neg_left {K : Type*} [CommRing K] {n : ℕ} (c : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) :
    bivNonnegSeries K c i j (-u) v =
      bivNonnegSeries K (fun m p ↦ (-1 : K) ^ m * c m p) i j u v := by
  ext g
  rw [coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg, ite_eq_left hg]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · rw [neg_eq_neg_one_mul u, mul_pow]; ring
    · rfl
  · rw [ite_eq_right hg, ite_eq_right hg]

private lemma inv_smul_zVar_eq_single (K : Type*) [Field K] {n : ℕ} (i : Fin n) (u : Kˣ) :
    ((u : K) • zVar K n i)⁻¹ =
      HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) ((u⁻¹ : Kˣ) : K) := by
  rw [smul_zVar_eq_single, HahnSeries.inv_single]
  congr 1
  · exact ofLex.injective (by simp)
  · exact (Units.val_inv_eq_inv_val u).symm

private lemma single_one_pow {K : Type*} [Field K] {n : ℕ} (i : Fin n) (c : K) (r : ℕ) :
    (HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) c : LSeries K n) ^ r =
      HahnSeries.single (toLex (Finsupp.single i (r : ℤ))) (c ^ r) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, pow_succ]
    refine congrArg (fun h ↦ HahnSeries.single h (c ^ k * c)) (ofLex.injective (Finsupp.ext
      fun s ↦ by rcases eq_or_ne i s with rfl | his <;> simp_all))

private lemma posOrderUnivSeries_smul_zVar_eq_biv_left (K : Type*) [Field K] {n : ℕ} (c : ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    posOrderUnivSeries K c ((u : K) • zVar K n i) =
      bivNonnegSeries K (fun m p ↦ if p = 0 ∧ 0 < m then c m else 0) i j
        ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
  have hpos := orderTop_inv_smul_zVar_pos K i u
  set si : LSeries K n := HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) ((u⁻¹ : Kˣ) : K)
  have hinv : ((u : K) • zVar K n i)⁻¹ = si := inv_smul_zVar_eq_single K i u
  have hpos_si : 0 < si.orderTop := hinv ▸ hpos
  have hcond (r : ℕ) (g : Lex (Fin n →₀ ℤ)) :
      toLex (Finsupp.single i (r : ℤ)) = g - toLex (Finsupp.single i (1 : ℤ)) ↔
        toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ)) = g := by
    rw [eq_sub_iff_add_eq]
    constructor <;> intro h <;> apply ofLex.injective <;> ext s <;>
    · have hs := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x s) h
      simp only [ofLex_add, ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply,
        Nat.cast_add, Nat.cast_one] at hs ⊢
      omega
  have hF (r : ℕ) (g : Lex (Fin n →₀ ℤ)) :
      ((c (r + 1) • SummableFamily.powers si r).coeff (g - toLex (Finsupp.single i (1 : ℤ)))) =
        if toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ)) = g then
          c (r + 1) * ((u⁻¹ : Kˣ) : K) ^ r
        else 0 := by
    rw [SummableFamily.powers_of_orderTop_pos hpos_si, single_one_pow, HahnSeries.coeff_smul,
      smul_eq_mul, HahnSeries.coeff_single, eq_comm (a := g - toLex (Finsupp.single i (1 : ℤ)))]
    by_cases h1 : toLex (Finsupp.single i (r : ℤ)) = g - toLex (Finsupp.single i (1 : ℤ))
    · rw [ite_eq_left h1, ite_eq_left ((hcond r g).mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt (hcond r g).mpr h1), mul_zero]
  ext g
  rw [posOrderUnivSeries_def, ite_eq_left hpos, mul_comm, hinv, HahnSeries.coeff_single_mul,
    coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg]
    have hsub : (SummableFamily.smulFamily (fun m ↦ c (m + 1))
          (SummableFamily.powers si)).hsum.coeff (g - toLex (Finsupp.single i (1 : ℤ))) =
        ∑ r ∈ Finset.range (ofLex g i).toNat,
          (c (r + 1) • SummableFamily.powers si r).coeff
            (g - toLex (Finsupp.single i (1 : ℤ))) := by
      refine SummableFamily.coeff_hsum_eq_sum_of_subset fun r hr ↦ ?_
      rw [Set.mem_ofPred_eq] at hr
      change (c (r + 1) • SummableFamily.powers si r).coeff _ ≠ 0 at hr
      rw [hF] at hr
      by_cases hc : toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ)) = g
      · rw [Finset.mem_coe, Finset.mem_range]
        have hc' : toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ) +
            Finsupp.single j (0 : ℤ)) = g := by simpa using hc
        have := (singleAddExp_le_of_eq hc').1; omega
      · rw [ite_eq_right hc] at hr; exact absurd rfl hr
    have hrhs : (∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
          ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
            if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
              (if p = 0 ∧ 0 < m then c m else 0) * ((u⁻¹ : Kˣ) : K) ^ m *
                ((v⁻¹ : Kˣ) : K) ^ p
            else 0) =
        ∑ r ∈ Finset.range (ofLex g i).toNat,
          if toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ)) = g then
            c (r + 1) * ((u⁻¹ : Kˣ) : K) ^ (r + 1)
          else 0 := by
      rw [Finset.sum_range_succ' (fun m ↦ ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
        if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
          (if p = 0 ∧ 0 < m then c m else 0) * ((u⁻¹ : Kˣ) : K) ^ m *
            ((v⁻¹ : Kˣ) : K) ^ p
        else 0)]
      have hz0 : (∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
          if toLex (Finsupp.single i ((0 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g then
            (if p = 0 ∧ (0 : ℕ) < 0 then c 0 else 0) * ((u⁻¹ : Kˣ) : K) ^ 0 *
              ((v⁻¹ : Kˣ) : K) ^ p
          else 0) = 0 := Finset.sum_eq_zero fun p _ ↦ by simp
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_range_succ' (fun p ↦
        if toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g then
          (if p = 0 ∧ 0 < r + 1 then c (r + 1) else 0) * ((u⁻¹ : Kˣ) : K) ^ (r + 1) *
            ((v⁻¹ : Kˣ) : K) ^ p
        else 0)]
      have hp0 : (∑ p ∈ Finset.range (ofLex g j).toNat,
          if toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ) +
              Finsupp.single j ((p + 1 : ℕ) : ℤ)) = g then
            (if p + 1 = 0 ∧ 0 < r + 1 then c (r + 1) else 0) *
              ((u⁻¹ : Kˣ) : K) ^ (r + 1) * ((v⁻¹ : Kˣ) : K) ^ (p + 1)
          else 0) = 0 := Finset.sum_eq_zero fun p _ ↦ by simp
      rw [hp0, zero_add]
      simp
    rw [hsub, hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hF]
    split_ifs <;> [rw [pow_succ']; rw [mul_zero]]; ring
  · rw [ite_eq_right hg, SummableFamily.coeff_hsum_eq_sum_of_subset (t := ∅)]
    · simp
    · intro r hr; rw [Set.mem_ofPred_eq] at hr
      change (c (r + 1) • SummableFamily.powers si r).coeff _ ≠ 0 at hr
      rw [hF] at hr
      by_cases hc : toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ)) = g
      · have hc' : toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ) +
            Finsupp.single j (0 : ℤ)) = g := by simpa using hc
        exact absurd (singleAddExp_le_of_eq hc').2.2 hg
      · rw [ite_eq_right hc] at hr; exact absurd rfl hr

private lemma posOrderUnivSeries_smul_zVar_eq_biv_right (K : Type*) [Field K] {n : ℕ} (c : ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    posOrderUnivSeries K c ((v : K) • zVar K n j) =
      bivNonnegSeries K (fun m p ↦ if m = 0 ∧ 0 < p then c p else 0) i j
        ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
  rw [posOrderUnivSeries_smul_zVar_eq_biv_left K c j i v u, bivNonnegSeries_swap]

private lemma posOrderBivSeries_smul_zVar_eq_biv (K : Type*) [Field K] {n : ℕ} (c : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    posOrderBivSeries K c ((u : K) • zVar K n i) ((v : K) • zVar K n j) =
      bivNonnegSeries K (fun m p ↦ if m = 0 ∨ p = 0 then 0 else c m p) i j
        ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
  have hpos_i := orderTop_inv_smul_zVar_pos K i u
  have hpos_j := orderTop_inv_smul_zVar_pos K j v
  set si : LSeries K n := HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) ((u⁻¹ : Kˣ) : K)
  set sj : LSeries K n := HahnSeries.single (toLex (Finsupp.single j (1 : ℤ))) ((v⁻¹ : Kˣ) : K)
  have hinv_i : ((u : K) • zVar K n i)⁻¹ = si := inv_smul_zVar_eq_single K i u
  have hinv_j : ((v : K) • zVar K n j)⁻¹ = sj := inv_smul_zVar_eq_single K j v
  have hpos_si : 0 < si.orderTop := hinv_i ▸ hpos_i
  have hpos_sj : 0 < sj.orderTop := hinv_j ▸ hpos_j
  set gij : Lex (Fin n →₀ ℤ) :=
    toLex (Finsupp.single i (1 : ℤ)) + toLex (Finsupp.single j (1 : ℤ))
  let F := SummableFamily.smulFamily (fun q : ℕ × ℕ ↦ c (q.1 + 1) (q.2 + 1))
    (SummableFamily.mul (SummableFamily.powers si) (SummableFamily.powers sj))
  have hcond (a b : ℕ) (g : Lex (Fin n →₀ ℤ)) :
      toLex (Finsupp.single i (a : ℤ)) + toLex (Finsupp.single j (b : ℤ)) = g - gij ↔
        toLex (Finsupp.single i ((a + 1 : ℕ) : ℤ) + Finsupp.single j ((b + 1 : ℕ) : ℤ)) = g := by
    rw [eq_sub_iff_add_eq]
    constructor <;> intro h <;> apply ofLex.injective <;> ext s <;>
    · have hs := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x s) h
      simp only [gij, ofLex_add, ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply,
        Nat.cast_add, Nat.cast_one] at hs ⊢
      omega
  have hF (a b : ℕ) (g : Lex (Fin n →₀ ℤ)) : (F (a, b)).coeff (g - gij) =
      if toLex (Finsupp.single i ((a + 1 : ℕ) : ℤ) + Finsupp.single j ((b + 1 : ℕ) : ℤ)) = g then
        c (a + 1) (b + 1) * ((u⁻¹ : Kˣ) : K) ^ a * ((v⁻¹ : Kˣ) : K) ^ b
      else 0 := by
    change (c (a + 1) (b + 1) • (SummableFamily.powers si a * SummableFamily.powers sj b)).coeff
        (g - gij) = _
    rw [SummableFamily.powers_of_orderTop_pos hpos_si,
      SummableFamily.powers_of_orderTop_pos hpos_sj, single_one_pow, single_one_pow,
      HahnSeries.single_mul_single, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single,
      eq_comm (a := g - gij)]
    by_cases h1 : toLex (Finsupp.single i (a : ℤ)) + toLex (Finsupp.single j (b : ℤ)) = g - gij
    · rw [ite_eq_left h1, ite_eq_left ((hcond a b g).mp h1)]; ring
    · rw [ite_eq_right h1, ite_eq_right (mt (hcond a b g).mpr h1), mul_zero]
  ext g
  rw [posOrderBivSeries_def, ite_eq_left hpos_i, ite_eq_left hpos_j, mul_comm, hinv_i, hinv_j,
    HahnSeries.single_mul_single, HahnSeries.coeff_single_mul, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg]
    have hsub : F.hsum.coeff (g - gij) =
        ∑ q ∈ Finset.range (ofLex g i).toNat ×ˢ Finset.range (ofLex g j).toNat,
          (F q).coeff (g - gij) := by
      refine SummableFamily.coeff_hsum_eq_sum_of_subset fun q hq ↦ ?_
      rw [Set.mem_ofPred_eq, hF] at hq
      by_cases hc :
          toLex (Finsupp.single i ((q.1 + 1 : ℕ) : ℤ) + Finsupp.single j ((q.2 + 1 : ℕ) : ℤ)) = g
      · have hle := singleAddExp_le_of_eq hc
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩)
      · rw [ite_eq_right hc] at hq; exact absurd rfl hq
    have hrhs : (∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
          ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
            if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
              (if m = 0 ∨ p = 0 then 0 else c m p) * ((u⁻¹ : Kˣ) : K) ^ m *
                ((v⁻¹ : Kˣ) : K) ^ p
            else 0) =
        ∑ a ∈ Finset.range (ofLex g i).toNat, ∑ b ∈ Finset.range (ofLex g j).toNat,
          if toLex (Finsupp.single i ((a + 1 : ℕ) : ℤ) +
              Finsupp.single j ((b + 1 : ℕ) : ℤ)) = g then
            c (a + 1) (b + 1) * ((u⁻¹ : Kˣ) : K) ^ (a + 1) * ((v⁻¹ : Kˣ) : K) ^ (b + 1)
          else 0 := by
      rw [Finset.sum_range_succ' (fun m ↦ ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
        if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
          (if m = 0 ∨ p = 0 then 0 else c m p) * ((u⁻¹ : Kˣ) : K) ^ m *
            ((v⁻¹ : Kˣ) : K) ^ p
        else 0)]
      have hz0 : (∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
          if toLex (Finsupp.single i ((0 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g then
            (if (0 : ℕ) = 0 ∨ p = 0 then 0 else c 0 p) * ((u⁻¹ : Kˣ) : K) ^ 0 *
              ((v⁻¹ : Kˣ) : K) ^ p
          else 0) = 0 := Finset.sum_eq_zero fun p _ ↦ by simp
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_range_succ' (fun p ↦
        if toLex (Finsupp.single i ((a + 1 : ℕ) : ℤ) + Finsupp.single j (p : ℤ)) = g then
          (if a + 1 = 0 ∨ p = 0 then 0 else c (a + 1) p) * ((u⁻¹ : Kˣ) : K) ^ (a + 1) *
            ((v⁻¹ : Kˣ) : K) ^ p
        else 0)]
      have hp0 : (if toLex (Finsupp.single i ((a + 1 : ℕ) : ℤ) +
            Finsupp.single j ((0 : ℕ) : ℤ)) = g then
          (if a + 1 = 0 ∨ (0 : ℕ) = 0 then 0 else c (a + 1) 0) *
            ((u⁻¹ : Kˣ) : K) ^ (a + 1) * ((v⁻¹ : Kˣ) : K) ^ 0
        else 0) = 0 := by simp
      rw [hp0, add_zero]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp
    rw [hsub, hrhs, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hF]
    split_ifs <;> [rw [pow_succ', pow_succ']; rw [mul_zero]]; ring
  · rw [ite_eq_right hg, SummableFamily.coeff_hsum_eq_sum_of_subset (t := ∅)]
    · simp
    · intro ⟨a, b⟩ hq; rw [Set.mem_ofPred_eq, hF] at hq
      by_cases hc :
          toLex (Finsupp.single i ((a + 1 : ℕ) : ℤ) + Finsupp.single j ((b + 1 : ℕ) : ℤ)) = g
      · exact absurd (singleAddExp_le_of_eq hc).2.2 hg
      · rw [ite_eq_right hc] at hq; exact absurd rfl hq

private lemma negOnePow_succ_add_one {K : Type*} [Ring K] (m : ℕ) :
    ((((m + 1 : ℕ) : ℤ) + 1).negOnePow : K) = (-1 : K) ^ m := by
  rw [show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by omega, Int.cast_negOnePow_natCast,
    pow_add]
  norm_num

private lemma negOnePow_succ_add_succ_add_one {K : Type*} [Ring K] (m p : ℕ) :
    (((((m + 1 : ℕ) : ℤ) + ((p + 1 : ℕ) : ℤ) + 1)).negOnePow : K) = -(-1 : K) ^ (m + p) := by
  rw [show ((m + 1 : ℕ) : ℤ) + ((p + 1 : ℕ) : ℤ) + 1 = ((m + p + 3 : ℕ) : ℤ) by omega,
    Int.cast_negOnePow_natCast, show m + p + 3 = (m + p + 1) + 2 by omega, pow_add, pow_succ]
  norm_num

private lemma posOrderUnivSeries_mul_posOrderUnivSeries (K : Type*) [Field K] {n : ℕ}
    (c₁ c₂ : ℕ → K) (x y : LSeries K n) :
    posOrderUnivSeries K c₁ x * posOrderUnivSeries K c₂ y =
      posOrderBivSeries K (fun m p ↦ c₁ m * c₂ p) x y := by
  rw [posOrderUnivSeries_def, posOrderUnivSeries_def, posOrderBivSeries_def]
  by_cases hx : 0 < x⁻¹.orderTop
  · by_cases hy : 0 < y⁻¹.orderTop
    · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left hx, ite_eq_left hy]
      set F₁ := SummableFamily.smulFamily (fun m : ℕ ↦ c₁ (m + 1)) (SummableFamily.powers x⁻¹)
      set F₂ := SummableFamily.smulFamily (fun p : ℕ ↦ c₂ (p + 1)) (SummableFamily.powers y⁻¹)
      have hfam : F₁.mul F₂ =
          SummableFamily.smulFamily (fun q : ℕ × ℕ ↦ c₁ (q.1 + 1) * c₂ (q.2 + 1))
            (SummableFamily.mul (SummableFamily.powers x⁻¹) (SummableFamily.powers y⁻¹)) := by
        apply SummableFamily.ext
        rintro ⟨a, b⟩
        change (c₁ (a + 1) • SummableFamily.powers x⁻¹ a) *
            (c₂ (b + 1) • SummableFamily.powers y⁻¹ b) =
          (c₁ (a + 1) * c₂ (b + 1)) •
            (SummableFamily.powers x⁻¹ a * SummableFamily.powers y⁻¹ b)
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      calc (F₁.hsum * x⁻¹) * (F₂.hsum * y⁻¹)
          = (F₁.hsum * F₂.hsum) * (x⁻¹ * y⁻¹) := by ring
        _ = (F₁.mul F₂).hsum * (x⁻¹ * y⁻¹) := by rw [← SummableFamily.hsum_mul]
        _ = _ := by rw [hfam]
    · simp [hx, hy]
  · simp [hx]

private lemma t0BKP_mul_t0BKP_eq_biv (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    t0BKP K aBKP (-((u : K) • zVar K n i)) * t0BKP K aBKP ((v : K) • zVar K n j) =
      bivNonnegSeries K
        (fun m p ↦ if m = 0 ∨ p = 0 then 0 else (-1 : K) ^ m * aBKP m 0 * aBKP p 0)
        i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
  have hneg_u : ((((-u : Kˣ)⁻¹ : Kˣ) : K)) = -((u⁻¹ : Kˣ) : K) := by
    rw [inv_neg, Units.val_neg, Units.val_inv_eq_inv_val]
  rw [t0BKP_def, t0BKP_def, neg_smul_zVar_eq_unit, posOrderUnivSeries_mul_posOrderUnivSeries,
    posOrderBivSeries_smul_zVar_eq_biv, hneg_u, bivNonnegSeries_neg_left]
  refine bivNonnegSeries_congr (fun m p ↦ ?_) i j _ _
  by_cases hmp : m = 0 ∨ p = 0
  · simp [hmp]
  · simp [hmp, mul_assoc]

/-- Skew-symmetry of `genSeriesBKP` under swapping `(i, u) ↔ (j, v)` whenever `aBKP` is
skew-symmetric (`Zhang_Type_B.tex` lines 353 and 396). -/
theorem genSeriesBKP_swap (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m p, aBKP p m = -aBKP m p) (i j : Fin n) (u v : Kˣ) :
    genSeriesBKP K aBKP j i v u = -genSeriesBKP K aBKP i j u v := by
  rw [genSeriesBKP_def, genSeriesBKP_def, bivNonnegSeries_swap, ← neg_one_smul K,
    bivNonnegSeries_smul]
  refine bivNonnegSeries_congr (fun m p ↦ ?_) i j _ _
  rcases m with _ | m' <;> rcases p with _ | p'
  · simp [coeffBKPSeries_def]
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, and_false, false_and, ↓reduceIte,
      hskew 0 (p' + 1)]
    ring
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, and_false, false_and, ↓reduceIte,
      hskew (m' + 1) 0]
    ring
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, and_self, ↓reduceIte,
      hskew (p' + 1) (m' + 1)]
    rw [add_comm ((p' + 1 : ℕ) : ℤ) ((m' + 1 : ℕ) : ℤ)]
    ring

/-- Equivalence between the two forms of `A^{BKP}(w, z)` in `Zhang_Type_B.tex` lines 396 and
400 (`\eqref{affBKP}`) under skew-symmetry `aBKP p m = -aBKP m p`. -/
theorem genSeriesBKP_eq_skew_split (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p) (i j : Fin n) (u v : Kˣ) :
    genSeriesBKP K aBKP i j u v =
      bivNonnegSeries K
        (fun m p ↦ if 0 < m ∧ 0 < p then (((m + p : ℤ) + 1).negOnePow : K) * aBKP m p else 0)
        i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) -
      (2⁻¹ : K) •
        (posOrderUnivSeries K (fun m ↦ (m : ℤ).negOnePow * aBKP m 0) ((u : K) • zVar K n i) -
         posOrderUnivSeries K (fun p ↦ (p : ℤ).negOnePow * aBKP p 0) ((v : K) • zVar K n j)) := by
  rw [genSeriesBKP_def, posOrderUnivSeries_smul_zVar_eq_biv_left K _ i j u v,
    posOrderUnivSeries_smul_zVar_eq_biv_right K _ i j u v, bivNonnegSeries_sub,
    bivNonnegSeries_smul, bivNonnegSeries_sub]
  refine bivNonnegSeries_congr (fun m p ↦ ?_) i j _ _
  rcases m with _ | m' <;> rcases p with _ | p'
  · simp [coeffBKPSeries_def]
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, and_false, false_and, lt_self_iff_false,
      Nat.zero_lt_succ, true_and, ↓reduceIte, zero_sub, hskew 0 (p' + 1)]
    have hp1 : (((p' + 1 : ℕ) : ℤ).negOnePow : K) = -(((p' + 1 : ℕ) : ℤ) + 1).negOnePow := by
      rw [negOnePow_succ_add_one, Int.cast_negOnePow_natCast, pow_succ]
      ring
    rw [hp1]
    ring
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, and_false, lt_self_iff_false,
      and_true, Nat.zero_lt_succ, ↓reduceIte, sub_zero]
    have hm1 : (((m' + 1 : ℕ) : ℤ).negOnePow : K) = -(((m' + 1 : ℕ) : ℤ) + 1).negOnePow := by
      rw [negOnePow_succ_add_one, Int.cast_negOnePow_natCast, pow_succ]
      ring
    rw [hm1]
    ring
  · simp [coeffBKPSeries_def]

private lemma neg_four_smul_genSeriesBKP_eq (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p)
    (i j : Fin n) (u v : Kˣ) :
    (-4 : K) • genSeriesBKP K aBKP i j u (-v) =
      2 * sBKP K aBKP (-((u : K) • zVar K n i)) ((v : K) • zVar K n j) +
        (2 * t0BKP K aBKP (-((u : K) • zVar K n i)) -
        2 * t0BKP K aBKP ((v : K) • zVar K n j)) := by
  have hneg_u : ((((-u : Kˣ)⁻¹ : Kˣ) : K)) = -((u⁻¹ : Kˣ) : K) := by
    rw [inv_neg, Units.val_neg, Units.val_inv_eq_inv_val]
  have hneg_v : ((((-v : Kˣ)⁻¹ : Kˣ) : K)) = -((v⁻¹ : Kˣ) : K) := by
    rw [inv_neg, Units.val_neg, Units.val_inv_eq_inv_val]
  rw [genSeriesBKP_def, hneg_v, bivNonnegSeries_neg_right, bivNonnegSeries_smul,
    sBKP_def, s0BKP_def, neg_neg, neg_smul_zVar_eq_unit, posOrderBivSeries_smul_zVar_eq_biv,
    two_mul_LSeries_eq_smul, t0BKP_def, t0BKP_def, two_mul_LSeries_eq_smul,
    two_mul_LSeries_eq_smul,
    posOrderUnivSeries_smul_zVar_eq_biv_left K _ i j (-u) v,
    posOrderUnivSeries_smul_zVar_eq_biv_right K _ i j u v, hneg_u,
    bivNonnegSeries_neg_left, bivNonnegSeries_neg_left, bivNonnegSeries_smul,
    bivNonnegSeries_smul, bivNonnegSeries_smul, bivNonnegSeries_sub, bivNonnegSeries_add]
  refine bivNonnegSeries_congr (K := K) (fun m p ↦ ?_) i j _ _
  rcases m with _ | m' <;> rcases p with _ | p'
  · simp [coeffBKPSeries_def]
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, and_false, true_or, ↓reduceIte,
      mul_zero, Nat.zero_lt_succ, and_self, lt_self_iff_false, hskew 0 (p' + 1),
      negOnePow_succ_add_one]
    have hsq : (-1 : K) ^ (p' * 2) = 1 := by rw [mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [pow_succ (-1 : K) p']
    ring_nf
    rw [hsq, mul_one]
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, false_and, or_true, ↓reduceIte,
      mul_zero, Nat.zero_lt_succ, and_self, lt_self_iff_false, negOnePow_succ_add_one]
    rw [pow_succ (-1 : K) m']
    ring
  · simp only [coeffBKPSeries_def, Nat.succ_ne_zero, and_self, false_or, false_and, ↓reduceIte,
      Nat.zero_lt_succ, mul_zero, sub_zero, add_zero, hskew (m' + 1) (p' + 1),
      negOnePow_succ_add_succ_add_one]
    rw [pow_add (-1 : K) m' p', pow_succ (-1 : K) p', pow_succ (-1 : K) m']
    have hsq : ((-1 : K) ^ p') ^ 2 = 1 := neg_one_pow_sq p'
    calc (-4 : K) * (((-1 : K) ^ p' * -1) * (-((-1 : K) ^ m' * (-1 : K) ^ p') *
          aBKP (m' + 1) (p' + 1)))
        = -4 * ((-1 : K) ^ p') ^ 2 * (-1 : K) ^ m' * aBKP (m' + 1) (p' + 1) := by ring
      _ = -4 * 1 * (-1 : K) ^ m' * aBKP (m' + 1) (p' + 1) := by rw [hsq]
      _ = 2 * ((-1 : K) ^ m' * -1 * (aBKP (m' + 1) (p' + 1) - -aBKP (m' + 1) (p' + 1))) := by
          ring

private lemma invAddQuot_neg_neg (K : Type*) [Field K] {n : ℕ} (a b : LSeries K n) :
    invAddQuot K (-a) (-b) = invAddQuot K a b := by
  classical
  have hneg_zero : -a + -b = 0 ↔ a + b = 0 := by
    rw [← neg_add, neg_eq_zero]
  rw [invAddQuot_def, invAddQuot_def]
  by_cases hab : a + b = 0
  · rw [ite_eq_left (hneg_zero.mpr hab), ite_eq_left hab]
  · rw [ite_eq_right (mt hneg_zero.mp hab), ite_eq_right hab, ← neg_add, neg_div_neg_eq]

private lemma invAddDiffQuot_neg_neg (K : Type*) [Field K] {n : ℕ} (a b : LSeries K n) :
    invAddDiffQuot K (-a) (-b) = invAddDiffQuot K a b := by
  rw [invAddDiffQuot_def, invAddDiffQuot_def, invAddQuot_neg_neg, invAddQuot_neg_neg]

/-- Kernel identification for Wang--Yang's piecewise kernel `xiBKP`:
$(-4)\,\xi(u z_i, -v z_j) = f(s, t_0)(-u z_i, v z_j)$ for every $i, j$ (requiring $u = v$ on the
diagonal $i = j$, as satisfied along any $n$-cycle). -/
theorem neg_four_smul_xiBKP_eq_fKernelLSeries (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p)
    {i j : Fin n} {u v : Kˣ} (hdiag : i = j → u = v) :
    (-4 : K) • xiBKP K aBKP i j u (-v) =
      fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
        (-((u : K) • zVar K n i)) ((v : K) • zVar K n j) := by
  rw [fKernelLSeries_eq, add_sub_assoc, ← neg_four_smul_genSeriesBKP_eq K aBKP hskew i j u v]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [xiBKP_def, ite_eq_left hij, hatABKP_def, smul_sub, smul_sub, smul_smul, smul_smul]
    have hinv : invAddDiffQuot K (-((u : K) • zVar K n i)) ((v : K) • zVar K n j) =
        1 + (2 : K) • altTailBKP K i j u (-v) := by
      rw [← invAddDiffQuot_neg_neg K (-((u : K) • zVar K n i)) ((v : K) • zVar K n j),
        neg_neg, neg_smul_zVar_eq_unit, invAddDiffQuot_smul_zVar_of_lt K hij u (-v),
        two_mul_LSeries_eq_smul]
    rw [hinv]
    have h40 : (4 : K) ≠ 0 := by norm_num
    have h20 : (2 : K) ≠ 0 := by norm_num
    have h41 : (-4 : K) * (4⁻¹ : K) = -1 := by field_simp
    have h42 : (-4 : K) * (2⁻¹ : K) = -2 := by field_simp; norm_num
    rw [h41, h42]
    module
  · have huv := hdiag rfl
    subst huv
    rw [xiBKP_def, ite_eq_right (lt_irrefl i), ite_eq_left rfl, invAddDiffQuot_neg_self, add_zero]
  · rw [xiBKP_def, ite_eq_right (lt_asymm hij), ite_eq_right hij.ne', hatABKP_def,
      genSeriesBKP_swap K aBKP hskew, smul_neg, smul_sub, smul_sub, smul_neg,
      smul_smul, smul_smul]
    have hinv : invAddDiffQuot K (-((u : K) • zVar K n i)) ((v : K) • zVar K n j) =
        -1 - (2 : K) • altTailBKP K j i (-v) u := by
      rw [← invAddDiffQuot_neg_neg K (-((u : K) • zVar K n i)) ((v : K) • zVar K n j),
        neg_neg, neg_smul_zVar_eq_unit, invAddDiffQuot_smul_zVar_of_gt K hij u (-v),
        two_mul_LSeries_eq_smul]
    rw [hinv]
    have h40 : (4 : K) ≠ 0 := by norm_num
    have h20 : (2 : K) ≠ 0 := by norm_num
    have h41 : (-4 : K) * (4⁻¹ : K) = -1 := by field_simp
    have h42 : (-4 : K) * (2⁻¹ : K) = -2 := by field_simp; norm_num
    rw [h41, h42]
    module

/-- Kernel identification for the KP-embedding kernel `hatAKP`:
$v z_j \hat{A}^{KP}(u z_i, v z_j) = g(s, t_0)(-u z_i, v z_j)$ for every $i, j$ (requiring $u = v$ on
the diagonal $i = j$). -/
theorem zVar_mul_hatAKP_eq_gKernelLSeries (K : Type*) [Field K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p)
    {i j : Fin n} {u v : Kˣ} (hdiag : i = j → u = v) :
    ((v : K) • zVar K n j) * hatAKP K (affKPOfBKP K aBKP) i j u v =
      gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
        (-((u : K) • zVar K n i)) ((v : K) • zVar K n j) := by
  rw [hatAKP_def, mul_add, gKernelLSeries_eq]
  have hinv_part : ((v : K) • zVar K n j) * invSubExpansion K i j u v =
      -invAddQuot K (-((u : K) • zVar K n i)) ((v : K) • zVar K n j) := by
    by_cases hij : i = j
    · subst hij
      have huv := hdiag rfl
      subst huv
      rw [invSubExpansion_def, ite_eq_left rfl, mul_zero, invAddQuot_def,
        ite_eq_left (neg_add_cancel ((u : K) • zVar K n i)), neg_zero]
    · have hne : -((u : K) • zVar K n i) + (v : K) • zVar K n j ≠ 0 := by
        simpa using smul_zVar_add_smul_zVar_ne_zero K hij (-u) v
      have hne' : (u : K) • zVar K n i - (v : K) • zVar K n j ≠ 0 := by
        intro h0; apply hne; rw [← sub_eq_neg_add, ← neg_eq_zero, neg_sub]; exact h0
      classical
      rw [invSubExpansion_def, ite_eq_right hij, invAddQuot_def, ite_eq_right hne,
        ← div_eq_mul_inv, ← neg_div, div_eq_div_iff hne' hne]
      ring
  have hgen_part : ((v : K) • zVar K n j) * genSeriesKP K (affKPOfBKP K aBKP) i j u v =
      sBKP K aBKP (-((u : K) • zVar K n i)) ((v : K) • zVar K n j) +
        2 * t0BKP K aBKP (-((u : K) • zVar K n i)) * (1 - t0BKP K aBKP ((v : K) • zVar K n j)) := by
    have hneg_u : ((((-u : Kˣ)⁻¹ : Kˣ) : K)) = -((u⁻¹ : Kˣ) : K) := by
      rw [inv_neg, Units.val_neg, Units.val_inv_eq_inv_val]
    rw [mul_sub, mul_one, mul_assoc (2 : LSeries K n) (t0BKP K aBKP (-((u : K) • zVar K n i))),
      two_mul_LSeries_eq_smul, two_mul_LSeries_eq_smul, t0BKP_mul_t0BKP_eq_biv,
      zVar_mul_genSeriesKP_eq_biv, sBKP_def, s0BKP_def, neg_neg, neg_smul_zVar_eq_unit,
      posOrderBivSeries_smul_zVar_eq_biv, t0BKP_def,
      posOrderUnivSeries_smul_zVar_eq_biv_left K _ i j (-u) v, hneg_u,
      bivNonnegSeries_neg_left, bivNonnegSeries_neg_left, bivNonnegSeries_smul,
      bivNonnegSeries_smul, bivNonnegSeries_sub, bivNonnegSeries_add]
    refine bivNonnegSeries_congr (K := K) (fun m p ↦ ?_) i j _ _
    rcases m with _ | m' <;> rcases p with _ | p'
    · simp
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, affKPOfBKP_zero,
        or_true, mul_zero, Nat.zero_lt_succ, and_self, sub_zero, zero_add]
      have hsign : (((m' : ℤ) + 1).negOnePow : K) = (-1 : K) ^ (m' + 1) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast]
      rw [hsign]
      ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, affKPOfBKP_succ,
        or_self, Nat.zero_lt_succ, false_and, mul_zero, hskew (m' + 1) (p' + 1), hskew 0 (p' + 1)]
      have hsign : (((m' : ℤ) + 1).negOnePow : K) = (-1 : K) ^ (m' + 1) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast]
      rw [hsign]
      ring
  rw [hinv_part, hgen_part]
  ring

end KernelIdentifications
end Papers.arxiv_2506_00451
end
