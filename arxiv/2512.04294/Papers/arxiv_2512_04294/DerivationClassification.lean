module

/- Source paper attribution (adapted work): Mohsen Ben Abdallah and Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294 (https://arxiv.org/abs/2512.04294), DOI:
   10.1016/j.geomphys.2026.105833, Copyright © 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Adapted/modified into Lean 4 formalization; no endorsement implied. -/

public import Papers.arxiv_2512_04294.Derivations

/-!
# Classification of Derivations and Lie Superderivations on Modified Witt Algebras

Complete classification theorems for ordinary Witt derivations and $\mathbb{Z}/2\mathbb{Z}$-graded
Lie superderivations on `ModifiedWitt K` over a characteristic-zero field `K`:

- Every ordinary Witt derivation decomposes uniquely as `adMap a + c • outerEvenDeriv K` for a
  unique `(a, c) : ModifiedWitt K × K` (`isWittDerivation_iff_existsUnique`).
- Every even Witt derivation (`IsHomogeneous D (grading K) (grading K) 0`) and every parity-`0` Lie
  superderivation decomposes uniquely as `adMap (a : ModifiedWitt K) + c • outerEvenDeriv K` for a
  unique `(a, c) : ↥(grading K 0) × K` (`isEvenWittDerivation_iff_existsUnique`,
  `isLieSuperderivation_zero_iff_existsUnique`).
- Every parity-`1` Lie superderivation decomposes uniquely as
  `adMap (a : ModifiedWitt K) + c • outerOddSuperderiv K` for a unique `(a, c) : ↥(grading K 1) × K`
  (`isLieSuperderivation_one_iff_existsUnique`).

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.isWittDerivation_iff_existsUnique`: unique
  decomposition of ordinary Witt derivations into `adMap a + c • outerEvenDeriv K`.
- `Papers.arxiv_2512_04294.ModifiedWitt.isEvenWittDerivation_iff_existsUnique`: unique
  decomposition of parity-`0` homogeneous Witt derivations.
- `Papers.arxiv_2512_04294.ModifiedWitt.isLieSuperderivation_zero_iff_existsUnique`: unique
  decomposition of parity-`0` Lie superderivations.
- `Papers.arxiv_2512_04294.ModifiedWitt.isLieSuperderivation_one_iff_existsUnique`: unique
  decomposition of parity-`1` Lie superderivations into `adMap a + c • outerOddSuperderiv K`.

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{prop:derivations}`, `main.tex:377-379`): complete derivation and graded
    superderivation classification results (`isWittDerivation_iff_existsUnique`,
    `isEvenWittDerivation_iff_existsUnique`, `isLieSuperderivation_zero_iff_existsUnique`,
    `isLieSuperderivation_one_iff_existsUnique`).
-/

@[expose] public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section DerivationClassification

private lemma witt_cocycle_seq_eq {K : Type*} [Field K] [CharZero K] (f : ℤ → K)
    (hf0 : f 0 = 0)
    (hrec : ∀ m n : ℤ, ((m - n : ℤ) : K) * f (m + n) = ((m - n : ℤ) : K) * (f m + f n))
    (m : ℤ) : f m = (m : K) * f 1 := by
  have hstep (k n : ℤ) (hk : k - n ≠ 0) : f (k + n) = f k + f n := by
    have h := hrec k n
    have hdiff : ((k - n : ℤ) : K) * (f (k + n) - (f k + f n)) = 0 := by linear_combination h
    exact sub_eq_zero.mp (eq_zero_of_int_mul_eq_zero hk hdiff)
  have hf_neg1 : f (-1) = -f 1 := by
    have h := hstep 1 (-1) (by omega)
    rw [add_neg_cancel, hf0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hf2 : f 2 = 2 * f 1 := by
    have h := hstep 2 (-1) (by omega)
    rw [show (2 : ℤ) + (-1) = 1 by omega, hf_neg1] at h
    linear_combination -h
  have hnat (k : ℕ) : f (k : ℤ) = (k : K) * f 1 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | k
      · simpa using hf0
      · simp
      · simpa using hf2
      · have h := hstep ((k + 2 : ℕ) : ℤ) 1 (by omega)
        have ihk := ih (k + 2) (by omega)
        rw [show ((k + 2 : ℕ) : ℤ) + 1 = ((k + 3 : ℕ) : ℤ) by omega] at h
        rw [h, ihk]
        push_cast; ring
  have hneg (k : ℕ) : f (-(k : ℤ)) = (-(k : ℤ) : K) * f 1 := by
    induction k with
    | zero => simpa using hf0
    | succ k ih =>
      have h := hstep (-(k + 1 : ℕ)) 1 (by omega)
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at h
      rw [ih] at h
      have h' : f (-((k + 1 : ℕ) : ℤ)) = (-(k : ℤ) : K) * f 1 - f 1 := eq_sub_of_add_eq h.symm
      rw [h']
      push_cast; ring
  rcases m with k | k
  · simpa using hnat k
  · simpa [Int.negSucc_eq] using hneg (k + 1)

private lemma witt_const_seq_eq {K : Type*} [Field K] [CharZero K] (f : ℤ → K)
    (hrec : ∀ m n : ℤ, ((m - n - 1 : ℤ) : K) * f (m + n) = ((m - n - 1 : ℤ) : K) * f n)
    (n : ℤ) : f n = f 0 := by
  have hne1 (k : ℤ) (hk : k ≠ 1) : f k = f 0 := by
    have h := hrec k 0
    rw [add_zero, sub_zero] at h
    have hdiff : ((k - 1 : ℤ) : K) * (f k - f 0) = 0 := by linear_combination h
    exact sub_eq_zero.mp (eq_zero_of_int_mul_eq_zero (by omega : k - 1 ≠ 0) hdiff)
  by_cases hn1 : n = 1
  · subst hn1
    have h := hrec (-1) 2
    have h2 : f 2 = f 0 := hne1 2 (by omega)
    rw [show (-1 : ℤ) + 2 = 1 by omega, h2] at h
    have hdiff : ((-4 : ℤ) : K) * (f 1 - f 0) = 0 := by linear_combination h
    exact sub_eq_zero.mp (eq_zero_of_int_mul_eq_zero (by omega : (-4 : ℤ) ≠ 0) hdiff)
  · exact hne1 n hn1

private lemma adMap_adjust_L_zero {K : Type*} [Field K] [CharZero K]
    (D : ModifiedWitt K →ₗ[K] ModifiedWitt K)
    (hLL : ∀ m n : ℤ, D ⁅L K m, L K n⁆ = ⁅D (L K m), L K n⁆ + ⁅L K m, D (L K n)⁆) :
    ∃ a : ModifiedWitt K, ∀ m : ℤ, (D - adMap a) (L K m) = 0 := by
  let y := D (L K 0)
  let a₀ : ModifiedWitt K :=
    (y.evenPart.sum fun k c ↦ if k = 0 then 0 else (c / (k : K)) • L K k) +
      (y.oddPart.sum fun k c ↦ if k = -1 then 0 else (c / ((k + 1 : ℤ) : K)) • G K k)
  have ha₀_L0 : ⁅a₀, L K 0⁆ = y - y.evenPart 0 • L K 0 - y.oddPart (-1) • G K (-1) := by
    have hev : (∑ k ∈ y.evenPart.support,
        if k = 0 then (0 : ModifiedWitt K) else (y.evenPart k / (k : K)) • ⁅L K k, L K 0⁆) =
        (∑ k ∈ y.evenPart.support, y.evenPart k • L K k) - y.evenPart 0 • L K 0 := by
      have hterm (k : ℤ) :
          (if k = 0 then (0 : ModifiedWitt K) else (y.evenPart k / (k : K)) • ⁅L K k, L K 0⁆) =
            if k = 0 then 0 else y.evenPart k • L K k := by
        split_ifs with hk
        · rfl
        · rw [lie_L_L, sub_zero, add_zero, smul_smul,
            div_mul_cancel₀ _ (int_cast_ne_zero_of_ne_zero hk)]
      simp_rw [hterm]
      by_cases h0 : (0 : ℤ) ∈ y.evenPart.support
      · rw [← Finset.add_sum_erase _ _ h0, ite_eq_left rfl, zero_add]
        have hsum : (∑ k ∈ y.evenPart.support.erase 0,
            if k = 0 then (0 : ModifiedWitt K) else y.evenPart k • L K k) =
            ∑ k ∈ y.evenPart.support.erase 0, y.evenPart k • L K k :=
          Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)
        rw [hsum, ← Finset.add_sum_erase _ _ h0]; abel
      · rw [Finsupp.notMem_support_iff.mp h0, zero_smul, sub_zero]
        exact Finset.sum_congr rfl fun k hk ↦
          ite_eq_right (fun hk0 : k = 0 ↦ h0 (hk0 ▸ hk))
    have hod : (∑ k ∈ y.oddPart.support,
        if k = -1 then (0 : ModifiedWitt K) else
          (y.oddPart k / ((k + 1 : ℤ) : K)) • ⁅G K k, L K 0⁆) =
        (∑ k ∈ y.oddPart.support, y.oddPart k • G K k) - y.oddPart (-1) • G K (-1) := by
      have hterm (k : ℤ) :
          (if k = -1 then (0 : ModifiedWitt K) else
            (y.oddPart k / ((k + 1 : ℤ) : K)) • ⁅G K k, L K 0⁆) =
            if k = -1 then 0 else y.oddPart k • G K k := by
        split_ifs with hk
        · rfl
        · rw [lie_G_L, sub_zero, add_zero, smul_smul,
            div_mul_cancel₀ _ (int_cast_ne_zero_of_ne_zero (by omega : k + 1 ≠ 0))]
      simp_rw [hterm]
      by_cases h1 : (-1 : ℤ) ∈ y.oddPart.support
      · rw [← Finset.add_sum_erase _ _ h1, ite_eq_left rfl, zero_add]
        have hsum : (∑ k ∈ y.oddPart.support.erase (-1),
            if k = -1 then (0 : ModifiedWitt K) else y.oddPart k • G K k) =
            ∑ k ∈ y.oddPart.support.erase (-1), y.oddPart k • G K k :=
          Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)
        rw [hsum, ← Finset.add_sum_erase _ _ h1]; abel
      · rw [Finsupp.notMem_support_iff.mp h1, zero_smul, sub_zero]
        exact Finset.sum_congr rfl fun k hk ↦
          ite_eq_right (fun hk1 : k = -1 ↦ h1 (hk1 ▸ hk))
    dsimp [a₀]
    simp only [Finsupp.sum, add_lie, sum_lie, apply_ite (fun z ↦ ⁅z, L K 0⁆), zero_lie, smul_lie,
      hev, hod]
    have hy_sum : y = (∑ k ∈ y.evenPart.support, y.evenPart k • L K k) +
        (∑ k ∈ y.oddPart.support, y.oddPart k • G K k) := by
      simpa [Finsupp.sum] using eq_sum y
    conv_rhs => lhs; lhs; rw [hy_sum]
    abel
  let D' : ModifiedWitt K →ₗ[K] ModifiedWitt K := D - adMap a₀
  have hD'LL : ∀ m n : ℤ,
      D' ⁅L K m, L K n⁆ = ⁅D' (L K m), L K n⁆ + ⁅L K m, D' (L K n)⁆ := fun m n ↦ by
    simp only [D', LinearMap.sub_apply, hLL, (isWittDerivation_ad a₀).map_bracket,
      sub_lie, lie_sub]
    abel
  have hD'L0_form : D' (L K 0) = y.evenPart 0 • L K 0 + y.oddPart (-1) • G K (-1) := by
    simp only [D', LinearMap.sub_apply, adMap_apply, ha₀_L0]
    change y - (y - y.evenPart 0 • L K 0 - y.oddPart (-1) • G K (-1)) = _
    abel
  have hL0_rel (m : ℤ) :
      ⁅L K 0, D' (L K m)⁆ + (m : K) • D' (L K m) =
        (m : K) • (y.evenPart 0 • L K m + y.oddPart (-1) • G K (m - 1)) := by
    have h := hD'LL 0 m
    rw [lie_L_L, zero_sub, zero_add, map_smul, hD'L0_form, add_lie, smul_lie, smul_lie,
      lie_L_L, lie_G_L, zero_sub, zero_add, show (-1 : ℤ) - m + 1 = -m by omega,
      show (-1 : ℤ) + m = m - 1 by omega] at h
    have heq : ((-m : ℤ) : K) • D' (L K m) = -((m : K) • D' (L K m)) := by
      rw [Int.cast_neg, neg_smul]
    rw [heq] at h
    have h2 : ⁅L K 0, D' (L K m)⁆ + (m : K) • D' (L K m) =
        -(y.evenPart 0 • ((-m : ℤ) : K) • L K m +
          y.oddPart (-1) • ((-m : ℤ) : K) • G K (m - 1)) := by
      calc
        ⁅L K 0, D' (L K m)⁆ + (m : K) • D' (L K m)
            = ⁅L K 0, D' (L K m)⁆ - (-((m : K) • D' (L K m))) := by abel
        _ = ⁅L K 0, D' (L K m)⁆ -
              (y.evenPart 0 • ((-m : ℤ) : K) • L K m +
                y.oddPart (-1) • ((-m : ℤ) : K) • G K (m - 1) + ⁅L K 0, D' (L K m)⁆) := by
              rw [← h]
        _ = -(y.evenPart 0 • ((-m : ℤ) : K) • L K m +
              y.oddPart (-1) • ((-m : ℤ) : K) • G K (m - 1)) := by abel
    rw [h2]
    simp only [Int.cast_neg, neg_smul, smul_neg, neg_add_rev, neg_neg, smul_add,
      smul_comm (m : K)]
    abel
  have hL0_1 := hL0_rel 1
  have hy0 : y.evenPart 0 = 0 := by
    have hc := congrArg (fun z : ModifiedWitt K ↦ z.evenPart 1) hL0_1
    have hL0x := (lie_L_zero_evenPart_oddPart (D' (L K 1)) 1).1
    simp only [add_evenPart, smul_evenPart, L_evenPart, G_evenPart, Finsupp.coe_add,
      Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      ↓reduceIte, mul_one, smul_zero, add_zero, one_smul, Int.cast_one] at hc hL0x
    rw [hL0x] at hc
    linear_combination -hc
  have hy1 : y.oddPart (-1) = 0 := by
    have hc := congrArg (fun z : ModifiedWitt K ↦ z.oddPart 0) hL0_1
    have hL0x := (lie_L_zero_evenPart_oddPart (D' (L K 1)) 0).2
    simp only [add_oddPart, smul_oddPart, L_oddPart, G_oddPart, Finsupp.coe_add,
      Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      sub_self, ↓reduceIte, mul_one, smul_zero, zero_add] at hc hL0x
    rw [hL0x] at hc
    linear_combination -hc
  have hD'L0 : D' (L K 0) = 0 := by rw [hD'L0_form, hy0, hy1, zero_smul, zero_smul, add_zero]
  have hD'Lm_diag (m : ℤ) :
      D' (L K m) = (D' (L K m)).evenPart m • L K m +
        (D' (L K m)).oddPart (m - 1) • G K (m - 1) := by
    have hm := hL0_rel m
    rw [hy0, hy1, zero_smul, zero_smul, add_zero, smul_zero] at hm
    ext j
    · by_cases hjm : j = m
      · subst hjm; simp [L_evenPart, G_evenPart]
      · have hc := congrArg (fun z : ModifiedWitt K ↦ z.evenPart j) hm
        have hL0x := (lie_L_zero_evenPart_oddPart (D' (L K m)) j).1
        simp only [add_evenPart, smul_evenPart, Finsupp.coe_add, Pi.add_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, zero_evenPart,
          Finsupp.coe_zero, Pi.zero_apply] at hc
        rw [hL0x] at hc
        have hmul : ((m - j : ℤ) : K) * (D' (L K m)).evenPart j = 0 := by
          calc
            ((m - j : ℤ) : K) * (D' (L K m)).evenPart j
                = -((j : ℤ) : K) * (D' (L K m)).evenPart j +
                    (m : K) * (D' (L K m)).evenPart j := by
              push_cast; ring
            _ = 0 := hc
        have hzj := eq_zero_of_int_mul_eq_zero (by omega : m - j ≠ 0) hmul
        simp [hzj, hjm, L_evenPart, G_evenPart]
    · by_cases hjm : j = m - 1
      · subst hjm; simp [L_oddPart, G_oddPart]
      · have hc := congrArg (fun z : ModifiedWitt K ↦ z.oddPart j) hm
        have hL0x := (lie_L_zero_evenPart_oddPart (D' (L K m)) j).2
        simp only [add_oddPart, smul_oddPart, Finsupp.coe_add, Pi.add_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, zero_oddPart,
          Finsupp.coe_zero, Pi.zero_apply] at hc
        rw [hL0x] at hc
        have hmul : ((m - 1 - j : ℤ) : K) * (D' (L K m)).oddPart j = 0 := by
          calc
            ((m - 1 - j : ℤ) : K) * (D' (L K m)).oddPart j
                = -((j + 1 : ℤ) : K) * (D' (L K m)).oddPart j +
                    (m : K) * (D' (L K m)).oddPart j := by
              push_cast; ring
            _ = 0 := hc
        have hzj := eq_zero_of_int_mul_eq_zero (by omega : m - 1 - j ≠ 0) hmul
        simp [hzj, hjm, L_oddPart, G_oddPart]
  let u : ℤ → K := fun m ↦ (D' (L K m)).evenPart m
  let v : ℤ → K := fun m ↦ (D' (L K m)).oddPart (m - 1)
  have huv_rec (m n : ℤ) :
      ((m - n : ℤ) : K) * u (m + n) = ((m - n : ℤ) : K) * (u m + u n) ∧
        ((m - n : ℤ) : K) * v (m + n) = ((m - n : ℤ) : K) * (v m + v n) := by
    have h := hD'LL m n
    rw [lie_L_L, map_smul, hD'Lm_diag (m + n), hD'Lm_diag m, hD'Lm_diag n] at h
    simp only [add_lie, smul_lie, lie_add, lie_smul, lie_L_L, lie_G_L, lie_L_G,
      show m - 1 - n + 1 = m - n by omega, show m - 1 + n = m + n - 1 by omega,
      show m - (n - 1) - 1 = m - n by omega, show m + (n - 1) = m + n - 1 by omega] at h
    have hce := congrArg (fun z : ModifiedWitt K ↦ z.evenPart (m + n)) h
    have hco := congrArg (fun z : ModifiedWitt K ↦ z.oddPart (m + n - 1)) h
    simp only [add_evenPart, smul_evenPart, L_evenPart, G_evenPart, add_oddPart, smul_oddPart,
      L_oddPart, G_oddPart, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply, ↓reduceIte, mul_one, smul_zero, add_zero, zero_add]
      at hce hco
    refine ⟨?_, ?_⟩
    · linear_combination hce
    · linear_combination hco
  have hu0 : u 0 = 0 := by simp [u, hD'L0]
  have hv0 : v 0 = 0 := by simp [v, hD'L0]
  have hu_eq (m : ℤ) : u m = (m : K) * u 1 :=
    witt_cocycle_seq_eq u hu0 (fun m n ↦ (huv_rec m n).1) m
  have hv_eq (m : ℤ) : v m = (m : K) * v 1 :=
    witt_cocycle_seq_eq v hv0 (fun m n ↦ (huv_rec m n).2) m
  let b : ModifiedWitt K := u 1 • L K 0 + v 1 • G K (-1)
  refine ⟨a₀ - b, fun m ↦ ?_⟩
  have hsub : (D - adMap (a₀ - b)) (L K m) = D' (L K m) + adMap b (L K m) := by
    simp only [D', adMap_sub, LinearMap.sub_apply]
    abel
  rw [hsub, hD'Lm_diag m]
  change u m • L K m + v m • G K (m - 1) + adMap b (L K m) = 0
  rw [hu_eq m, hv_eq m, mul_comm (m : K) (u 1), mul_comm (m : K) (v 1)]
  simp only [adMap_apply, b, add_lie, smul_lie, lie_L_L, lie_G_L, zero_sub,
    show (-1 : ℤ) - m + 1 = -m by omega, show (-1 : ℤ) + m = m - 1 by omega,
    Int.cast_neg, neg_smul, smul_neg, mul_smul]
  abel_nf

private lemma deriv_classify_aux {K : Type*} [Field K] [CharZero K]
    (D : ModifiedWitt K →ₗ[K] ModifiedWitt K)
    (hLL : ∀ m n : ℤ, D ⁅L K m, L K n⁆ = ⁅D (L K m), L K n⁆ + ⁅L K m, D (L K n)⁆)
    (hLG : ∀ m n : ℤ, D ⁅L K m, G K n⁆ = ⁅D (L K m), G K n⁆ + ⁅L K m, D (G K n)⁆) :
    ∃ a : ModifiedWitt K, ∃ p c : K,
      D = adMap a + p • outerOddSuperderiv K + c • outerEvenDeriv K := by
  obtain ⟨a, ha⟩ := adMap_adjust_L_zero D hLL
  let D'' : ModifiedWitt K →ₗ[K] ModifiedWitt K := D - adMap a
  have hD''L : ∀ m : ℤ, D'' (L K m) = 0 := ha
  have hD''LG : ∀ m n : ℤ,
      D'' ⁅L K m, G K n⁆ = ⁅D'' (L K m), G K n⁆ + ⁅L K m, D'' (G K n)⁆ := fun m n ↦ by
    simp only [D'', LinearMap.sub_apply, hLG, (isWittDerivation_ad a).map_bracket, sub_lie, lie_sub]
    abel
  have hD''Gn_diag (n : ℤ) :
      D'' (G K n) = (D'' (G K n)).evenPart (n + 1) • L K (n + 1) +
        (D'' (G K n)).oddPart n • G K n := by
    have hn := hD''LG 0 n
    rw [lie_L_G, zero_sub, zero_add, map_smul, hD''L 0, zero_lie, zero_add] at hn
    have heq : ⁅L K 0, D'' (G K n)⁆ + ((n + 1 : ℤ) : K) • D'' (G K n) = 0 := by
      have hsub : ⁅L K 0, D'' (G K n)⁆ - ((-n - 1 : ℤ) : K) • D'' (G K n) = 0 :=
        sub_eq_zero.mpr hn.symm
      rwa [show (-n - 1 : ℤ) = -(n + 1) by omega, Int.cast_neg, neg_smul, sub_neg_eq_add]
        at hsub
    ext j
    · by_cases hjn : j = n + 1
      · subst hjn; simp [L_evenPart, G_evenPart]
      · have hc := congrArg (fun z : ModifiedWitt K ↦ z.evenPart j) heq
        have hL0x := (lie_L_zero_evenPart_oddPart (D'' (G K n)) j).1
        simp only [add_evenPart, smul_evenPart, Finsupp.coe_add, Pi.add_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, zero_evenPart,
          Finsupp.coe_zero, Pi.zero_apply] at hc
        rw [hL0x] at hc
        have hmul : ((n + 1 - j : ℤ) : K) * (D'' (G K n)).evenPart j = 0 := by
          calc
            ((n + 1 - j : ℤ) : K) * (D'' (G K n)).evenPart j
                = -((j : ℤ) : K) * (D'' (G K n)).evenPart j +
                    ((n + 1 : ℤ) : K) * (D'' (G K n)).evenPart j := by
              push_cast; ring
            _ = 0 := hc
        have hzj := eq_zero_of_int_mul_eq_zero (by omega : n + 1 - j ≠ 0) hmul
        simp [hzj, hjn, L_evenPart, G_evenPart]
    · by_cases hjn : j = n
      · subst hjn; simp [L_oddPart, G_oddPart]
      · have hc := congrArg (fun z : ModifiedWitt K ↦ z.oddPart j) heq
        have hL0x := (lie_L_zero_evenPart_oddPart (D'' (G K n)) j).2
        simp only [add_oddPart, smul_oddPart, Finsupp.coe_add, Pi.add_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, zero_oddPart,
          Finsupp.coe_zero, Pi.zero_apply] at hc
        rw [hL0x] at hc
        have hmul : ((n - j : ℤ) : K) * (D'' (G K n)).oddPart j = 0 := by
          calc
            ((n - j : ℤ) : K) * (D'' (G K n)).oddPart j
                = -((j + 1 : ℤ) : K) * (D'' (G K n)).oddPart j +
                    ((n + 1 : ℤ) : K) * (D'' (G K n)).oddPart j := by
              push_cast; ring
            _ = 0 := hc
        have hzj := eq_zero_of_int_mul_eq_zero (by omega : n - j ≠ 0) hmul
        simp [hzj, hjn, L_oddPart, G_oddPart]
  let pseq : ℤ → K := fun n ↦ (D'' (G K n)).evenPart (n + 1)
  let qseq : ℤ → K := fun n ↦ (D'' (G K n)).oddPart n
  have hpq_rec (m n : ℤ) :
      ((m - n - 1 : ℤ) : K) * pseq (m + n) = ((m - n - 1 : ℤ) : K) * pseq n ∧
        ((m - n - 1 : ℤ) : K) * qseq (m + n) = ((m - n - 1 : ℤ) : K) * qseq n := by
    have h := hD''LG m n
    rw [lie_L_G, map_smul, hD''L m, zero_lie, zero_add, hD''Gn_diag (m + n),
      hD''Gn_diag n] at h
    simp only [lie_add, lie_smul, lie_L_L, lie_L_G,
      show m - (n + 1) = m - n - 1 by omega, show m + (n + 1) = m + n + 1 by omega] at h
    have hce := congrArg (fun z : ModifiedWitt K ↦ z.evenPart (m + n + 1)) h
    have hco := congrArg (fun z : ModifiedWitt K ↦ z.oddPart (m + n)) h
    simp only [add_evenPart, smul_evenPart, L_evenPart, G_evenPart, add_oddPart, smul_oddPart,
      L_oddPart, G_oddPart, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      ↓reduceIte, mul_one, smul_zero, add_zero, zero_add] at hce hco
    refine ⟨?_, ?_⟩
    · exact hce.trans (mul_comm _ _)
    · exact hco.trans (mul_comm _ _)
  have hp_eq (n : ℤ) : pseq n = pseq 0 :=
    witt_const_seq_eq pseq (fun m n ↦ (hpq_rec m n).1) n
  have hq_eq (n : ℤ) : qseq n = qseq 0 :=
    witt_const_seq_eq qseq (fun m n ↦ (hpq_rec m n).2) n
  refine ⟨a, pseq 0, qseq 0, ?_⟩
  refine linearMap_ext_LG (fun m ↦ ?_) (fun n ↦ ?_)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, outerOddSuperderiv_L,
      outerEvenDeriv_L, smul_zero, add_zero]
    have hm := hD''L m
    dsimp [D''] at hm
    exact sub_eq_zero.mp hm
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, outerOddSuperderiv_G,
      outerEvenDeriv_G]
    have hn := hD''Gn_diag n
    change D (G K n) - adMap a (G K n) = pseq n • L K (n + 1) + qseq n • G K n at hn
    rw [hp_eq n, hq_eq n] at hn
    rw [eq_add_of_sub_eq hn]
    abel

/-- Classification of ordinary Witt derivations over a characteristic-zero field `K`:
`D` is a Witt derivation if and only if there exists a unique `(a, c) : ModifiedWitt K × K` such
that `D = adMap a + c • outerEvenDeriv K`. -/
theorem isWittDerivation_iff_existsUnique {K : Type*} [Field K] [CharZero K]
    (D : ModifiedWitt K →ₗ[K] ModifiedWitt K) :
    IsWittDerivation D ↔
      ∃! p : ModifiedWitt K × K, D = adMap p.1 + p.2 • outerEvenDeriv K := by
  constructor
  · intro hD
    obtain ⟨a, p, c, hDeq⟩ :=
      deriv_classify_aux D (fun m n ↦ hD.map_bracket _ _) (fun m n ↦ hD.map_bracket _ _)
    have hp_deriv : IsWittDerivation (p • outerOddSuperderiv K) := by
      have heq : p • outerOddSuperderiv K = D - (adMap a + c • outerEvenDeriv K) := by
        rw [hDeq]; abel
      rw [heq]
      exact isWittDerivation_sub hD
        (isWittDerivation_add (isWittDerivation_ad a)
          (isWittDerivation_smul c isWittDerivation_outerEvenDeriv))
    have hGG := hp_deriv.map_bracket (G K 1) (G K 0)
    simp only [lie_G_G, map_zero, LinearMap.smul_apply, outerOddSuperderiv_G, smul_lie,
      lie_smul, lie_L_G, lie_G_L] at hGG
    have hc := congrArg (fun z : ModifiedWitt K ↦ z.oddPart 2) hGG
    simp only [zero_oddPart, Finsupp.coe_zero, Pi.zero_apply, add_oddPart, smul_oddPart,
      G_oddPart, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply] at hc
    norm_num at hc
    have h2p : (2 : K) * p = 0 := by linear_combination -hc
    have hp0 : p = 0 := (mul_eq_zero.mp h2p).resolve_left (by norm_num)
    rw [hp0, zero_smul, add_zero] at hDeq
    refine ⟨(a, c), hDeq, ?_⟩
    rintro ⟨a', c'⟩ hD'
    have hdiff : adMap (a' - a) + (c' - c) • outerEvenDeriv K = 0 := by
      rw [adMap_sub, sub_smul]
      have hsub : D - D = (adMap a' + c' • outerEvenDeriv K) -
          (adMap a + c • outerEvenDeriv K) := by
        rw [← hD', ← hDeq]
      rw [sub_self] at hsub
      rw [hsub]; abel
    have hL : ∀ m : ℤ, ⁅a' - a, L K m⁆ = 0 := fun m ↦ by
      have hm := LinearMap.congr_fun hdiff (L K m)
      simpa [outerEvenDeriv_L, adMap_apply] using hm
    have ha' : a' = a := sub_eq_zero.mp (eq_zero_of_lie_L_eq_zero hL)
    have hc' : c' = c := by
      have hG0 := LinearMap.congr_fun hdiff (G K 0)
      rw [ha', sub_self, adMap_zero, LinearMap.zero_apply, zero_add, LinearMap.smul_apply,
        outerEvenDeriv_G] at hG0
      have hg := congrArg (fun z : ModifiedWitt K ↦ z.oddPart 0) hG0
      simp only [smul_oddPart, G_oddPart, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, ↓reduceIte, mul_one, zero_oddPart, Finsupp.coe_zero,
        Pi.zero_apply] at hg
      exact sub_eq_zero.mp hg
    exact Prod.ext ha' hc'
  · rintro ⟨⟨a, c⟩, rfl, _⟩
    exact isWittDerivation_add (isWittDerivation_ad a)
      (isWittDerivation_smul c isWittDerivation_outerEvenDeriv)

/-- Classification of even Witt derivations over a characteristic-zero field `K`: when `D` is
homogeneous of parity `0`, `D` is a Witt derivation if and only if there exists a unique
`(a, c) : ↥(grading K 0) × K` with `D = adMap (a : ModifiedWitt K) + c • outerEvenDeriv K`. -/
theorem isEvenWittDerivation_iff_existsUnique {K : Type*} [Field K] [CharZero K]
    {D : ModifiedWitt K →ₗ[K] ModifiedWitt K}
    (hD : TauCeti.LinearMap.IsHomogeneous D (grading K) (grading K) 0) :
    IsWittDerivation D ↔
      ∃! p : ↥(grading K 0) × K, D = adMap (p.1 : ModifiedWitt K) + p.2 • outerEvenDeriv K := by
  constructor
  · intro hderiv
    obtain ⟨⟨a, c⟩, hDeq, huniq⟩ := (isWittDerivation_iff_existsUnique D).mp hderiv
    have had_hom : TauCeti.LinearMap.IsHomogeneous (adMap a) (grading K) (grading K) 0 := by
      have heq : adMap a = D - c • outerEvenDeriv K := by rw [hDeq]; abel
      rw [heq]
      exact hD.sub (isHomogeneous_outerEvenDeriv.smul c)
    have ha1_L : ∀ m : ℤ, ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ = 0 := fun m ↦ by
      have h0mem : ⁅a, L K m⁆ ∈ grading K 0 := by
        simpa [adMap_apply] using had_hom.map_mem (L_mem_zero m)
      have ha0mem : ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ ∈ grading K 0 := by
        simpa only [← lieSuperalgebra_bracket_eq, zero_add] using
          LieSuperalgebra.bracket_mem_grading (Superalgebra.proj_mem (grading K) 0 a) (L_mem_zero m)
      have h1mem0 : ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ ∈ grading K 0 := by
        have hsum : ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ +
            ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ = ⁅a, L K m⁆ := by
          rw [← add_lie, Superalgebra.proj_zero_add_proj_one]
        have hsub : ⁅a, L K m⁆ - ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ =
            ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ := by
          rw [← hsum]; abel
        rw [← hsub]
        exact sub_mem h0mem ha0mem
      have h1mem1 : ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ ∈ grading K 1 := by
        simpa only [← lieSuperalgebra_bracket_eq, add_zero] using
          LieSuperalgebra.bracket_mem_grading (Superalgebra.proj_mem (grading K) 1 a) (L_mem_zero m)
      exact Superalgebra.eq_zero_of_mem_of_mem_add_one (grading K) h1mem0 h1mem1
    have ha1_0 : Superalgebra.proj (grading K) 1 a = 0 := eq_zero_of_lie_L_eq_zero ha1_L
    have ha_mem : a ∈ grading K 0 := by
      rw [← Superalgebra.proj_zero_add_proj_one (grading K) a, ha1_0, add_zero]
      exact Superalgebra.proj_mem (grading K) 0 a
    refine ⟨(⟨a, ha_mem⟩, c), hDeq, ?_⟩
    rintro ⟨⟨a', ha'⟩, c'⟩ hD'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (a', c') hD')
    rfl
  · rintro ⟨⟨a, c⟩, rfl, _⟩
    exact isWittDerivation_add (isWittDerivation_ad (a : ModifiedWitt K))
      (isWittDerivation_smul c isWittDerivation_outerEvenDeriv)

/-- Classification of even Lie superderivations over a characteristic-zero field `K`:
`D` is a parity-`0` Lie superderivation iff there exists a unique `(a, c) : ↥(grading K 0) × K`
with `D = adMap (a : ModifiedWitt K) + c • outerEvenDeriv K`. -/
theorem isLieSuperderivation_zero_iff_existsUnique {K : Type*} [Field K] [CharZero K]
    (D : ModifiedWitt K →ₗ[K] ModifiedWitt K) :
    LieSuperalgebra.IsLieSuperderivation (grading K) 0 D ↔
      ∃! p : ↥(grading K 0) × K, D = adMap (p.1 : ModifiedWitt K) + p.2 • outerEvenDeriv K := by
  constructor
  · intro hD
    rw [LieSuperalgebra.isLieSuperderivation_iff] at hD
    have hderiv : IsWittDerivation D := by
      rw [isWittDerivation_iff]
      intro x y
      rw [← Superalgebra.proj_zero_add_proj_one (grading K) x, map_add, add_lie]
      have h0 := hD.2 0 _ (Superalgebra.proj_mem (grading K) 0 x) y
      have h1 := hD.2 1 _ (Superalgebra.proj_mem (grading K) 1 x) y
      simp only [Superalgebra.koszulSign_zero_left, one_smul, lieSuperalgebra_bracket_eq] at h0 h1
      rw [map_add, h0, h1]
      simp only [add_lie]; abel
    exact (isEvenWittDerivation_iff_existsUnique hD.1).mp hderiv
  · rintro ⟨⟨⟨a, ha⟩, c⟩, rfl, _⟩
    exact (isLieSuperderivation_ad ha).add (isLieSuperderivation_zero_outerEvenDeriv.smul c)

/-- Classification of odd Lie superderivations over a characteristic-zero field `K`:
`D` is a parity-`1` Lie superderivation iff there exists a unique `(a, c) : ↥(grading K 1) × K`
with `D = adMap (a : ModifiedWitt K) + c • outerOddSuperderiv K`. -/
theorem isLieSuperderivation_one_iff_existsUnique {K : Type*} [Field K] [CharZero K]
    (D : ModifiedWitt K →ₗ[K] ModifiedWitt K) :
    LieSuperalgebra.IsLieSuperderivation (grading K) 1 D ↔
      ∃! p : ↥(grading K 1) × K,
        D = adMap (p.1 : ModifiedWitt K) + p.2 • outerOddSuperderiv K := by
  constructor
  · intro hD
    have hLL : ∀ m n : ℤ, D ⁅L K m, L K n⁆ = ⁅D (L K m), L K n⁆ + ⁅L K m, D (L K n)⁆ :=
      fun m n ↦ by
        have h := hD.leibniz (L_mem_zero m) (L K n)
        simpa only [Superalgebra.koszulSign_zero_right, one_smul,
          lieSuperalgebra_bracket_eq] using h
    have hLG : ∀ m n : ℤ, D ⁅L K m, G K n⁆ = ⁅D (L K m), G K n⁆ + ⁅L K m, D (G K n)⁆ :=
      fun m n ↦ by
        have h := hD.leibniz (L_mem_zero m) (G K n)
        simpa only [Superalgebra.koszulSign_zero_right, one_smul,
          lieSuperalgebra_bracket_eq] using h
    obtain ⟨a, p, c, hDeq⟩ := deriv_classify_aux D hLL hLG
    have ha0_L : ∀ m : ℤ, ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ = 0 := fun m ↦ by
      have hD_L : D (L K m) ∈ grading K 1 := by
        simpa only [zero_add] using hD.map_mem (L_mem_zero m)
      have ha_L : ⁅a, L K m⁆ ∈ grading K 1 := by
        have hm := LinearMap.congr_fun hDeq (L K m)
        rw [hm] at hD_L
        simpa only [LinearMap.add_apply, LinearMap.smul_apply, outerOddSuperderiv_L,
          outerEvenDeriv_L, smul_zero, add_zero, adMap_apply] using hD_L
      have ha1_L : ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ ∈ grading K 1 := by
        simpa only [← lieSuperalgebra_bracket_eq, add_zero] using
          LieSuperalgebra.bracket_mem_grading (Superalgebra.proj_mem (grading K) 1 a) (L_mem_zero m)
      have ha0_mem1 : ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ ∈ grading K 1 := by
        have hsum : ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ +
            ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ = ⁅a, L K m⁆ := by
          rw [← add_lie, Superalgebra.proj_zero_add_proj_one]
        have hsub : ⁅a, L K m⁆ - ⁅Superalgebra.proj (grading K) 1 a, L K m⁆ =
            ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ := by
          rw [← hsum]; abel
        rw [← hsub]
        exact sub_mem ha_L ha1_L
      have ha0_mem0 : ⁅Superalgebra.proj (grading K) 0 a, L K m⁆ ∈ grading K 0 := by
        simpa only [← lieSuperalgebra_bracket_eq, zero_add] using
          LieSuperalgebra.bracket_mem_grading (Superalgebra.proj_mem (grading K) 0 a) (L_mem_zero m)
      exact Superalgebra.eq_zero_of_mem_of_mem_add_one (grading K) ha0_mem0 ha0_mem1
    have ha0_0 : Superalgebra.proj (grading K) 0 a = 0 := eq_zero_of_lie_L_eq_zero ha0_L
    have ha_mem : a ∈ grading K 1 := by
      rw [← Superalgebra.proj_zero_add_proj_one (grading K) a, ha0_0, zero_add]
      exact Superalgebra.proj_mem (grading K) 1 a
    have hD_G0 : D (G K 0) ∈ grading K 0 := by
      simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using hD.map_mem (G_mem_one 0)
    have haG0 : ⁅a, G K 0⁆ = 0 := by
      rw [eq_sum a, mem_grading_one_iff.mp ha_mem]
      simp [Finsupp.sum, sum_lie, smul_lie]
    have hcG0 : c • G K 0 ∈ grading K 0 := by
      have hm := LinearMap.congr_fun hDeq (G K 0)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, adMap_apply, haG0, zero_add,
        outerOddSuperderiv_G, outerEvenDeriv_G] at hm
      have hsub : D (G K 0) - p • L K 1 = c • G K 0 := by
        rw [hm]; abel
      rw [← hsub]
      exact sub_mem hD_G0 (Submodule.smul_mem _ _ (L_mem_zero 1))
    have hc_mem1 : c • G K 0 ∈ grading K 1 := Submodule.smul_mem _ _ (G_mem_one 0)
    have hcG0_eq : c • G K 0 = 0 :=
      Superalgebra.eq_zero_of_mem_of_mem_add_one (grading K) hcG0 hc_mem1
    have hc0 : c = 0 := by
      have h0 := congrArg (fun z : ModifiedWitt K ↦ z.oddPart 0) hcG0_eq
      simpa using h0
    rw [hc0, zero_smul, add_zero] at hDeq
    refine ⟨(⟨a, ha_mem⟩, p), hDeq, ?_⟩
    rintro ⟨⟨a', ha'⟩, p'⟩ hD'
    have hdiff : adMap (a' - a) + (p' - p) • outerOddSuperderiv K = 0 := by
      rw [adMap_sub, sub_smul]
      have hsub : D - D = (adMap a' + p' • outerOddSuperderiv K) -
          (adMap a + p • outerOddSuperderiv K) := by
        rw [← hD', ← hDeq]
      rw [sub_self] at hsub
      rw [hsub]; abel
    have hL : ∀ m : ℤ, ⁅a' - a, L K m⁆ = 0 := fun m ↦ by
      have hm := LinearMap.congr_fun hdiff (L K m)
      simpa [outerOddSuperderiv_L, adMap_apply] using hm
    have ha'eq : a' = a := sub_eq_zero.mp (eq_zero_of_lie_L_eq_zero hL)
    have hp'eq : p' = p := by
      have hG0 := LinearMap.congr_fun hdiff (G K 0)
      rw [ha'eq, sub_self, adMap_zero, LinearMap.zero_apply, zero_add, LinearMap.smul_apply,
        outerOddSuperderiv_G] at hG0
      have hg := congrArg (fun z : ModifiedWitt K ↦ z.evenPart 1) hG0
      simp only [smul_evenPart, L_evenPart, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, zero_evenPart, Finsupp.coe_zero, Pi.zero_apply] at hg
      norm_num at hg
      exact sub_eq_zero.mp hg
    exact Prod.ext (Subtype.ext ha'eq) hp'eq
  · rintro ⟨⟨⟨a, ha⟩, c⟩, rfl, _⟩
    exact (isLieSuperderivation_ad ha).add (isLieSuperderivation_one_outerOddSuperderiv.smul c)

end DerivationClassification

end ModifiedWitt

end Papers.arxiv_2512_04294
