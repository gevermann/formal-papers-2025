module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.Counting

import Mathlib.Tactic.Ring

/-!
# Permutation and Wreath Containment Counts

This module formalizes the fiber-counting relation between `Equiv.Perm (ZMod n)` and
`Wreath n k`, single-block containment counts (`main.tex:229-239`), and two-disjoint-block
containment counts `q_{S,T}` when `k ∣ n` (`main.tex:484`), re-exporting `Counting`.

## Main declarations

* `card_perm_wreathObj_mem_eq`: fiber-counting relation between permutations and wreaths.
* `card_perm_containing_slice`:
  `#{π | T ∈ (wreathObj n k π).val} = (n / gcd n k) * k! * (n - k)!`.
* `card_wreath_containing_mul_of_dvd'`, `card_wreath_containing_of_dvd'`,
  `card_wreath_containing_of_dvd`: divisible-case wreath containment counts (`main.tex:235, 482`).
* `card_wreath_containing_mul_of_not_dvd`, `card_wreath_containing_of_not_dvd`:
  repaired non-divisible wreath containment counts (`main.tex:229`).
* `card_perm_containing_two_disjoint_of_dvd`, `card_wreath_containing_pair_of_dvd`:
  two-disjoint-block containment counts `q_{S,T}` when `k ∣ n` (`main.tex:484`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 2
(lines 229–239) and Section 4 (lines 482–484).

## Formalization Notes

The literal `k ∤ n` containment count `(n - k)! k! / (2 (g!)^{n/g})` requires `1 ≤ k`,
`2 * k ≤ n`, `¬ k ∣ n` (failing e.g. at `(4, 3)`; see `CountingLambda`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

/-! ### 1. Fiber Counting and Single-Block Containment Counts -/

/-- Fiber counting from `Equiv.Perm (ZMod n)` to `Wreath n k`: for any `s : Finset (Wreath n k)`,
the number of permutations `π` with `wreathObj n k π ∈ s` equals `#s` times the stabilizer size
of `wreathId n k`. -/
theorem card_perm_wreathObj_mem_eq (n k : ℕ) [NeZero n] (s : Finset (Wreath n k)) :
    #(Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ wreathObj n k π ∈ s) =
      #s * Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) := by
  have hpart : (Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ wreathObj n k π ∈ s) =
      s.biUnion (fun ℱ ↦ Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
        wreathObj n k π = ℱ) := by
    ext π
    simp
  have hdisj : (s : Set (Wreath n k)).PairwiseDisjoint
      (fun ℱ ↦ Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ wreathObj n k π = ℱ) := by
    intro ℱ₁ _ ℱ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro π _ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hpart, Finset.card_biUnion hdisj]
  have hfib : ∀ ℱ ∈ s,
      #(Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ wreathObj n k π = ℱ) =
        Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) := by
    intro ℱ _
    obtain ⟨π₀, hπ₀⟩ := wreathObj_surjective n k ℱ
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun π hπ ↦ (⟨π₀⁻¹ * π, by
        have hw : wreathObj n k π = π • wreathId n k := by
          rw [wreathId_def, smul_wreathObj, mul_one]
        have hw0 : wreathObj n k π₀ = π₀ • wreathId n k := by
          rw [wreathId_def, smul_wreathObj, mul_one]
        have hsm : π • wreathId n k = π₀ • wreathId n k := by
          rw [← hw, ← hw0, (Finset.mem_filter.mp hπ).2, hπ₀]
        rw [MulAction.mem_stabilizer_iff, mul_smul, hsm, inv_smul_smul]⟩ :
        MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)))
      (fun π _ ↦ Finset.mem_univ _)
      (fun π₁ _ π₂ _ hEq ↦ mul_left_cancel (congrArg Subtype.val hEq))
      (fun ⟨τ, hτ⟩ _ ↦ ⟨π₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hstab : τ • wreathId n k = wreathId n k := MulAction.mem_stabilizer_iff.mp hτ
        have hw : wreathObj n k (π₀ * τ) = (π₀ * τ) • wreathId n k := by
          rw [wreathId_def, smul_wreathObj, mul_one]
        have hw0 : wreathObj n k π₀ = π₀ • wreathId n k := by
          rw [wreathId_def, smul_wreathObj, mul_one]
        rw [hw, mul_smul, hstab, ← hw0, hπ₀]⟩,
        Subtype.ext (inv_mul_cancel_left π₀ τ)⟩)
  calc
    ∑ ℱ ∈ s, #(Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ wreathObj n k π = ℱ)
        = ∑ _ℱ ∈ s, Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) :=
          Finset.sum_congr rfl hfib
    _ = #s * Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) := by
          simp

private lemma card_perm_map_eq {α : Type*} [Fintype α] [DecidableEq α] (B T : Finset α)
    (hBT : #B = #T) :
    #(Finset.univ.filter fun π : Equiv.Perm α ↦ B.map π.toEmbedding = T) =
      (#B).factorial * (Fintype.card α - #B).factorial := by
  obtain ⟨π₀, hπ₀⟩ := permSlice_transitive (⟨B, rfl⟩ : Johnson.Slice α #B) ⟨T, hBT.symm⟩
  have hBπ₀ : B.map π₀.toEmbedding = T := by
    simpa [permSlice_val] using congrArg Subtype.val hπ₀
  have hiff : ∀ π : Equiv.Perm α,
      B.map π.toEmbedding = T ↔ B.map (π₀⁻¹ * π).toEmbedding = B := by
    intro π
    constructor
    · intro hπ
      ext x
      simp only [Finset.mem_map_equiv]
      have h1 : (π₀⁻¹ * π).symm x = π.symm (π₀ x) := by
        rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [h1]
      have hx : π₀ x ∈ T ↔ x ∈ B := by
        rw [← hBπ₀]; simp
      have hpi : π.symm (π₀ x) ∈ B ↔ π₀ x ∈ T := by
        rw [← hπ]; simp [Finset.mem_map_equiv]
      exact hpi.trans hx
    · intro hσ
      ext y
      have hy : π₀⁻¹ y ∈ B ↔ y ∈ T := by
        rw [← hBπ₀]; simp [Finset.mem_map_equiv]
      have h1 : (π₀⁻¹ * π).symm (π₀⁻¹ y) = π.symm y := by
        rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      have h2 : π₀⁻¹ y ∈ B ↔ π.symm y ∈ B := by
        nth_rw 1 [← hσ]
        simp only [Finset.mem_map_equiv, h1]
      have hpi : y ∈ B.map π.toEmbedding ↔ π.symm y ∈ B := by
        simp [Finset.mem_map_equiv]
      exact hpi.trans (h2.symm.trans hy)
  let S_B := {σ : Equiv.Perm α // B.map σ.toEmbedding = B}
  have hcard_filt :
      #(Finset.univ.filter fun π : Equiv.Perm α ↦ B.map π.toEmbedding = T) =
        Fintype.card S_B := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun π ↦ ⟨π₀⁻¹ * π.1, (hiff π.1).mp (Finset.mem_filter.mp π.2).2⟩
        invFun := fun σ ↦ ⟨π₀ * σ.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff (π₀ * σ.1)).mpr (by simpa using σ.2)⟩⟩
        left_inv := fun π ↦ Subtype.ext (mul_inv_cancel_left π₀ π.1)
        right_inv := fun σ ↦ Subtype.ext (inv_mul_cancel_left π₀ σ.1) }
  have hmem_iff : ∀ σ : S_B, ∀ x : α, σ.1 x ∈ B ↔ x ∈ B := by
    intro σ x
    constructor
    · intro hx
      have hx' : σ.1 x ∈ B.map σ.1.toEmbedding := (Finset.ext_iff.mp σ.2 (σ.1 x)).mpr hx
      rw [Finset.mem_map] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact σ.1.injective hyx ▸ hy
    · intro hx
      have hx' : σ.1 x ∈ B.map σ.1.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact (Finset.ext_iff.mp σ.2 (σ.1 x)).mp hx'
  let P := Equiv.Perm ↥B × Equiv.Perm ↥(Finset.univ \ B)
  have heq_prod : S_B ≃ P :=
    { toFun := fun σ ↦
        (σ.1.subtypeEquiv (fun x ↦ (hmem_iff σ x).symm),
         σ.1.subtypeEquiv (fun x ↦ by simp [hmem_iff σ x]))
      invFun := fun p ↦ ⟨
        { toFun := fun x ↦ if hx : x ∈ B then (p.1 ⟨x, hx⟩).1 else
            (p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
          invFun := fun y ↦ if hy : y ∈ B then (p.1.symm ⟨y, hy⟩).1 else
            (p.2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
          left_inv := fun x ↦ by
            by_cases hx : x ∈ B
            · have hy : (p.1 ⟨x, hx⟩).1 ∈ B := (p.1 ⟨x, hx⟩).2
              simp [hx, hy]
            · have hy : (p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ B :=
                (Finset.mem_sdiff.mp
                  (p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
              simp [hx, hy]
          right_inv := fun y ↦ by
            by_cases hy : y ∈ B
            · have hx : (p.1.symm ⟨y, hy⟩).1 ∈ B := (p.1.symm ⟨y, hy⟩).2
              simp [hy, hx]
            · have hx : (p.2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∉ B :=
                (Finset.mem_sdiff.mp
                  (p.2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
              simp [hy, hx] },
        by
          ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            simp only [hx, ↓reduceDIte]
            exact (p.1 ⟨x, hx⟩).2
          · intro hy
            refine ⟨(p.1.symm ⟨y, hy⟩).1, (p.1.symm ⟨y, hy⟩).2, ?_⟩
            have hx : (p.1.symm ⟨y, hy⟩).1 ∈ B := (p.1.symm ⟨y, hy⟩).2
            simp [hx]⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext; ext x
        simp
      right_inv := fun p ↦ by
        ext ⟨x, hx⟩
        · simp [hx]
        · have hx' : x ∉ B := (Finset.mem_sdiff.mp hx).2
          simp [hx'] }
  rw [hcard_filt, Fintype.card_congr heq_prod, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]

/-- Number of permutations `π ∈ S_n` such that `T ∈ (wreathObj n k π).val` (`main.tex:229`):
`(n / gcd n k) * k! * (n - k)!`. -/
theorem card_perm_containing_slice {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (T : Johnson.Slice (ZMod n) k) :
    #(Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ T.1 ∈ (wreathObj n k π).val) =
      (n / Nat.gcd n k) * k.factorial * (n - k).factorial := by
  have hpart : (Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ T.1 ∈ (wreathObj n k π).val) =
      (wreathId n k).val.biUnion (fun B ↦
        Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ B.map π.toEmbedding = T.1) := by
    ext π
    have hw : wreathObj n k π = π • wreathId n k := by
      rw [wreathId_def, smul_wreathObj, mul_one]
    simp only [hw, smul_wreath_val, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image]
  have hdisj : ((wreathId n k).val : Set (Finset (ZMod n))).PairwiseDisjoint
      (fun B ↦ Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ B.map π.toEmbedding = T.1) := by
    intro B₁ _ B₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro π _ h₁ h₂
    exact hne (Finset.map_injective π.toEmbedding (h₁.trans h₂.symm))
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ B ∈ (wreathId n k).val,
      #(Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ B.map π.toEmbedding = T.1) =
        k.factorial * (n - k).factorial := by
    intro B hB
    have hBk : #B = k := card_mem_wreath_val hkn hB
    rw [card_perm_map_eq B T.1 (hBk.trans T.2.symm), hBk, ZMod.card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    card_wreath_val hk1 hkn (wreathId n k), mul_assoc]

/-- Product form for the number of wreaths containing `T` when `1 ≤ k ≤ n` and `k ∣ n`
(`main.tex:235`, `482`). -/
theorem card_wreath_containing_mul_of_dvd' {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) (T : Johnson.Slice (ZMod n) k) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
        (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) =
      (n - k).factorial := by
  have hcnt := card_perm_wreathObj_mem_eq n k
    (Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val)
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
      wreathObj n k π ∈ Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
      Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ T.1 ∈ (wreathObj n k π).val := by
    ext π; simp
  rw [hfilt, card_perm_containing_slice hk1 hkn T, card_stabilizer_wreathId_of_dvd hk1 hkn hdvd,
    Nat.gcd_eq_right hdvd] at hcnt
  have hm1 : 1 ≤ n / k := div_pos_of_dvd hdvd
  have hpow : k.factorial ^ (n / k) = k.factorial * k.factorial ^ (n / k - 1) := by
    conv_lhs => rw [show n / k = (n / k - 1) + 1 by omega]
    rw [pow_succ']
  have hfac : (n / k).factorial = (n / k) * (n / k - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  have hmul : #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
      (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) * ((n / k) * k.factorial) =
      (n - k).factorial * ((n / k) * k.factorial) := by
    calc
      #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
          (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) * ((n / k) * k.factorial)
          = #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
              (k.factorial ^ (n / k) * (n / k).factorial) := by
            rw [hpow, hfac]; ring
      _ = (n / k) * k.factorial * (n - k).factorial := hcnt.symm
      _ = (n - k).factorial * ((n / k) * k.factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (mul_pos hm1 (Nat.factorial_pos k)) hmul

/-- Number of wreaths containing `T` when `1 ≤ k ≤ n` and `k ∣ n` (`main.tex:235`, `482`):
`(n - k)! / (k!^{n/k - 1} (n/k - 1)!)`. -/
theorem card_wreath_containing_of_dvd' {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) (T : Johnson.Slice (ZMod n) k) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
      (n - k).factorial / (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) := by
  have hpos : 0 < k.factorial ^ (n / k - 1) * (n / k - 1).factorial :=
    mul_pos (pow_pos (Nat.factorial_pos k) _) (Nat.factorial_pos _)
  exact (Nat.div_eq_of_eq_mul_left hpos
    (card_wreath_containing_mul_of_dvd' hk1 hkn hdvd T).symm).symm

/-- Number of wreaths containing `T` when `1 ≤ k ≤ n` and `k ∣ n` (`main.tex:235`):
`n (n - k)! / (k (k!)^{n/k - 1} (n/k)!)`. -/
theorem card_wreath_containing_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) (T : Johnson.Slice (ZMod n) k) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
      n * (n - k).factorial / (k * k.factorial ^ (n / k - 1) * (n / k).factorial) := by
  rw [card_wreath_containing_of_dvd' hk1 hkn hdvd T]
  have hm1 : 1 ≤ n / k := div_pos_of_dvd hdvd
  have hfac : (n / k).factorial = (n / k) * (n / k - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  have hden : k * k.factorial ^ (n / k - 1) * (n / k).factorial =
      n * (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) := by
    rw [hfac]
    calc
      k * k.factorial ^ (n / k - 1) * ((n / k) * (n / k - 1).factorial)
          = ((n / k) * k) * (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) := by ring
      _ = n * (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) := by
          rw [Nat.div_mul_cancel hdvd]
  rw [hden, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero (NeZero.ne n))]

/-- Product form for the number of wreaths containing `T` when `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`
(`main.tex:229`). -/
theorem card_wreath_containing_mul_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) (T : Johnson.Slice (ZMod n) k) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
        (2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) =
      (n - k).factorial * k.factorial := by
  have hkn : k ≤ n := by omega
  have hcnt := card_perm_wreathObj_mem_eq n k
    (Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val)
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
      wreathObj n k π ∈ Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
      Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦ T.1 ∈ (wreathObj n k π).val := by
    ext π; simp
  rw [hfilt, card_perm_containing_slice hk1 hkn T,
    card_stabilizer_wreathId_of_not_dvd hk1 h2k hndvd] at hcnt
  have hm_pos : 0 < n / Nat.gcd n k := div_pos_of_dvd (Nat.gcd_dvd_left n k)
  have hmul : #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
      (2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) * (n / Nat.gcd n k) =
      (n - k).factorial * k.factorial * (n / Nat.gcd n k) := by
    calc
      #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
          (2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) * (n / Nat.gcd n k)
          = #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
              (2 * (n / Nat.gcd n k) * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) := by ring
      _ = (n / Nat.gcd n k) * k.factorial * (n - k).factorial := hcnt.symm
      _ = (n - k).factorial * k.factorial * (n / Nat.gcd n k) := by ring
  exact Nat.eq_of_mul_eq_mul_right hm_pos hmul

/-- Number of wreaths containing `T` when `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n` (`main.tex:229`):
`(n - k)! k! / (2 (g!)^{n/g})`. -/
theorem card_wreath_containing_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) (T : Johnson.Slice (ZMod n) k) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
      (n - k).factorial * k.factorial / (2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) := by
  have hpos : 0 < 2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k) :=
    mul_pos (by decide) (pow_pos (Nat.factorial_pos _) _)
  exact (Nat.div_eq_of_eq_mul_left hpos
    (card_wreath_containing_mul_of_not_dvd hk1 h2k hndvd T).symm).symm

/-! ### 2. Two-Disjoint-Block Containment Count `q_{S,T}` when `k ∣ n` (`main.tex:484`) -/

private lemma card_perm_map_pair_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {B₁ B₂ S₁ T₁ : Finset α} (hB₁ : #B₁ = k) (hB₂ : #B₂ = k) (hS₁ : #S₁ = k) (hT₁ : #T₁ = k)
    (hdisjB : Disjoint B₁ B₂) (hdisjST : Disjoint S₁ T₁) :
    #(Finset.univ.filter fun π : Equiv.Perm α ↦
        B₁.map π.toEmbedding = S₁ ∧ B₂.map π.toEmbedding = T₁) =
      k.factorial ^ 2 * (Fintype.card α - 2 * k).factorial := by
  have hBU : #(Finset.univ \ (B₁ ∪ B₂)) = Fintype.card α - 2 * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisjB, hB₁, hB₂, two_mul]
  have hSU : #(Finset.univ \ (S₁ ∪ T₁)) = Fintype.card α - 2 * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisjST, hS₁, hT₁, two_mul]
  let e₁ : ↥B₁ ≃ ↥S₁ :=
    (Finset.equivFinOfCardEq hB₁).trans (Finset.equivFinOfCardEq hS₁).symm
  let e₂ : ↥B₂ ≃ ↥T₁ :=
    (Finset.equivFinOfCardEq hB₂).trans (Finset.equivFinOfCardEq hT₁).symm
  let e₃ : ↥(Finset.univ \ (B₁ ∪ B₂)) ≃ ↥(Finset.univ \ (S₁ ∪ T₁)) :=
    (Finset.equivFinOfCardEq hBU).trans (Finset.equivFinOfCardEq hSU).symm
  let π₀ : Equiv.Perm α :=
    { toFun := fun x ↦ if hx₁ : x ∈ B₁ then (e₁ ⟨x, hx₁⟩).1 else if hx₂ : x ∈ B₂ then
        (e₂ ⟨x, hx₂⟩).1 else
        (e₃ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx₁, hx₂]⟩⟩).1
      invFun := fun y ↦ if hy₁ : y ∈ S₁ then (e₁.symm ⟨y, hy₁⟩).1 else if hy₂ : y ∈ T₁ then
        (e₂.symm ⟨y, hy₂⟩).1 else
        (e₃.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hy₁, hy₂]⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx₁ : x ∈ B₁
        · have hy₁ : (e₁ ⟨x, hx₁⟩).1 ∈ S₁ := (e₁ ⟨x, hx₁⟩).2
          simp [hx₁, hy₁]
        · by_cases hx₂ : x ∈ B₂
          · have hy₂ : (e₂ ⟨x, hx₂⟩).1 ∈ T₁ := (e₂ ⟨x, hx₂⟩).2
            have hy₁ : (e₂ ⟨x, hx₂⟩).1 ∉ S₁ := Finset.disjoint_right.mp hdisjST hy₂
            simp [hx₁, hx₂, hy₁, hy₂]
          · have hy := (Finset.mem_sdiff.mp
              (e₃ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx₁, hx₂]⟩⟩).2).2
            simp only [Finset.mem_union, not_or] at hy
            simp [hx₁, hx₂, hy.1, hy.2]
      right_inv := fun y ↦ by
        by_cases hy₁ : y ∈ S₁
        · have hx₁ : (e₁.symm ⟨y, hy₁⟩).1 ∈ B₁ := (e₁.symm ⟨y, hy₁⟩).2
          simp [hy₁, hx₁]
        · by_cases hy₂ : y ∈ T₁
          · have hx₂ : (e₂.symm ⟨y, hy₂⟩).1 ∈ B₂ := (e₂.symm ⟨y, hy₂⟩).2
            have hx₁ : (e₂.symm ⟨y, hy₂⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdisjB hx₂
            simp [hy₁, hy₂, hx₁, hx₂]
          · have hx := (Finset.mem_sdiff.mp
              (e₃.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hy₁, hy₂]⟩⟩).2).2
            simp only [Finset.mem_union, not_or] at hx
            simp [hy₁, hy₂, hx.1, hx.2] }
  have hB₁π₀ : B₁.map π₀.toEmbedding = S₁ := by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [π₀, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      exact (e₁ ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
      have hx : (e₁.symm ⟨y, hy⟩).1 ∈ B₁ := (e₁.symm ⟨y, hy⟩).2
      simp [π₀, hx]
  have hB₂π₀ : B₂.map π₀.toEmbedding = T₁ := by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx₁ : x ∉ B₁ := Finset.disjoint_right.mp hdisjB hx
      simp only [π₀, Equiv.coe_fn_mk, hx₁, hx, ↓reduceDIte]
      exact (e₂ ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e₂.symm ⟨y, hy⟩).1, (e₂.symm ⟨y, hy⟩).2, ?_⟩
      have hx₂ : (e₂.symm ⟨y, hy⟩).1 ∈ B₂ := (e₂.symm ⟨y, hy⟩).2
      have hx₁ : (e₂.symm ⟨y, hy⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdisjB hx₂
      simp [π₀, hx₁, hx₂]
  have hiff : ∀ π : Equiv.Perm α,
      (B₁.map π.toEmbedding = S₁ ∧ B₂.map π.toEmbedding = T₁) ↔
        (B₁.map (π₀⁻¹ * π).toEmbedding = B₁ ∧ B₂.map (π₀⁻¹ * π).toEmbedding = B₂) := by
    intro π
    have hmul : ∀ A R : Finset α, A.map π₀.toEmbedding = R →
        (A.map π.toEmbedding = R ↔ A.map (π₀⁻¹ * π).toEmbedding = A) := fun A R hAR ↦ by
      constructor
      · intro hπ
        ext x
        simp only [Finset.mem_map_equiv]
        have h1 : (π₀⁻¹ * π).symm x = π.symm (π₀ x) := by
          rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rw [h1]
        have hx : π₀ x ∈ R ↔ x ∈ A := by rw [← hAR]; simp
        have hpi : π.symm (π₀ x) ∈ A ↔ π₀ x ∈ R := by rw [← hπ]; simp [Finset.mem_map_equiv]
        exact hpi.trans hx
      · intro hσ
        ext y
        have hy : π₀⁻¹ y ∈ A ↔ y ∈ R := by rw [← hAR]; simp [Finset.mem_map_equiv]
        have h1 : (π₀⁻¹ * π).symm (π₀⁻¹ y) = π.symm y := by
          rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        have h2 : π₀⁻¹ y ∈ A ↔ π.symm y ∈ A := by
          nth_rw 1 [← hσ]
          simp only [Finset.mem_map_equiv, h1]
        have hpi : y ∈ A.map π.toEmbedding ↔ π.symm y ∈ A := by simp [Finset.mem_map_equiv]
        exact hpi.trans (h2.symm.trans hy)
    exact and_congr (hmul B₁ S₁ hB₁π₀) (hmul B₂ T₁ hB₂π₀)
  let S_B := {σ : Equiv.Perm α // B₁.map σ.toEmbedding = B₁ ∧ B₂.map σ.toEmbedding = B₂}
  have hcard_filt :
      #(Finset.univ.filter fun π : Equiv.Perm α ↦
          B₁.map π.toEmbedding = S₁ ∧ B₂.map π.toEmbedding = T₁) = Fintype.card S_B := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun π ↦ ⟨π₀⁻¹ * π.1, (hiff π.1).mp (Finset.mem_filter.mp π.2).2⟩
        invFun := fun σ ↦ ⟨π₀ * σ.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff (π₀ * σ.1)).mpr (by simpa using σ.2)⟩⟩
        left_inv := fun π ↦ Subtype.ext (mul_inv_cancel_left π₀ π.1)
        right_inv := fun σ ↦ Subtype.ext (inv_mul_cancel_left π₀ σ.1) }
  have hmem₁ : ∀ σ : S_B, ∀ x : α, σ.1 x ∈ B₁ ↔ x ∈ B₁ := fun σ x ↦ by
    constructor
    · intro hx
      have hx' : σ.1 x ∈ B₁.map σ.1.toEmbedding := (Finset.ext_iff.mp σ.2.1 (σ.1 x)).mpr hx
      rw [Finset.mem_map] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact σ.1.injective hyx ▸ hy
    · intro hx
      have hx' : σ.1 x ∈ B₁.map σ.1.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact (Finset.ext_iff.mp σ.2.1 (σ.1 x)).mp hx'
  have hmem₂ : ∀ σ : S_B, ∀ x : α, σ.1 x ∈ B₂ ↔ x ∈ B₂ := fun σ x ↦ by
    constructor
    · intro hx
      have hx' : σ.1 x ∈ B₂.map σ.1.toEmbedding := (Finset.ext_iff.mp σ.2.2 (σ.1 x)).mpr hx
      rw [Finset.mem_map] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact σ.1.injective hyx ▸ hy
    · intro hx
      have hx' : σ.1 x ∈ B₂.map σ.1.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact (Finset.ext_iff.mp σ.2.2 (σ.1 x)).mp hx'
  let P := Equiv.Perm ↥B₁ × Equiv.Perm ↥B₂ × Equiv.Perm ↥(Finset.univ \ (B₁ ∪ B₂))
  have heq_prod : S_B ≃ P :=
    { toFun := fun σ ↦
        (σ.1.subtypeEquiv (fun x ↦ (hmem₁ σ x).symm),
         σ.1.subtypeEquiv (fun x ↦ (hmem₂ σ x).symm),
         σ.1.subtypeEquiv (fun x ↦ by simp [hmem₁ σ x, hmem₂ σ x]))
      invFun := fun p ↦ ⟨
        { toFun := fun x ↦ if hx₁ : x ∈ B₁ then (p.1 ⟨x, hx₁⟩).1 else if hx₂ : x ∈ B₂ then
            (p.2.1 ⟨x, hx₂⟩).1 else
            (p.2.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx₁, hx₂]⟩⟩).1
          invFun := fun y ↦ if hy₁ : y ∈ B₁ then (p.1.symm ⟨y, hy₁⟩).1 else if hy₂ : y ∈ B₂ then
            (p.2.1.symm ⟨y, hy₂⟩).1 else
            (p.2.2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hy₁, hy₂]⟩⟩).1
          left_inv := fun x ↦ by
            by_cases hx₁ : x ∈ B₁
            · have hy₁ : (p.1 ⟨x, hx₁⟩).1 ∈ B₁ := (p.1 ⟨x, hx₁⟩).2
              simp [hx₁, hy₁]
            · by_cases hx₂ : x ∈ B₂
              · have hy₂ : (p.2.1 ⟨x, hx₂⟩).1 ∈ B₂ := (p.2.1 ⟨x, hx₂⟩).2
                have hy₁ : (p.2.1 ⟨x, hx₂⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdisjB hy₂
                simp [hx₁, hx₂, hy₁, hy₂]
              · have hy := (Finset.mem_sdiff.mp
                  (p.2.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx₁, hx₂]⟩⟩).2).2
                simp only [Finset.mem_union, not_or] at hy
                simp [hx₁, hx₂, hy.1, hy.2]
          right_inv := fun y ↦ by
            by_cases hy₁ : y ∈ B₁
            · have hx₁ : (p.1.symm ⟨y, hy₁⟩).1 ∈ B₁ := (p.1.symm ⟨y, hy₁⟩).2
              simp [hy₁, hx₁]
            · by_cases hy₂ : y ∈ B₂
              · have hx₂ : (p.2.1.symm ⟨y, hy₂⟩).1 ∈ B₂ := (p.2.1.symm ⟨y, hy₂⟩).2
                have hx₁ : (p.2.1.symm ⟨y, hy₂⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdisjB hx₂
                simp [hy₁, hy₂, hx₁, hx₂]
              · have hx := (Finset.mem_sdiff.mp
                  (p.2.2.symm ⟨y,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hy₁, hy₂]⟩⟩).2).2
                simp only [Finset.mem_union, not_or] at hx
                simp [hy₁, hy₂, hx.1, hx.2] },
        ⟨by
          ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            simp only [hx, ↓reduceDIte]
            exact (p.1 ⟨x, hx⟩).2
          · intro hy
            refine ⟨(p.1.symm ⟨y, hy⟩).1, (p.1.symm ⟨y, hy⟩).2, ?_⟩
            have hx : (p.1.symm ⟨y, hy⟩).1 ∈ B₁ := (p.1.symm ⟨y, hy⟩).2
            simp [hx],
         by
          ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx₁ : x ∉ B₁ := Finset.disjoint_right.mp hdisjB hx
            simp only [hx₁, hx, ↓reduceDIte]
            exact (p.2.1 ⟨x, hx⟩).2
          · intro hy
            refine ⟨(p.2.1.symm ⟨y, hy⟩).1, (p.2.1.symm ⟨y, hy⟩).2, ?_⟩
            have hx₂ : (p.2.1.symm ⟨y, hy⟩).1 ∈ B₂ := (p.2.1.symm ⟨y, hy⟩).2
            have hx₁ : (p.2.1.symm ⟨y, hy⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdisjB hx₂
            simp [hx₁, hx₂]⟩⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext; ext x
        simp
      right_inv := fun p ↦ by
        ext ⟨x, hx⟩
        · simp [hx]
        · have hx₁ : x ∉ B₁ := Finset.disjoint_right.mp hdisjB hx
          simp [hx₁, hx]
        · have hmem := (Finset.mem_sdiff.mp hx).2
          simp only [Finset.mem_union, not_or] at hmem
          simp [hmem.1, hmem.2] }
  rw [hcard_filt, Fintype.card_congr heq_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, hB₁, hB₂, hBU]
  ring

private lemma pairwiseDisjoint_wreathId_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hdvd : k ∣ n) :
    ((wreathId n k).val : Set (Finset (ZMod n))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  obtain ⟨j₁, rfl⟩ := (mem_wreathId_iff B₁).mp hB₁
  obtain ⟨j₂, rfl⟩ := (mem_wreathId_iff B₂).mp hB₂
  have hg : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hgcd : Nat.gcd n k = k := Nat.gcd_eq_right hdvd
  have hkg : k / Nat.gcd n k = 1 := by rw [hgcd, Nat.div_self hk1]
  have hblk : ∀ j : ZMod (n / Nat.gcd n k),
      Finset.cyclicShiftBlock n k ((j.val : ZMod n) * (Nat.gcd n k : ZMod n)) =
        gBlock n (Nat.gcd n k) j := fun j ↦ by
    rw [cyclicShiftBlock_k_eq_biUnion_gBlock j, hkg, Finset.range_one, Finset.singleton_biUnion,
      Nat.cast_zero, add_zero]
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [hblk j₁] at hx₁
  rw [hblk j₂] at hx₂
  have hj₁ := (blockEquiv_fst_eq_iff hg x j₁).mpr hx₁
  have hj₂ := (blockEquiv_fst_eq_iff hg x j₂).mpr hx₂
  have hj : j₁ = j₂ := hj₁.symm.trans hj₂
  exact hne (by subst hj; rfl)

/-- Number of permutations `π ∈ S_n` such that `S, T ∈ (wreathObj n k π).val` when
`1 ≤ k`, `2 * k ≤ n`, `k ∣ n`, and `Disjoint S.1 T.1` (`main.tex:484`):
`(n / k) * (n / k - 1) * (k!)^2 * (n - 2 * k)!`. -/
theorem card_perm_containing_two_disjoint_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hdvd : k ∣ n) {S T : Johnson.Slice (ZMod n) k} (hdisj : Disjoint S.1 T.1) :
    #(Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
        S.1 ∈ (wreathObj n k π).val ∧ T.1 ∈ (wreathObj n k π).val) =
      (n / k) * (n / k - 1) * k.factorial ^ 2 * (n - 2 * k).factorial := by
  have hkn : k ≤ n := by omega
  have hS_ne : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2]; omega)
  have hpart : (Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
      S.1 ∈ (wreathObj n k π).val ∧ T.1 ∈ (wreathObj n k π).val) =
      (wreathId n k).val.offDiag.biUnion (fun p ↦ Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
        p.1.map π.toEmbedding = S.1 ∧ p.2.map π.toEmbedding = T.1) := by
    ext π
    have hw : wreathObj n k π = π • wreathId n k := by
      rw [wreathId_def, smul_wreathObj, mul_one]
    simp only [hw, smul_wreath_val, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_biUnion, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨B₁, hB₁, h₁⟩, ⟨B₂, hB₂, h₂⟩⟩
      refine ⟨(B₁, B₂), ⟨hB₁, hB₂, ?_⟩, h₁, h₂⟩
      intro hEq
      dsimp only at hEq
      rw [hEq, h₂] at h₁
      obtain ⟨x, hx⟩ := hS_ne
      exact Finset.disjoint_left.mp hdisj hx (h₁ ▸ hx)
    · rintro ⟨⟨B₁, B₂⟩, ⟨hB₁, hB₂, _⟩, h₁, h₂⟩
      exact ⟨⟨B₁, hB₁, h₁⟩, ⟨B₂, hB₂, h₂⟩⟩
  have hdisj_fib : (((wreathId n k).val.offDiag) :
      Set (Finset (ZMod n) × Finset (ZMod n))).PairwiseDisjoint (fun p ↦
        Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
          p.1.map π.toEmbedding = S.1 ∧ p.2.map π.toEmbedding = T.1) := by
    intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro π _ ⟨h₁a, h₁b⟩ ⟨h₂a, h₂b⟩
    exact hne (Prod.ext (Finset.map_injective π.toEmbedding (h₁a.trans h₂a.symm))
      (Finset.map_injective π.toEmbedding (h₁b.trans h₂b.symm)))
  rw [hpart, Finset.card_biUnion hdisj_fib]
  have hterm : ∀ p ∈ (wreathId n k).val.offDiag,
      #(Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
        p.1.map π.toEmbedding = S.1 ∧ p.2.map π.toEmbedding = T.1) =
        k.factorial ^ 2 * (n - 2 * k).factorial := by
    intro p hp
    obtain ⟨hB₁, hB₂, hne⟩ := Finset.mem_offDiag.mp hp
    have hdisjB : Disjoint p.1 p.2 := pairwiseDisjoint_wreathId_of_dvd hk1 hdvd hB₁ hB₂ hne
    rw [card_perm_map_pair_eq (card_mem_wreath_val hkn hB₁) (card_mem_wreath_val hkn hB₂)
      S.2 T.2 hdisjB hdisj, ZMod.card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
    card_wreath_val hk1 hkn (wreathId n k), Nat.gcd_eq_right hdvd, ← Nat.mul_sub_one]
  ring

/-- Number `q_{S,T}` of wreaths containing two disjoint `k`-subsets `S, T` when `1 ≤ k`,
`2 * k ≤ n`, `k ∣ n` (`main.tex:484`): `(n - 2k)! / (k!^{n/k - 2} (n/k - 2)!)`. -/
theorem card_wreath_containing_pair_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hdvd : k ∣ n) {S T : Johnson.Slice (ZMod n) k} (hdisj : Disjoint S.1 T.1) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) =
      (n - 2 * k).factorial / (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) := by
  have hkn : k ≤ n := by omega
  have hcnt := card_perm_wreathObj_mem_eq n k
    (Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val)
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
      wreathObj n k π ∈ Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) =
      Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
        S.1 ∈ (wreathObj n k π).val ∧ T.1 ∈ (wreathObj n k π).val := by
    ext π; simp
  rw [hfilt, card_perm_containing_two_disjoint_of_dvd hk1 h2k hdvd hdisj,
    card_stabilizer_wreathId_of_dvd hk1 hkn hdvd] at hcnt
  have hm2 : 2 ≤ n / k := by
    refine Nat.le_div_iff_mul_le hk1 |>.mpr ?_
    simpa [mul_comm] using h2k
  have hpow : k.factorial ^ (n / k) = k.factorial ^ 2 * k.factorial ^ (n / k - 2) := by
    conv_lhs => rw [show n / k = (n / k - 2) + 2 by omega]
    rw [pow_add, mul_comm]
  have hfac : (n / k).factorial = (n / k) * (n / k - 1) * (n / k - 2).factorial := by
    have h1 : (n / k).factorial = (n / k) * (n / k - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    have h2 : (n / k - 1).factorial = (n / k - 1) * (n / k - 2).factorial := by
      have := (Nat.mul_factorial_pred (by omega : n / k - 1 ≠ 0)).symm
      rwa [show n / k - 1 - 1 = n / k - 2 by omega] at this
    rw [h1, h2, mul_assoc]
  have hc_pos : 0 < (n / k) * (n / k - 1) * k.factorial ^ 2 :=
    mul_pos (mul_pos (by omega) (by omega)) (pow_pos (Nat.factorial_pos k) 2)
  have hmul : #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) *
      (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) *
      ((n / k) * (n / k - 1) * k.factorial ^ 2) =
      (n - 2 * k).factorial * ((n / k) * (n / k - 1) * k.factorial ^ 2) := by
    calc
      #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) *
          (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) *
          ((n / k) * (n / k - 1) * k.factorial ^ 2)
          = #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) *
              (k.factorial ^ (n / k) * (n / k).factorial) := by
            rw [hpow, hfac]; ring
      _ = (n / k) * (n / k - 1) * k.factorial ^ 2 * (n - 2 * k).factorial := hcnt.symm
      _ = (n - 2 * k).factorial * ((n / k) * (n / k - 1) * k.factorial ^ 2) := by ring
  have hprod := Nat.eq_of_mul_eq_mul_right hc_pos hmul
  have hpos : 0 < k.factorial ^ (n / k - 2) * (n / k - 2).factorial :=
    mul_pos (pow_pos (Nat.factorial_pos k) _) (Nat.factorial_pos _)
  exact (Nat.div_eq_of_eq_mul_left hpos hprod.symm).symm

end Papers.arxiv_2501_07269
