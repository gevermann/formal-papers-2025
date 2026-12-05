module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, "On
   irredundant orthogonal arrays", arXiv:2506.03688 (v1), https://arxiv.org/abs/2506.03688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import Mathlib.Algebra.Module.Submodule.Basic
public import Papers.arxiv_2506_03688.LinearDuality

/-!
# Irredundant Orthogonal Arrays from Binary Reed–Muller Codes

This module formalizes Section 3.3 (Lemma 4 and Theorem 5, `\label{070}`) of Maryam Bajalan and
Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`), on
`TauCeti.reedMullerCode (ZMod 2)`.

## Main declarations

* `Papers.«arxiv-2506.03688».finrank_reedMullerCode_zmod_two`,
  `Papers.«arxiv-2506.03688».hammingMinDist_reedMullerCode_zmod_two_eq`,
  `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_zmod_two_eq`,
  `Papers.«arxiv-2506.03688».isSelfDual_reedMullerCode_zmod_two_iff`,
  `Papers.«arxiv-2506.03688».finrank_reedMullerCode_zmod_two_of_eq_two_mul_add_one`: binary
  Reed–Muller dimension `∑ i ∈ Finset.Iic r, m.choose i`, minimum Hamming distance `2 ^ (m - r)`,
  Euclidean dual `reedMullerCode (ZMod 2) ((m : ℤ) - (r : ℤ) - 1) m`, and self-duality criterion
  `m = 2 * r + 1` (Lemma 4).
* `Papers.«arxiv-2506.03688».reedMullerCode_zmod_two_isIrredundantOA_of_eq_two_mul_add_one`,
  `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_zmod_two_isIrredundantOA`,
  `Papers.«arxiv-2506.03688».reedMullerCode_zmod_two_isIrredundantOA`: irredundant orthogonal
  arrays constructed from binary Reed–Muller codes and their Euclidean duals (Theorem 5).

## Source correspondence

* `Irredundant_Orthogonal_Arrays.tex` (`arXiv:2506.03688v1`):
  * Section 3.3, Lemma 4: `Papers.«arxiv-2506.03688».finrank_reedMullerCode_zmod_two`,
    `Papers.«arxiv-2506.03688».hammingMinDist_reedMullerCode_zmod_two_eq`,
    `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_zmod_two_eq`,
    `Papers.«arxiv-2506.03688».isSelfDual_reedMullerCode_zmod_two_iff`.
  * `\label{070}` (Theorem 5):
    `Papers.«arxiv-2506.03688».reedMullerCode_zmod_two_isIrredundantOA_of_eq_two_mul_add_one`,
    `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_zmod_two_isIrredundantOA`,
    `Papers.«arxiv-2506.03688».reedMullerCode_zmod_two_isIrredundantOA`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_03688

open Finset Function Module Set Submodule TauCeti

section BinaryReedMuller

/-- **Section 3.3, Lemma 4(1)**: For `0 ≤ r ≤ m`, the binary Reed–Muller code
`reedMullerCode (ZMod 2) (r : ℤ) m` has dimension `∑ i ∈ Finset.Iic r, m.choose i`. -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ i ∈ Finset.Iic r, m.choose i := by
  classical
  rw [finrank_reedMullerCode, ZMod.card]
  let S : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Fin m)).powerset.filter fun s ↦ s.card ≤ r
  have hbij :
      #((reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ r) = S.card := by
    refine Finset.card_bij (fun i _ ↦ Finset.univ.filter fun j ↦ i j = 1)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter, mem_reducedExponents_iff] at hi
      rcases hi with ⟨hlt, hsum⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard_eq : (Finset.univ.filter fun j : Fin m ↦ i j = 1).card = ∑ j : Fin m, i j := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hlt j
        interval_cases hval : i j <;> simp
      rw [← Nat.cast_sum] at hsum
      omega
    · rw [Finset.mem_filter, mem_reducedExponents_iff] at hi₁ hi₂
      ext j
      have hj1 := hi₁.1 j
      have hj2 := hi₂.1 j
      have hmem : (j ∈ Finset.univ.filter fun j ↦ i₁ j = 1) ↔
          (j ∈ Finset.univ.filter fun j ↦ i₂ j = 1) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
    · rw [Finset.mem_filter, Finset.mem_powerset] at hs
      refine ⟨fun j ↦ if j ∈ s then 1 else 0, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_reducedExponents_iff]
        refine ⟨fun j ↦ by split_ifs <;> omega, ?_⟩
        rw [← Nat.cast_sum]
        have hsum_eq : (∑ j : Fin m, if j ∈ s then 1 else 0) = s.card := by
          simp
        omega
      · ext j
        simp
  rw [hbij]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun s : Finset (Fin m) ↦ s.card) (s := S) (t := Finset.Iic r)
    (fun s hs ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hs).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ r := Finset.mem_Iic.mp hk
  have hfib : (S.filter fun s ↦ s.card = k) =
      (Finset.univ : Finset (Fin m)).powersetCard k := by
    ext s
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hsub, _⟩, hcard⟩ ↦ ⟨hsub, hcard⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨⟨hsub, hcard ▸ hk_le⟩, hcard⟩⟩
  rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Section 3.3, Lemma 4(2)**: For `r ≤ m`, the minimum Hamming distance of the binary
Reed–Muller code `reedMullerCode (ZMod 2) (r : ℤ) m` is `2 ^ (m - r)`. -/
theorem hammingMinDist_reedMullerCode_zmod_two_eq {r m : ℕ} (hrm : r ≤ m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist =
      2 ^ (m - r) :=
  TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm

/-- **Section 3.3, Lemma 4(3)**: For `r, m : ℕ`, the Euclidean dual of
`reedMullerCode (ZMod 2) (r : ℤ) m` is `reedMullerCode (ZMod 2) ((m : ℤ) - (r : ℤ) - 1) m`. -/
theorem euclideanDual_reedMullerCode_zmod_two_eq (r m : ℕ) :
    (reedMullerCode (ZMod 2) (r : ℤ) m).euclideanDual =
      reedMullerCode (ZMod 2) ((m : ℤ) - (r : ℤ) - 1) m := by
  rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card]; ring_nf

/-- **Section 3.3, self-duality criterion**: For `r ≤ m`, the binary Reed–Muller code
`reedMullerCode (ZMod 2) (r : ℤ) m` is Euclidean self-dual if and only if `m = 2 * r + 1`. -/
theorem isSelfDual_reedMullerCode_zmod_two_iff {r m : ℕ} (hr : r ≤ m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m).IsSelfDual ↔ m = 2 * r + 1 := by
  rw [Submodule.isSelfDual_iff, euclideanDual_reedMullerCode, ZMod.card]
  have hcast : (m : ℤ) * ((2 : ℕ) - 1) - 1 - (r : ℤ) = (m : ℤ) - 1 - (r : ℤ) := by
    norm_num
  rw [hcast]
  constructor
  · intro heq
    have hdim := congrArg (fun M : LinearCode (ZMod 2) (Fin m → ZMod 2) ↦
      Module.finrank (ZMod 2) M) heq
    by_cases hrm : r = m
    · subst hrm
      have hm1 : (r : ℤ) - 1 - (r : ℤ) = -1 := by omega
      rw [hm1, reedMullerCode_neg_one, finrank_bot, finrank_reedMullerCode_zmod_two] at hdim
      have hpos : 0 < ∑ i ∈ Finset.Iic r, r.choose i :=
        Finset.sum_pos (fun i hi ↦ Nat.choose_pos (Finset.mem_Iic.mp hi)) ⟨0, by simp⟩
      omega
    · have hnonneg : (m : ℤ) - 1 - (r : ℤ) = ((m - 1 - r : ℕ) : ℤ) := by omega
      rw [hnonneg, finrank_reedMullerCode_zmod_two,
        finrank_reedMullerCode_zmod_two] at hdim
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Finset.Iic (m - 1 - r) ⊂ Finset.Iic r :=
          Finset.Iic_ssubset_Iic.mpr (by omega)
        have hlt_sum : (∑ i ∈ Finset.Iic (m - 1 - r), m.choose i) <
            ∑ i ∈ Finset.Iic r, m.choose i :=
          Finset.sum_lt_sum_of_subset hsub.subset (Finset.mem_Iic.mpr le_rfl)
            (by simp; omega) (Nat.choose_pos (by omega)) (fun _ _ _ ↦ Nat.zero_le _)
        omega
      · have hsub : Finset.Iic r ⊂ Finset.Iic (m - 1 - r) :=
          Finset.Iic_ssubset_Iic.mpr (by omega)
        have hlt_sum : (∑ i ∈ Finset.Iic r, m.choose i) <
            ∑ i ∈ Finset.Iic (m - 1 - r), m.choose i :=
          Finset.sum_lt_sum_of_subset hsub.subset (Finset.mem_Iic.mpr le_rfl)
            (by simp; omega) (Nat.choose_pos (by omega)) (fun _ _ _ ↦ Nat.zero_le _)
        omega
  · intro hm
    subst hm
    congr 1
    omega

/-- When `m = 2 * r + 1`, the binary Reed–Muller code `reedMullerCode (ZMod 2) (r : ℤ) m` has
dimension `2 ^ (m - 1)`. -/
theorem finrank_reedMullerCode_zmod_two_of_eq_two_mul_add_one {r m : ℕ} (hm : m = 2 * r + 1) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) = 2 ^ (m - 1) := by
  have hsd : (reedMullerCode (ZMod 2) (r : ℤ) m).IsSelfDual :=
    (isSelfDual_reedMullerCode_zmod_two_iff (by omega)).mpr hm
  have h2k := hsd.two_mul_finrank_eq_card
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2k
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- **Theorem 5(1) (`\label{070}`)**: If `m = 2 * r + 1`, then `reedMullerCode (ZMod 2) (r : ℤ) m`
is Euclidean self-dual and forms an `IrOA(2 ^ (2 ^ (m - 1)), 2 ^ m, 2, 2 ^ (r + 1) - 1)` with
`2 * (2 ^ (r + 1) - 1) ≤ 2 ^ m`. -/
theorem reedMullerCode_zmod_two_isIrredundantOA_of_eq_two_mul_add_one
    {r m : ℕ} (hm : m = 2 * r + 1) :
    let C := reedMullerCode (ZMod 2) (r : ℤ) m
    C.IsSelfDual ∧
      Nat.card (C : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (2 ^ (m - 1)) ∧
      IsIrredundantOA (C : Set ((Fin m → ZMod 2) → ZMod 2)) (2 ^ (r + 1) - 1)
        (2 ^ (2 ^ (m - 1) - (2 ^ (r + 1) - 1))) ∧
      2 * (2 ^ (r + 1) - 1) ≤ 2 ^ m := by
  intro C
  have hsd : C.IsSelfDual := (isSelfDual_reedMullerCode_zmod_two_iff (by omega)).mpr hm
  have hd : (C : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (r + 1) := by
    rw [hammingMinDist_reedMullerCode_zmod_two (by omega)]
    congr 1
    omega
  have hcard_idx : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
    simp [ZMod.card, Fintype.card_fin]
  have hdiv : 2 ^ m / 2 = 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ', Nat.mul_div_cancel_left _ (by omega)]
  have h := isIrredundantOA_of_isSelfDual (C := C) hsd
  dsimp only at h
  rw [hd, hcard_idx, ZMod.card, hdiv] at h
  have hlen : 2 * (2 ^ (r + 1) - 1) ≤ 2 ^ m := by
    rw [hm, pow_succ' 2 (2 * r), pow_succ' 2 r]
    have hsq : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← pow_add, two_mul]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    zify [show 1 ≤ 2 * 2 ^ r by omega] at hsq hpos ⊢
    nlinarith
  refine ⟨hsd, h.1, ?_, hlen⟩
  convert h.2.1 using 2

/-- **Theorem 5(2) (`\label{070}`)**: If `1 ≤ r`, `r ≤ m`, and `m < 2 * r + 1`, then the
Euclidean dual `(reedMullerCode (ZMod 2) (r : ℤ) m).euclideanDual` forms an
`IrOA(2 ^ k', 2 ^ m, 2, 2 ^ (m - r) - 1)` where `k' = ∑ i ∈ Finset.range (m - r), m.choose i`
(which equals `∑ i ∈ Finset.Iic (m - r - 1), m.choose i` when `r < m` and `0` when `r = m`),
and `2 * (2 ^ (m - r) - 1) ≤ 2 ^ m`. -/
theorem euclideanDual_reedMullerCode_zmod_two_isIrredundantOA
    {r m : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hm : m < 2 * r + 1) :
    let C := reedMullerCode (ZMod 2) (r : ℤ) m
    let k' := ∑ i ∈ Finset.range (m - r), m.choose i
    Nat.card (C.euclideanDual : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ k' ∧
      IsIrredundantOA (C.euclideanDual : Set ((Fin m → ZMod 2) → ZMod 2)) (2 ^ (m - r) - 1)
        (2 ^ (k' - (2 ^ (m - r) - 1))) ∧
      2 * (2 ^ (m - r) - 1) ≤ 2 ^ m := by
  intro C k'
  rcases eq_or_lt_of_le hrm with rfl | hrm_lt
  · have hdual_bot : C.euclideanDual = ⊥ := by
      rw [euclideanDual_reedMullerCode_zmod_two_eq]
      have hm1 : (r : ℤ) - (r : ℤ) - 1 = -1 := by omega
      rw [hm1, reedMullerCode_neg_one]
    have hk0 : k' = 0 := by simp [k']
    have ht0 : 2 ^ (r - r) - 1 = 0 := by simp
    have hcard_zero : Nat.card ({0} : Set ((Fin r → ZMod 2) → ZMod 2)) = 1 :=
      Set.ncard_singleton 0
    have hcard : Nat.card (C.euclideanDual : Set ((Fin r → ZMod 2) → ZMod 2)) = 2 ^ k' := by
      rw [hdual_bot, Submodule.bot_coe, hcard_zero, hk0]
      norm_num
    have hirr : IsIrredundantOA (C.euclideanDual : Set ((Fin r → ZMod 2) → ZMod 2))
        (2 ^ (r - r) - 1) (2 ^ (k' - (2 ^ (r - r) - 1))) := by
      rw [hdual_bot, Submodule.bot_coe, hk0, ht0, isIrredundantOA_iff, isOA_iff]
      refine ⟨⟨Nat.zero_le _, fun f u ↦ ?_⟩, fun g c₁ c₂ _ ↦ Subtype.ext ?_⟩
      · have hset : {c ∈ ({0} : Set ((Fin r → ZMod 2) → ZMod 2)) | ∀ j, c (f j) = u j} =
            {0} := by
          ext c
          simp
        rw [hset, hcard_zero]
        norm_num
      · have hc₁ := c₁.2
        have hc₂ := c₂.2
        simp only [Set.mem_singleton_iff] at hc₁ hc₂
        rw [hc₁, hc₂]
    have hlen : 2 * (2 ^ (r - r) - 1) ≤ 2 ^ r := by simp
    exact ⟨hcard, hirr, hlen⟩
  · have hd : (C : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (m - r) :=
      hammingMinDist_reedMullerCode_zmod_two_eq hrm_lt.le
    have hdual_eq : C.euclideanDual = reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
      rw [euclideanDual_reedMullerCode_zmod_two_eq]
      congr 1
      omega
    have hrange : Finset.range (m - r) = Finset.Iic (m - r - 1) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_Iic]
      omega
    have hdim_dual : Module.finrank (ZMod 2) C.euclideanDual = k' := by
      rw [hdual_eq, finrank_reedMullerCode_zmod_two, ← hrange]
    have hd_dual :
        (C.euclideanDual : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (r + 1) := by
      rw [hdual_eq, hammingMinDist_reedMullerCode_zmod_two_eq (by omega)]
      congr 1
      omega
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      have hd0 := congrArg (fun M : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) ↦
        (M : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist) hbot
      rw [hd] at hd0
      have hbot0 : ((⊥ : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2)) :
          Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 0 := by
        rw [Submodule.bot_coe, Set.hammingMinDist_singleton]
      rw [hbot0] at hd0
      have hpos : 0 < 2 ^ (m - r) := pow_pos (by omega) _
      omega
    have hdual_ne : C.euclideanDual ≠ ⊥ := by
      intro hbot
      have hd0 := congrArg (fun M : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) ↦
        (M : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist) hbot
      rw [hd_dual] at hd0
      have hbot0 : ((⊥ : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2)) :
          Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 0 := by
        rw [Submodule.bot_coe, Set.hammingMinDist_singleton]
      rw [hbot0] at hd0
      have hpos : 0 < 2 ^ (r + 1) := pow_pos (by omega) _
      omega
    have hle_d : (C : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist ≤
        (C.euclideanDual : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist := by
      rw [hd, hd_dual]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hirr := (isIrredundantOA_euclideanDual_iff_hammingMinDist_le hC_ne hdual_ne).mpr hle_d
    have hcard_idx : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
      simp [ZMod.card, Fintype.card_fin]
    have hdim_C : Module.finrank (ZMod 2) C = 2 ^ m - k' := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual C
      rw [hcard_idx, hdim_dual] at hsum
      omega
    have hsub_eq : 2 ^ m - Module.finrank (ZMod 2) C = k' := by
      have hle_k' : k' ≤ 2 ^ m := by
        rw [← hdim_dual, ← hcard_idx]
        simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C.euclideanDual
      omega
    rw [hd, hcard_idx, ZMod.card, hsub_eq] at hirr
    have hcard : Nat.card (C.euclideanDual : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ k' := by
      change Nat.card C.euclideanDual = 2 ^ k'
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hdim_dual]
    have hlen : 2 * (2 ^ (m - r) - 1) ≤ 2 ^ m := by
      have hpow : 2 * 2 ^ (m - r) ≤ 2 ^ m := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ⟨hcard, hirr, hlen⟩

/-- **Theorem 5(3) (`\label{070}`)**: If `max (2 * r + 1) (r + 2) < m`, then
`reedMullerCode (ZMod 2) (r : ℤ) m` forms an `IrOA(2 ^ k, 2 ^ m, 2, 2 ^ (r + 1) - 1)` where
`k = ∑ i ∈ Finset.Iic r, m.choose i`, and `2 * (2 ^ (r + 1) - 1) ≤ 2 ^ m`. -/
theorem reedMullerCode_zmod_two_isIrredundantOA
    {r m : ℕ} (hm : max (2 * r + 1) (r + 2) < m) :
    let C := reedMullerCode (ZMod 2) (r : ℤ) m
    let k := ∑ i ∈ Finset.Iic r, m.choose i
    Nat.card (C : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ k ∧
      IsIrredundantOA (C : Set ((Fin m → ZMod 2) → ZMod 2)) (2 ^ (r + 1) - 1)
        (2 ^ (k - (2 ^ (r + 1) - 1))) ∧
      2 * (2 ^ (r + 1) - 1) ≤ 2 ^ m := by
  intro C k
  have hrm : r ≤ m := by omega
  have hd : (C : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (m - r) :=
    hammingMinDist_reedMullerCode_zmod_two hrm
  have hdual_eq : C.euclideanDual = reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
    rw [euclideanDual_reedMullerCode, ZMod.card]
    congr 1
    rw [show m - r - 1 = m - (r + 1) by omega, Nat.cast_sub (show r + 1 ≤ m by omega)]
    push_cast
    omega
  have hd_dual :
      (C.euclideanDual : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (r + 1) := by
    rw [hdual_eq, hammingMinDist_reedMullerCode_zmod_two (by omega)]
    congr 1
    omega
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have hd0 := congrArg (fun M : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) ↦
      (M : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist) hbot
    rw [hd] at hd0
    have hbot0 : ((⊥ : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2)) :
        Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 0 := by
      rw [Submodule.bot_coe, Set.hammingMinDist_singleton]
    rw [hbot0] at hd0
    have hpos : 0 < 2 ^ (m - r) := pow_pos (by omega) _
    omega
  have hdual_ne : C.euclideanDual ≠ ⊥ := by
    intro hbot
    have hd0 := congrArg (fun M : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) ↦
      (M : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist) hbot
    rw [hd_dual] at hd0
    have hbot0 : ((⊥ : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2)) :
        Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 0 := by
      rw [Submodule.bot_coe, Set.hammingMinDist_singleton]
    rw [hbot0] at hd0
    have hpos : 0 < 2 ^ (r + 1) := pow_pos (by omega) _
    omega
  have hle_d : (C.euclideanDual : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist ≤
      (C : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist := by
    rw [hd, hd_dual]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hirr := (isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le hC_ne hdual_ne).mpr
    hle_d
  have hdim_C : Module.finrank (ZMod 2) C = k := finrank_reedMullerCode_zmod_two r m
  rw [hd_dual, ZMod.card, hdim_C] at hirr
  have hcard : Nat.card (C : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ k := by
    change Nat.card C = 2 ^ k
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hdim_C]
  have hlen : 2 * (2 ^ (r + 1) - 1) ≤ 2 ^ m := by
    have hpow : 2 * 2 ^ (r + 1) ≤ 2 ^ m := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨hcard, hirr, hlen⟩

end BinaryReedMuller

end Papers.arxiv_2506_03688
