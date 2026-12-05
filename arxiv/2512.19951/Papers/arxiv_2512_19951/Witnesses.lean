module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Zhou, "Efficient Mod Approximation
   and Its Applications to CKKS Ciphertexts", arXiv:2512.19951,
   https://arxiv.org/abs/2512.19951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19951.Applications
public import Papers.arxiv_2512_19951.BitStack
public import Papers.arxiv_2512_19951.CRTStack
public import Papers.arxiv_2512_19951.Defs
public import Papers.arxiv_2512_19951.ModApproximation
public import Papers.arxiv_2512_19951.SlotPacking

import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (`arXiv:2512.19951`)

This module provides unconditional, non-degenerate intended-domain witness theorems instantiating
every main construction and theorem of the formalization on the concrete benchmark parameters
used in Yufei Zhou, *Efficient Mod Approximation and Its Applications to CKKS Ciphertexts*
(`arXiv:2512.19951`), including:

* RLWE SIMD slot isomorphism for `(N, t) = (4, 17)` (`main.tex:274`),
* Chebyshev `ModP(x, 4)` and `ModP(x, 5)` over `[0, 29]` with degrees `35` and `45`
  (`main.tex:694`, Tables 1–2),
* Chebyshev Paterson–Stockmeyer degree reduction for `(k, m, D) = (4, 3, 20)` (`main.tex:354-364`),
* `CRTStack` over moduli `{4, 5, 7}` (`main.tex:775`, range `[0, 139]`) and `{9, 10}`
  (`main.tex:584`, Figure 2),
* `BitStack` for three 2-bit layers (`main.tex:774`, range `[0, 63]`),
* Combined `VecConcat` → `CRTStack` → `ImgConcat` end-to-end roundtrip (`main.tex:584, 607`),
* `Floor`, `Ceil`, and `Round` for even (`p = 4`) and odd (`p = 5`) moduli (`main.tex:621-634`),
* 8-party `ZMod 16` additive secret sharing (`CslibFrontier`) and 2-group-of-4 tree
  reconstruction (`main.tex:920, 931`, Table 9).
-/

public section

namespace Papers.arxiv_2512_19951

open Polynomial Polynomial.Chebyshev

/-- Non-degenerate RLWE SIMD slot isomorphism witness: for `N = 4` (a power of 2) and prime
`t = 17` (`2 * 4 = 8 ∣ 16`), `rlweModRing 4 17 ≃+* (Fin 4 → ZMod 17)`. -/
theorem witness_rlweModRing_equiv_pi :
    Nonempty (rlweModRing 4 17 ≃+* (Fin 4 → ZMod 17)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact rlweModRing_equiv_pi (N := 4) (t := 17) (by norm_num) (by decide)

/-- Non-degenerate witness for Table 1 (`main.tex:694`): `ModP(x, 4)` over `[0, 29]` with degree
`D = 35` has full rank `30`, exact minimal-`ℓ₂`-norm solution, and a scaling factor `δ > 0`
keeping all scaled Chebyshev coefficients `< 1` in magnitude. -/
theorem witness_modP_chebyshev_mod4 :
    (chebyshevSystemMatrix 29 35).rank = 30 ∧
    (∀ k : Fin 30,
      chebyshevEval 29 35 (chebyshevMinNormSolution 29 35 4).ofLp (k.val : ℝ) =
        (modP (k.val : ℤ) 4 : ℝ)) ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i : Fin 36, |scaledCoeffs (chebyshevMinNormSolution 29 35 4).ofLp δ i| < 1) ∧
      ∀ k : Fin 30,
        δ * chebyshevEval 29 35
          (scaledCoeffs (chebyshevMinNormSolution 29 35 4).ofLp δ) (k.val : ℝ) =
          (modP (k.val : ℤ) 4 : ℝ) := by
  have hrank := chebyshevSystemMatrix_rank (B := 29) (D := 35) (by norm_num) (by norm_num)
  have hsol := chebyshevMinNormSolution_solves (B := 29) (D := 35) 4 (by norm_num) (by norm_num)
  obtain ⟨δ, hδpos, hlt1⟩ := exists_scaling_factor_lt_one (chebyshevMinNormSolution 29 35 4).ofLp
  refine ⟨hrank, hsol, δ, hδpos, hlt1, fun k ↦ scaled_chebyshevEval_modP hδpos.ne' hsol k⟩

/-- Non-degenerate witness for Table 2 and Figure 3 (`main.tex:671, 694`): `ModP(x, 5)` over
`[0, 29]` has non-increasing minimal `ℓ₂`-norm from degree `35` to degree `45`. -/
theorem witness_modP_chebyshev_mod5_antitone :
    ‖chebyshevMinNormSolution 29 45 5‖ ≤ ‖chebyshevMinNormSolution 29 35 5‖ :=
  chebyshevMinNormSolution_norm_antitone 5 (by norm_num) (by norm_num) (by norm_num)

/-- Non-degenerate witness for the Chen–Chillotti–Song Chebyshev Paterson–Stockmeyer degree
reduction (`main.tex:354-364`): for `k = 4`, `m = 3`, and `f = T_20` (`20 < 4 * (2^3 - 1) = 28`),
the quotient has exact degree `12`, the baby-step polynomial `c` has degree `< 4`, and the
recursive remainder `s` has degree `< 12`. -/
theorem witness_patersonStockmeyer_ccs :
    let f : ℝ[X] := T ℝ 20
    let fTilde := f + T ℝ 28
    let q := fTilde / T ℝ 16
    let r := fTilde % T ℝ 16
    let rTilde := r - T ℝ 12
    let c := rTilde / q
    let s := rTilde % q
    let sTilde := s + T ℝ 12
    q ≠ 0 ∧ q.natDegree = 12 ∧ c.natDegree < 4 ∧ s.natDegree < 12 ∧
    ∀ u : ℝ,
      f.eval u =
        ((T ℝ 16).eval u + c.eval u) * q.eval u + sTilde.eval u - (T ℝ 28).eval u := by
  have hdeg : (T ℝ 20).natDegree < 4 * (2 ^ 3 - 1) := by
    simp [natDegree_T]
  simpa using patersonStockmeyer_ccs_degree_bounds (k := 4) (m := 3) (by norm_num) (by norm_num)
    hdeg

/-- Non-degenerate witness for `CRTStack` with benchmark moduli `{4, 5, 7}` (`main.tex:775`,
range `[0, 139]`): verifies pairwise coprimality, total modulus `140`, equality of direct and
precomputed packing, and exact parallel `ModP` unpacking on `(3, 2, 1)`. -/
theorem witness_crtStack_4_5_7 :
    let P : Fin 3 → ℕ := ![4, 5, 7]
    let a : Fin 3 → ℕ := ![3, 2, 1]
    crtTotalMod P = 140 ∧
    crtStackPack P a = crtStackPackPrecomp P a ∧
    crtStackPack P a < 140 ∧
    ∀ i : Fin 3, modP (crtStackPack P a : ℤ) (P i) = (a i : ℤ) := by
  intro P a
  have hcop : Pairwise (Function.onFun Nat.Coprime P) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have ha : ∀ i : Fin 3, a i < P i := by
    intro i; fin_cases i <;> decide
  have hP : ∀ i : Fin 3, 0 < P i := by
    intro i; fin_cases i <;> decide
  have htot : crtTotalMod P = 140 := by decide
  refine ⟨htot, crtStackPack_eq_precomp P a, ?_, fun i ↦ crtStackUnpack_crtStackPack hcop ha i⟩
  rw [← htot]
  exact crtStackPack_lt a hP

/-- Non-degenerate witness for `BitStack` with three 2-bit layers (`main.tex:774-776`, range
`[0, 63]`): packing `(3, 2, 1)` produces `27 < 64` and both `bitStackUnpack` and 6-bit
`extractAllBits` recover the input exactly. -/
theorem witness_bitStack_3x2bit :
    let l : Fin 3 → ℕ := ![2, 2, 2]
    let a : Fin 3 → ℕ := ![3, 2, 1]
    bitStackPack l a = 27 ∧
    bitStackPack l a < 64 ∧
    (∀ i : Fin 3, bitStackUnpack l (bitStackPack l a : ℤ) i = (a i : ℤ)) ∧
    ∑ k : Fin 6, extractAllBits 6 (bitStackPack l a : ℝ) k * (2 : ℝ) ^ k.val = 27 := by
  intro l a
  have ha : ∀ i : Fin 3, a i < 2 ^ l i := by
    intro i; fin_cases i <;> decide
  have hval : bitStackPack l a = 27 := by
    rw [bitStackPack_succ, bitStackPack_succ, bitStackPack_succ,
      bitStackPack_eq_mixedRadixPack, mixedRadixPack_zero]
    rfl
  have hlt : bitStackPack l a < 64 := by rw [hval]; norm_num
  have hbits := (extractAllBits_correct 6 (bitStackPack l a) (by rw [hval]; norm_num)).2
  rw [hval] at hbits
  refine ⟨hval, hlt, fun i ↦ bitStackUnpack_bitStackPack l a ha i, ?_⟩
  simpa [hval] using hbits

/-- Non-degenerate witness for the Figure 2 combined pipeline (`main.tex:584, 607`):
`VecConcat` → `CRTStack` (moduli `{9, 10}`) → `ImgConcat` into `n = 8` complex slots recovers
every packed input entry identically under reverse-order unpacking. -/
theorem witness_combine_figure2 :
    let P : Fin 2 → ℕ := ![9, 10]
    let lens : Fin 2 → Fin 2 → Fin 2 → ℕ := fun _ _ _ ↦ 3
    let vecs : (s : Fin 2) → (l : Fin 2) → (k : Fin 2) → Fin (lens s l k) → ℕ :=
      fun s l k idx ↦ (s.val + 2 * l.val + k.val + idx.val) % 8
    let packed : Fin 8 → ℂ := combineCRTPack P lens vecs
    let halfVec : Fin 2 → Fin 8 → ℂ :=
      Fin.cases (imgConcatUnpackRe 8 packed) (fun _ ↦ imgConcatUnpackIm 8 packed)
    ∀ (s : Fin 2) (l : Fin 2) (k : Fin 2) (j : Fin 8),
      let layerReal : Fin 8 → ℂ :=
        fun slot ↦ ((modP (⌊(halfVec s slot).re⌋) (P l) : ℤ) : ℂ)
      vecConcatUnpack (lens s l) layerReal k j =
        if hj : j.val < lens s l k then (vecs s l k ⟨j.val, hj⟩ : ℂ) else 0 := by
  intro P lens vecs packed halfVec s l k j layerReal
  have hcop : Pairwise (Function.onFun Nat.Coprime P) := by
    intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide
  have hfit : ∀ s' l', ∑ k' : Fin 2, lens s' l' k' ≤ 8 := by
    intro s' l'; decide
  have hbound : ∀ s' l' k' idx, vecs s' l' k' idx < P l' := by
    intro s' l' k' idx
    fin_cases l'
    · exact lt_trans (Nat.mod_lt _ (by norm_num)) (by decide)
    · exact lt_trans (Nat.mod_lt _ (by norm_num)) (by decide)
  have hP : ∀ l', 0 < P l' := by
    intro l'; fin_cases l' <;> decide
  exact combineCRT_roundtrip hcop lens hfit vecs hbound hP s l k j

/-- Non-degenerate witness for homomorphic rounding (`main.tex:621-634`): exact `Floor`, `Ceil`,
and `Round` values for both an even modulus (`p = 4`, at the half-integer `x = 6`) and an odd
modulus (`p = 5`, at `x = 7` and `x = 8`). -/
theorem witness_rounding_even_odd :
    heFloor 6 4 = 1 ∧ heCeil 6 4 = 2 ∧ heRound 6 4 = 2 ∧
    heFloor 7 5 = 1 ∧ heCeil 7 5 = 2 ∧ heRound 7 5 = 1 ∧
    heFloor 8 5 = 1 ∧ heCeil 8 5 = 2 ∧ heRound 8 5 = 2 := by
  have hf6 : heFloor 6 4 = 1 := by
    rw [heFloor_eq_ediv 6 (by norm_num)]; norm_num
  have hc6 : heCeil 6 4 = 2 := by
    rw [heCeil_eq_ceil 6 (by norm_num)]
    have h : (⌈(6 : ℝ) / 4⌉ : ℤ) = 2 := by rw [Int.ceil_eq_iff]; norm_num
    push_cast
    rw [h]
    norm_num
  have hr6 : heRound 6 4 = 2 := by
    rw [heRound_eq_floor_add_half 6 (by norm_num)]
    have h : (⌊(6 : ℝ) / 4 + 1 / 2⌋ : ℤ) = 2 := by rw [Int.floor_eq_iff]; norm_num
    push_cast
    rw [h]
    norm_num
  have hf7 : heFloor 7 5 = 1 := by
    rw [heFloor_eq_ediv 7 (by norm_num)]; norm_num
  have hc7 : heCeil 7 5 = 2 := by
    rw [heCeil_eq_ceil 7 (by norm_num)]
    have h : (⌈(7 : ℝ) / 5⌉ : ℤ) = 2 := by rw [Int.ceil_eq_iff]; norm_num
    push_cast
    rw [h]
    norm_num
  have hr7 : heRound 7 5 = 1 := by
    rw [heRound_eq_floor_add_half 7 (by norm_num)]
    have h : (⌊(7 : ℝ) / 5 + 1 / 2⌋ : ℤ) = 1 := by rw [Int.floor_eq_iff]; norm_num
    push_cast
    rw [h]
    norm_num
  have hf8 : heFloor 8 5 = 1 := by
    rw [heFloor_eq_ediv 8 (by norm_num)]; norm_num
  have hc8 : heCeil 8 5 = 2 := by
    rw [heCeil_eq_ceil 8 (by norm_num)]
    have h : (⌈(8 : ℝ) / 5⌉ : ℤ) = 2 := by rw [Int.ceil_eq_iff]; norm_num
    push_cast
    rw [h]
    norm_num
  have hr8 : heRound 8 5 = 2 := by
    rw [heRound_eq_floor_add_half 8 (by norm_num)]
    have h : (⌊(8 : ℝ) / 5 + 1 / 2⌋ : ℤ) = 2 := by rw [Int.floor_eq_iff]; norm_num
    push_cast
    rw [h]
    norm_num
  exact ⟨hf6, hc6, hr6, hf7, hc7, hr7, hf8, hc8, hr8⟩

/-- Non-degenerate witness for Table 9 (`main.tex:920, 931`): 8-party `ZMod 16` additive secret
sharing via `CslibFrontier` reconstructed both directly (Eq. 25) and via the 2-group-of-4 tree
(`3` `ModP` calls, max argument `60`). -/
theorem witness_secretShare_8party_zmod16 :
    let r : Fin 7 → ZMod 16 := ![3, 11, 5, 14, 9, 2, 13]
    let secret : ZMod 16 := 7
    let shares : Fin 8 → ℤ :=
      fun j ↦ ((Cslib.Crypto.Protocols.SecretSharing.additiveShare r secret j).val : ℤ)
    let leftGroup := ShareTree.node
      [ShareTree.leaf (shares 0), ShareTree.leaf (shares 1),
        ShareTree.leaf (shares 2), ShareTree.leaf (shares 3)]
    let rightGroup := ShareTree.node
      [ShareTree.leaf (shares 4), ShareTree.leaf (shares 5),
        ShareTree.leaf (shares 6), ShareTree.leaf (shares 7)]
    let tree := ShareTree.node [leftGroup, rightGroup]
    modP (∑ j : Fin 8, shares j) 16 = 7 ∧
    tree.modCalls = 3 ∧
    tree.AllInternalSumsBounded 16 60 ∧
    tree.evalMod 16 = 7 := by
  intro r secret shares leftGroup rightGroup tree
  have hdir := secretShare_direct_reconstruct_cslib (m := 7) (p := 16) r secret
  have hval7 : (secret.val : ℤ) = 7 := by decide
  have hdirect : modP (∑ j : Fin 8, shares j) 16 = 7 := by
    simpa [shares, hval7] using hdir.2.2
  have hs : ∀ i : Fin 8, 0 ≤ shares i ∧ shares i < 16 := fun i ↦
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (hdir.1 i)⟩
  have htree := ShareTree.eight_party_two_group_tree_spec shares hs
  refine ⟨hdirect, htree.1, htree.2.1, ?_⟩
  rw [htree.2.2, hdirect]

end Papers.arxiv_2512_19951
