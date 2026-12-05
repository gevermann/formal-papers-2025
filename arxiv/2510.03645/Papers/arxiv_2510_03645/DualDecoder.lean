module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import Papers.arxiv_2510_03645.DualPairInv

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Linear-Algebraic List Decoder for the `𝔽₂`-Dual YZ Code

This module constructs an explicit polynomial-time decoder `yzDualDecodeBits` for `yzDualCode n`
correcting up to `3 n / 5` block errors via Guruswami's `k = 3` linear-algebraic list-decoding
algorithm over `Cslib.BinaryField (yzFieldDeg n)`, proves exact decoding correctness under unique
radius-`3 n / 5` conditions, establishes polynomial-time computability, and compiles the decoder to
a uniform polynomial-size De Morgan circuit family.

## Main definitions

* `Papers.arxiv_2510_03645.frsInterpRow`, `frsInterpMat`, `frsEvalAugMat`, `frsCandWords`,
  `blockHWDistWords`, `frsPickCandidate`, `yzDualDecodeBits`: Guruswami `k = 3` list decoder.

## Main results

* `Papers.arxiv_2510_03645.yzDualDecodeBits_correct`: for every `n ≥ 1`, `u`, and error `e` with
  `blockHWBits n e ≤ 3 n / 5` and no nonzero dual collision within radius `3 n / 5`,
  `yzDualDecodeBits n (List.ofFn (yzDualEncode n u + e)) = List.ofFn u`.
* `Papers.arxiv_2510_03645.computableInPolyTime_yzDualDecodeBits`,
  `exists_uniformCircuit_yzDualDecode`: polynomial-time certificate and uniform Boolean circuit
  family for `yzDualDecodeBits`.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BinaryField Cslib.BitString InformationTheory
open Turing.MultiTapeTM ComputableInPolyTime
open Polynomial

attribute [local irreducible] ComputableInPolyTime

private theorem list_sum_map_range'' {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  have h : (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [h, List.sum_ofFn]

private theorem list_flatten_getElem_of_len {w : ℕ} (l : List (List Bool))
    (hl : ∀ r ∈ l, r.length = w) (a b : ℕ) (ha : a < l.length) (hb : b < w) :
    l.flatten[a * w + b]'(by
      have hlen : l.flatten.length = l.length * w := by
        rw [List.length_flatten]
        have hmap : l.map List.length = List.replicate l.length w :=
          List.ext_getElem (by simp) fun p hp _ => by
            simp [hl _ (List.getElem_mem (by simpa using hp))]
        rw [hmap, List.sum_replicate, smul_eq_mul]
      rw [hlen]; nlinarith) = (l.getD a []).getD b false := by
  induction l generalizing a with
  | nil => simp at ha
  | cons hd tl ih =>
    have hhd : hd.length = w := hl hd (List.mem_cons_self ..)
    have htl : ∀ r ∈ tl, r.length = w := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    cases a with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_append_left
        (by omega : b < hd.length), List.getD_eq_getElem _ _ (by omega : b < hd.length),
        List.getD_cons_zero]
    | succ a =>
      have hge : hd.length ≤ (a + 1) * w + b := by rw [hhd, Nat.add_mul, one_mul]; omega
      simp only [List.flatten_cons, List.getElem_append_right hge, List.getD_cons_succ]
      have hsub : (a + 1) * w + b - hd.length = a * w + b := by
        rw [hhd, Nat.add_mul, one_mul]; omega
      simp only [hsub]
      exact ih htl a (by simpa using ha)

/-! ### 1. Computable Guruswami `k = 3` list decoder for `yzDualCode n` -/

/-- One row `(i, j)` of the `k = 3` Guruswami interpolation matrix. -/
def frsInterpRow (tab : List (List (List Bool))) (pows gWords : List (List Bool))
    (m D₀ D₁ i j : ℕ) : List (List Bool) :=
  let α := pows.getD (i * m + j) []
  let αPows := bfPowList tab α D₀
  αPows ++
    ((List.range 3).flatMap fun r =>
      let gr := gWords.getD (i * m + j + r) []
      (List.range D₁).map fun d => fieldMul tab (αPows.getD d []) gr)

/-- The `n * (m - 2) × (D₀ + 3 * D₁)` interpolation matrix for `k = 3` Guruswami list decoding. -/
def frsInterpMat (tab : List (List (List Bool))) (pows gWords : List (List Bool))
    (n m D₀ D₁ : ℕ) : List (List (List Bool)) :=
  (List.range n).flatMap fun i =>
    (List.range (m - 2)).map fun j => frsInterpRow tab pows gWords m D₀ D₁ i j

/-- Single matrix entry `(t, d)` of `frsEvalAugMat`. -/
def frsEvalEntry (tab : List (List (List Bool))) (pows sol₀ : List (List Bool))
    (D₀ D₁ t d : ℕ) : List Bool :=
  let w := tab.length
  listXor w ((List.range 3).map fun r =>
    if d ≤ t ∧ t - d < D₁ then
      fieldMul tab (sol₀.getD (D₀ + r * D₁ + (t - d)) (bfZero w))
        (bfPow tab (pows.getD r []) d)
    else bfZero w)

/-- The `D₀ × (K_d + 1)` augmented matrix for the linear system
`∑_{r < 3} A_r(X) * f(γ^r X) = A₀(X)` in coefficient coordinates. -/
def frsEvalAugMat (tab : List (List (List Bool))) (pows sol₀ : List (List Bool))
    (K_d D₀ D₁ : ℕ) : List (List (List Bool)) :=
  let w := tab.length
  (List.range D₀).map fun t =>
    ((List.range K_d).map fun d => frsEvalEntry tab pows sol₀ D₀ D₁ t d) ++
      [sol₀.getD t (bfZero w)]

/-- Form candidate message words `f₀ + s₀ * b₀ + s₁ * b₁` for integer field indices `c₀, c₁`. -/
def frsCandWords (tab : List (List (List Bool))) (K_d : ℕ)
    (f₀ b₀ b₁ : List (List Bool)) (c₀ c₁ : ℕ) : List (List Bool) :=
  let w := tab.length
  let s₀ := lowBits w c₀
  let s₁ := lowBits w c₁
  (List.range K_d).map fun d =>
    bfAdd w (f₀.getD d [])
      (bfAdd w (fieldMul tab s₀ (b₀.getD d [])) (fieldMul tab s₁ (b₁.getD d [])))

/-- Block Hamming distance between two flat word lists representing `n × m` folded codewords. -/
def blockHWDistWords (n m w : ℕ) (a b : List (List Bool)) : ℕ :=
  ((List.range n).filter fun i =>
    (List.range m).any fun j =>
      !bfIsZero w (bfAdd w (a.getD (i * m + j) []) (b.getD (i * m + j) []))).length

/-- Enumerate the `q^2` affine subspace candidates `f₀ + s₀ * b₀ + s₁ * b₁` and return the
flattened bits of the first candidate within block Hamming distance `3 n / 5` of `yWords`. -/
def frsPickCandidate (n m K_d q : ℕ) (tab : List (List (List Bool)))
    (pows nodalWeights yWords f₀ b₀ b₁ : List (List Bool)) : List Bool :=
  let pairs := (List.range q).flatMap fun c₀ => (List.range q).map fun c₁ => (c₀, c₁)
  let opt := pairs.find? fun p =>
    decide (5 * blockHWDistWords n m tab.length
      (yzDualEncodeWords tab pows nodalWeights (frsCandWords tab K_d f₀ b₀ b₁ p.1 p.2))
      yWords ≤ 3 * n)
  if opt.isSome then
    let p := opt.getD (0, 0)
    (frsCandWords tab K_d f₀ b₀ b₁ p.1 p.2).flatten
  else List.replicate (K_d * tab.length) false

/-- Precomputed `bfPairInvCols` for `fieldTable (yzFieldDeg n)`. -/
def yzSetupInvCols (n : ℕ) : List (List (List Bool)) :=
  bfPairInvCols (fieldTable (yzFieldDeg n))

/-- Unweighted received FRS words recovered from noisy dual codeword bits `x`. -/
def yzDecodeGWords (n : ℕ) (x : List Bool) : List (List Bool) :=
  let tab := fieldTable (yzFieldDeg n)
  let denoms := yzSetupDenoms n
  let invCols := yzSetupInvCols n
  let yWords := sliceWords (yzFolding n * n) (yzFieldDeg n) x
  (List.range (yzFolding n * n)).map fun t =>
    fieldMul tab (denoms.getD t []) (bfPairInvApply invCols (yWords.getD t []))

/-- First kernel vector of the Guruswami `k = 3` interpolation matrix for `(n, x)`. -/
def yzDecodeSol0 (n : ℕ) (x : List Bool) : List (List Bool) :=
  let tab := fieldTable (yzFieldDeg n)
  let interpMat := frsInterpMat tab (yzSetupPows n) (yzDecodeGWords n x)
    n (yzFolding n) (frsD0 n) (frsD1 n)
  (bfKernelBasis tab (frsD0 n + 3 * frsD1 n) interpMat).getD 0 []

/-- Particular solution and kernel basis of the Guruswami `k = 3` message system for `(n, x)`. -/
def yzDecodeAffine (n : ℕ) (x : List Bool) : List (List Bool) × List (List (List Bool)) :=
  let tab := fieldTable (yzFieldDeg n)
  let evalMat := frsEvalAugMat tab (yzSetupPows n) (yzDecodeSol0 n x)
    (yzDualDim n) (frsD0 n) (frsD1 n)
  bfSolveAffine tab (yzDualDim n) evalMat

/-- Full computable polynomial-time decoder for `yzDualCode n`: maps a noisy `32 n² w`-bit word
`x` back to the `4 n² w`-bit dual message `u`. -/
def yzDualDecodeBits (n : ℕ) (x : List Bool) : List Bool :=
  let res := yzDecodeAffine n x
  let zeroVec := List.replicate (yzDualDim n) (bfZero (yzFieldDeg n))
  frsPickCandidate n (yzFolding n) (yzDualDim n) (yzFieldSize n)
    (fieldTable (yzFieldDeg n)) (yzSetupPows n) (yzSetupWeights n)
    (sliceWords (yzFolding n * n) (yzFieldDeg n) x)
    res.1 (res.2.getD 0 zeroVec) (res.2.getD 1 zeroVec)

/-! ### 2. Algebraic correctness of `yzDualDecodeBits` -/

private theorem blockHWDistWords_eq_blockHWBits {n : ℕ}
    (a b : List (List Bool)) (c₁ c₂ : BitString (yzOutBits n))
    (ha : ∀ (i : Fin n) (j : Fin (yzFolding n)),
      fieldOfBits (BinaryField.basis (yzFieldDeg_ne_zero n))
        (a.getD (i.val * yzFolding n + j.val) []) = (yzCodewordEquiv n).symm c₁ i j)
    (hb : ∀ (i : Fin n) (j : Fin (yzFolding n)),
      fieldOfBits (BinaryField.basis (yzFieldDeg_ne_zero n))
        (b.getD (i.val * yzFolding n + j.val) []) = (yzCodewordEquiv n).symm c₂ i j) :
    blockHWDistWords n (yzFolding n) (yzFieldDeg n) a b = blockHWBits n (c₁ + c₂) := by
  classical
  have hw := yzFieldDeg_ne_zero n
  have hsum_symm : (yzCodewordEquiv n).symm (c₁ + c₂) =
      (yzCodewordEquiv n).symm c₁ + (yzCodewordEquiv n).symm c₂ := by
    apply (yzCodewordEquiv n).injective
    rw [Equiv.apply_symm_apply, yzCodewordEquiv_add, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  have hcw : blockHWBits n (c₁ + c₂) = blockHammingWeight ((yzCodewordEquiv n).symm (c₁ + c₂)) := by
    conv_lhs => rw [← Equiv.apply_symm_apply (yzCodewordEquiv n) (c₁ + c₂)]
    exact blockHWBits_yzCodewordEquiv _
  rw [hcw, blockHammingWeight_eq, blockHWDistWords]
  have hnodup : ((List.range n).filter fun i =>
      (List.range (yzFolding n)).any fun j =>
        !bfIsZero (yzFieldDeg n) (bfAdd (yzFieldDeg n) (a.getD (i * yzFolding n + j) [])
          (b.getD (i * yzFolding n + j) []))).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun i hi => ⟨i, by
      have := List.mem_toFinset.mp hi
      rw [List.mem_filter, List.mem_range] at this
      exact this.1⟩) ?_ ?_ ?_
  · intro i hi
    have hmem := List.mem_toFinset.mp hi
    rw [List.mem_filter, List.mem_range] at hmem
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [List.any_eq_true] at hmem
    obtain ⟨j, hj_rng, hj_nz⟩ := hmem.2
    have hj_lt : j < yzFolding n := List.mem_range.mp hj_rng
    intro hzero
    have hj0 : (yzCodewordEquiv n).symm (c₁ + c₂) ⟨i, hmem.1⟩ ⟨j, hj_lt⟩ = 0 :=
      congrFun hzero ⟨j, hj_lt⟩
    rw [hsum_symm, Pi.add_apply, Pi.add_apply, ← ha ⟨i, hmem.1⟩ ⟨j, hj_lt⟩,
      ← hb ⟨i, hmem.1⟩ ⟨j, hj_lt⟩, ← fieldOfBits_bfAdd] at hj0
    have htrue := (bfIsZero_eq_true_iff (BinaryField.basis hw) _).mpr hj0
    rw [htrue] at hj_nz
    simp at hj_nz
  · intro i₁ _ i₂ _ heq
    exact congrArg Fin.val heq
  · intro i hi
    have hne : (yzCodewordEquiv n).symm (c₁ + c₂) i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hex : ∃ j : Fin (yzFolding n), (yzCodewordEquiv n).symm (c₁ + c₂) i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr i.isLt, ?_⟩), Fin.ext rfl⟩
    rw [List.any_eq_true]
    refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
    rw [hsum_symm, Pi.add_apply, Pi.add_apply, ← ha i j, ← hb i j, ← fieldOfBits_bfAdd] at hj
    have hfalse : bfIsZero (yzFieldDeg n)
        (bfAdd (yzFieldDeg n) (a.getD (i.val * yzFolding n + j.val) [])
          (b.getD (i.val * yzFolding n + j.val) [])) = false := by
      cases h : bfIsZero (yzFieldDeg n)
          (bfAdd (yzFieldDeg n) (a.getD (i.val * yzFolding n + j.val) [])
            (b.getD (i.val * yzFolding n + j.val) []))
      · rfl
      · exact False.elim (hj ((bfIsZero_eq_true_iff (BinaryField.basis hw) _).mp h))
    rw [hfalse]
    rfl

private theorem yzDecodeSol0_spec {n : ℕ} (hn : 1 ≤ n)
    (u : BitString (yzDualBits n)) (e : BitString (yzOutBits n))
    (he : blockHWBits n e ≤ 3 * n / 5) :
    let w := yzFieldDeg n
    let hw := yzFieldDeg_ne_zero n
    let D₀ := frsD0 n
    let D₁ := frsD1 n
    let yBit : BitString (yzOutBits n) := yzDualEncode n u + e
    let sol₀ := yzDecodeSol0 n (List.ofFn yBit)
    let A₀ : Polynomial.degreeLT (BinaryField w) D₀ :=
      (Polynomial.degreeLTEquiv (BinaryField w) D₀).symm fun d => vecEntry hw sol₀ d.val
    let A : Fin 3 → Polynomial.degreeLT (BinaryField w) D₁ := fun r =>
      (Polynomial.degreeLTEquiv (BinaryField w) D₁).symm fun d =>
        vecEntry hw sol₀ (D₀ + r.val * D₁ + d.val)
    sol₀.length = D₀ + 3 * D₁ ∧
    (∀ entry ∈ sol₀, entry.length = w) ∧
    frsListEvalMap (yzPrimitive n) (yzDualDim n) 3 (fun r => (A r).1) (yzDualPoly n u) = A₀.1 ∧
    (∃ r : Fin 3, (A r).1 ≠ 0) ∧
    (∀ (i : Fin n) (j : Fin (yzFolding n)),
      fieldOfBits (BinaryField.basis hw)
        ((sliceWords (yzFolding n * n) w (List.ofFn yBit)).getD (i.val * yzFolding n + j.val) []) =
        (yzCodewordEquiv n).symm yBit i j) := by
  classical
  dsimp only
  let w := yzFieldDeg n
  have hw : w ≠ 0 := yzFieldDeg_ne_zero n
  have htab : IsMulTable (BinaryField.basis hw) (fieldTable w) := isMulTable_fieldTable hw
  let m := yzFolding n
  let K_d := yzDualDim n
  let N := m * n
  let tab := fieldTable w
  let pows := yzSetupPows n
  let denoms := yzSetupDenoms n
  let invCols := yzSetupInvCols n
  let yBit : BitString (yzOutBits n) := yzDualEncode n u + e
  let yWords := sliceWords N w (List.ofFn yBit)
  let gWords := yzDecodeGWords n (List.ofFn yBit)
  let D₁ := frsD1 n
  let D₀ := frsD0 n
  let interpMat := frsInterpMat tab pows gWords n m D₀ D₁
  let interpKer := bfKernelBasis tab (D₀ + 3 * D₁) interpMat
  let sol₀ := yzDecodeSol0 n (List.ofFn yBit)
  have hm_eq : m = 32 * n := yzFolding_eq n
  have hK_eq : K_d = 4 * n ^ 2 := yzDualDim_eq n
  have hK_lt : K_d < (m - 2) * n := by
    rw [hm_eq, hK_eq]
    have h2 : 2 ≤ 32 * n := by omega
    have : (32 * n - 2) * n + 2 * n = 32 * n ^ 2 := by zify [h2]; ring
    nlinarith
  have hD₁_pos : 1 ≤ D₁ := by
    have h1 : D₁ = ((m - 2) * n - K_d + 1) / 4 + 1 := frsD1_eq n
    omega
  have hK1 : 1 ≤ K_d := by rw [hK_eq]; nlinarith
  have hD0_eq : D₀ = D₁ + K_d - 1 := frsD0_eq n
  have hD₁_le_D₀ : D₁ ≤ D₀ := by omega
  have hpows_get : ∀ s < N, fieldOfBits (BinaryField.basis hw) (pows.getD s []) =
      (yzPrimitive n) ^ s := fun s hs => fieldOfBits_yzSetupPows hs
  -- 1. Check `yWords` represents `(yzCodewordEquiv n).symm yBit`.
  have hyWords_eq : ∀ (i : Fin n) (j : Fin m),
      fieldOfBits (BinaryField.basis hw) (yWords.getD (i.val * m + j.val) []) =
        (yzCodewordEquiv n).symm yBit i j := by
    intro i j
    have ht_lt : i.val * m + j.val < N := by
      have hi : i.val < n := i.isLt
      have hj : j.val < m := j.isLt
      have : i.val * m + j.val < n * m := by nlinarith
      dsimp only [N]
      linarith [mul_comm m n]
    apply (BinaryField.equivBits hw).injective
    funext k
    rw [equivBits_fieldOfBits hw, getD_sliceWords ht_lt k.isLt]
    have hidx_lt : (i.val * m + j.val) * w + k.val < yzOutBits n := by
      have hi : i.val < n := i.isLt
      have hj : j.val < m := j.isLt
      have hk : k.val < w := k.isLt
      have h1 : i.val * m + j.val + 1 ≤ n * m := by nlinarith
      have h2 : (i.val * m + j.val + 1) * w ≤ (n * m) * w := Nat.mul_le_mul_right w h1
      rw [yzOutBits_eq, yzBlockBits_eq]
      change (i.val * m + j.val) * w + k.val < n * (m * w)
      have h3 : (i.val * m + j.val) * w + w = (i.val * m + j.val + 1) * w := by ring
      have h4 : n * (m * w) = (n * m) * w := by ring
      omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hidx_lt), List.getElem_ofFn]
    have hfin : (⟨(i.val * m + j.val) * w + k.val, hidx_lt⟩ : Fin (yzOutBits n)) =
        yzOutIdxEquiv n (i, yzBlockIdxEquiv n (j, k)) := by
      apply Fin.ext
      rw [yzOutIdxEquiv_val, yzBlockIdxEquiv_val, yzBlockBits_eq]
      change (i.val * m + j.val) * w + k.val = i.val * (m * w) + (j.val * w + k.val)
      ring
    rw [hfin]
    conv_lhs => rw [← Equiv.apply_symm_apply (yzCodewordEquiv n) yBit]
    exact yzCodewordEquiv_apply_idx n _ i j k
  -- 2. Define the mathematical received FRS word `g` represented by `gWords`.
  let g : Fin n → Fin m → BinaryField w := fun i j =>
    ((yzNodalUnit n i j : BinaryField w)⁻¹) *
      (bfPairMap hw).symm ((yzCodewordEquiv n).symm yBit i j)
  have hgWords_eq : ∀ (i : Fin n) (j : Fin m),
      fieldOfBits (BinaryField.basis hw) (gWords.getD (i.val * m + j.val) []) = g i j := by
    intro i j
    have ht_lt : i.val * m + j.val < N := by
      have hi : i.val < n := i.isLt
      have hj : j.val < m := j.isLt
      have : i.val * m + j.val < n * m := by nlinarith
      dsimp only [N]
      linarith [mul_comm m n]
    have hget : gWords.getD (i.val * m + j.val) [] =
        fieldMul tab (denoms.getD (i.val * m + j.val) [])
          (bfPairInvApply invCols (yWords.getD (i.val * m + j.val) [])) := by
      simp [gWords, yzDecodeGWords, tab, denoms, invCols, yWords, N, m, w,
        List.getD_eq_getElem?_getD, ht_lt]
    rw [hget, fieldOfBits_fieldMul htab]
    dsimp only [invCols, yzSetupInvCols, g]
    rw [fieldOfBits_bfPairInvApply hw htab, hyWords_eq i j]
    congr 1
    exact fieldOfBits_yzSetupDenoms i j
  -- 3. Check `hammingDist(frsEncode (yzDualPoly n u), g) ≤ 3 * n / 5`.
  have hdist_g : (Finset.univ.filter fun i : Fin n =>
      frsEncode (yzPrimitive n) m n (yzDualPoly n u).1 i ≠ g i).card ≤ 3 * n / 5 := by
    have hsub : (Finset.univ.filter fun i : Fin n =>
        frsEncode (yzPrimitive n) m n (yzDualPoly n u).1 i ≠ g i) ⊆
        (Finset.univ.filter fun i : Fin n =>
          (yzCodewordEquiv n).symm e i ≠ 0) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, fun he0 => hi.2 (funext fun j => ?_)⟩
      have hy_symm : (yzCodewordEquiv n).symm yBit i j =
          (yzCodewordEquiv n).symm (yzDualEncode n u) i j + (yzCodewordEquiv n).symm e i j := by
        have hadd : (yzCodewordEquiv n).symm (yzDualEncode n u + e) =
            (yzCodewordEquiv n).symm (yzDualEncode n u) + (yzCodewordEquiv n).symm e := by
          apply (yzCodewordEquiv n).injective
          rw [Equiv.apply_symm_apply, yzCodewordEquiv_add, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        exact congrFun (congrFun hadd i) j
      have heij : (yzCodewordEquiv n).symm e i j = 0 := congrFun he0 j
      dsimp only [g]
      rw [hy_symm, heij, add_zero, yzCodewordEquiv_symm_yzDualEncode,
        LinearEquiv.symm_apply_apply, inv_mul_cancel_left₀ (Units.ne_zero _), frsEncode_apply]
    have hcard_e : (Finset.univ.filter fun i : Fin n => (yzCodewordEquiv n).symm e i ≠ 0).card =
        blockHWBits n e := by
      rw [← blockHammingWeight_eq, ← blockHWBits_yzCodewordEquiv, Equiv.apply_symm_apply]
    exact (Finset.card_le_card hsub).trans (hcard_e ▸ he)
  -- 4. Apply `bfKernelBasis_spec` to `interpMat` and show `interpKer` is nonempty.
  have hinterp_len : interpMat.length = n * (m - 2) := by
    simp [interpMat, frsInterpMat, List.length_flatMap, List.map_const', List.sum_replicate,
      smul_eq_mul]
  have hinterp_row : ∀ row ∈ interpMat, row.length = D₀ + 3 * D₁ := by
    intro row hrow
    obtain ⟨i, _, hrow⟩ := List.mem_flatMap.mp hrow
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow
    simp [frsInterpRow, length_bfPowList, List.length_flatMap, List.map_const']
    omega
  have hinterp_entry : ∀ row ∈ interpMat, ∀ entry ∈ row, entry.length = w := by
    intro row hrow entry hentry
    obtain ⟨i, _, hrow⟩ := List.mem_flatMap.mp hrow
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow
    rcases List.mem_append.mp hentry with h1 | h2
    · obtain ⟨d, _, rfl⟩ := (mem_bfPowList_iff _ _ _ _).mp h1
      rw [length_bfPow, htab.1]
    · obtain ⟨r, _, h2⟩ := List.mem_flatMap.mp h2
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp h2
      rw [length_fieldMul, htab.1]
  have hker_spec := bfKernelBasis_spec hw htab interpMat hinterp_row hinterp_entry
  have hdim_lt : interpMat.length < D₀ + 3 * D₁ := by
    rw [hinterp_len]
    have hdiv : ((m - 2) * n - K_d) + 1 < 4 * D₁ := by
      have h1 := frsD1_eq n
      have h2 := Nat.lt_mul_div_succ ((m - 2) * n - K_d + 1) (by norm_num : 0 < 4)
      dsimp only [D₁, m, K_d] at h1 ⊢
      omega
    have hD0_eq : D₀ = D₁ + K_d - 1 := frsD0_eq n
    have hmul_comm : n * (m - 2) = (m - 2) * n := mul_comm _ _
    omega
  have hinterpKer_pos : 0 < interpKer.length := by
    by_contra h0
    have hlen0 : interpKer.length = 0 := by omega
    let T : (Fin (D₀ + 3 * D₁) → BinaryField w) →ₗ[BinaryField w]
        (Fin interpMat.length → BinaryField w) :=
      { toFun := fun x r => matRowDot hw interpMat (D₀ + 3 * D₁) r.val x
        map_add' := fun x₁ x₂ => funext fun r => by
          simp [matRowDot_eq, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => funext fun r => by
          simp only [matRowDot_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hfin_lt : Module.finrank (BinaryField w) (Fin interpMat.length → BinaryField w) <
        Module.finrank (BinaryField w) (Fin (D₀ + 3 * D₁) → BinaryField w) := by
      simp [Module.finrank_fintype_fun_eq_card, hdim_lt]
    obtain ⟨x, hxker, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin_lt)
    have hxr : ∀ r < interpMat.length, matRowDot hw interpMat (D₀ + 3 * D₁) r x = 0 := fun r hr =>
      congrFun (LinearMap.mem_ker.mp hxker : T x = 0) ⟨r, hr⟩
    obtain ⟨c, hc⟩ := hker_spec.2.2.2 x hxr
    apply hx0
    rw [hc]
    funext j
    have : IsEmpty (Fin interpKer.length) := by rw [hlen0]; exact Fin.isEmpty
    simp
  -- 5. Unpack `sol₀` into `(A₀, A)` and verify interpolation equations + nonvanishing of `A`.
  have hsol₀_eq : sol₀ = interpKer.getD 0 [] := rfl
  have hsol₀_mem : sol₀ ∈ interpKer := by
    have : sol₀ = interpKer[0]'hinterpKer_pos := by
      rw [hsol₀_eq]; simp [List.getD_eq_getElem?_getD, hinterpKer_pos]
    rw [this]; exact List.getElem_mem hinterpKer_pos
  have hsol₀_ne : (fun j : Fin (D₀ + 3 * D₁) => vecEntry hw sol₀ j.val) ≠ 0 := by
    rw [hsol₀_eq]
    exact hker_spec.2.2.1.ne_zero ⟨0, hinterpKer_pos⟩
  let A₀ : Polynomial.degreeLT (BinaryField w) D₀ :=
    (Polynomial.degreeLTEquiv (BinaryField w) D₀).symm fun d => vecEntry hw sol₀ d.val
  let A : Fin 3 → Polynomial.degreeLT (BinaryField w) D₁ := fun r =>
    (Polynomial.degreeLTEquiv (BinaryField w) D₁).symm fun d =>
      vecEntry hw sol₀ (D₀ + r.val * D₁ + d.val)
  have hm_ge2 : 2 ≤ m := by rw [hm_eq]; omega
  have hΦ : ∀ (i : Fin n) (j : Fin (m - 2)),
      A₀.1.eval ((yzPrimitive n) ^ ((i : ℕ) * m + (j : ℕ))) +
        ∑ r : Fin 3, (A r).1.eval ((yzPrimitive n) ^ ((i : ℕ) * m + (j : ℕ))) *
          g i ⟨(j : ℕ) + (r : ℕ), by have := j.isLt; have := r.isLt; omega⟩ = 0 := by
    intro i j
    have hrow_idx : i.val * (m - 2) + j.val < interpMat.length := by
      rw [hinterp_len]; have := i.isLt; have := j.isLt; nlinarith
    have hdot0 := hker_spec.2.1 sol₀ hsol₀_mem (i.val * (m - 2) + j.val) hrow_idx
    have hrow_eq : interpMat.getD (i.val * (m - 2) + j.val) [] =
        frsInterpRow tab pows gWords m D₀ D₁ i.val j.val := by
      have hfm : ∀ (l : List ℕ) (f : ℕ → List (List (List Bool))) (L : ℕ),
          (∀ a ∈ l, (f a).length = L) →
          ∀ (p q : ℕ) (hp : p < l.length) (hq : q < L),
            (l.flatMap f).getD (p * L + q) [] = (f (l.getD p 0)).getD q [] := by
        intro l f L hlen p q hp hq
        induction l generalizing p with
        | nil => simp at hp
        | cons hd tl ih =>
          have hhd : (f hd).length = L := hlen hd (List.mem_cons_self ..)
          have htl : ∀ a ∈ tl, (f a).length = L := fun a ha => hlen a (List.mem_cons_of_mem _ ha)
          cases p with
          | zero =>
            simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : q < (f hd).length), List.getElem?_cons_zero,
              Option.getD_some]
          | succ p =>
            have hge : (f hd).length ≤ (p + 1) * L + q := by rw [hhd, Nat.add_mul, one_mul]; omega
            simp only [List.flatMap_cons, List.getD_eq_getElem?_getD,
              List.getElem?_append_right hge, List.getElem?_cons_succ]
            have hsub : (p + 1) * L + q - (f hd).length = p * L + q := by
              rw [hhd, Nat.add_mul, one_mul]; omega
            rw [hsub]
            simpa [List.getD_eq_getElem?_getD] using ih htl p (by simpa using hp)
      have h1 := hfm (List.range n)
        (fun a => (List.range (m - 2)).map fun b => frsInterpRow tab pows gWords m D₀ D₁ a b)
        (m - 2) (fun _ _ => by simp) i.val j.val (by simp [i.isLt]) j.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_range i.isLt, Option.getD_some,
        List.getElem?_map, List.getElem?_range j.isLt, Option.map_some] at h1
      simpa [interpMat, frsInterpMat, List.getD_eq_getElem?_getD] using h1
    have hα_lt : i.val * m + j.val < N := by
      have hi : i.val < n := i.isLt
      have hj : j.val < m := lt_of_lt_of_le j.isLt (Nat.sub_le m 2)
      have : i.val * m + j.val < n * m := by nlinarith
      dsimp only [N]
      linarith [mul_comm m n]
    have hent_left : ∀ d : Fin D₀,
        matEntry hw interpMat (i.val * (m - 2) + j.val) d.val =
          ((yzPrimitive n) ^ (i.val * m + j.val)) ^ d.val := by
      intro d
      rw [matEntry_eq, hrow_eq, frsInterpRow, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [length_bfPowList]; exact d.isLt),
        ← List.getD_eq_getElem?_getD, getD_bfPowList _ _ d.isLt, fieldOfBits_bfPow hw htab,
        hpows_get _ hα_lt]
    have hent_right : ∀ (r : Fin 3) (d : Fin D₁),
        matEntry hw interpMat (i.val * (m - 2) + j.val) (D₀ + r.val * D₁ + d.val) =
          ((yzPrimitive n) ^ (i.val * m + j.val)) ^ d.val *
            g i ⟨j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩ := by
      intro r d
      rw [matEntry_eq, hrow_eq, frsInterpRow, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [length_bfPowList]; omega)]
      have hsub : D₀ + r.val * D₁ + d.val -
          (bfPowList tab (pows.getD (i.val * m + j.val) []) D₀).length =
          r.val * D₁ + d.val := by rw [length_bfPowList]; omega
      rw [hsub]
      have hfm2 : ∀ (k : ℕ) (f : ℕ → List (List Bool)),
          (∀ a < k, (f a).length = D₁) →
          ∀ (r0 d0 : ℕ), r0 < k → d0 < D₁ →
            ((List.range k).flatMap f)[r0 * D₁ + d0]? = (f r0)[d0]? := by
        intro k f hlen r0 d0 hr0 hd0
        induction k generalizing r0 with
        | zero => omega
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hpref : ((List.range k).flatMap f).length = k * D₁ := by
            rw [List.length_flatMap]
            have hm : (List.range k).map (fun x => (f x).length) = List.replicate k D₁ :=
              List.ext_getElem (by simp) fun p hp _ => by
                have hp' : p < k := by simpa using hp
                simp [hlen p (by omega)]
            rw [hm, List.sum_replicate, smul_eq_mul]
          by_cases hrk : r0 < k
          · rw [List.getElem?_append_left (by rw [hpref]; nlinarith)]
            exact ih (fun a ha => hlen a (by omega)) r0 hrk
          · have hr_eq : r0 = k := by omega
            subst hr_eq
            rw [List.getElem?_append_right (by rw [hpref]; omega)]
            simp [hpref]
      rw [hfm2 3 _ (fun _ _ => by simp) r.val d.val r.isLt d.isLt]
      simp only [List.getElem?_map, List.getElem?_range d.isLt, Option.map_some, Option.getD_some]
      rw [fieldOfBits_fieldMul htab]
      have hd_lt : d.val < D₀ := lt_of_lt_of_le d.isLt hD₁_le_D₀
      have hpow_d : fieldOfBits (BinaryField.basis hw)
          ((bfPowList tab (pows.getD (i.val * m + j.val) []) D₀).getD d.val []) =
          ((yzPrimitive n) ^ (i.val * m + j.val)) ^ d.val := by
        rw [getD_bfPowList _ _ hd_lt, fieldOfBits_bfPow hw htab, hpows_get _ hα_lt]
      have hg_r : fieldOfBits (BinaryField.basis hw) (gWords.getD (i.val * m + j.val + r.val) []) =
          g i ⟨j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩ := by
        have hadd : i.val * m + j.val + r.val = i.val * m + (j.val + r.val) := by ring
        rw [hadd]
        exact hgWords_eq i ⟨j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩
      rw [hpow_d, hg_r]
    rw [matRowDot_eq, Fin.sum_univ_add] at hdot0
    have hleft_eq :
        (∑ d : Fin D₀,
          matEntry hw interpMat (i.val * (m - 2) + j.val) (Fin.castAdd (3 * D₁) d).val *
            vecEntry hw sol₀ (Fin.castAdd (3 * D₁) d).val) =
        A₀.1.eval ((yzPrimitive n) ^ (i.val * m + j.val)) := by
      rw [Polynomial.eval_eq_sum_degreeLTEquiv A₀.2]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Fin.val_castAdd, hent_left d, A₀, Subtype.coe_eta, LinearEquiv.apply_symm_apply]
      ring
    have hright_eq :
        (∑ x : Fin (3 * D₁),
          matEntry hw interpMat (i.val * (m - 2) + j.val) (Fin.natAdd D₀ x).val *
            vecEntry hw sol₀ (Fin.natAdd D₀ x).val) =
        ∑ r : Fin 3, (A r).1.eval ((yzPrimitive n) ^ (i.val * m + j.val)) *
          g i ⟨j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩ := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.eval_eq_sum_degreeLTEquiv (A r).2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hidx : (Fin.natAdd D₀ (finProdFinEquiv (r, d))).val = D₀ + r.val * D₁ + d.val := by
        simp [finProdFinEquiv]; ring
      rw [hidx, hent_right r d]
      simp only [A, Subtype.coe_eta, LinearEquiv.apply_symm_apply]
      ring
    rw [← hleft_eq, ← hright_eq]
    exact hdot0
  -- Apply Guruswami theorem to `yzDualPoly n u`!
  have hfeq : frsListEvalMap (yzPrimitive n) K_d 3 (fun r => (A r).1) (yzDualPoly n u) = A₀.1 :=
    frsListEvalMap_eq_of_blockHW_le hn g A₀ A hΦ (yzDualPoly n u) hdist_g
  have hA_ne : ∃ r : Fin 3, (A r).1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hA₀0 : A₀.1 = 0 := by
      rw [← hfeq, frsListEvalMap_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [hall r, zero_mul]
    apply hsol₀_ne
    funext j
    by_cases hj : j.val < D₀
    · have hc := congrArg (fun p : Polynomial (BinaryField w) => p.coeff j.val) hA₀0
      have hcoeffA₀ : A₀.1.coeff j.val = vecEntry hw sol₀ j.val := by
        change (Polynomial.degreeLTEquiv (BinaryField w) D₀ A₀) ⟨j.val, hj⟩ = _
        simp [A₀]
      simpa [hcoeffA₀] using hc
    · have hr_lt : (j.val - D₀) / D₁ < 3 := by
        have := j.isLt; exact Nat.div_lt_of_lt_mul (by omega)
      let r : Fin 3 := ⟨(j.val - D₀) / D₁, hr_lt⟩
      let d : Fin D₁ := ⟨(j.val - D₀) % D₁, Nat.mod_lt _ hD₁_pos⟩
      have hj_eq : D₀ + r.val * D₁ + d.val = j.val := by
        have hdm := Nat.div_add_mod (j.val - D₀) D₁
        have hcm : r.val * D₁ = D₁ * ((j.val - D₀) / D₁) := mul_comm _ _
        dsimp [r, d] at hcm ⊢
        omega
      have hc := congrArg (fun p : Polynomial (BinaryField w) => p.coeff d.val) (hall r)
      have hcoeffAr : (A r).1.coeff d.val = vecEntry hw sol₀ (D₀ + r.val * D₁ + d.val) := by
        change (Polynomial.degreeLTEquiv (BinaryField w) D₁ (A r)) d = _
        simp [A]
      rw [hj_eq] at hcoeffAr
      simpa [hcoeffAr] using hc
  exact ⟨(hker_spec.1 sol₀ hsol₀_mem).1, (hker_spec.1 sol₀ hsol₀_mem).2, hfeq, hA_ne, hyWords_eq⟩

/-- **Exact algebraic correctness of `yzDualDecodeBits`**: whenever `n ≥ 1`,
`blockHWBits n e ≤ 3 n / 5`, and no nonzero dual codeword lands within block Hamming distance
`3 n / 5` of `e`, `yzDualDecodeBits n (List.ofFn (yzDualEncode n u + e)) = List.ofFn u`. -/
theorem yzDualDecodeBits_correct {n : ℕ} (hn : 1 ≤ n)
    (u : BitString (yzDualBits n)) (e : BitString (yzOutBits n))
    (he : blockHWBits n e ≤ 3 * n / 5)
    (huniq : ∀ v ∈ yzDualCode n, v ≠ 0 → 3 * n / 5 < blockHWBits n (e + v)) :
    yzDualDecodeBits n (List.ofFn (yzDualEncode n u + e)) = List.ofFn u := by
  classical
  let w := yzFieldDeg n
  have hw : w ≠ 0 := yzFieldDeg_ne_zero n
  have htab : IsMulTable (BinaryField.basis hw) (fieldTable w) := isMulTable_fieldTable hw
  let m := yzFolding n
  let K_d := yzDualDim n
  let q := yzFieldSize n
  let N := m * n
  let tab := fieldTable w
  let pows := yzSetupPows n
  let nodalWeights := yzSetupWeights n
  let yBit : BitString (yzOutBits n) := yzDualEncode n u + e
  let yWords := sliceWords N w (List.ofFn yBit)
  let D₁ := frsD1 n
  let D₀ := frsD0 n
  let sol₀ := yzDecodeSol0 n (List.ofFn yBit)
  let evalMat := frsEvalAugMat tab pows sol₀ K_d D₀ D₁
  let res := yzDecodeAffine n (List.ofFn yBit)
  let f₀ := res.1
  let zeroVec := List.replicate K_d (bfZero w)
  let b₀ := res.2.getD 0 zeroVec
  let b₁ := res.2.getD 1 zeroVec
  have hm_eq : m = 32 * n := yzFolding_eq n
  have hK_eq : K_d = 4 * n ^ 2 := yzDualDim_eq n
  have hD₁_pos : 1 ≤ D₁ := by
    have h1 : D₁ = ((m - 2) * n - K_d + 1) / 4 + 1 := frsD1_eq n
    omega
  have hK1 : 1 ≤ K_d := by rw [hK_eq]; nlinarith
  have hD0_eq : D₀ = D₁ + K_d - 1 := frsD0_eq n
  have hpows_get : ∀ s < N, fieldOfBits (BinaryField.basis hw) (pows.getD s []) =
      (yzPrimitive n) ^ s := fun s hs => fieldOfBits_yzSetupPows hs
  let A₀ : Polynomial.degreeLT (BinaryField w) D₀ :=
    (Polynomial.degreeLTEquiv (BinaryField w) D₀).symm fun d => vecEntry hw sol₀ d.val
  let A : Fin 3 → Polynomial.degreeLT (BinaryField w) D₁ := fun r =>
    (Polynomial.degreeLTEquiv (BinaryField w) D₁).symm fun d =>
      vecEntry hw sol₀ (D₀ + r.val * D₁ + d.val)
  obtain ⟨hsol_len, hsol_entry, hfeq, hA_ne, hyWords_eq⟩ := yzDecodeSol0_spec hn u e he
  change sol₀.length = D₀ + 3 * D₁ at hsol_len
  change ∀ entry ∈ sol₀, entry.length = w at hsol_entry
  change frsListEvalMap (yzPrimitive n) K_d 3 (fun r => (A r).1) (yzDualPoly n u) = A₀.1 at hfeq
  change ∃ r : Fin 3, (A r).1 ≠ 0 at hA_ne
  change ∀ (i : Fin n) (j : Fin m),
    fieldOfBits (BinaryField.basis hw) (yWords.getD (i.val * m + j.val) []) =
      (yzCodewordEquiv n).symm yBit i j at hyWords_eq
  -- 6. Connect `evalMat` linear system to `frsListEvalMap`, apply `bfSolveAffine_spec`.
  have heval_len : evalMat.length = D₀ := by simp [evalMat, frsEvalAugMat]
  have heval_row : ∀ row ∈ evalMat, row.length = K_d + 1 := by
    intro row hrow
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hrow
    simp
  have heval_entry : ∀ row ∈ evalMat, ∀ entry ∈ row, entry.length = w := by
    intro row hrow entry hentry
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hrow
    rcases List.mem_append.mp hentry with h1 | h2
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h1
      rw [frsEvalEntry, length_listXor, htab.1]
    · simp only [List.mem_singleton] at h2
      subst h2
      by_cases ht : t < sol₀.length
      · rw [List.getD_eq_getElem _ _ ht]
        exact hsol_entry _ (List.getElem_mem ht)
      · rw [List.getD_eq_default _ _ (not_lt.mp ht), length_bfZero, htab.1]
  have heval_coeff : ∀ (p : Polynomial.degreeLT (BinaryField w) K_d) (t : Fin D₀),
      (frsListEvalMap (yzPrimitive n) K_d 3 (fun r => (A r).1) p).coeff t.val =
        ∑ d : Fin K_d, matEntry hw evalMat t.val d.val *
          Polynomial.degreeLTEquiv (BinaryField w) K_d p d := by
    intro p t
    rw [frsListEvalMap_apply, Polynomial.finsetSum_coeff]
    have hrow_t : evalMat.getD t.val [] =
        ((List.range K_d).map fun d =>
          listXor w ((List.range 3).map fun r =>
            if d ≤ t.val ∧ t.val - d < D₁ then
              fieldMul tab (sol₀.getD (D₀ + r * D₁ + (t.val - d)) (bfZero w))
                (bfPow tab (pows.getD r []) d)
            else bfZero w)) ++
        [sol₀.getD t.val (bfZero w)] := by
      simp [evalMat, frsEvalAugMat, frsEvalEntry, tab, htab.1, List.getD_eq_getElem?_getD, t.isLt]
    have hmat_td : ∀ d : Fin K_d,
        matEntry hw evalMat t.val d.val =
          ∑ r : Fin 3, if d.val ≤ t.val then
            (A r).1.coeff (t.val - d.val) * ((yzPrimitive n) ^ r.val) ^ d.val else 0 := by
      intro d
      rw [matEntry_eq, hrow_t, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [d.isLt])]
      simp only [List.getElem?_map, List.getElem?_range d.isLt, Option.map_some, Option.getD_some,
        fieldOfBits_listXor, List.map_map, Function.comp_def, list_sum_map_range'']
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hdt : d.val ≤ t.val
      · rw [ite_eq_left hdt]
        by_cases htd : t.val - d.val < D₁
        · rw [ite_eq_left ⟨hdt, htd⟩, fieldOfBits_fieldMul htab, fieldOfBits_bfPow hw htab]
          have hr_lt : r.val < N := by
            dsimp only [N]; rw [hm_eq]; have := r.isLt; nlinarith
          rw [hpows_get r.val hr_lt]
          congr 1
          have h1 : (A r).1.coeff (t.val - d.val) =
              vecEntry hw sol₀ (D₀ + r.val * D₁ + (t.val - d.val)) := by
            change (Polynomial.degreeLTEquiv (BinaryField w) D₁ (A r)) ⟨t.val - d.val, htd⟩ = _
            simp [A]
          have hidx_lt : D₀ + r.val * D₁ + (t.val - d.val) < sol₀.length := by
            rw [hsol_len]; have hr := r.isLt; nlinarith
          have hget_def : sol₀.getD (D₀ + r.val * D₁ + (t.val - d.val)) (bfZero w) =
              sol₀.getD (D₀ + r.val * D₁ + (t.val - d.val)) [] := by
            rw [List.getD_eq_getElem _ _ hidx_lt, List.getD_eq_getElem _ _ hidx_lt]
          rw [hget_def, h1, vecEntry_eq]
        · rw [ite_eq_right (fun h => htd h.2), fieldOfBits_bfZero]
          have h0 : (A r).1.coeff (t.val - d.val) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (natDegree_le_sub_one_of_mem_degreeLT_dual (A r).2) (by omega))
          rw [h0, zero_mul]
      · rw [ite_eq_right (fun h => hdt h.1), ite_eq_right hdt, fieldOfBits_bfZero]
    simp_rw [hmat_td, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_mul]
    have hsum_anti :
        (∑ x ∈ Finset.antidiagonal t.val,
          (A r).1.coeff x.1 *
            (p.1.comp (Polynomial.C ((yzPrimitive n) ^ r.val) * Polynomial.X)).coeff x.2) =
        ∑ x ∈ (Finset.antidiagonal t.val).filter (fun x => x.2 < K_d),
          (A r).1.coeff x.1 * (p.1.coeff x.2 * ((yzPrimitive n) ^ r.val) ^ x.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal t.val) (fun x => x.2 < K_d)]
      have hzero :
          (∑ x ∈ (Finset.antidiagonal t.val).filter (fun x => ¬x.2 < K_d),
            (A r).1.coeff x.1 *
              (p.1.comp (Polynomial.C ((yzPrimitive n) ^ r.val) * Polynomial.X)).coeff x.2) =
            0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxge : K_d ≤ x.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
        have hp0 : p.1.coeff x.2 = 0 := by
          by_cases hpf : p.1 = 0
          · simp [hpf]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le
                ((Polynomial.natDegree_lt_iff_degree_lt hpf).mpr (Polynomial.mem_degreeLT.mp p.2))
                hxge)
        rw [coeff_comp_C_mul_X_dual, hp0, zero_mul, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun x _ => by rw [coeff_comp_C_mul_X_dual]
    rw [hsum_anti]
    have hrhs_filt :
        (∑ d : Fin K_d,
          (if d.val ≤ t.val then
            (A r).1.coeff (t.val - d.val) * ((yzPrimitive n) ^ r.val) ^ d.val else 0) *
            Polynomial.degreeLTEquiv (BinaryField w) K_d p d) =
        ∑ d ∈ Finset.univ.filter (fun d : Fin K_d => d.val ≤ t.val),
          (A r).1.coeff (t.val - d.val) *
            (p.1.coeff d.val * ((yzPrimitive n) ^ r.val) ^ d.val) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · change ((A r).1.coeff (t.val - d.val) * ((yzPrimitive n) ^ r.val) ^ d.val) *
            p.1.coeff d.val = _
        ring
      · simp
    rw [hrhs_filt]
    refine Finset.sum_bij (fun x hx => ⟨x.2, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hadd := Finset.mem_antidiagonal.mp hx.1
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h2 : x₁.2 = x₂.2 := congrArg Fin.val heq
      have ha1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx₁).1
      have ha2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx₂).1
      exact Prod.ext (by omega) h2
    · intro d hd
      have hdt : d.val ≤ t.val := (Finset.mem_filter.mp hd).2
      refine ⟨(t.val - d.val, d.val), ?_, Fin.ext rfl⟩
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, d.isLt⟩
    · intro x hx
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have hx1 : t.val - x.2 = x.1 := by omega
      rw [hx1]
  have heval_rhs : ∀ t : Fin D₀, matEntry hw evalMat t.val K_d = A₀.1.coeff t.val := by
    intro t
    have hrow_t : evalMat.getD t.val [] =
        ((List.range K_d).map fun d =>
          listXor w ((List.range 3).map fun r =>
            if d ≤ t.val ∧ t.val - d < D₁ then
              fieldMul tab (sol₀.getD (D₀ + r * D₁ + (t.val - d)) (bfZero w))
                (bfPow tab (pows.getD r []) d)
            else bfZero w)) ++
        [sol₀.getD t.val (bfZero w)] := by
      simp [evalMat, frsEvalAugMat, frsEvalEntry, tab, htab.1, List.getD_eq_getElem?_getD, t.isLt]
    rw [matEntry_eq, hrow_t, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]
    have ht_lt_sol : t.val < sol₀.length := by omega
    have hget_def : sol₀.getD t.val (bfZero w) = sol₀.getD t.val [] := by
      rw [List.getD_eq_getElem _ _ ht_lt_sol, List.getD_eq_getElem _ _ ht_lt_sol]
    rw [hget_def]
    have h1 : A₀.1.coeff t.val = vecEntry hw sol₀ t.val := by
      change (Polynomial.degreeLTEquiv (BinaryField w) D₀ A₀) t = _
      simp [A₀]
    rw [h1, vecEntry_eq]
  -- 7. Apply `bfSolveAffine_spec` to `evalMat` and bound `res.2.length ≤ 2`.
  have haff_spec := bfSolveAffine_spec hw htab evalMat heval_row heval_entry
  have hker_len_le : res.2.length ≤ 2 := by
    let φ : Fin res.2.length →
        LinearMap.ker (frsListEvalMap (yzPrimitive n) K_d 3 fun r => (A r).1) :=
      fun i =>
        let pv := (Polynomial.degreeLTEquiv (BinaryField w) K_d).symm
          (fun d => vecEntry hw (res.2.getD i.val []) d.val)
        ⟨pv, by
          rw [LinearMap.mem_ker]
          ext k
          rw [Polynomial.coeff_zero]
          by_cases hk : k < D₀
          · rw [heval_coeff pv ⟨k, hk⟩]
            have hmem : res.2.getD i.val [] ∈ (bfSolveAffine tab K_d evalMat).2 := by
              change res.2.getD i.val [] ∈ res.2
              rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt
            have hdot := haff_spec.2.2.2.1 _ hmem k (by rw [heval_len]; exact hk)
            have hpv_eq : Polynomial.degreeLTEquiv (BinaryField w) K_d pv =
                fun d => vecEntry hw (res.2.getD i.val []) d.val :=
              LinearEquiv.apply_symm_apply _ _
            rw [hpv_eq]
            exact hdot
          · have hdeg :
                (frsListEvalMap (yzPrimitive n) K_d 3 (fun r => (A r).1) pv).natDegree < D₀ := by
              rw [frsListEvalMap_apply]
              have hsum_deg :
                  (∑ r : Fin 3, (A r).1 *
                    pv.1.comp (Polynomial.C ((yzPrimitive n) ^ (r : ℕ)) * Polynomial.X)).natDegree ≤
                    D₀ - 1 := by
                refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ => ?_)
                have hAr : (A r).1.natDegree ≤ D₁ - 1 :=
                  natDegree_le_sub_one_of_mem_degreeLT_dual (A r).2
                have hpc : (pv.1.comp
                    (Polynomial.C ((yzPrimitive n) ^ (r : ℕ)) * Polynomial.X)).natDegree ≤
                    K_d - 1 :=
                  (natDegree_comp_C_mul_X_le_dual _ _).trans
                    (natDegree_le_sub_one_of_mem_degreeLT_dual pv.2)
                exact Polynomial.natDegree_mul_le.trans (by omega)
              omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
    have hli_ker : LinearIndependent (BinaryField w) φ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hvec : (∑ i : Fin res.2.length, g i •
          fun d : Fin K_d => vecEntry hw (res.2.getD i.val []) d.val) = 0 := by
        have hg' : (∑ i : Fin res.2.length, g i • (φ i).1) = 0 := by
          have := congrArg Subtype.val hg
          simpa using this
        have hg'' := congrArg (Polynomial.degreeLTEquiv (BinaryField w) K_d) hg'
        simpa [φ] using hg''
      exact (Fintype.linearIndependent_iff.mp haff_spec.2.2.2.2.1) g hvec
    have : Module.Finite (BinaryField w) (Polynomial.degreeLT (BinaryField w) K_d) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv (BinaryField w) K_d).symm
    have hcard := hli_ker.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact hcard.trans (finrank_ker_frsListEvalMap_le_two (fun r => (A r).1) hA_ne)
  -- 8. Show `yzDualMsgEquiv n u` solves `evalMat`, hence lies in `f₀ + span{b₀, b₁}`.
  have hu_sol : ∀ r < evalMat.length,
      (∑ d : Fin K_d, matEntry hw evalMat r d.val * yzDualMsgEquiv n u d) =
        matEntry hw evalMat r K_d := by
    intro r hr
    have hr' : r < D₀ := by omega
    have hc := congrArg (fun p : Polynomial (BinaryField w) => p.coeff r) hfeq
    rw [heval_coeff (yzDualPoly n u) ⟨r, hr'⟩] at hc
    have hdeg_u : Polynomial.degreeLTEquiv (BinaryField w) K_d (yzDualPoly n u) =
        yzDualMsgEquiv n u := degreeLTEquiv_yzDualPoly n u
    rw [hdeg_u] at hc
    rw [heval_rhs ⟨r, hr'⟩]
    exact hc
  obtain ⟨c_lin, hc_lin⟩ := (haff_spec.2.2.2.2.2 (yzDualMsgEquiv n u) hu_sol).2
  let c₀_f : BinaryField w := if h : 0 < res.2.length then c_lin ⟨0, h⟩ else 0
  let c₁_f : BinaryField w := if h : 1 < res.2.length then c_lin ⟨1, h⟩ else 0
  let c₀ : ℕ := (BinaryField.equivFin hw c₀_f).val
  let c₁ : ℕ := (BinaryField.equivFin hw c₁_f).val
  have hc₀_lt2 : c₀ < 2 ^ w := (BinaryField.equivFin hw c₀_f).isLt
  have hc₁_lt2 : c₁ < 2 ^ w := (BinaryField.equivFin hw c₁_f).isLt
  have hc₀_lt : c₀ < q := by
    have : q = 2 ^ w := yzFieldSize_eq n
    rw [this]; exact hc₀_lt2
  have hc₁_lt : c₁ < q := by
    have : q = 2 ^ w := yzFieldSize_eq n
    rw [this]; exact hc₁_lt2
  have hcand_u : ∀ d : Fin K_d,
      fieldOfBits (BinaryField.basis hw) ((frsCandWords tab K_d f₀ b₀ b₁ c₀ c₁).getD d.val []) =
        yzDualMsgEquiv n u d := by
    intro d
    have hget : (frsCandWords tab K_d f₀ b₀ b₁ c₀ c₁).getD d.val [] =
        bfAdd w (f₀.getD d.val [])
          (bfAdd w (fieldMul tab (lowBits w c₀) (b₀.getD d.val []))
            (fieldMul tab (lowBits w c₁) (b₁.getD d.val []))) := by
      simp [frsCandWords, tab, htab.1, List.getD_eq_getElem?_getD, d.isLt]
    rw [hget, fieldOfBits_bfAdd, fieldOfBits_bfAdd, fieldOfBits_fieldMul htab,
      fieldOfBits_fieldMul htab, fieldOfBits_lowBits hw hc₀_lt2, fieldOfBits_lowBits hw hc₁_lt2]
    have hs₀ : (BinaryField.equivFin hw).symm ⟨c₀, hc₀_lt2⟩ = c₀_f := by simp [c₀]
    have hs₁ : (BinaryField.equivFin hw).symm ⟨c₁, hc₁_lt2⟩ = c₁_f := by simp [c₁]
    rw [hs₀, hs₁]
    have hzd : fieldOfBits (BinaryField.basis hw) (zeroVec.getD d.val []) = 0 := by
      simp [zeroVec, List.getD_eq_getElem?_getD, d.isLt, fieldOfBits_bfZero]
    have hcd := congrFun hc_lin d
    rw [hcd]
    rw [← vecEntry_eq]
    change vecEntry hw f₀ d.val +
        (c₀_f * fieldOfBits (BinaryField.basis hw) (b₀.getD d.val []) +
          c₁_f * fieldOfBits (BinaryField.basis hw) (b₁.getD d.val [])) =
      vecEntry hw f₀ d.val +
        ∑ i : Fin res.2.length, c_lin i * vecEntry hw (res.2.getD i.val []) d.val
    congr 1
    have hlen_cases : res.2.length = 0 ∨ res.2.length = 1 ∨ res.2.length = 2 := by omega
    rcases hlen_cases with h0 | h1 | h2
    · have : IsEmpty (Fin res.2.length) := by rw [h0]; exact Fin.isEmpty
      simp [c₀_f, c₁_f, h0]
    · have hb₀_eq : b₀ = res.2.getD 0 [] := by simp [b₀, List.getD_eq_getElem?_getD, h1]
      have h0_lt : 0 < (bfSolveAffine (fieldTable w) K_d evalMat).2.length := by
        change 0 < res.2.length; omega
      have hsum1 : (∑ i : Fin res.2.length, c_lin i * vecEntry hw (res.2.getD i.val []) d.val) =
          c_lin ⟨0, h0_lt⟩ * vecEntry hw (res.2.getD 0 []) d.val := by
        refine Finset.sum_eq_single (⟨0, h0_lt⟩ : Fin res.2.length) ?_
          (fun h => absurd (Finset.mem_univ _) h)
        intro i _ hne
        exact False.elim (hne (Fin.ext (by omega)))
      rw [hsum1, hb₀_eq]
      simp [c₀_f, c₁_f, h1, vecEntry_eq]
    · have hb₀_eq : b₀ = res.2.getD 0 [] := by simp [b₀, List.getD_eq_getElem?_getD, h2]
      have hb₁_eq : b₁ = res.2.getD 1 [] := by simp [b₁, List.getD_eq_getElem?_getD, h2]
      have h0_lt : 0 < (bfSolveAffine (fieldTable w) K_d evalMat).2.length := by
        change 0 < res.2.length; omega
      have h1_lt : 1 < (bfSolveAffine (fieldTable w) K_d evalMat).2.length := by
        change 1 < res.2.length; omega
      have hsum2 : (∑ i : Fin res.2.length, c_lin i * vecEntry hw (res.2.getD i.val []) d.val) =
          c_lin ⟨0, h0_lt⟩ * vecEntry hw (res.2.getD 0 []) d.val +
            c_lin ⟨1, h1_lt⟩ * vecEntry hw (res.2.getD 1 []) d.val := by
        have huniv : (Finset.univ : Finset (Fin res.2.length)) =
            {⟨0, h0_lt⟩, ⟨1, h1_lt⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
            Fin.ext_iff]
          have := i.isLt; omega
        rw [huniv, Finset.sum_pair (by simp [Fin.ext_iff])]
        rfl
      rw [hsum2, hb₀_eq, hb₁_eq]
      simp [c₀_f, c₁_f, h2, vecEntry_eq]
  -- 9. Analyze `frsPickCandidate`: `(c₀, c₁)` passes the test, and ANY passing pair equals `u`.
  let pairs := (List.range q).flatMap fun a => (List.range q).map fun b => (a, b)
  let pred : ℕ × ℕ → Bool := fun p =>
    decide (5 * blockHWDistWords n m w
      (yzDualEncodeWords tab pows nodalWeights (frsCandWords tab K_d f₀ b₀ b₁ p.1 p.2))
      yWords ≤ 3 * n)
  have hmem_pairs : (c₀, c₁) ∈ pairs := by
    rw [List.mem_flatMap]
    refine ⟨c₀, List.mem_range.mpr hc₀_lt, List.mem_map.mpr ⟨c₁, List.mem_range.mpr hc₁_lt, rfl⟩⟩
  have hpred_u : pred (c₀, c₁) = true := by
    dsimp only [pred]
    rw [decide_eq_true_iff]
    have hu_enc := yzDualEncodeWords_fieldOfBits (n := n) (frsCandWords tab K_d f₀ b₀ b₁ c₀ c₁)
      (by simp [frsCandWords]; rfl)
    have hu_symm : (yzDualMsgEquiv n).symm (fun d =>
        fieldOfBits (BinaryField.basis hw) ((frsCandWords tab K_d f₀ b₀ b₁ c₀ c₁).getD d.val [])) =
        u := by
      have hfn : (fun d => fieldOfBits (BinaryField.basis hw)
          ((frsCandWords tab K_d f₀ b₀ b₁ c₀ c₁).getD d.val [])) = yzDualMsgEquiv n u :=
        funext hcand_u
      rw [hfn, Equiv.symm_apply_apply]
    dsimp only at hu_enc
    rw [hu_symm] at hu_enc
    have hdist_eq := blockHWDistWords_eq_blockHWBits
      (yzDualEncodeWords tab pows nodalWeights (frsCandWords tab K_d f₀ b₀ b₁ c₀ c₁))
      yWords (yzDualEncode n u) yBit hu_enc hyWords_eq
    have hcancel : yzDualEncode n u + yBit = e := by
      funext idx
      simp only [yBit, Pi.add_apply, Bool.add_eq_xor]
      cases yzDualEncode n u idx <;> cases e idx <;> rfl
    rw [hdist_eq, hcancel]
    omega
  have hsome : (pairs.find? pred).isSome = true :=
    List.find?_isSome.mpr ⟨(c₀, c₁), hmem_pairs, hpred_u⟩
  obtain ⟨p, hp_eq⟩ := Option.isSome_iff_exists.mp hsome
  have hp_pred : pred p = true := List.find?_some hp_eq
  let candWords := frsCandWords tab K_d f₀ b₀ b₁ p.1 p.2
  have hcand_len : candWords.length = K_d := by simp [candWords, frsCandWords]
  have hcand_wlen : ∀ word ∈ candWords, word.length = w := by
    intro word hword
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hword
    dsimp only [tab]
    rw [length_bfAdd, htab.1]
  let u' : BitString (yzDualBits n) := (yzDualMsgEquiv n).symm fun d =>
    fieldOfBits (BinaryField.basis hw) (candWords.getD d.val [])
  have hu'_eq : u' = u := by
    have hdist_p : 5 * blockHWDistWords n m w
        (yzDualEncodeWords tab pows nodalWeights candWords) yWords ≤ 3 * n :=
      of_decide_eq_true hp_pred
    have hu'_enc := yzDualEncodeWords_fieldOfBits candWords hcand_len
    have hdist_eq := blockHWDistWords_eq_blockHWBits
      (yzDualEncodeWords tab pows nodalWeights candWords) yWords
      (yzDualEncode n u') yBit hu'_enc hyWords_eq
    rw [hdist_eq] at hdist_p
    have hsum_eq : yzDualEncode n u' + yBit = e + yzDualEncode n (u' + u) := by
      rw [yzDualEncode_add]
      funext idx
      simp only [yBit, Pi.add_apply, Bool.add_eq_xor]
      cases yzDualEncode n u' idx <;> cases yzDualEncode n u idx <;> cases e idx <;> rfl
    rw [hsum_eq] at hdist_p
    have hle_div : blockHWBits n (e + yzDualEncode n (u' + u)) ≤ 3 * n / 5 := by omega
    have hv0 : yzDualEncode n (u' + u) = 0 := by
      by_contra hne
      have hgt := huniq _ (yzDualEncode_mem_yzDualCode n (u' + u)) hne
      omega
    have huu0 : u' + u = 0 := injective_yzDualEncode n (hv0.trans (yzDualEncode_zero n).symm)
    funext idx
    have hi := congrFun huu0 idx
    simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor] at hi
    cases hu' : u' idx <;> cases hu : u idx
    · rfl
    · rw [hu', hu] at hi; exact absurd hi (by decide)
    · rw [hu', hu] at hi; exact absurd hi (by decide)
    · rfl
  have hres_eq : yzDualDecodeBits n (List.ofFn yBit) = candWords.flatten := by
    change frsPickCandidate n m K_d q tab pows nodalWeights yWords f₀ b₀ b₁ = candWords.flatten
    unfold frsPickCandidate
    dsimp only [tab]
    rw [htab.1]
    change (if (pairs.find? pred).isSome then
        let p' := (pairs.find? pred).getD (0, 0)
        (frsCandWords tab K_d f₀ b₀ b₁ p'.1 p'.2).flatten
      else List.replicate (K_d * w) false) = candWords.flatten
    rw [hp_eq]
    rfl
  rw [hres_eq]
  have hflat_len : candWords.flatten.length = yzDualBits n := by
    rw [List.length_flatten]
    have hmap : candWords.map List.length = List.replicate candWords.length w :=
      List.ext_getElem (by simp) fun j hj _ => by
        simp [hcand_wlen _ (List.getElem_mem (by simpa using hj))]
    rw [hmap, List.sum_replicate, smul_eq_mul, hcand_len, yzDualBits_eq]
  apply List.ext_getElem (by rw [hflat_len, List.length_ofFn])
  intro idx hidx_l hidx_r
  have hidx_lt : idx < yzDualBits n := by simpa [List.length_ofFn] using hidx_r
  rw [List.getElem_ofFn]
  let dk := (yzDualMsgIdxEquiv n).symm ⟨idx, hidx_lt⟩
  let d : Fin K_d := dk.1
  let k : Fin w := dk.2
  have hidx_eq : idx = d.val * w + k.val := by
    have h1 : (⟨idx, hidx_lt⟩ : Fin (yzDualBits n)) = yzDualMsgIdxEquiv n (d, k) := by
      simp [d, k, dk]
    have := congrArg Fin.val h1
    rw [yzDualMsgIdxEquiv_val] at this
    exact this
  have hflat_get := list_flatten_getElem_of_len candWords hcand_wlen d.val k.val
    (by rw [hcand_len]; exact d.isLt) k.isLt
  have hget_eq : candWords.flatten[idx]'hidx_l = (candWords.getD d.val []).getD k.val false := by
    simpa [hidx_eq] using hflat_get
  rw [hget_eq, ← equivBits_fieldOfBits hw]
  have hmsg_eq : fieldOfBits (BinaryField.basis hw) (candWords.getD d.val []) =
      yzDualMsgEquiv n u d := by
    rw [← hu'_eq]
    simp [u']
  rw [hmsg_eq, equivBits_yzDualMsgEquiv]
  congr 1
  apply Fin.ext
  have h1 : (⟨idx, hidx_lt⟩ : Fin (yzDualBits n)) = yzDualMsgIdxEquiv n (d, k) := by
    simp [d, k, dk]
  exact congrArg Fin.val h1.symm

/-! ### 3. Polynomial-time certificates and uniform Boolean circuit family for `yzDualDecodeBits` -/

@[fun_prop]
theorem computableInPolyTime_frsInterpRow :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) × List (List Bool) ×
          ℕ × ℕ × ℕ × ℕ × ℕ =>
        frsInterpRow p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
      (encPair encTable (encPair (encList encBits) (encPair (encList encBits)
        (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))))))
      (encList encBits) := by
  unfold frsInterpRow
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frsInterpMat :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) × List (List Bool) ×
          ℕ × ℕ × ℕ × ℕ =>
        frsInterpMat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encPair encTable (encPair (encList encBits) (encPair (encList encBits)
        (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))))
      encMatrix := by
  unfold frsInterpMat
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frsEvalEntry :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) × List (List Bool) ×
          ℕ × ℕ × ℕ × ℕ =>
        frsEvalEntry p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encPair encTable (encPair (encList encBits) (encPair (encList encBits)
        (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))))
      encBits := by
  unfold frsEvalEntry
  simp_rw [List.getD_eq_getElem?_getD]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frsEvalAugMat :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) × List (List Bool) × ℕ × ℕ × ℕ =>
        frsEvalAugMat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encTable (encPair (encList encBits) (encPair (encList encBits)
        (encPair encUnary (encPair encUnary encUnary)))))
      encMatrix := by
  unfold frsEvalAugMat
  simp_rw [List.getD_eq_getElem?_getD]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frsCandWords :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ × List (List Bool) × List (List Bool) ×
          List (List Bool) × ℕ × ℕ =>
        frsCandWords p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encPair encTable (encPair encUnary (encPair (encList encBits) (encPair (encList encBits)
        (encPair (encList encBits) (encPair encUnary encUnary))))))
      (encList encBits) := by
  unfold frsCandWords
  fun_prop

@[fun_prop]
theorem computableInPolyTime_blockHWDistWords :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List Bool) × List (List Bool) =>
        blockHWDistWords p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair (encList encBits) (encList encBits)))))
      encUnary := by
  unfold blockHWDistWords
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frsPickCandidate :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × List (List (List Bool)) ×
          (List (List Bool) × List (List Bool) × List (List Bool)) ×
          (List (List Bool) × List (List Bool) × List (List Bool)) =>
        frsPickCandidate p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1
          p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2
          p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair encTable
          (encPair (encPair (encList encBits) (encPair (encList encBits) (encList encBits)))
            (encPair (encList encBits) (encPair (encList encBits) (encList encBits))))))
      encBits := by
  unfold frsPickCandidate
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzSetupInvCols :
    ComputableInPolyTime yzSetupInvCols encUnary encMatrix :=
  computableInPolyTime_bfPairInvCols.comp computableInPolyTime_yzFieldTable

@[fun_prop]
theorem computableInPolyTime_yzDecodeGWords :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => yzDecodeGWords p.1 p.2)
      (encPair encUnary encBits) (encList encBits) := by
  have h1 := fst encUnary encBits
  have h2 := snd encUnary encBits
  have hN := unary_mul' (computableInPolyTime_yzFolding.comp h1) h1
  have htab := computableInPolyTime_yzFieldTable.comp h1
  have hdenoms := computableInPolyTime_yzSetupDenoms.comp h1
  have hinvCols := computableInPolyTime_yzSetupInvCols.comp h1
  have hyWords := computableInPolyTime_sliceWords.comp
    (hN.prod ((computableInPolyTime_yzFieldDeg.comp h1).prod h2))
  have hstep : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List (List Bool) × List (List (List Bool)) ×
          List (List Bool)) × ℕ =>
        fieldMul q.1.1 (q.1.2.1.getD q.2 []) (bfPairInvApply q.1.2.2.1 (q.1.2.2.2.getD q.2 [])))
      (encPair (encPair encTable (encPair (encList encBits)
        (encPair encMatrix (encList encBits)))) encUnary)
      encBits := by
    fun_prop
  exact (mapWith hstep (htab.prod (hdenoms.prod (hinvCols.prod hyWords)))
    (range.comp hN)).of_enc_eq fun p => by
    simp only [Function.comp_def, yzDecodeGWords]

@[fun_prop]
theorem computableInPolyTime_yzDecodeSol0 :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => yzDecodeSol0 p.1 p.2)
      (encPair encUnary encBits) (encList encBits) := by
  have h1 := fst encUnary encBits
  have htab := computableInPolyTime_yzFieldTable.comp h1
  have hpows := computableInPolyTime_yzSetupPows.comp h1
  have hD0 := computableInPolyTime_frsD0.comp h1
  have hD1 := computableInPolyTime_frsD1.comp h1
  have hmat := computableInPolyTime_frsInterpMat.comp
    (htab.prod (hpows.prod (computableInPolyTime_yzDecodeGWords.prod
      (h1.prod ((computableInPolyTime_yzFolding.comp h1).prod (hD0.prod hD1))))))
  have hcols := unary_add' hD0 (unary_mul' (const 3) hD1)
  have hker := computableInPolyTime_bfKernelBasis.comp (htab.prod (hcols.prod hmat))
  exact (listGetDWithInput hker (const 0) []).of_enc_eq fun p => by
    simp only [Function.comp_def, yzDecodeSol0]

@[fun_prop]
theorem computableInPolyTime_yzDecodeAffine :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => yzDecodeAffine p.1 p.2)
      (encPair encUnary encBits)
      (encPair (encList encBits) (encList (encList encBits))) := by
  have h1 := fst encUnary encBits
  have htab := computableInPolyTime_yzFieldTable.comp h1
  have hpows := computableInPolyTime_yzSetupPows.comp h1
  have hKd := computableInPolyTime_yzDualDim.comp h1
  have hD0 := computableInPolyTime_frsD0.comp h1
  have hD1 := computableInPolyTime_frsD1.comp h1
  have heval := computableInPolyTime_frsEvalAugMat.comp
    (htab.prod (hpows.prod (computableInPolyTime_yzDecodeSol0.prod (hKd.prod (hD0.prod hD1)))))
  exact (computableInPolyTime_bfSolveAffine.comp (htab.prod (hKd.prod heval))).of_enc_eq fun p => by
    simp only [Function.comp_def, yzDecodeAffine]

theorem computableInPolyTime_yzDualDecodeBits :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => yzDualDecodeBits p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have h1 := fst encUnary encBits
  have h2 := snd encUnary encBits
  have hw := computableInPolyTime_yzFieldDeg.comp h1
  have hm := computableInPolyTime_yzFolding.comp h1
  have hKd := computableInPolyTime_yzDualDim.comp h1
  have hq := computableInPolyTime_yzFieldSize.comp h1
  have htab := computableInPolyTime_yzFieldTable.comp h1
  have hpows := computableInPolyTime_yzSetupPows.comp h1
  have hweights := computableInPolyTime_yzSetupWeights.comp h1
  have hyWords := computableInPolyTime_sliceWords.comp
    ((unary_mul' hm h1).prod (hw.prod h2))
  have hf0 := (fst (encList encBits) (encList (encList encBits))).comp
    computableInPolyTime_yzDecodeAffine
  have hker := (snd (encList encBits) (encList (encList encBits))).comp
    computableInPolyTime_yzDecodeAffine
  have hzeroVec := replicate hKd (computableInPolyTime_bfZero.comp hw)
  have hb0 := optionGetDWithInput (ComputableInPolyTime.getElem? hker (const 0)) hzeroVec
  have hb1 := optionGetDWithInput (ComputableInPolyTime.getElem? hker (const 1)) hzeroVec
  exact (computableInPolyTime_frsPickCandidate.comp
    ((h1.prod (hm.prod (hKd.prod hq))).prod
      (htab.prod ((hpows.prod (hweights.prod hyWords)).prod (hf0.prod (hb0.prod hb1)))))).of_enc_eq
    fun p => by simp only [Function.comp_def, yzDualDecodeBits, List.getD_eq_getElem?_getD]

/-- **Uniform polynomial-size De Morgan circuit family for `yzDualDecodeBits`**: compiled directly
from `computableInPolyTime_yzDualDecodeBits` via `exists_uniformCircuitFamily`. -/
theorem exists_uniformCircuit_yzDualDecode :
    ∃ circuits : (n : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature
        (yzOutBits n) (yzDualBits n),
      ComputableInPolyTime (fun n => (circuits n).code) encUnary Cslib.Circuits.Boolean.encCode ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n) (u : BitString (yzDualBits n)) (e : BitString (yzOutBits n)),
        blockHWBits n e ≤ 3 * n / 5 →
        (∀ v ∈ yzDualCode n, v ≠ 0 → 3 * n / 5 < blockHWBits n (e + v)) →
        (circuits n).eval Cslib.Circuits.Boolean.interpretation (yzDualEncode n u + e) = u := by
  obtain ⟨circuits, hcode, hsem⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    computableInPolyTime_yzOutBits computableInPolyTime_yzDualBits
    computableInPolyTime_yzDualDecodeBits
  refine ⟨circuits, hcode, fun n hn u e he huniq => funext fun j => ?_⟩
  rw [hsem n (yzDualEncode n u + e) j, yzDualDecodeBits_correct hn u e he huniq]
  simp [List.getD_eq_getElem?_getD, j.isLt]

end Papers.arxiv_2510_03645
