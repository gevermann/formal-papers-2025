module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.OptimisticQFTCircuits
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_2505_00701.CommutationLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Analysis of the Optimistic QFT (Theorem 3, Appendices A–B)

This module proves the boundary-block counterexample for the literal "all blocks" Step 2 wording of
Algorithm 2 (`alg:oqft-qft-only`, line 479 of `main.tex`), establishes the hybrid error analysis
connecting Algorithm 3 (`linearApproxQftUnitary`) to Algorithm 1 (`optimisticQftCircuit`) via
Lemma 2 (`commutation_normalized_frobenius_le`), and proves **Theorem 3** (`thm:oqft`).

## Main definitions

* `Papers.arxiv_2505_00701.oqftBlockSize`: explicit block size `m = O(log(n / ε))` for
  Theorem 3 (`thm:oqft`).

## Main results

* `Papers.arxiv_2505_00701.optimisticQftAlt_allBlocks_ne`: concrete counterexample
  (`n = 2, m = 1`) showing the literal "all blocks" wording of Step 2 of Algorithm 2 differs from
  Algorithm 1.
* `Papers.arxiv_2505_00701.optimisticQft_frobenius_error_le`: explicit normalized Frobenius error
  bound `(2^n)⁻¹ ‖OQFT_{n,m} - QFT_n‖_F² ≤ 100 * B² * m / 2^m`.
* `Papers.arxiv_2505_00701.oqftBlockSize_le_log`:
  `oqftBlockSize n ε ≤ 28 + 4 * log₂(max 1 (n / ε))`.
* `Papers.arxiv_2505_00701.optimisticQft_isOptimistic` &
  `Papers.arxiv_2505_00701.optimisticQftNN1D_isOptimistic`: **Theorem 3** (`thm:oqft`), proving
  that both Algorithm 1 and the strict 1D nearest-neighbor Algorithm 2 are optimistic circuits with
  error parameter `ε` for `qftBitRev n` in `O(log(n/ε))` depth, `O(n log(n/ε))` 2-qubit gates, and
  `0` ancillas.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Counterexample to Literal "All Blocks" Step 2 of Algorithm 2 -/

section BoundaryCounterexample

/-- **Counterexample to the literal "all blocks" Step 2 wording of Algorithm 2 (`alg:oqft-qft-only`,
line 479 of `main.tex`)**: at `n = 2, m = 1` (`B = 2` blocks), applying `QFT†` to all blocks
(including boundary blocks `0` and `1`) produces a different unitary from Algorithm 1
(`optimisticQftCircuit 2 1`, which equals `qftBitRev 2`). -/
theorem optimisticQftAlt_allBlocks_ne :
    optimisticQftAltAllBlocksUnitary 2 1 ≠ (optimisticQftCircuit 2 1).matrix := by
  have hB : numBlocks 2 1 = 2 := by rw [numBlocks_eq_div]
  have hsz0 : blockSize 2 1 0 = 1 := by rw [blockSize_eq_sub]; norm_num
  have hsz1 : blockSize 2 1 1 = 1 := by rw [blockSize_eq_sub]; norm_num
  -- Algorithm 1 on `n = 2, m = 1` equals `qftBitRev 2`.
  have halg1 : (optimisticQftCircuit 2 1).matrix = qftBitRev 2 := by
    rw [← matrix_optimisticQftNN1DCircuit_eq_alg1 (n := 2) (m := 1) le_rfl,
      optimisticQftNN1DCircuit_of_gt_one (by omega : ¬numBlocks 2 1 ≤ 1)]
    have hep : evenPairIdxs 2 = [0] := by decide
    have hint : interiorBlockIdxs 2 = [] := by decide
    have hop : oddPairIdxs 2 = [] := by decide
    simp only [hB, hep, hint, hop, LayeredCircuit.matrix_concat, pairParallel_qft_matrix,
      matrix_blockParallelCircuit, List.map_cons, List.map_nil, List.reverse_nil, List.prod_nil,
      prodComm_nil, prodComm_cons, List.prod_cons, mul_one, one_mul, List.reverse_cons,
      List.nil_append, List.append_assoc, List.prod_append]
    rw [← place_adjPair_qft_eq]
    apply Subtype.ext; ext y x
    have haps : adjPairSize 2 1 0 = 2 := by rw [adjPairSize_eq_add, hsz0, hsz1]
    have he : ∀ i : Fin (adjPairSize 2 1 0), (adjPairEmb 2 1 0 i : ℕ) = i.val := fun i => by
      simp [adjPairEmb_val, blockOffset_eq_min]
    rw [place_apply, ite_eq_left]
    · rw [qftBitRev_apply, qftBitRev_apply]
      have hbig : bitsToNatBig (x ∘ adjPairEmb 2 1 0) = bitsToNatBig x := by
        rw [bitsToNatBig_eq_sum, bitsToNatBig_eq_sum]
        refine Finset.sum_bij (fun i _ => adjPairEmb 2 1 0 i)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => (adjPairEmb 2 1 0).injective h)
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [he])⟩)
          (fun i _ => by simp only [Function.comp_apply, he, haps])
      have hlit : bitsToNatLittle (y ∘ adjPairEmb 2 1 0) = bitsToNatLittle y := by
        rw [bitsToNatLittle_eq_sum, bitsToNatLittle_eq_sum]
        refine Finset.sum_bij (fun i _ => adjPairEmb 2 1 0 i)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => (adjPairEmb 2 1 0).injective h)
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [he])⟩)
          (fun i _ => by simp only [Function.comp_apply, he])
      rw [hbig, hlit, haps]
    · intro j hj; exfalso
      exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by simp [he])⟩
  -- Compute the `(00, 00)` entry of `optimisticQftAltAllBlocksUnitary 2 1` (`= 1`) vs
  -- `qftBitRev 2` (`= 1 / 2`).
  have halt : optimisticQftAltAllBlocksUnitary 2 1 =
      (blockQftUnitary 2 1 0)⁻¹ * blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0 := by
    rw [optimisticQftAltAllBlocksUnitary_eq_prod]
    have hep : evenPairIdxs 2 = [0] := by decide
    have hop : oddPairIdxs 2 = [] := by decide
    have hrg : List.range 2 = [0, 1] := by decide
    simp only [hB, hep, hop, hrg, pairParallel_qft_matrix, matrix_blockParallelCircuit,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_append, List.prod_cons, List.prod_nil, prodComm_nil, prodComm_cons, mul_one,
      one_mul, LayeredCircuit.matrix_inv, matrix_exactQftNN1DCircuit, ← place_inv]
    change (blockQftUnitary 2 1 1)⁻¹ * (blockQftUnitary 2 1 0)⁻¹ *
        (blockQftUnitary 2 1 1 * blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0) = _
    have hc : (blockQftUnitary 2 1 0)⁻¹ * blockQftUnitary 2 1 1 =
        blockQftUnitary 2 1 1 * (blockQftUnitary 2 1 0)⁻¹ :=
      inv_comm_of_comm (blockQftUnitary_comm (by norm_num : 0 ≠ 1))
    calc (blockQftUnitary 2 1 1)⁻¹ * (blockQftUnitary 2 1 0)⁻¹ *
          (blockQftUnitary 2 1 1 * blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0)
        = (blockQftUnitary 2 1 1)⁻¹ * ((blockQftUnitary 2 1 0)⁻¹ * blockQftUnitary 2 1 1) *
          blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0 := by simp only [mul_assoc]
      _ = (blockQftUnitary 2 1 1)⁻¹ * blockQftUnitary 2 1 1 * (blockQftUnitary 2 1 0)⁻¹ *
          blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0 := by rw [hc]; simp only [mul_assoc]
      _ = _ := by simp [mul_assoc]
  intro heq
  rw [halg1, halt] at heq
  let z0 : Fin 2 → Bool := fun _ => false
  have hentry := congrArg (fun U : Gate 2 => (U : Matrix _ _ ℂ) z0 z0) heq
  have hrhs : (qftBitRev 2 : Matrix _ _ ℂ) z0 z0 = 1 / 2 := by
    rw [qftBitRev_apply]
    have hb : bitsToNatBig z0 = 0 := by simp [bitsToNatBig_eq_sum, z0]
    have hl : bitsToNatLittle z0 = 0 := by simp [bitsToNatLittle_eq_sum, z0]
    rw [hb, hl]
    have hsq : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [hsq]
  let Q0i : Gate 2 := (blockQftUnitary 2 1 0)⁻¹
  have hlhs : ((Q0i * blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0 :
      Gate 2) : Matrix _ _ ℂ) z0 z0 = 1 := by
    have hmul : ((Q0i * blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0 :
        Gate 2) : Matrix _ _ ℂ) z0 z0 =
        ∑ y : Fin 2 → Bool,
          (Q0i : Matrix _ _ ℂ) z0 y *
            (blockPhaseUnitary 2 1 0 : Matrix _ _ ℂ) y y *
            (blockQftUnitary 2 1 0 : Matrix _ _ ℂ) y z0 := by
      simp only [Submonoid.coe_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [Finset.sum_eq_single y]
      · intro w _ hw
        let e : Fin (blockSize 2 1 0 + blockSize 2 1 1) ↪ Fin 2 := adjPairEmb 2 1 0
        have hP : (blockPhaseUnitary 2 1 0 : Matrix _ _ ℂ) w y =
            (place e (blockPhaseRot (blockSize 2 1 0) (blockSize 2 1 1)) : Matrix _ _ ℂ) w y := rfl
        rw [hP, place_apply, blockPhaseRot_apply]
        split_ifs with h1 h2
        · exfalso; apply hw; funext j
          by_cases hj : ∃ a, e a = j
          · obtain ⟨a, rfl⟩ := hj; exact congrFun h2 a
          · exact h1 j hj
        all_goals simp
      · intro h; exact absurd (Finset.mem_univ y) h
    have hP1 : ∀ y : Fin 2 → Bool,
        (Q0i : Matrix _ _ ℂ) z0 y *
          (blockPhaseUnitary 2 1 0 : Matrix _ _ ℂ) y y *
          (blockQftUnitary 2 1 0 : Matrix _ _ ℂ) y z0 =
        (Q0i : Matrix _ _ ℂ) z0 y *
          (blockQftUnitary 2 1 0 : Matrix _ _ ℂ) y z0 := fun y => by
      by_cases hy1 : y 1 = false
      · have hdiag : (blockPhaseUnitary 2 1 0 : Matrix _ _ ℂ) y y = 1 := by
          let e : Fin (blockSize 2 1 0 + blockSize 2 1 1) ↪ Fin 2 := adjPairEmb 2 1 0
          have hP : (blockPhaseUnitary 2 1 0 : Matrix _ _ ℂ) y y =
              (place e (blockPhaseRot (blockSize 2 1 0) (blockSize 2 1 1)) :
                Matrix _ _ ℂ) y y := rfl
          rw [hP, place_apply, blockPhaseRot_apply, ite_eq_left (fun _ _ => rfl), ite_eq_left rfl]
          have hbig0 : bitsToNatBig
              (fun j : Fin (blockSize 2 1 1) => (y ∘ e) (Fin.natAdd (blockSize 2 1 0) j)) = 0 := by
            rw [bitsToNatBig_eq_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hj1 : e (Fin.natAdd (blockSize 2 1 0) j) = 1 := by
              apply Fin.ext
              have hval : (e (Fin.natAdd (blockSize 2 1 0) j) : ℕ) =
                  blockOffset 2 1 0 + (Fin.natAdd (blockSize 2 1 0) j).val :=
                adjPairEmb_val 2 1 0 _
              have hjlt := j.isLt
              simp only [Fin.val_natAdd, blockOffset_eq_min, hsz0, hsz1] at hval hjlt ⊢
              omega
            simp [Function.comp_apply, hj1, hy1]
          rw [hbig0]; simp
        rw [hdiag, mul_one]
      · have hQ0 : (blockQftUnitary 2 1 0 : Matrix _ _ ℂ) y z0 = 0 := by
          rw [blockQftUnitary_eq_place, place_apply, ite_eq_right]
          intro hall
          have hnot : ¬∃ i : Fin (blockSize 2 1 0), blockSliceEmb 2 1 0 i = 1 := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            have hilt := i.isLt
            simp only [blockSliceEmb_val, blockOffset_eq_min, hsz0] at hv hilt
            omega
          exact hy1 (hall 1 hnot)
        rw [hQ0, mul_zero, mul_zero]
    rw [hmul, Finset.sum_congr rfl fun y _ => hP1 y]
    have hunit : ((Q0i * blockQftUnitary 2 1 0 : Gate 2) : Matrix _ _ ℂ) z0 z0 = 1 := by
      simp only [Q0i, inv_mul_cancel, Submonoid.coe_one, Matrix.one_apply_eq]
    simpa only [Submonoid.coe_mul, Matrix.mul_apply] using hunit
  change ((Q0i * blockPhaseUnitary 2 1 0 * blockQftUnitary 2 1 0 :
      Gate 2) : Matrix _ _ ℂ) z0 z0 = (qftBitRev 2 : Matrix _ _ ℂ) z0 z0 at hentry
  rw [hlhs, hrhs] at hentry
  norm_num at hentry

end BoundaryCounterexample

/-! ### Hybrid Sequence & Theorem 3 (`thm:oqft`) -/

section Theorem3

/-- Contiguous embedding of three adjacent blocks `(j - 1, j, j + 1)` of sizes `(m, m, r)`
into `Fin n` when `blockSize n m (j - 1) = m` and `blockSize n m j = m`. -/
private def threeBlockEmb {n m j : ℕ} (hs0 : blockSize n m (j - 1) = m)
    (hs1 : blockSize n m j = m) (hj : 1 ≤ j) :
    Fin (m + m + blockSize n m (j + 1)) ↪ Fin n :=
  blockEmb (blockOffset n m (j - 1)) (by
    have h1 := blockOffset_add_blockSize n m (j - 1)
    have h2 := blockOffset_add_blockSize n m j
    have h3 := blockOffset_add_blockSize n m (j + 1)
    have h4 := blockOffset_le n m (j + 2)
    have hj' : j - 1 + 1 = j := by omega
    have hj2 : j + 1 + 1 = j + 2 := by omega
    rw [hj'] at h1
    rw [hj2] at h3
    omega)

private theorem threeBlock_components {n m j : ℕ} (hs0 : blockSize n m (j - 1) = m)
    (hs1 : blockSize n m j = m) (hj : 1 ≤ j) :
    let r := blockSize n m (j + 1)
    let e := threeBlockEmb hs0 hs1 hj
    place ((commBlock1Emb m r).trans e) (qftBitRev m) = blockQftUnitary n m j ∧
    place ((commPair01Emb m r).trans e) (blockPhaseRot m m) = blockPhaseUnitary n m (j - 1) ∧
    place ((commPair12Emb m r).trans e) (blockPhaseRot m r) = blockPhaseUnitary n m j := by
  dsimp only
  let r := blockSize n m (j + 1)
  have hj' : j - 1 + 1 = j := by omega
  have hbo1 : blockOffset n m j = blockOffset n m (j - 1) + m := by
    have := blockOffset_add_blockSize n m (j - 1); rw [hj', hs0] at this; exact this.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [blockQftUnitary_eq_place]
    have heq : ∀ (k : ℕ) (hk : k = m) (e₁ : Fin m ↪ Fin n) (e₂ : Fin k ↪ Fin n),
        (∀ i : Fin m, (e₁ i : ℕ) = (e₂ ⟨i.val, by omega⟩ : ℕ)) →
        place e₁ (qftBitRev m) = place e₂ (qftBitRev k) := by
      rintro k rfl e₁ e₂ h; exact place_congr_emb (fun i => Fin.ext (h i)) _
    refine heq (blockSize n m j) hs1 _ _ fun i => ?_
    simp only [Function.Embedding.trans_apply, threeBlockEmb, blockEmb_apply_val,
      commBlock1Emb_val, blockSliceEmb_val, hbo1]
    omega
  · rw [blockPhaseUnitary_eq_place]
    have hpair : ∀ (s₀ s₁ : ℕ) (h0 : s₀ = m) (h1 : s₁ = m)
        (e₁ : Fin (m + m) ↪ Fin n) (e₂ : Fin (s₀ + s₁) ↪ Fin n),
        (∀ i : Fin (m + m), (e₁ i : ℕ) = (e₂ ⟨i.val, by omega⟩ : ℕ)) →
        place e₁ (blockPhaseRot m m) = place e₂ (blockPhaseRot s₀ s₁) := by
      rintro s₀ s₁ rfl rfl e₁ e₂ h; exact place_congr_emb (fun i => Fin.ext (h i)) _
    let e2 : Fin (blockSize n m (j - 1) + blockSize n m (j - 1 + 1)) ↪ Fin n :=
      adjPairEmb n m (j - 1)
    refine hpair (blockSize n m (j - 1)) (blockSize n m (j - 1 + 1)) hs0 (by rw [hj']; exact hs1)
      _ e2 fun i => ?_
    have he2 : ∀ k : Fin (blockSize n m (j - 1) + blockSize n m (j - 1 + 1)),
        (e2 k : ℕ) = k.val + blockOffset n m (j - 1) := fun k =>
      blockEmb_apply_val (blockOffset n m (j - 1)) (blockOffset_add_adjPairSize_le n m (j - 1)) k
    rw [he2]
    simp only [Function.Embedding.trans_apply, threeBlockEmb, blockEmb_apply_val, commPair01Emb_val]
  · rw [blockPhaseUnitary_eq_place]
    have hpair : ∀ (s₀ : ℕ) (h0 : s₀ = m)
        (e₁ : Fin (m + r) ↪ Fin n) (e₂ : Fin (s₀ + r) ↪ Fin n),
        (∀ i : Fin (m + r), (e₁ i : ℕ) = (e₂ ⟨i.val, by omega⟩ : ℕ)) →
        place e₁ (blockPhaseRot m r) = place e₂ (blockPhaseRot s₀ r) := by
      rintro s₀ rfl e₁ e₂ h; exact place_congr_emb (fun i => Fin.ext (h i)) _
    let e2 : Fin (blockSize n m j + r) ↪ Fin n := adjPairEmb n m j
    refine hpair (blockSize n m j) hs1 _ e2 fun i => ?_
    have he2 : ∀ k : Fin (blockSize n m j + r), (e2 k : ℕ) = k.val + blockOffset n m j := fun k =>
      blockEmb_apply_val (blockOffset n m j) (blockOffset_add_adjPairSize_le n m j) k
    rw [he2]
    simp only [Function.Embedding.trans_apply, threeBlockEmb, blockEmb_apply_val, commPair12Emb_val]
    omega

private theorem place_threeBlock_commW {n m j : ℕ} (hs0 : blockSize n m (j - 1) = m)
    (hs1 : blockSize n m j = m) (hj : 1 ≤ j) :
    blockQftUnitary n m j *
        place (threeBlockEmb hs0 hs1 hj) (commW m (blockSize n m (j + 1))) =
      blockPhaseUnitary n m j * blockQftUnitary n m j * blockPhaseUnitary n m (j - 1) := by
  obtain ⟨hQ, hP01, hP12⟩ := threeBlock_components hs0 hs1 hj
  rw [commW_eq_prod]
  simp only [place_mul, place_place, ← place_inv, hQ, hP01, hP12]
  simp [mul_assoc]

private theorem place_threeBlock_commW' {n m j : ℕ} (hs0 : blockSize n m (j - 1) = m)
    (hs1 : blockSize n m j = m) (hj : 1 ≤ j) :
    blockQftUnitary n m j *
        place (threeBlockEmb hs0 hs1 hj) (commW' m (blockSize n m (j + 1))) =
      blockQftUnitary n m j * blockPhaseUnitary n m (j - 1) * (blockQftUnitary n m j)⁻¹ *
        blockPhaseUnitary n m j * blockQftUnitary n m j := by
  obtain ⟨hQ, hP01, hP12⟩ := threeBlock_components hs0 hs1 hj
  rw [commW'_eq_prod]
  simp only [place_mul, place_place, ← place_inv, hQ, hP01, hP12, mul_assoc]

/-- Local even-block gadget at interior even index `j = 2 * k`: either `Alg3`'s
`P_j * Q_j * P_{j-1}` (`swapped = false`) or `Alg1`'s `Q_j * P_{j-1} * Q_j⁻¹ * P_j * Q_j`
(`swapped = true`). -/
private noncomputable def evenPairGadget (n m : ℕ) (swapped : Bool) (j : ℕ) : Gate n :=
  if swapped then
    blockQftUnitary n m j * blockPhaseUnitary n m (j - 1) * (blockQftUnitary n m j)⁻¹ *
      blockPhaseUnitary n m j * blockQftUnitary n m j
  else
    blockPhaseUnitary n m j * blockQftUnitary n m j * blockPhaseUnitary n m (j - 1)

/-- Hybrid prefix over `r` pairs after the initial pair `(0, 1)`, swapping the first `t`
interior even blocks `2 * 1, ..., 2 * t`. -/
private noncomputable def oqftHybridPairs (n m t : ℕ) : ℕ → Gate n
  | 0 => blockQftUnitary n m 1 * blockPhaseUnitary n m 0 * blockQftUnitary n m 0
  | r + 1 =>
    blockQftUnitary n m (2 * r + 3) *
      evenPairGadget n m (decide (r < t)) (2 * r + 2) *
      oqftHybridPairs n m t r

/-- Full hybrid unitary interpolating between Algorithm 3 (`t = 0`) and Algorithm 1
(`t = (B - 2) / 2`) for `B ≥ 2`. -/
private noncomputable def oqftHybrid (n m t : ℕ) : Gate n :=
  let B := numBlocks n m
  let base := oqftHybridPairs n m t ((B - 2) / 2)
  if B % 2 = 1 then
    blockQftUnitary n m (B - 1) * blockPhaseUnitary n m (B - 2) * base
  else base

private theorem oqftHybridPairs_zero_eq_prefix (n m r : ℕ) (hr : 2 * r + 2 ≤ numBlocks n m) :
    oqftHybridPairs n m 0 r =
      (if 2 * r + 2 < numBlocks n m then (blockPhaseUnitary n m (2 * r + 1))⁻¹ else 1) *
        linearApproxQftPrefix n m (2 * r + 2) := by
  induction r with
  | zero =>
    simp only [oqftHybridPairs, linearApproxQftPrefix_zero, linearApproxQftPrefix_succ,
      mul_one, Nat.mul_zero, zero_add]
    rw [ite_eq_left (by omega : 0 + 1 < numBlocks n m)]
    split_ifs <;> simp [mul_assoc]
  | succ r ih =>
    have hr' : 2 * r + 2 ≤ numBlocks n m := by omega
    have hlt1 : 2 * r + 2 < numBlocks n m := by omega
    rw [oqftHybridPairs, ih hr', ite_eq_left hlt1]
    simp only [Nat.not_lt_zero, decide_false, evenPairGadget, Bool.false_eq_true, ↓reduceIte]
    have hpref : linearApproxQftPrefix n m (2 * (r + 1) + 2) =
        (if 2 * (r + 1) + 2 < numBlocks n m then blockPhaseUnitary n m (2 * r + 3) else 1) *
          blockQftUnitary n m (2 * r + 3) *
          blockPhaseUnitary n m (2 * r + 2) *
          blockQftUnitary n m (2 * r + 2) *
          linearApproxQftPrefix n m (2 * r + 2) := by
      have h1 : 2 * (r + 1) + 2 = (2 * r + 2 + 1) + 1 := by omega
      rw [h1, linearApproxQftPrefix_succ, linearApproxQftPrefix_succ,
        ite_eq_left (by omega : 2 * r + 2 + 1 < numBlocks n m)]
      have h2 : 2 * r + 2 + 1 + 1 = 2 * (r + 1) + 2 := by omega
      rw [h2]; simp only [mul_assoc]
    rw [hpref]
    have hsub : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    have hsub2 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
    rw [hsub, hsub2]
    split_ifs <;> simp [mul_assoc]

private theorem oqftHybrid_zero {n m : ℕ} (hB : 2 ≤ numBlocks n m) :
    oqftHybrid n m 0 = linearApproxQftUnitary n m := by
  unfold oqftHybrid
  rw [linearApproxQftUnitary_eq_prefix]
  dsimp only
  set B := numBlocks n m
  by_cases hpar : B % 2 = 1
  · rw [ite_eq_left hpar]
    have hlen : 2 * ((B - 2) / 2) + 2 = B - 1 := by omega
    rw [oqftHybridPairs_zero_eq_prefix n m ((B - 2) / 2) (by omega), hlen,
      ite_eq_left (by omega : B - 1 < B)]
    have hB_eq : B = (B - 1) + 1 := by omega
    conv_rhs => rw [hB_eq, linearApproxQftPrefix_succ]
    rw [ite_eq_right (by omega : ¬(B - 1) + 1 < B), one_mul]
    have hsub : 2 * ((B - 2) / 2) + 1 = B - 2 := by omega
    rw [hsub]; simp [mul_assoc]
  · rw [ite_eq_right hpar]
    have hlen : 2 * ((B - 2) / 2) + 2 = B := by omega
    rw [oqftHybridPairs_zero_eq_prefix n m ((B - 2) / 2) (by omega), hlen,
      ite_eq_right (by omega : ¬B < B), one_mul]

/-- Inductive 6-layer normal form of `oqftHybridPairs n m r r` (all `r` interior even blocks
swapped). -/
private theorem oqftHybridPairs_all_swapped (n m r : ℕ) :
    oqftHybridPairs n m r r =
      prodComm (blockQftUnitary n m) ((evenBlockIdxs (2 * r + 2)).filter (· ≠ 0)) *
        prodComm (blockPhaseUnitary n m) (oddPairIdxs (2 * r + 2)) *
        prodComm (blockQftUnitary n m) (oddBlockIdxs (2 * r + 2)) *
        prodComm (fun i => (blockQftUnitary n m i)⁻¹) (evenInteriorIdxs (2 * r + 2)) *
        prodComm (blockPhaseUnitary n m) (evenPairIdxs (2 * r + 2)) *
        prodComm (blockQftUnitary n m) (evenPairIdxs (2 * r + 2)) := by
  let Q := blockQftUnitary n m
  let Qinv : ℕ → Gate n := fun i => (blockQftUnitary n m i)⁻¹
  let P := blockPhaseUnitary n m
  induction r with
  | zero =>
    have h1 : (evenBlockIdxs 2).filter (· ≠ 0) = [] := by decide
    have h2 : oddPairIdxs 2 = [] := by decide
    have h3 : oddBlockIdxs 2 = [1] := by decide
    have h4 : evenInteriorIdxs 2 = [] := by decide
    have h5 : evenPairIdxs 2 = [0] := by decide
    simp only [Nat.mul_zero, zero_add]
    rw [h1, h2, h3, h4, h5]
    simp [oqftHybridPairs, prodComm_nil, prodComm_cons]
  | succ r ih =>
    have heq_prev : ∀ k ≤ r, oqftHybridPairs n m (r + 1) k = oqftHybridPairs n m r k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [oqftHybridPairs, ihk (by omega)]
        rw [decide_eq_true (by omega : k < r + 1), decide_eq_true (by omega : k < r)]
    rw [oqftHybridPairs, heq_prev r le_rfl, ih, decide_eq_true (by omega : r < r + 1)]
    simp only [evenPairGadget, ↓reduceIte]
    have hsub : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    rw [hsub]
    have hp1 : ((evenBlockIdxs (2 * (r + 1) + 2)).filter (· ≠ 0)).Perm
        ((2 * r + 2) :: (evenBlockIdxs (2 * r + 2)).filter (· ≠ 0)) := by
      refine (List.perm_ext_iff_of_nodup ((evenBlockIdxs_nodup _).filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, (evenBlockIdxs_nodup _).filter _⟩
        simp [evenBlockIdxs_eq_filter]
      · simp only [evenBlockIdxs_eq_filter, List.mem_cons, List.mem_filter, List.mem_range,
          decide_eq_true_eq, ne_eq]; omega
    have hp2 : (oddPairIdxs (2 * (r + 1) + 2)).Perm
        ((2 * r + 1) :: oddPairIdxs (2 * r + 2)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_range.filter _⟩
        simp [oddPairIdxs_eq_filter]
      · simp only [oddPairIdxs_eq_filter, List.mem_cons, List.mem_filter, List.mem_range,
          decide_eq_true_eq]; omega
    have hp3 : (oddBlockIdxs (2 * (r + 1) + 2)).Perm
        ((2 * r + 3) :: oddBlockIdxs (2 * r + 2)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_range.filter _⟩
        simp [oddBlockIdxs_eq_filter]
      · simp only [oddBlockIdxs_eq_filter, List.mem_cons, List.mem_filter, List.mem_range,
          decide_eq_true_eq]; omega
    have hp4 : (evenInteriorIdxs (2 * (r + 1) + 2)).Perm
        ((2 * r + 2) :: evenInteriorIdxs (2 * r + 2)) := by
      refine (List.perm_ext_iff_of_nodup ((interiorBlockIdxs_nodup _).filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, (interiorBlockIdxs_nodup _).filter _⟩
        simp [evenInteriorIdxs_eq_filter, interiorBlockIdxs_eq_filter]
      · simp only [evenInteriorIdxs_eq_filter, interiorBlockIdxs_eq_filter, List.mem_cons,
          List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
    have hp5 : (evenPairIdxs (2 * (r + 1) + 2)).Perm
        ((2 * r + 2) :: evenPairIdxs (2 * r + 2)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_range.filter _⟩
        simp [evenPairIdxs_eq_filter]
      · simp only [evenPairIdxs_eq_filter, List.mem_cons, List.mem_filter, List.mem_range,
          decide_eq_true_eq]; omega
    rw [prodComm_perm (prodComm_blockQft_comm n m) hp1,
      prodComm_perm (blockPhaseUnitary_comm n m) hp2,
      prodComm_perm (prodComm_blockQft_comm n m) hp3,
      prodComm_perm (prodComm_blockQftInv_comm n m) hp4,
      prodComm_perm (blockPhaseUnitary_comm n m) hp5,
      prodComm_perm (prodComm_blockQft_comm n m) hp5]
    simp only [prodComm_cons]
    set L1 := prodComm Q ((evenBlockIdxs (2 * r + 2)).filter (· ≠ 0))
    set L2 := prodComm P (oddPairIdxs (2 * r + 2))
    set L3 := prodComm Q (oddBlockIdxs (2 * r + 2))
    set L4 := prodComm Qinv (evenInteriorIdxs (2 * r + 2))
    set L5 := prodComm P (evenPairIdxs (2 * r + 2))
    set L6 := prodComm Q (evenPairIdxs (2 * r + 2))
    have hc_Q3_Q2 : Q (2 * r + 3) * Q (2 * r + 2) = Q (2 * r + 2) * Q (2 * r + 3) :=
      prodComm_blockQft_comm n m _ _
    have hc_Q3_P1 : Q (2 * r + 3) * P (2 * r + 1) = P (2 * r + 1) * Q (2 * r + 3) :=
      blockQft_blockPhase_comm (by omega) (by omega)
    have hc_Q2_L1 : Q (2 * r + 2) * L1 = L1 * Q (2 * r + 2) :=
      prodComm_comm_elem fun j _ => prodComm_blockQft_comm n m _ _
    have hc_P1_L1 : P (2 * r + 1) * L1 = L1 * P (2 * r + 1) :=
      prodComm_comm_elem fun j hj => by
        simp only [evenBlockIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq,
          ne_eq] at hj
        exact (blockQft_blockPhase_comm (by omega) (by omega)).symm
    have hc_Q3_L1 : Q (2 * r + 3) * L1 = L1 * Q (2 * r + 3) :=
      prodComm_comm_elem fun j _ => prodComm_blockQft_comm n m _ _
    have hc_Q3_L2 : Q (2 * r + 3) * L2 = L2 * Q (2 * r + 3) :=
      prodComm_comm_elem fun j hj => by
        simp only [oddPairIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        exact blockQft_blockPhase_comm (by omega) (by omega)
    have hc_Q2inv_L1 : Qinv (2 * r + 2) * L1 = L1 * Qinv (2 * r + 2) :=
      prodComm_comm_elem fun j _ => inv_comm_of_comm (prodComm_blockQft_comm n m _ _)
    have hc_Q2inv_L2 : Qinv (2 * r + 2) * L2 = L2 * Qinv (2 * r + 2) :=
      prodComm_comm_elem fun j hj => by
        simp only [oddPairIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        exact inv_comm_of_comm (blockQft_blockPhase_comm (by omega) (by omega))
    have hc_Q2inv_L3 : Qinv (2 * r + 2) * L3 = L3 * Qinv (2 * r + 2) :=
      prodComm_comm_elem fun j _ => inv_comm_of_comm (prodComm_blockQft_comm n m _ _)
    have hc_P2_L1 : P (2 * r + 2) * L1 = L1 * P (2 * r + 2) :=
      prodComm_comm_elem fun j hj => by
        simp only [evenBlockIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq,
          ne_eq] at hj
        exact (blockQft_blockPhase_comm (by omega) (by omega)).symm
    have hc_P2_L2 : P (2 * r + 2) * L2 = L2 * P (2 * r + 2) :=
      prodComm_comm_elem fun j _ => blockPhaseUnitary_comm n m _ _
    have hc_P2_L3 : P (2 * r + 2) * L3 = L3 * P (2 * r + 2) :=
      prodComm_comm_elem fun j hj => by
        simp only [oddBlockIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        exact (blockQft_blockPhase_comm (by omega) (by omega)).symm
    have hc_P2_L4 : P (2 * r + 2) * L4 = L4 * P (2 * r + 2) :=
      prodComm_comm_elem fun j hj => by
        simp only [evenInteriorIdxs_eq_filter, interiorBlockIdxs_eq_filter, List.mem_filter,
          List.mem_range, decide_eq_true_eq] at hj
        exact (inv_comm_of_comm (blockQft_blockPhase_comm (by omega) (by omega))).symm
    have hc_Q2_L2 : Q (2 * r + 2) * L2 = L2 * Q (2 * r + 2) :=
      prodComm_comm_elem fun j hj => by
        simp only [oddPairIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        exact blockQft_blockPhase_comm (by omega) (by omega)
    have hc_Q2_L3 : Q (2 * r + 2) * L3 = L3 * Q (2 * r + 2) :=
      prodComm_comm_elem fun j _ => prodComm_blockQft_comm n m _ _
    have hc_Q2_L4 : Q (2 * r + 2) * L4 = L4 * Q (2 * r + 2) :=
      prodComm_comm_elem fun j _ => (inv_comm_of_comm (prodComm_blockQft_comm n m _ _)).symm
    have hc_Q2_L5 : Q (2 * r + 2) * L5 = L5 * Q (2 * r + 2) :=
      prodComm_comm_elem fun j hj => by
        simp only [evenPairIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        exact blockQft_blockPhase_comm (by omega) (by omega)
    have hfront :
        Q (2 * r + 3) * (Q (2 * r + 2) * P (2 * r + 1) * Qinv (2 * r + 2) *
          P (2 * r + 2) * Q (2 * r + 2)) =
        Q (2 * r + 2) * P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) *
          P (2 * r + 2) * Q (2 * r + 2) := by
      calc Q (2 * r + 3) * (Q (2 * r + 2) * P (2 * r + 1) * Qinv (2 * r + 2) *
              P (2 * r + 2) * Q (2 * r + 2))
          = (Q (2 * r + 3) * Q (2 * r + 2)) * P (2 * r + 1) * Qinv (2 * r + 2) *
              P (2 * r + 2) * Q (2 * r + 2) := by simp only [mul_assoc]
        _ = Q (2 * r + 2) * (Q (2 * r + 3) * P (2 * r + 1)) * Qinv (2 * r + 2) *
              P (2 * r + 2) * Q (2 * r + 2) := by rw [hc_Q3_Q2]; simp only [mul_assoc]
        _ = Q (2 * r + 2) * P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) *
              P (2 * r + 2) * Q (2 * r + 2) := by rw [hc_Q3_P1]; simp only [mul_assoc]
    change Q (2 * r + 3) * (Q (2 * r + 2) * P (2 * r + 1) * Qinv (2 * r + 2) *
        P (2 * r + 2) * Q (2 * r + 2)) * (L1 * L2 * L3 * L4 * L5 * L6) =
      Q (2 * r + 2) * L1 * (P (2 * r + 1) * L2) * (Q (2 * r + 3) * L3) *
        (Qinv (2 * r + 2) * L4) * (P (2 * r + 2) * L5) * (Q (2 * r + 2) * L6)
    rw [hfront]
    have hb1 : (P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2)) *
        L1 = L1 * (P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) *
        Q (2 * r + 2)) := by
      calc _ = P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) *
              (Q (2 * r + 2) * L1) := by simp only [mul_assoc]
        _ = P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) * (P (2 * r + 2) * L1) *
              Q (2 * r + 2) := by rw [hc_Q2_L1]; simp only [mul_assoc]
        _ = P (2 * r + 1) * Q (2 * r + 3) * (Qinv (2 * r + 2) * L1) * P (2 * r + 2) *
              Q (2 * r + 2) := by rw [hc_P2_L1]; simp only [mul_assoc]
        _ = P (2 * r + 1) * (Q (2 * r + 3) * L1) * Qinv (2 * r + 2) * P (2 * r + 2) *
              Q (2 * r + 2) := by rw [hc_Q2inv_L1]; simp only [mul_assoc]
        _ = (P (2 * r + 1) * L1) * Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) *
              Q (2 * r + 2) := by rw [hc_Q3_L1]; simp only [mul_assoc]
        _ = _ := by rw [hc_P1_L1]; simp only [mul_assoc]
    have hb2 : (Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2)) * L2 =
        L2 * (Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2)) := by
      calc _ = Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) * (Q (2 * r + 2) * L2) := by
              simp only [mul_assoc]
        _ = Q (2 * r + 3) * Qinv (2 * r + 2) * (P (2 * r + 2) * L2) * Q (2 * r + 2) := by
              rw [hc_Q2_L2]; simp only [mul_assoc]
        _ = Q (2 * r + 3) * (Qinv (2 * r + 2) * L2) * P (2 * r + 2) * Q (2 * r + 2) := by
              rw [hc_P2_L2]; simp only [mul_assoc]
        _ = (Q (2 * r + 3) * L2) * Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2) := by
              rw [hc_Q2inv_L2]; simp only [mul_assoc]
        _ = _ := by rw [hc_Q3_L2]; simp only [mul_assoc]
    have hb3 : (Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2)) * L3 =
        L3 * (Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2)) := by
      calc _ = Qinv (2 * r + 2) * P (2 * r + 2) * (Q (2 * r + 2) * L3) := by simp only [mul_assoc]
        _ = Qinv (2 * r + 2) * (P (2 * r + 2) * L3) * Q (2 * r + 2) := by
              rw [hc_Q2_L3]; simp only [mul_assoc]
        _ = (Qinv (2 * r + 2) * L3) * P (2 * r + 2) * Q (2 * r + 2) := by
              rw [hc_P2_L3]; simp only [mul_assoc]
        _ = _ := by rw [hc_Q2inv_L3]; simp only [mul_assoc]
    have hb4 : (P (2 * r + 2) * Q (2 * r + 2)) * L4 = L4 * (P (2 * r + 2) * Q (2 * r + 2)) := by
      calc _ = P (2 * r + 2) * (Q (2 * r + 2) * L4) := by simp only [mul_assoc]
        _ = (P (2 * r + 2) * L4) * Q (2 * r + 2) := by rw [hc_Q2_L4]; simp only [mul_assoc]
        _ = _ := by rw [hc_P2_L4]; simp only [mul_assoc]
    calc Q (2 * r + 2) * P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) *
            Q (2 * r + 2) * (L1 * L2 * L3 * L4 * L5 * L6)
        = Q (2 * r + 2) * ((P (2 * r + 1) * Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) *
            Q (2 * r + 2)) * L1) * L2 * L3 * L4 * L5 * L6 := by simp only [mul_assoc]
      _ = Q (2 * r + 2) * L1 * P (2 * r + 1) *
            ((Q (2 * r + 3) * Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2)) * L2) *
            L3 * L4 * L5 * L6 := by rw [hb1]; simp only [mul_assoc]
      _ = Q (2 * r + 2) * L1 * (P (2 * r + 1) * L2) * Q (2 * r + 3) *
            ((Qinv (2 * r + 2) * P (2 * r + 2) * Q (2 * r + 2)) * L3) * L4 * L5 * L6 := by
          rw [hb2]; simp only [mul_assoc]
      _ = Q (2 * r + 2) * L1 * (P (2 * r + 1) * L2) * (Q (2 * r + 3) * L3) * Qinv (2 * r + 2) *
            ((P (2 * r + 2) * Q (2 * r + 2)) * L4) * L5 * L6 := by rw [hb3]; simp only [mul_assoc]
      _ = Q (2 * r + 2) * L1 * (P (2 * r + 1) * L2) * (Q (2 * r + 3) * L3) *
            (Qinv (2 * r + 2) * L4) * P (2 * r + 2) * (Q (2 * r + 2) * L5) * L6 := by
          rw [hb4]; simp only [mul_assoc]
      _ = _ := by rw [hc_Q2_L5]; simp only [mul_assoc]

private theorem oqftHybrid_final {n m : ℕ} (hB : 2 ≤ numBlocks n m) :
    oqftHybrid n m ((numBlocks n m - 2) / 2) = (optimisticQftCircuit n m).matrix := by
  rw [matrix_optimisticQftCircuit_eq n m hB]
  unfold oqftHybrid
  dsimp only
  set B := numBlocks n m
  rw [oqftHybridPairs_all_swapped]
  by_cases hpar : B % 2 = 1
  · rw [ite_eq_left hpar]
    have hlen : 2 * ((B - 2) / 2) + 2 = B - 1 := by omega
    rw [hlen]
    let Q := blockQftUnitary n m
    let Qinv : ℕ → Gate n := fun i => (blockQftUnitary n m i)⁻¹
    let P := blockPhaseUnitary n m
    have hp1 : ((evenBlockIdxs B).filter (· ≠ 0)).Perm
        ((B - 1) :: (evenBlockIdxs (B - 1)).filter (· ≠ 0)) := by
      refine (List.perm_ext_iff_of_nodup ((evenBlockIdxs_nodup _).filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, (evenBlockIdxs_nodup _).filter _⟩
        simp [evenBlockIdxs_eq_filter]
      · simp only [evenBlockIdxs_eq_filter, List.mem_cons, List.mem_filter, List.mem_range,
          decide_eq_true_eq, ne_eq]; omega
    have hp2 : (oddPairIdxs B).Perm ((B - 2) :: oddPairIdxs (B - 1)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_range.filter _⟩
        simp [oddPairIdxs_eq_filter]; omega
      · simp only [oddPairIdxs_eq_filter, List.mem_cons, List.mem_filter, List.mem_range,
          decide_eq_true_eq]; omega
    have hp3 : (oddBlockIdxs B).Perm (oddBlockIdxs (B - 1)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
        (List.nodup_range.filter _)).mpr fun x => ?_
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
    have hp4 : (evenInteriorIdxs B).Perm (evenInteriorIdxs (B - 1)) := by
      refine (List.perm_ext_iff_of_nodup ((interiorBlockIdxs_nodup _).filter _)
        ((interiorBlockIdxs_nodup _).filter _)).mpr fun x => ?_
      simp only [interiorBlockIdxs_eq_filter, List.mem_filter, List.mem_range,
        decide_eq_true_eq]; omega
    have hp5 : (evenPairIdxs B).Perm (evenPairIdxs (B - 1)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
        (List.nodup_range.filter _)).mpr fun x => ?_
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
    rw [prodComm_perm (prodComm_blockQft_comm n m) hp1,
      prodComm_perm (blockPhaseUnitary_comm n m) hp2,
      prodComm_perm (prodComm_blockQft_comm n m) hp3,
      prodComm_perm (prodComm_blockQftInv_comm n m) hp4,
      prodComm_perm (blockPhaseUnitary_comm n m) hp5,
      prodComm_perm (prodComm_blockQft_comm n m) hp5, prodComm_cons, prodComm_cons]
    have hP_L1 : P (B - 2) * prodComm Q ((evenBlockIdxs (B - 1)).filter (· ≠ 0)) =
        prodComm Q ((evenBlockIdxs (B - 1)).filter (· ≠ 0)) * P (B - 2) :=
      prodComm_comm_elem fun j hj => by
        simp only [evenBlockIdxs_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq,
          ne_eq] at hj
        exact (blockQft_blockPhase_comm (by omega) (by omega)).symm
    calc Q (B - 1) * P (B - 2) *
          (prodComm Q ((evenBlockIdxs (B - 1)).filter (· ≠ 0)) * prodComm P (oddPairIdxs (B - 1)) *
            prodComm Q (oddBlockIdxs (B - 1)) * prodComm Qinv (evenInteriorIdxs (B - 1)) *
            prodComm P (evenPairIdxs (B - 1)) * prodComm Q (evenPairIdxs (B - 1)))
        = Q (B - 1) * (P (B - 2) * prodComm Q ((evenBlockIdxs (B - 1)).filter (· ≠ 0))) *
            prodComm P (oddPairIdxs (B - 1)) * prodComm Q (oddBlockIdxs (B - 1)) *
            prodComm Qinv (evenInteriorIdxs (B - 1)) * prodComm P (evenPairIdxs (B - 1)) *
            prodComm Q (evenPairIdxs (B - 1)) := by simp only [mul_assoc]
      _ = _ := by rw [hP_L1]; simp [P, Q, Qinv, mul_assoc]
  · rw [ite_eq_right hpar]
    have hlen : 2 * ((B - 2) / 2) + 2 = B := by omega
    rw [hlen]

/-- Single hybrid step bound via **Lemma 2** (`commutation_normalized_frobenius_le`). -/
private theorem frobeniusErrorSq_oqftHybrid_succ {n m t : ℕ} (hm : 1 ≤ m)
    (ht : t < (numBlocks n m - 2) / 2) :
    frobeniusErrorSq (unitaryEquiv (oqftHybrid n m t))
        (unitaryEquiv (oqftHybrid n m (t + 1))) ≤
      104 * (m : ℝ) / (2 : ℝ) ^ m := by
  set B := numBlocks n m
  have hfactor : ∀ r : ℕ, t < r →
      ∃ L R : Gate n,
        oqftHybridPairs n m t r = L * evenPairGadget n m false (2 * t + 2) * R ∧
        oqftHybridPairs n m (t + 1) r = L * evenPairGadget n m true (2 * t + 2) * R := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro hr
      by_cases hrt : r = t
      · subst hrt
        have hprev : ∀ k ≤ r, oqftHybridPairs n m (r + 1) k = oqftHybridPairs n m r k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            simp only [oqftHybridPairs, ihk (by omega)]
            rw [decide_eq_true (by omega : k < r + 1), decide_eq_true (by omega : k < r)]
        refine ⟨blockQftUnitary n m (2 * r + 3), oqftHybridPairs n m r r, ?_, ?_⟩
        · simp [oqftHybridPairs]
        · simp [oqftHybridPairs, hprev r le_rfl]
      · obtain ⟨L, R, hL, hR⟩ := ih (by omega)
        have h1 : decide (r < t) = false := decide_eq_false (by omega)
        have h2 : decide (r < t + 1) = false := decide_eq_false (by omega)
        refine ⟨blockQftUnitary n m (2 * r + 3) * evenPairGadget n m false (2 * r + 2) * L, R,
          ?_, ?_⟩
        · simp only [oqftHybridPairs, h1, hL, mul_assoc]
        · simp only [oqftHybridPairs, h2, hR, mul_assoc]
  obtain ⟨L₀, R, h0, h1⟩ := hfactor ((B - 2) / 2) ht
  let tail : Gate n :=
    if B % 2 = 1 then blockQftUnitary n m (B - 1) * blockPhaseUnitary n m (B - 2) else 1
  have hyb0 : oqftHybrid n m t = tail * L₀ * evenPairGadget n m false (2 * t + 2) * R := by
    have hB_eq : numBlocks n m = B := rfl
    unfold oqftHybrid tail; dsimp only
    simp only [hB_eq]
    split_ifs <;> simp [h0, mul_assoc]
  have hyb1 : oqftHybrid n m (t + 1) = tail * L₀ * evenPairGadget n m true (2 * t + 2) * R := by
    have hB_eq : numBlocks n m = B := rfl
    unfold oqftHybrid tail; dsimp only
    simp only [hB_eq]
    split_ifs <;> simp [h1, mul_assoc]
  have hj_lt2 : 2 * t + 2 + 1 < B := by omega
  have hs0 : blockSize n m (2 * t + 2 - 1) = m :=
    blockSize_eq_of_lt_pred hm (by omega)
  have hs1 : blockSize n m (2 * t + 2) = m :=
    blockSize_eq_of_lt_pred hm hj_lt2
  have hj1 : 1 ≤ 2 * t + 2 := by omega
  have hgF : evenPairGadget n m false (2 * t + 2) =
      blockQftUnitary n m (2 * t + 2) *
        place (threeBlockEmb hs0 hs1 hj1) (commW m (blockSize n m (2 * t + 2 + 1))) := by
    rw [place_threeBlock_commW]; rfl
  have hgT : evenPairGadget n m true (2 * t + 2) =
      blockQftUnitary n m (2 * t + 2) *
        place (threeBlockEmb hs0 hs1 hj1) (commW' m (blockSize n m (2 * t + 2 + 1))) := by
    rw [place_threeBlock_commW']; rfl
  rw [hyb0, hyb1, hgF, hgT]
  have hre0 : tail * L₀ * (blockQftUnitary n m (2 * t + 2) *
        place (threeBlockEmb hs0 hs1 hj1) (commW m (blockSize n m (2 * t + 2 + 1)))) * R =
      (tail * L₀ * blockQftUnitary n m (2 * t + 2)) *
        place (threeBlockEmb hs0 hs1 hj1) (commW m (blockSize n m (2 * t + 2 + 1))) * R := by
    simp only [mul_assoc]
  have hre1 : tail * L₀ * (blockQftUnitary n m (2 * t + 2) *
        place (threeBlockEmb hs0 hs1 hj1) (commW' m (blockSize n m (2 * t + 2 + 1)))) * R =
      (tail * L₀ * blockQftUnitary n m (2 * t + 2)) *
        place (threeBlockEmb hs0 hs1 hj1) (commW' m (blockSize n m (2 * t + 2 + 1))) * R := by
    simp only [mul_assoc]
  rw [hre0, hre1, frobeniusErrorSq_gate_mul_left_right, frobeniusErrorSq_place_eq,
    frobeniusErrorSq_comm]
  exact commutation_normalized_frobenius_le hm

/-- **Explicit Frobenius error bound for the Optimistic QFT (Appendix B)**:
For all `n` and `m ≥ 1`,
`(2^n)⁻¹ ‖OQFT_{n,m} - QFT_n‖_F² ≤ 100 * B² * m / 2^m`, where `B = numBlocks n m = ⌈n / m⌉`. -/
theorem optimisticQft_frobenius_error_le {n m : ℕ} (hm : 1 ≤ m) :
    frobeniusErrorSq (unitaryEquiv (qftBitRev n))
        (unitaryEquiv (optimisticQftCircuit n m).matrix) ≤
      100 * ((numBlocks n m : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m := by
  set B := numBlocks n m
  by_cases hB : B ≤ 1
  · rw [← matrix_optimisticQftNN1DCircuit_eq_alg1 hm, optimisticQftNN1DCircuit_of_le_one hB,
      matrix_exactQftNN1DCircuit, frobeniusErrorSq_self]
    positivity
  · have hB2 : 2 ≤ B := by omega
    set K := (B - 2) / 2
    have hhyb : ∀ t ≤ K,
        Real.sqrt (frobeniusErrorSq (unitaryEquiv (oqftHybrid n m 0))
            (unitaryEquiv (oqftHybrid n m t))) ≤
          (t : ℝ) * Real.sqrt (104 * (m : ℝ) / (2 : ℝ) ^ m) := by
      intro t ht
      induction t with
      | zero => simp [frobeniusErrorSq_self]
      | succ t ih =>
        have hstep := frobeniusErrorSq_oqftHybrid_succ (n := n) (m := m) (t := t) hm (by omega)
        have htri := sqrt_frobeniusErrorSq_triangle
          (unitaryEquiv (oqftHybrid n m 0))
          (unitaryEquiv (oqftHybrid n m t))
          (unitaryEquiv (oqftHybrid n m (t + 1)))
        have hsq : Real.sqrt (frobeniusErrorSq (unitaryEquiv (oqftHybrid n m t))
            (unitaryEquiv (oqftHybrid n m (t + 1)))) ≤
            Real.sqrt (104 * (m : ℝ) / (2 : ℝ) ^ m) := Real.sqrt_le_sqrt hstep
        have hih := ih (by omega)
        push_cast
        linarith
    have hK := hhyb K le_rfl
    rw [oqftHybrid_zero hB2, oqftHybrid_final hB2] at hK
    set a := Real.sqrt (frobeniusErrorSq (unitaryEquiv (qftBitRev n))
      (unitaryEquiv (linearApproxQftUnitary n m)))
    set b := Real.sqrt (frobeniusErrorSq (unitaryEquiv (linearApproxQftUnitary n m))
      (unitaryEquiv (optimisticQftCircuit n m).matrix))
    have htri := sqrt_frobeniusErrorSq_triangle
      (unitaryEquiv (qftBitRev n))
      (unitaryEquiv (linearApproxQftUnitary n m))
      (unitaryEquiv (optimisticQftCircuit n m).matrix)
    have herr_le : frobeniusErrorSq (unitaryEquiv (qftBitRev n))
        (unitaryEquiv (optimisticQftCircuit n m).matrix) ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rw [Real.sq_sqrt (frobeniusErrorSq_nonneg _ _)] at hsq
      nlinarith [sq_nonneg (a - b)]
    have ha2 : a ^ 2 ≤ 16 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m := by
      rw [Real.sq_sqrt (frobeniusErrorSq_nonneg _ _)]
      refine (linearApproxQft_frobenius_sq_sharp hm).trans ?_
      have hpi : π < 3.15 := Real.pi_lt_d2
      have h16 : 4 * π ^ 2 / 3 ≤ 16 := by nlinarith [Real.pi_pos]
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      calc (4 * π ^ 2 / 3) * ((B : ℝ) / (2 : ℝ) ^ m) ^ 2
          ≤ 16 * ((B : ℝ) / (2 : ℝ) ^ m) ^ 2 := by gcongr
        _ = 16 * ((B : ℝ) ^ 2) / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
        _ ≤ 16 * ((B : ℝ) ^ 2) / (1 * (2 : ℝ) ^ m) := by gcongr
        _ = 16 * ((B : ℝ) ^ 2) * 1 / (2 : ℝ) ^ m := by ring
        _ ≤ 16 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m := by gcongr
    have hb2 : b ^ 2 ≤ 26 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m := by
      rw [Real.sq_sqrt (frobeniusErrorSq_nonneg _ _)]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK 2
      rw [Real.sq_sqrt (frobeniusErrorSq_nonneg _ _), mul_pow,
        Real.sq_sqrt (by positivity)] at hsq
      have hKB : (K : ℝ) ≤ (B : ℝ) / 2 := by
        have hnat : 2 * K ≤ B := by omega
        have : (2 : ℝ) * (K : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
        linarith
      have hK2 : (K : ℝ) ^ 2 ≤ ((B : ℝ) / 2) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hKB 2
      calc frobeniusErrorSq (unitaryEquiv (linearApproxQftUnitary n m))
            (unitaryEquiv (optimisticQftCircuit n m).matrix)
          ≤ (K : ℝ) ^ 2 * (104 * (m : ℝ) / (2 : ℝ) ^ m) := hsq
        _ ≤ ((B : ℝ) / 2) ^ 2 * (104 * (m : ℝ) / (2 : ℝ) ^ m) := by gcongr
        _ = 26 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m := by ring
    have hnonneg : 0 ≤ ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m := by positivity
    have hcomb : 2 * (16 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m) +
        2 * (26 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m) ≤
        100 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m := by
      have h1 : 100 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m -
          (2 * (16 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m) +
            2 * (26 * ((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m)) =
          16 * (((B : ℝ) ^ 2) * (m : ℝ) / (2 : ℝ) ^ m) := by ring
      linarith
    linarith

/-- Explicit block size `m = O(log(n / ε))` for **Theorem 3** (`thm:oqft`):
`1` when `ε ≥ 4` (since any unitary has Frobenius error `≤ 4`), and
`2 * max 12 ⌈log₂ ⌈n² / ε⌉⌉` when `0 < ε < 4`. -/
noncomputable def oqftBlockSize (n : ℕ) (ε : ℝ) : ℕ :=
  if 4 ≤ ε then 1 else 2 * max 12 (Nat.clog 2 (Nat.ceil ((n : ℝ) ^ 2 / ε)))

/-- The block size `oqftBlockSize n ε` is always at least `1`. -/
theorem oqftBlockSize_pos (n : ℕ) (ε : ℝ) : 1 ≤ oqftBlockSize n ε := by
  unfold oqftBlockSize
  split_ifs
  · exact le_rfl
  · have := le_max_left 12 (Nat.clog 2 (Nat.ceil ((n : ℝ) ^ 2 / ε)))
    omega

/-- Elementary exponential-vs-linear bound `200 * k ≤ 2 ^ k` for all `k ≥ 12`. -/
private theorem two_hundred_mul_le_two_pow {k : ℕ} (hk : 12 ≤ k) :
    200 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    have h200 : 200 ≤ 2 ^ k := by
      have : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    omega

/-- Explicit logarithmic upper bound on the block size `oqftBlockSize n ε`:
for all `n` and `ε > 0`, `oqftBlockSize n ε ≤ 28 + 4 * log₂(max 1 (n / ε))`. -/
theorem oqftBlockSize_le_log {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ((oqftBlockSize n ε : ℕ) : ℝ) ≤ 28 + 4 * Real.logb 2 (max 1 ((n : ℝ) / ε)) := by
  unfold oqftBlockSize
  set M := max 1 ((n : ℝ) / ε)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  by_cases h4 : 4 ≤ ε
  · rw [ite_eq_left h4]; norm_num; linarith
  · rw [ite_eq_right h4]
    push Not at h4
    set c := Nat.ceil ((n : ℝ) ^ 2 / ε)
    by_cases h12 : Nat.clog 2 c ≤ 12
    · rw [max_eq_left h12]; push_cast; linarith
    · push Not at h12
      rw [max_eq_right h12.le]
      have hc_gt : 1 < c := by
        by_contra hle; push Not at hle
        have : Nat.clog 2 c = 0 := Nat.clog_of_right_le_one hle 2
        omega
      have hpow_lt : 2 ^ (Nat.clog 2 c - 1) < c :=
        Nat.pow_pred_clog_lt_self 2 hc_gt
      have hrat_le : (n : ℝ) ^ 2 / ε ≤ 4 * M ^ 2 := by
        have h1 : (n : ℝ) / ε ≤ M := le_max_right 1 _
        have hsq : ((n : ℝ) / ε) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have hEq : (n : ℝ) ^ 2 / ε = ε * ((n : ℝ) / ε) ^ 2 := by field_simp [hε.ne']
        rw [hEq]
        calc ε * ((n : ℝ) / ε) ^ 2 ≤ 4 * ((n : ℝ) / ε) ^ 2 := by gcongr
          _ ≤ 4 * M ^ 2 := by gcongr
      have hc_lt : (c : ℝ) < 8 * M ^ 2 := by
        have hceil_lt : (c : ℝ) < (n : ℝ) ^ 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
        have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
        linarith
      have hpowR_lt : (2 : ℝ) ^ (Nat.clog 2 c - 1) < (2 : ℝ) ^ (3 : ℕ) * M ^ 2 := by
        have h1 : ((2 ^ (Nat.clog 2 c - 1) : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hpow_lt
        have h2 : ((2 ^ (Nat.clog 2 c - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (Nat.clog 2 c - 1) := by
          push_cast; rfl
        rw [h2] at h1
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        linarith [h8]
      have hlog_lt : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 c - 1)) <
          Real.logb 2 ((2 : ℝ) ^ (3 : ℕ) * M ^ 2) :=
        Real.logb_lt_logb (by norm_num) (by positivity) hpowR_lt
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog_lt
      have hsub : ((Nat.clog 2 c - 1 : ℕ) : ℝ) = (Nat.clog 2 c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub] at hlog_lt
      push_cast at hlog_lt ⊢
      linarith

/-- **Theorem 3 (`thm:oqft`, Algorithm 1 form)**:
With block size `m = oqftBlockSize n ε = O(log(n / ε))`, the 5-stage optimistic QFT circuit
`optimisticQftCircuit n m` (Algorithm 1) is an optimistic circuit with error parameter `ε` for
`qftBitRev n`. -/
theorem optimisticQft_isOptimistic {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsOptimisticCircuit (qftBitRev n)
      (optimisticQftCircuit n (oqftBlockSize n ε)).toCircuit ε := by
  change frobeniusErrorSq (unitaryEquiv (qftBitRev n))
      (unitaryEquiv (optimisticQftCircuit n (oqftBlockSize n ε)).matrix) ≤ ε
  by_cases h4 : 4 ≤ ε
  · exact (frobeniusErrorSq_le_four _ _).trans h4
  · set k := max 12 (Nat.clog 2 (Nat.ceil ((n : ℝ) ^ 2 / ε)))
    have hm_eq : oqftBlockSize n ε = 2 * k := by unfold oqftBlockSize; rw [ite_eq_right h4]
    have hk12 : 12 ≤ k := le_max_left 12 _
    have hm1 : 1 ≤ oqftBlockSize n ε := oqftBlockSize_pos n ε
    refine (optimisticQft_frobenius_error_le hm1).trans ?_
    have hB_le : numBlocks n (oqftBlockSize n ε) ≤ n := by
      rw [numBlocks_eq_div]
      have h1 : (n + oqftBlockSize n ε - 1) / oqftBlockSize n ε ≤ n := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have : n * oqftBlockSize n ε ≥ n := Nat.le_mul_of_pos_right n (by omega)
        have hcomm : oqftBlockSize n ε * n = n * oqftBlockSize n ε := mul_comm _ _
        omega
      exact h1
    have hBR : (numBlocks n (oqftBlockSize n ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le
    have h200 : ((200 * k : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (two_hundred_mul_le_two_pow hk12)
    have h200' : 200 * (k : ℝ) ≤ (2 : ℝ) ^ k := by push_cast at h200; exact h200
    have hclog : (n : ℝ) ^ 2 / ε ≤ (2 : ℝ) ^ k := by
      have h1 : (n : ℝ) ^ 2 / ε ≤ (Nat.ceil ((n : ℝ) ^ 2 / ε) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ((n : ℝ) ^ 2 / ε) ≤ 2 ^ Nat.clog 2 (Nat.ceil ((n : ℝ) ^ 2 / ε)) :=
        Nat.le_pow_clog (by norm_num : 1 < 2) _
      have h3 : 2 ^ Nat.clog 2 (Nat.ceil ((n : ℝ) ^ 2 / ε)) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right 12 _)
      have h23 : ((Nat.ceil ((n : ℝ) ^ 2 / ε) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast h2.trans h3
      exact h1.trans h23
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow2k : (2 : ℝ) ^ (oqftBlockSize n ε) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [hm_eq, two_mul, pow_add]
    have hfrac1 : 200 * (k : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
      rw [div_le_one h2k_pos]; exact h200'
    have hfrac2 : (n : ℝ) ^ 2 / (2 : ℝ) ^ k ≤ ε := by
      rw [div_le_iff₀ h2k_pos]
      have := (div_le_iff₀ hε).mp hclog
      nlinarith
    have hm_cast : (oqftBlockSize n ε : ℝ) = 2 * (k : ℝ) := by rw [hm_eq]; push_cast; rfl
    calc 100 * ((numBlocks n (oqftBlockSize n ε) : ℝ) ^ 2) * (oqftBlockSize n ε : ℝ) /
            (2 : ℝ) ^ (oqftBlockSize n ε)
        ≤ 100 * ((n : ℝ) ^ 2) * (oqftBlockSize n ε : ℝ) / (2 : ℝ) ^ (oqftBlockSize n ε) := by
          gcongr
      _ = (200 * (k : ℝ) / (2 : ℝ) ^ k) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ k) := by
          rw [hm_cast, hpow2k]; ring
      _ ≤ 1 * ε := mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
      _ = ε := one_mul ε

/-- **Theorem 3 (`thm:oqft`, 1D nearest-neighbor Algorithm 2 form)**:
With block size `m = oqftBlockSize n ε = O(log(n / ε))`, the 3-stage QFT-only circuit
`optimisticQftNN1DCircuit n m` (Algorithm 2) is an optimistic circuit with error parameter `ε`
for `qftBitRev n`, using `0` ancillas, `ArityBounded 2`, and strict `LocalityRange 1`. -/
theorem optimisticQftNN1D_isOptimistic {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsOptimisticCircuit (qftBitRev n)
      (optimisticQftNN1DCircuit n (oqftBlockSize n ε)).toCircuit ε := by
  have heq := matrix_optimisticQftNN1DCircuit_eq_alg1 (n := n) (oqftBlockSize_pos n ε)
  change frobeniusErrorSq (unitaryEquiv (qftBitRev n))
      (unitaryEquiv (optimisticQftNN1DCircuit n (oqftBlockSize n ε)).matrix) ≤ ε
  rw [heq]
  exact optimisticQft_isOptimistic hε

/-- **Bundled Theorem 3 (`thm:oqft`)**: for any `n` and `ε > 0`, there exists an explicit
`0`-ancilla, 1D nearest-neighbor (`LocalityRange 1`), 2-qubit-gate (`ArityBounded 2`) layered
circuit `C : LayeredCircuit n` that is optimistic with error parameter `ε` for `qftBitRev n`,
with depth `≤ 20 * (28 + 4 * log₂(max 1 (n / ε)))` and gate count
`≤ 10 * n * (2 * (28 + 4 * log₂(max 1 (n / ε))) + 1)`. -/
theorem exists_optimistic_qft_nn1d {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C : LayeredCircuit n,
      IsOptimisticCircuit (qftBitRev n) C.toCircuit ε ∧
      C.ArityBounded 2 ∧
      C.LocalityRange 1 ∧
      (C.depth : ℝ) ≤ 20 * (28 + 4 * Real.logb 2 (max 1 ((n : ℝ) / ε))) ∧
      (C.gateCount : ℝ) ≤
        10 * (n : ℝ) * (2 * (28 + 4 * Real.logb 2 (max 1 ((n : ℝ) / ε))) + 1) := by
  let m := oqftBlockSize n ε
  have hm1 : 1 ≤ m := oqftBlockSize_pos n ε
  have hlog := oqftBlockSize_le_log (n := n) hε
  refine ⟨optimisticQftNN1DCircuit n m, optimisticQftNN1D_isOptimistic hε,
    arityBounded_optimisticQftNN1DCircuit n m, localityRange_optimisticQftNN1DCircuit n m,
    ?_, ?_⟩
  · have hd : ((optimisticQftNN1DCircuit n m).depth : ℝ) ≤ 20 * (m : ℝ) := by
      exact_mod_cast depth_optimisticQftNN1DCircuit_le (n := n) hm1
    linarith
  · have hg : ((optimisticQftNN1DCircuit n m).gateCount : ℝ) ≤
        10 * (n : ℝ) * (2 * (m : ℝ) + 1) := by
      exact_mod_cast gateCount_optimisticQftNN1DCircuit_le (n := n) hm1
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

end Theorem3

end Papers.arxiv_2505_00701
