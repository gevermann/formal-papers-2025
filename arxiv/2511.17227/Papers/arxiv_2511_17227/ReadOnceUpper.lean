module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.QuantumComm
public import Papers.arxiv_2511_17227.ReadOnceWalk
import Papers.arxiv_2511_17227.ReadOnceProtocol
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `[BCW98]` Quantum Communication Upper Bound for Read-Once Formulas

Tracks the quantum state of `walkProtocol` from `Papers.arxiv_2511_17227.ReadOnceProtocol`
through all `T - 1` walk blocks and final Householder readout, proving the upper-bound half of
**Corollary 5.3 (`coro:for_readonce`)** in `contents/hybrid.tex:66-78`: for `n ≥ 2` and
`b ≥ 20 log₂ n`, every `n`-variable read-once formula `F` admits a `0`-classical-bit,
`q ≤ 150 √n · b`-qubit hybrid protocol computing `F.evalSign ∘ G^n` with error `0.1`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix

/-! ### State evolution and readout analysis of `walkProtocol` -/

private noncomputable def mkWalkState {n b T : ℕ} (hT : 0 < T)
    (x y : Fin n → BitString b) (amp : Fin T → Fin (n + 1) → ℂ)
    (buf : Fin T → Fin (n + 1) → BitString (walkMsgLen n b))
    (ch : Fin T → Fin (n + 1) → Bool) :
    ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool ×
      ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) → ℂ :=
  fun ((x', wA), c, (y', wB)) =>
    let pA := (walkWorkEquiv n b T).symm wA
    let pB := (walkWorkEquiv n b T).symm wB
    if x' = x ∧ pA.2.2 = (fun _ => false) ∧ c = ch pA.1 pA.2.1 ∧
        y' = y ∧ pB = (⟨0, hT⟩, 0, buf pA.1 pA.2.1) then
      amp pA.1 pA.2.1
    else 0

private def walkPrefixMask {M : ℕ} (m : ℕ) (v : BitString M) : BitString M :=
  fun j => if j.1 < m then v j else false

private def walkSuffixMask {M : ℕ} (m : ℕ) (v : BitString M) : BitString M :=
  fun j => if m ≤ j.1 then v j else false

private noncomputable def walkStepAmp {n b T : ℕ} (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x y : Fin n → BitString b)
    (s : ℕ) (k : Fin T) (idx : Fin (n + 1)) : ℂ :=
  let z := ipGadgetAll x y
  let RB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Fin.cases 1 fun i => if xor (z i) (pol i) then 1 else -1)
  let e0 : Fin (n + 1) → ℝ := fun j => if j = 0 then 1 else 0
  ((1 / √(T : ℝ) * (((RA * RB) ^ (min s k.1)) *ᵥ e0) idx : ℝ) : ℂ)

private theorem walkProtocol_stateAfter_two {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) :
    (walkProtocol hT pol RA hRA).stateAfter x y 2 (by rw [walkRounds_eq]; omega) =
      mkWalkState hT x y (walkStepAmp pol RA x y 0) (fun _ _ => (fun _ => false))
        (fun _ _ => false) := by
  classical
  have hr1 : (walkProtocol hT pol RA hRA).stateAfter x y 1 (by rw [walkRounds_eq]; omega) =
      mkWalkState hT x y (walkStepAmp pol RA x y 0) (fun _ _ => (fun _ => false))
        (fun _ _ => false) := by
    rw [walkProtocol_stateAfter_alice hT pol RA hRA x y _ (by omega) _
      (walkProtocol_stateAfter_zero hT pol RA hRA x y), walkAliceRound_zero hT RA _]
    funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
    rcases heA : (walkWorkEquiv n b T).symm wA with ⟨kA, idxA, bufA⟩
    rcases heB : (walkWorkEquiv n b T).symm wB with ⟨kB, idxB, bufB⟩
    simp only [QuantumProtocol.applyAlice_apply, walkAliceHT_apply, mkWalkState, heA, heB]
    by_cases hcond : x' = x ∧ bufA = (fun _ => false) ∧ c = false ∧ y' = y ∧
        (kB, idxB, bufB) = (⟨0, hT⟩, 0, (fun _ => false))
    · rcases hcond with ⟨rfl, rfl, rfl, rfl, hB⟩
      simp only [hB, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (x', walkWorkEquiv n b T (⟨0, hT⟩, idxA, (fun _ => false)))]
      · rw [Finset.sum_eq_single false]
        · simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte]
          by_cases hidx0 : idxA = 0
          · subst hidx0
            have hwB : wB = walkWorkEquiv n b T (⟨0, hT⟩, 0, (fun _ => false)) :=
              (walkWorkEquiv n b T).symm.injective (by simp [heB, hB])
            rw [hwB]
            simp only [and_self, ↓reduceIte, mul_one, walkStepAmp, Nat.zero_min, pow_zero,
              Matrix.one_mulVec, Matrix.map_apply, uniformHouseholderMat_zero_col]
          · have hwne : walkWorkEquiv n b T (⟨0, hT⟩, idxA, (fun _ => false)) ≠ wB := by
              intro h
              have := congrArg (walkWorkEquiv n b T).symm h
              simp only [Equiv.symm_apply_apply, heB, hB, Prod.mk.injEq] at this
              exact hidx0 this.2.1
            simp [hwne, walkStepAmp, hidx0]
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun c' _ => by
          by_cases h1 : x' = a'.1 ∧ (idxA, (fun _ => false)) =
              ((walkWorkEquiv n b T).symm a'.2).2 ∧ false = c'
          · by_cases h2 : a'.2 = wB ∧ wB = walkWorkEquiv n b T (⟨0, hT⟩, 0, (fun _ => false))
            · exfalso; apply ha'
              rcases h1 with ⟨rfl, htail, -⟩
              have hw : (walkWorkEquiv n b T).symm a'.2 = (⟨0, hT⟩, idxA, (fun _ => false)) := by
                rw [h2.1, heB, hB] at htail ⊢; exact Prod.ext rfl htail.symm
              exact Prod.ext rfl ((walkWorkEquiv n b T).symm.injective (by simp [hw]))
            · have hzero : (if a'.1 = x' ∧ True ∧ a'.2 = wB ∧ c' = false then
                  if a'.2 = walkWorkEquiv n b T (⟨0, hT⟩, 0, (fun _ => false)) then (1 : ℂ) else 0
                else 0) = 0 := by
                split_ifs with ha hb
                · exact (h2 ⟨ha.2.2.1, ha.2.2.1 ▸ hb⟩).elim
                · rfl
                · rfl
              rw [hzero, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun c' _ => ?_
      by_cases h1 : x' = a'.1 ∧ (idxA, bufA) = ((walkWorkEquiv n b T).symm a'.2).2 ∧ c = c'
      · by_cases h2 : a'.1 = x ∧ y' = y ∧ a'.2 = wB ∧ c' = false ∧
            wB = walkWorkEquiv n b T (⟨0, hT⟩, 0, (fun _ => false))
        · exfalso; apply hcond
          rcases h1 with ⟨rfl, htail, rfl⟩
          rcases h2 with ⟨rfl, rfl, rfl, rfl, hwB⟩
          rw [hwB, Equiv.symm_apply_apply] at heB htail
          exact ⟨rfl, (Prod.mk.inj htail).2, rfl, rfl, heB.symm⟩
        · have hzero : (if a'.1 = x ∧ y' = y ∧ a'.2 = wB ∧ c' = false then
              if a'.2 = walkWorkEquiv n b T (⟨0, hT⟩, 0, (fun _ => false)) then (1 : ℂ) else 0
            else 0) = 0 := by
            split_ifs with ha hb
            · exact (h2 ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, ha.2.2.1 ▸ hb⟩).elim
            · rfl
            · rfl
          rw [hzero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  rw [walkProtocol_stateAfter_bob hT pol RA hRA x y _ (by omega) _ hr1,
    walkBobRound_one pol _, applyBob_one]

private theorem walkProtocol_send {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) {s : ℕ} (hs : s + 1 ≤ T - 1)
    (hbase : (walkProtocol hT pol RA hRA).stateAfter x y (2 + s * walkBlockLen n b)
      (by have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
          have := walk_block_lt (n := n) (b := b) (T := T) hs (by omega : 0 < walkBlockLen n b)
          rw [walkRounds_eq]; omega) =
      mkWalkState hT x y (walkStepAmp pol RA x y s) (fun _ _ => (fun _ => false))
        (fun _ _ => false)) :
    ∀ (m : ℕ) (hm : m ≤ walkMsgLen n b),
      (walkProtocol hT pol RA hRA).stateAfter x y (2 + s * walkBlockLen n b + 2 * m)
        (by have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
            have := walk_block_lt (T := T) hs (by omega : 2 * m < walkBlockLen n b)
            rw [walkRounds_eq]; omega) =
        mkWalkState hT x y (walkStepAmp pol RA x y s)
          (fun k idx => walkPrefixMask m (walkPackMsg s x k idx)) (fun _ _ => false) := by
  classical
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : (fun (k : Fin T) idx => walkPrefixMask 0 (walkPackMsg s x k idx)) =
        fun _ _ => (fun _ => false) := by
      funext k idx j; simp [walkPrefixMask]
    simpa [h0] using hbase
  | succ m ihm =>
    intro hm
    have hmlt : m < walkMsgLen n b := by omega
    have hlt1 := walk_block_lt (T := T) hs (by omega : 2 * m < walkBlockLen n b)
    have hlt2 := walk_block_lt (T := T) hs (by omega : 2 * m + 1 < walkBlockLen n b)
    have hr1 : (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 2 * m + 1) (by rw [walkRounds_eq]; omega) =
        mkWalkState hT x y (walkStepAmp pol RA x y s)
          (fun k idx => walkPrefixMask m (walkPackMsg s x k idx))
          (fun k idx => walkPackMsg s x k idx ⟨m, hmlt⟩) := by
      have hpar : (2 + s * walkBlockLen n b + 2 * m) % 2 = 0 := by
        have := walkBlockLen_mul_mod_two n b s; omega
      rw [walkProtocol_stateAfter_alice hT pol RA hRA x y _ hpar _ (ihm (by omega)),
        walkAliceRound_send hT RA hs hmlt _]
      funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
      rw [applyAlice_perm (walkAliceXorBit s ⟨m, hmlt⟩)]
      simp only [walkAliceXorBit_symm_apply, mkWalkState]
      have hbool (b₁ b₂ : Bool) : (xor b₁ b₂ = false) ↔ b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> decide
      by_cases hx' : x' = x
      · subst hx'; simp only [true_and, hbool]
      · simp [hx']
    rw [stateAfter_congr (walkProtocol hT pol RA hRA) x y
      (show 2 + s * walkBlockLen n b + 2 * (m + 1) =
        2 + s * walkBlockLen n b + 2 * m + 1 + 1 by omega) _
      (by rw [walkRounds_eq]; omega)]
    have hpar : (2 + s * walkBlockLen n b + 2 * m + 1) % 2 ≠ 0 := by
      have := walkBlockLen_mul_mod_two n b s; omega
    rw [walkProtocol_stateAfter_bob hT pol RA hRA x y _ hpar _ hr1,
      walkBobRound_send pol hs hmlt _]
    funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
    rw [applyBob_perm (walkBobSwapBit ⟨m, hmlt⟩)]
    simp only [walkBobSwapBit_symm_apply, mkWalkState, Equiv.symm_apply_apply]
    have hbuf_iff (k : Fin T) (idx : Fin (n + 1)) (bufB : BitString (walkMsgLen n b)) :
        (bufB ⟨m, hmlt⟩ = walkPackMsg s x k idx ⟨m, hmlt⟩ ∧
          Function.update bufB ⟨m, hmlt⟩ c = walkPrefixMask m (walkPackMsg s x k idx)) ↔
        (c = false ∧ bufB = walkPrefixMask (m + 1) (walkPackMsg s x k idx)) := by
      constructor
      · rintro ⟨hm_eq, hupd⟩
        have hc : c = false := by
          have := congrFun hupd ⟨m, hmlt⟩; simpa [walkPrefixMask] using this
        refine ⟨hc, funext fun j => ?_⟩
        by_cases hj : j = ⟨m, hmlt⟩
        · subst hj; simpa [walkPrefixMask] using hm_eq
        · have := congrFun hupd j
          simp only [Function.update_of_ne hj, walkPrefixMask] at this ⊢
          have hlt_iff : j.1 < m ↔ j.1 < m + 1 := by
            have hne : j.1 ≠ m := fun h => hj (Fin.ext h); omega
          simpa [hlt_iff] using this
      · rintro ⟨rfl, rfl⟩
        refine ⟨by simp [walkPrefixMask], funext fun j => ?_⟩
        by_cases hj : j = ⟨m, hmlt⟩
        · subst hj; simp [walkPrefixMask]
        · have hne : j.1 ≠ m := fun h => hj (Fin.ext h)
          have hlt_iff : j.1 < m + 1 ↔ j.1 < m := by omega
          simp [Function.update_of_ne hj, walkPrefixMask, hlt_iff]
    by_cases hx' : x' = x ∧ ((walkWorkEquiv n b T).symm wA).2.2 = (fun _ => false) ∧ y' = y ∧
        ((walkWorkEquiv n b T).symm wB).1 = ⟨0, hT⟩ ∧ ((walkWorkEquiv n b T).symm wB).2.1 = 0
    · rcases hx' with ⟨hx'eq, hbufA, hy'eq, hkB, hidxB⟩
      simp only [hx'eq, hy'eq, hbufA, true_and]
      have hB_eq : (((walkWorkEquiv n b T).symm wB).1, ((walkWorkEquiv n b T).symm wB).2.1,
            Function.update ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ c) =
          (⟨0, hT⟩, 0, walkPrefixMask m
            (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
              ((walkWorkEquiv n b T).symm wA).2.1)) ↔
          Function.update ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ c =
            walkPrefixMask m
              (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                ((walkWorkEquiv n b T).symm wA).2.1) := by simp [hkB, hidxB]
      have hB_eq2 : (walkWorkEquiv n b T).symm wB =
          (⟨0, hT⟩, 0, walkPrefixMask (m + 1)
            (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
              ((walkWorkEquiv n b T).symm wA).2.1)) ↔
          ((walkWorkEquiv n b T).symm wB).2.2 =
            walkPrefixMask (m + 1)
              (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                ((walkWorkEquiv n b T).symm wA).2.1) := by
        rw [Prod.ext_iff, Prod.ext_iff]; simp [hkB, hidxB]
      simp only [hB_eq, hB_eq2]
      have := hbuf_iff ((walkWorkEquiv n b T).symm wA).1 ((walkWorkEquiv n b T).symm wA).2.1
        ((walkWorkEquiv n b T).symm wB).2.2
      split_ifs with h1 h2 h3
      · rfl
      · exact (h2 (this.mp h1)).elim
      · exact (h1 (this.mpr h3)).elim
      · rfl
    · have h1 : ¬(x' = x ∧ ((walkWorkEquiv n b T).symm wA).2.2 = (fun _ => false) ∧
          ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ =
            walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
              ((walkWorkEquiv n b T).symm wA).2.1 ⟨m, hmlt⟩ ∧
          y' = y ∧ (((walkWorkEquiv n b T).symm wB).1, ((walkWorkEquiv n b T).symm wB).2.1,
            Function.update ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ c) =
          (⟨0, hT⟩, 0, walkPrefixMask m
            (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
              ((walkWorkEquiv n b T).symm wA).2.1))) := by
        rintro ⟨rfl, h2, -, rfl, h5⟩
        exact hx' ⟨rfl, h2, rfl, (Prod.mk.inj h5).1, (Prod.mk.inj (Prod.mk.inj h5).2).1⟩
      have h2 : ¬(x' = x ∧ ((walkWorkEquiv n b T).symm wA).2.2 = (fun _ => false) ∧ c = false ∧
          y' = y ∧ (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0,
            walkPrefixMask (m + 1)
              (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                ((walkWorkEquiv n b T).symm wA).2.1))) := by
        rintro ⟨rfl, h2, -, rfl, h5⟩
        exact hx' ⟨rfl, h2, rfl, by rw [h5], by rw [h5]⟩
      split_ifs <;> first | rfl | exact (h1 ‹_›).elim

private theorem walkProtocol_uncomp {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) {s : ℕ} (hs : s + 1 ≤ T - 1)
    (amp : Fin T → Fin (n + 1) → ℂ)
    (hphased : (walkProtocol hT pol RA hRA).stateAfter x y
      (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3)
      (by have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
          have := walk_block_lt (T := T) hs (by omega : 2 * walkMsgLen n b + 3 < walkBlockLen n b)
          rw [walkRounds_eq]; omega) =
      mkWalkState hT x y amp (fun k idx => walkPackMsg s x k idx) (fun _ _ => false)) :
    ∀ (m : ℕ) (hm : m ≤ walkMsgLen n b),
      (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m)
        (by have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
            have := walk_block_lt (T := T) hs
              (by omega : 2 * walkMsgLen n b + 3 + 2 * m < walkBlockLen n b)
            rw [walkRounds_eq]; omega) =
        mkWalkState hT x y amp
          (fun k idx => walkSuffixMask m (walkPackMsg s x k idx)) (fun _ _ => false) := by
  classical
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : (fun (k : Fin T) idx => walkSuffixMask 0 (walkPackMsg s x k idx)) =
        fun k idx => walkPackMsg s x k idx := by
      funext k idx j; simp [walkSuffixMask]
    simpa [h0] using hphased
  | succ m ihm =>
    intro hm
    have hmlt : m < walkMsgLen n b := by omega
    have hlt1 := walk_block_lt (T := T) hs
      (by omega : 2 * walkMsgLen n b + 3 + 2 * m < walkBlockLen n b)
    have hlt2 := walk_block_lt (T := T) hs
      (by omega : 2 * walkMsgLen n b + 4 + 2 * m < walkBlockLen n b)
    have hr1 : (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1)
        (by rw [walkRounds_eq]; omega) =
        mkWalkState hT x y amp
          (fun k idx => walkSuffixMask (m + 1) (walkPackMsg s x k idx))
          (fun k idx => walkPackMsg s x k idx ⟨m, hmlt⟩) := by
      have hpar : (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m) % 2 ≠ 0 := by
        have := walkBlockLen_mul_mod_two n b s; omega
      rw [walkProtocol_stateAfter_bob hT pol RA hRA x y _ hpar _ (ihm (by omega)),
        walkBobRound_uncomp pol hs hmlt _]
      funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
      rw [applyBob_perm (walkBobSwapBit ⟨m, hmlt⟩)]
      simp only [walkBobSwapBit_symm_apply, mkWalkState, Equiv.symm_apply_apply]
      have hbuf_iff (k : Fin T) (idx : Fin (n + 1)) (bufB : BitString (walkMsgLen n b)) :
          (bufB ⟨m, hmlt⟩ = false ∧
            Function.update bufB ⟨m, hmlt⟩ c = walkSuffixMask m (walkPackMsg s x k idx)) ↔
          (c = walkPackMsg s x k idx ⟨m, hmlt⟩ ∧
            bufB = walkSuffixMask (m + 1) (walkPackMsg s x k idx)) := by
        constructor
        · rintro ⟨hm_eq, hupd⟩
          have hc : c = walkPackMsg s x k idx ⟨m, hmlt⟩ := by
            have := congrFun hupd ⟨m, hmlt⟩; simpa [walkSuffixMask] using this
          refine ⟨hc, funext fun j => ?_⟩
          by_cases hj : j = ⟨m, hmlt⟩
          · subst hj; simpa [walkSuffixMask] using hm_eq
          · have := congrFun hupd j
            simp only [Function.update_of_ne hj, walkSuffixMask] at this ⊢
            have hle_iff : m ≤ j.1 ↔ m + 1 ≤ j.1 := by
              have hne : j.1 ≠ m := fun h => hj (Fin.ext h); omega
            simpa [hle_iff] using this
        · rintro ⟨rfl, rfl⟩
          refine ⟨by simp [walkSuffixMask], funext fun j => ?_⟩
          by_cases hj : j = ⟨m, hmlt⟩
          · subst hj; simp [walkSuffixMask]
          · have hne : j.1 ≠ m := fun h => hj (Fin.ext h)
            have hle_iff : m + 1 ≤ j.1 ↔ m ≤ j.1 := by omega
            simp [Function.update_of_ne hj, walkSuffixMask, hle_iff]
      by_cases hx' : x' = x ∧ ((walkWorkEquiv n b T).symm wA).2.2 = (fun _ => false) ∧ y' = y ∧
          ((walkWorkEquiv n b T).symm wB).1 = ⟨0, hT⟩ ∧ ((walkWorkEquiv n b T).symm wB).2.1 = 0
      · rcases hx' with ⟨hx'eq, hbufA, hy'eq, hkB, hidxB⟩
        simp only [hx'eq, hy'eq, hbufA, true_and]
        have hB1 : (((walkWorkEquiv n b T).symm wB).1, ((walkWorkEquiv n b T).symm wB).2.1,
              Function.update ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ c) =
            (⟨0, hT⟩, 0, walkSuffixMask m
              (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                ((walkWorkEquiv n b T).symm wA).2.1)) ↔
            Function.update ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ c =
              walkSuffixMask m
                (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                  ((walkWorkEquiv n b T).symm wA).2.1) := by simp [hkB, hidxB]
        have hB2 : (walkWorkEquiv n b T).symm wB =
            (⟨0, hT⟩, 0, walkSuffixMask (m + 1)
              (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                ((walkWorkEquiv n b T).symm wA).2.1)) ↔
            ((walkWorkEquiv n b T).symm wB).2.2 =
              walkSuffixMask (m + 1)
                (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                  ((walkWorkEquiv n b T).symm wA).2.1) := by
          rw [Prod.ext_iff, Prod.ext_iff]; simp [hkB, hidxB]
        simp only [hB1, hB2]
        have := hbuf_iff ((walkWorkEquiv n b T).symm wA).1 ((walkWorkEquiv n b T).symm wA).2.1
          ((walkWorkEquiv n b T).symm wB).2.2
        split_ifs with h1 h2 h3
        · rfl
        · exact (h2 (this.mp h1)).elim
        · exact (h1 (this.mpr h3)).elim
        · rfl
      · have h1 : ¬(x' = x ∧ ((walkWorkEquiv n b T).symm wA).2.2 = (fun _ => false) ∧
            ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ = false ∧ y' = y ∧
            (((walkWorkEquiv n b T).symm wB).1, ((walkWorkEquiv n b T).symm wB).2.1,
              Function.update ((walkWorkEquiv n b T).symm wB).2.2 ⟨m, hmlt⟩ c) =
            (⟨0, hT⟩, 0, walkSuffixMask m
              (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                ((walkWorkEquiv n b T).symm wA).2.1))) := by
          rintro ⟨rfl, h2, -, rfl, h5⟩
          exact hx' ⟨rfl, h2, rfl, (Prod.mk.inj h5).1, (Prod.mk.inj (Prod.mk.inj h5).2).1⟩
        have h2 : ¬(x' = x ∧ ((walkWorkEquiv n b T).symm wA).2.2 = (fun _ => false) ∧
            c = walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
              ((walkWorkEquiv n b T).symm wA).2.1 ⟨m, hmlt⟩ ∧ y' = y ∧
            (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0, walkSuffixMask (m + 1)
              (walkPackMsg s x ((walkWorkEquiv n b T).symm wA).1
                ((walkWorkEquiv n b T).symm wA).2.1))) := by
          rintro ⟨rfl, h2, -, rfl, h5⟩
          exact hx' ⟨rfl, h2, rfl, by rw [h5], by rw [h5]⟩
        split_ifs <;> first | rfl | exact (h1 ‹_›).elim
    rw [stateAfter_congr (walkProtocol hT pol RA hRA) x y
      (show 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * (m + 1) =
        2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 + 1 by omega) _
      (by rw [walkRounds_eq]; omega)]
    have hpar : (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1) % 2 = 0 := by
      have := walkBlockLen_mul_mod_two n b s; omega
    rw [walkProtocol_stateAfter_alice hT pol RA hRA x y _ hpar _ hr1,
      walkAliceRound_uncomp hT RA hs hmlt _]
    funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
    rw [applyAlice_perm (walkAliceXorBit s ⟨m, hmlt⟩)]
    simp only [walkAliceXorBit_symm_apply, mkWalkState]
    have hbool (b₁ b₂ : Bool) : (xor b₁ b₂ = b₂) ↔ b₁ = false := by
      cases b₁ <;> cases b₂ <;> decide
    by_cases hx' : x' = x
    · subst hx'; simp only [true_and, hbool]
    · simp [hx']

private theorem walkProtocol_stateAfter_blocks {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) :
    ∀ (s : ℕ) (hs : s ≤ T - 1),
      (walkProtocol hT pol RA hRA).stateAfter x y (2 + s * walkBlockLen n b)
        (by rw [walkRounds_eq]
            have : s * walkBlockLen n b ≤ (T - 1) * walkBlockLen n b :=
              Nat.mul_le_mul_right _ hs
            omega) =
        mkWalkState hT x y (walkStepAmp pol RA x y s) (fun _ _ => (fun _ => false))
          (fun _ _ => false) := by
  classical
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  intro s
  induction s with
  | zero =>
    intro _
    rw [stateAfter_congr (walkProtocol hT pol RA hRA) x y (by simp : 2 + 0 * walkBlockLen n b = 2)
      _ (by rw [walkRounds_eq]; omega)]
    exact walkProtocol_stateAfter_two hT pol RA hRA x y
  | succ s ih =>
    intro hs
    have hlt_all (off : ℕ) (hoff : off < walkBlockLen n b) :
        2 + s * walkBlockLen n b + off < 2 + (T - 1) * walkBlockLen n b :=
      walk_block_lt hs hoff
    have hbase := ih (by omega)
    -- Sub-phase 1: Alice sends `packMsg s` to Bob.
    have hsent : (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 2 * walkMsgLen n b)
        (by have := hlt_all (2 * walkMsgLen n b) (by omega); rw [walkRounds_eq]; omega) =
        mkWalkState hT x y (walkStepAmp pol RA x y s)
          (fun k idx => walkPackMsg s x k idx) (fun _ _ => false) := by
      have hfull : (fun (k : Fin T) idx =>
            walkPrefixMask (walkMsgLen n b) (walkPackMsg s x k idx)) =
          fun k idx => walkPackMsg s x k idx := by
        funext k idx j; simp [walkPrefixMask, j.2]
      simpa [hfull] using walkProtocol_send hT pol RA hRA x y hs hbase (walkMsgLen n b) le_rfl
    -- Sub-phase 2: Bob applies `walkBobPhaseMat`.
    let phasedAmp (k : Fin T) (idx : Fin (n + 1)) : ℂ :=
      walkBobPhase pol y (walkPackMsg s x k idx) * walkStepAmp pol RA x y s k idx
    have hphased : (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3)
        (by have := hlt_all (2 * walkMsgLen n b + 3) (by omega); rw [walkRounds_eq]; omega) =
        mkWalkState hT x y phasedAmp (fun k idx => walkPackMsg s x k idx) (fun _ _ => false) := by
      have hstepA1 : (walkProtocol hT pol RA hRA).stateAfter x y
          (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 1)
          (by have := hlt_all (2 * walkMsgLen n b + 1) (by omega); rw [walkRounds_eq]; omega) =
          mkWalkState hT x y (walkStepAmp pol RA x y s)
            (fun k idx => walkPackMsg s x k idx) (fun _ _ => false) := by
        have hpar : (2 + s * walkBlockLen n b + 2 * walkMsgLen n b) % 2 = 0 := by
          have := walkBlockLen_mul_mod_two n b s; omega
        rw [walkProtocol_stateAfter_alice hT pol RA hRA x y _ hpar _ hsent,
          walkAliceRound_idle hT RA hs (Or.inl rfl) _, applyAlice_one]
      have hstepB : (walkProtocol hT pol RA hRA).stateAfter x y
          (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 2)
          (by have := hlt_all (2 * walkMsgLen n b + 2) (by omega); rw [walkRounds_eq]; omega) =
          mkWalkState hT x y phasedAmp (fun k idx => walkPackMsg s x k idx)
            (fun _ _ => false) := by
        have hpar : (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 1) % 2 ≠ 0 := by
          have := walkBlockLen_mul_mod_two n b s; omega
        rw [walkProtocol_stateAfter_bob hT pol RA hRA x y _ hpar _ hstepA1]
        have hbob : walkBobRound (b := b) (T := T) pol
            ⟨2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 1,
              by have := hlt_all (2 * walkMsgLen n b + 1) (by omega)
                 rw [walkRounds_eq]; omega⟩ = walkBobPhaseMat pol := by
          have hfin : (⟨2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 1,
                by have := hlt_all (2 * walkMsgLen n b + 1) (by omega)
                   rw [walkRounds_eq]; omega⟩ : Fin (walkRounds n b T)) =
              ⟨2 + s * walkBlockLen n b + (2 * walkMsgLen n b + 1),
                by have := hlt_all (2 * walkMsgLen n b + 1) (by omega)
                   rw [walkRounds_eq]; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin, walkBobRound_phase pol hs]
        rw [hbob]
        funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
        simp only [QuantumProtocol.applyBob_apply, walkBobPhaseMat_apply, ite_mul, zero_mul]
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single (y', wB)]
          · simp only [↓reduceIte, mkWalkState, phasedAmp]
            split_ifs with h
            · rcases h with ⟨rfl, -, -, rfl, hB'⟩; rw [hB']
            · rw [mul_zero]
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpar : (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 2) % 2 = 0 := by
        have := walkBlockLen_mul_mod_two n b s; omega
      rw [walkProtocol_stateAfter_alice hT pol RA hRA x y _ hpar _ hstepB]
      have hal : walkAliceRound (b := b) hT RA
          ⟨2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 2,
            by have := hlt_all (2 * walkMsgLen n b + 2) (by omega)
               rw [walkRounds_eq]; omega⟩ = 1 := by
        have hfin : (⟨2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 2,
              by have := hlt_all (2 * walkMsgLen n b + 2) (by omega)
                 rw [walkRounds_eq]; omega⟩ : Fin (walkRounds n b T)) =
            ⟨2 + s * walkBlockLen n b + (2 * walkMsgLen n b + 2),
              by have := hlt_all (2 * walkMsgLen n b + 2) (by omega)
                 rw [walkRounds_eq]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, walkAliceRound_idle hT RA hs (Or.inr rfl)]
      rw [hal, applyAlice_one]
    -- Sub-phase 3: uncompute Bob's buffer.
    have hcleared : (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 3)
        (by have := hlt_all (4 * walkMsgLen n b + 3) (by omega); rw [walkRounds_eq]; omega) =
        mkWalkState hT x y phasedAmp (fun _ _ => (fun _ => false)) (fun _ _ => false) := by
      have hM : (fun (k : Fin T) idx => walkSuffixMask (walkMsgLen n b) (walkPackMsg s x k idx)) =
          fun _ _ => (fun _ => false) := by
        funext k idx j; simp [walkSuffixMask, not_le.mpr j.2]
      rw [stateAfter_congr (walkProtocol hT pol RA hRA) x y
        (show 2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 3 =
          2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * walkMsgLen n b by omega) _
        (by have := hlt_all (4 * walkMsgLen n b + 3) (by omega); rw [walkRounds_eq]; omega)]
      simpa [hM] using
        walkProtocol_uncomp hT pol RA hRA x y hs phasedAmp hphased (walkMsgLen n b) le_rfl
    -- Sub-phase 4: Alice applies controlled `RA`.
    have hstepB1 : (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 4)
        (by have := hlt_all (4 * walkMsgLen n b + 4) (by omega); rw [walkRounds_eq]; omega) =
        mkWalkState hT x y phasedAmp (fun _ _ => (fun _ => false)) (fun _ _ => false) := by
      have hpar : (2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 3) % 2 ≠ 0 := by
        have := walkBlockLen_mul_mod_two n b s; omega
      rw [walkProtocol_stateAfter_bob hT pol RA hRA x y _ hpar _ hcleared]
      have hbob : walkBobRound (b := b) (T := T) pol
          ⟨2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 3,
            by have := hlt_all (4 * walkMsgLen n b + 3) (by omega)
               rw [walkRounds_eq]; omega⟩ = 1 := by
        have hfin : (⟨2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 3,
              by have := hlt_all (4 * walkMsgLen n b + 3) (by omega)
                 rw [walkRounds_eq]; omega⟩ : Fin (walkRounds n b T)) =
            ⟨2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 3),
              by have := hlt_all (4 * walkMsgLen n b + 3) (by omega)
                 rw [walkRounds_eq]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, walkBobRound_idle pol hs (Or.inl rfl)]
      rw [hbob, applyBob_one]
    have hstepA2 : (walkProtocol hT pol RA hRA).stateAfter x y
        (2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 5)
        (by have := hlt_all (4 * walkMsgLen n b + 5) (by omega); rw [walkRounds_eq]; omega) =
        mkWalkState hT x y (walkStepAmp pol RA x y (s + 1)) (fun _ _ => (fun _ => false))
          (fun _ _ => false) := by
      have hpar : (2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 4) % 2 = 0 := by
        have := walkBlockLen_mul_mod_two n b s; omega
      rw [walkProtocol_stateAfter_alice hT pol RA hRA x y _ hpar _ hstepB1]
      have hal : walkAliceRound (b := b) hT RA
          ⟨2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 4,
            by have := hlt_all (4 * walkMsgLen n b + 4) (by omega)
               rw [walkRounds_eq]; omega⟩ = walkAliceCtrlRA RA s := by
        have hfin : (⟨2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 4,
              by have := hlt_all (4 * walkMsgLen n b + 4) (by omega)
                 rw [walkRounds_eq]; omega⟩ : Fin (walkRounds n b T)) =
            ⟨2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 4),
              by have := hlt_all (4 * walkMsgLen n b + 4) (by omega)
                 rw [walkRounds_eq]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, walkAliceRound_ctrlRA hT RA hs]
      rw [hal]
      funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
      rcases heA : (walkWorkEquiv n b T).symm wA with ⟨kA, idxA, bufA⟩
      simp only [QuantumProtocol.applyAlice_apply, walkAliceCtrlRA_apply, mkWalkState, heA]
      by_cases hcond : x' = x ∧ bufA = (fun _ => false) ∧ c = false ∧ y' = y ∧
          (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0, (fun _ => false))
      · rcases hcond with ⟨rfl, rfl, rfl, rfl, hB'⟩
        simp only [hB', and_self, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
        · rw [← Fintype.sum_equiv (walkWorkEquiv n b T) _ _ (fun _ => rfl), Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single kA]
          · simp only [Equiv.symm_apply_apply, true_and, and_true, Matrix.map_apply]
            have hinner (idx' : Fin (n + 1)) :
                (∑ buf' : BitString (walkMsgLen n b), ∑ c' : Bool,
                  (if (fun _ => false) = buf' ∧ false = c' then
                    (if s < kA.1 then (RA idxA idx' : ℂ)
                     else if idxA = idx' then 1 else 0) else 0) *
                  (if buf' = (fun _ => false) ∧ c' = false then phasedAmp kA idx' else 0)) =
                (if s < kA.1 then (RA idxA idx' : ℂ)
                 else if idxA = idx' then 1 else 0) * phasedAmp kA idx' := by
              rw [Finset.sum_eq_single ((fun _ => false))]
              · rw [Finset.sum_eq_single false]
                · simp
                · intro c' _ hc'; simp [Ne.symm hc']
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl fun idx' _ => hinner idx']
            by_cases hsk : s < kA.1
            · simp only [hsk, ↓reduceIte, phasedAmp, walkBobPhase_packMsg, walkStepAmp,
                show min s kA.1 = s by omega, show min (s + 1) kA.1 = s + 1 by omega]
              have hmv (d : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
                  (((RA * Matrix.diagonal d) ^ (s + 1)) *ᵥ v) idxA =
                    ∑ idx' : Fin (n + 1), RA idxA idx' *
                      (d idx' * (((RA * Matrix.diagonal d) ^ s) *ᵥ v) idx') := by
                rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                change ∑ idx', RA idxA idx' *
                  (Matrix.diagonal d *ᵥ (((RA * Matrix.diagonal d) ^ s) *ᵥ v)) idx' = _
                simp only [Matrix.mulVec_diagonal]
              rw [hmv]
              push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun idx' _ => ?_
              simp only [ipGadgetAll_apply]
              refine Fin.cases (by simp; ring) (fun i => ?_) idx'
              cases xor (ipGadget (x' i) (y' i)) (pol i) <;> simp <;> ring
            · simp only [hsk, ↓reduceIte, phasedAmp, walkBobPhase_packMsg, one_mul, walkStepAmp,
                show min (s + 1) kA.1 = min s kA.1 by omega]
              rw [Finset.sum_eq_single idxA]
              · simp
              · intro idx' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          · intro k' _ hk'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [Equiv.symm_apply_apply, Ne.symm hk']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₂ _ hx₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hx₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun c' _ => ?_
        by_cases h1 : x' = a'.1 ∧ kA = ((walkWorkEquiv n b T).symm a'.2).1 ∧
            bufA = ((walkWorkEquiv n b T).symm a'.2).2.2 ∧ c = c'
        · by_cases h2 : a'.1 = x ∧ ((walkWorkEquiv n b T).symm a'.2).2.2 = (fun _ => false) ∧
              c' = false ∧ y' = y ∧
              (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0, (fun _ => false))
          · exfalso; apply hcond
            exact ⟨h1.1.trans h2.1, h1.2.2.1.trans h2.2.1, h1.2.2.2.trans h2.2.2.1,
              h2.2.2.2.1, h2.2.2.2.2⟩
          · simp [h2]
        · simp [h1]
    rw [stateAfter_congr (walkProtocol hT pol RA hRA) x y
      (show 2 + (s + 1) * walkBlockLen n b =
        2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 5 + 1 by
        rw [Nat.add_mul, one_mul]; omega) _
      (by have := hlt_all (4 * walkMsgLen n b + 5) (by omega); rw [walkRounds_eq]; omega)]
    have hpar : (2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 5) % 2 ≠ 0 := by
      have := walkBlockLen_mul_mod_two n b s; omega
    rw [walkProtocol_stateAfter_bob hT pol RA hRA x y _ hpar _ hstepA2]
    have hbob : walkBobRound (b := b) (T := T) pol
        ⟨2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 5,
          by have := hlt_all (4 * walkMsgLen n b + 5) (by omega)
             rw [walkRounds_eq]; omega⟩ = 1 := by
      have hfin : (⟨2 + s * walkBlockLen n b + 4 * walkMsgLen n b + 5,
            by have := hlt_all (4 * walkMsgLen n b + 5) (by omega)
               rw [walkRounds_eq]; omega⟩ : Fin (walkRounds n b T)) =
          ⟨2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 5),
            by have := hlt_all (4 * walkMsgLen n b + 5) (by omega)
               rw [walkRounds_eq]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, walkBobRound_idle pol hs (Or.inr rfl)]
    rw [hbob, applyBob_one]

private theorem walkProtocol_negProb {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) :
    let z := ipGadgetAll x y
    let RB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (Fin.cases 1 fun i => if xor (z i) (pol i) then 1 else -1)
    let e0 : Fin (n + 1) → ℝ := fun idx => if idx = 0 then 1 else 0
    (walkProtocol hT pol RA hRA).negProb x y =
      ∑ idx : Fin (n + 1),
        ((1 / (T : ℝ)) * ∑ k : Fin T, (((RA * RB) ^ k.1) *ᵥ e0) idx) ^ 2 := by
  classical
  intro z RB e0
  have hpre_final : (walkProtocol hT pol RA hRA).stateAfter x y (2 + (T - 1) * walkBlockLen n b)
      (by rw [walkRounds_eq]; omega) =
      mkWalkState hT x y (walkStepAmp pol RA x y (T - 1)) (fun _ _ => (fun _ => false))
        (fun _ _ => false) :=
    walkProtocol_stateAfter_blocks hT pol RA hRA x y (T - 1) le_rfl
  have hfinal : (walkProtocol hT pol RA hRA).finalState x y =
      fun ((x', wA), c, (y', wB)) =>
        let pA := (walkWorkEquiv n b T).symm wA
        if x' = x ∧ pA.2.2 = (fun _ => false) ∧ c = decide (pA.1.1 = 0) ∧
            y' = y ∧ (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0, (fun _ => false)) then
          ∑ k : Fin T, (uniformHouseholderMat hT).map Complex.ofReal pA.1 k *
            walkStepAmp pol RA x y (T - 1) k pA.2.1
        else 0 := by
    rw [QuantumProtocol.finalState_eq]
    rw [stateAfter_congr (walkProtocol hT pol RA hRA) x y
      (show walkRounds n b T = 2 + (T - 1) * walkBlockLen n b + 1 by rw [walkRounds_eq]; omega)
      _ (by rw [walkRounds_eq]; omega)]
    have hpar : (2 + (T - 1) * walkBlockLen n b) % 2 = 0 := by
      have := walkBlockLen_mul_mod_two n b (T - 1); omega
    rw [walkProtocol_stateAfter_alice hT pol RA hRA x y _ hpar _ hpre_final,
      walkAliceRound_final hT RA _, applyAlice_mul]
    have hHT_apply : QuantumProtocol.applyAlice (walkAliceHT hT)
        (mkWalkState hT x y (walkStepAmp pol RA x y (T - 1)) (fun _ _ => (fun _ => false))
          (fun _ _ => false)) =
        fun ((x', wA), c, (y', wB)) =>
          let pA := (walkWorkEquiv n b T).symm wA
          if x' = x ∧ pA.2.2 = (fun _ => false) ∧ c = false ∧
              y' = y ∧ (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0, (fun _ => false)) then
            ∑ k : Fin T, (uniformHouseholderMat hT).map Complex.ofReal pA.1 k *
              walkStepAmp pol RA x y (T - 1) k pA.2.1
          else 0 := by
      funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
      rcases heA : (walkWorkEquiv n b T).symm wA with ⟨kA, idxA, bufA⟩
      simp only [QuantumProtocol.applyAlice_apply, walkAliceHT_apply, mkWalkState, heA]
      by_cases hcond : x' = x ∧ bufA = (fun _ => false) ∧ c = false ∧ y' = y ∧
          (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0, (fun _ => false))
      · rcases hcond with ⟨rfl, rfl, rfl, rfl, hB'⟩
        simp only [hB', and_self, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
        · rw [← Fintype.sum_equiv (walkWorkEquiv n b T) _ _ (fun _ => rfl), Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply, true_and]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (idxA, (fun _ => false))]
          · rw [Finset.sum_eq_single false]
            · simp
            · intro c' _ hc'; simp [Ne.symm hc']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ht]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₂ _ hx₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hx₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun c' _ => ?_
        by_cases h1 : x' = a'.1 ∧ (idxA, bufA) = ((walkWorkEquiv n b T).symm a'.2).2 ∧ c = c'
        · by_cases h2 : a'.1 = x ∧ ((walkWorkEquiv n b T).symm a'.2).2.2 = (fun _ => false) ∧
              c' = false ∧ y' = y ∧
              (walkWorkEquiv n b T).symm wB = (⟨0, hT⟩, 0, (fun _ => false))
          · exfalso; apply hcond
            exact ⟨h1.1.trans h2.1, (Prod.mk.inj h1.2.1).2.trans h2.2.1, h1.2.2.trans h2.2.2.1,
              h2.2.2.2.1, h2.2.2.2.2⟩
          · simp [h2]
        · simp [h1]
    rw [hHT_apply]
    funext ⟨⟨x', wA⟩, c, ⟨y', wB⟩⟩
    rw [applyAlice_perm (walkAliceReadoutPerm n b T)]
    simp only [walkAliceReadoutPerm_symm_apply]
    have hbool (b₁ b₂ : Bool) : (xor b₁ b₂ = false) ↔ b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> decide
    simp only [hbool]
  rw [QuantumProtocol.negProb_eq_sum]
  change (∑ a : (Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T)),
    ∑ b' : (Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T)),
      ‖(walkProtocol hT pol RA hRA).finalState x y (a, true, b')‖ ^ 2) = _
  rw [hfinal]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [← Fintype.sum_equiv (walkWorkEquiv n b T) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, hT⟩]
    · refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.sum_eq_single ((fun _ => false))]
      · rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single (walkWorkEquiv n b T (⟨0, hT⟩, 0, (fun _ => false)))]
          · simp only [Equiv.symm_apply_apply, and_self, decide_true, ↓reduceIte]
            have hval : (∑ k : Fin T, (uniformHouseholderMat hT).map Complex.ofReal ⟨0, hT⟩ k *
                  walkStepAmp pol RA x y (T - 1) k idx) =
                (((1 / (T : ℝ)) * ∑ k : Fin T, (((RA * RB) ^ k.1) *ᵥ e0) idx : ℝ) : ℂ) := by
              push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hmin : min (T - 1) k.1 = k.1 := Nat.min_eq_right (Nat.le_sub_one_of_lt k.2)
              simp only [Matrix.map_apply, uniformHouseholderMat_zero_row, walkStepAmp, hmin]
              push_cast
              rw [← mul_assoc]
              congr 1
              have hsq : (1 / √(T : ℝ)) * (1 / √(T : ℝ)) = 1 / (T : ℝ) := by
                rw [mul_comm, div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg T)]
              simpa using congrArg Complex.ofReal hsq
            rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · intro wB _ hwB
            have : (walkWorkEquiv n b T).symm wB ≠ (⟨0, hT⟩, 0, (fun _ => false)) := fun h =>
              hwB ((walkWorkEquiv n b T).symm.injective (by simpa using h))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro buf _ hbuf; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Equiv.symm_apply_apply, hbuf]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Equiv.symm_apply_apply, hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hx']
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Public quantum and hybrid upper bounds for read-once formulas -/

/-- **Quantum communication upper bound for read-once formulas (`[CKK12]` + `[BCW98]`)**:
For any `n`-variable read-once formula `F` and gadget width `b`, there exists a quantum
communication protocol (equivalently a `0`-classical-bit hybrid protocol) computing
`composedFun F.evalSign` with error `0.1` using
`q = 3 + (⌈15 √n⌉ - 1) * (4 * (1 + ⌈log₂(n + 1)⌉ + b) + 6)` qubits of communication. -/
theorem exists_readOnce_quantum_protocol {n b : ℕ} (F : ReadOnceFormula n) :
    let T := Nat.ceil (15 * √(n : ℝ))
    let M := 1 + Nat.clog 2 (n + 1) + b
    let q := 3 + (T - 1) * (4 * M + 6)
    ∃ P : QuantumProtocol (Fin n → BitString b) (Fin n → BitString b) q,
      P.Computes (composedFun F.evalSign) (1 / 10) := by
  intro T M q
  obtain ⟨pol, RA, hRA_orth, hwalk⟩ := exists_belovs_walk F
  have hn_pos : 0 < n := F.pos
  have hT_pos : 0 < T := by
    have h1 : (0 : ℝ) < 15 * √(n : ℝ) := by positivity
    exact Nat.cast_pos.mp (lt_of_lt_of_le h1 (Nat.le_ceil _))
  refine ⟨walkProtocol hT_pos pol RA hRA_orth, fun x y => ?_⟩
  rw [walkProtocol_negProb hT_pos pol RA hRA_orth x y]
  obtain ⟨hpos, hneg⟩ := hwalk (ipGadgetAll x y)
  constructor
  · intro h1
    have htrue : F.evalBool (ipGadgetAll x y) = true := by
      rw [composedFun_apply, ReadOnceFormula.evalSign_eq] at h1
      cases hb : F.evalBool (ipGadgetAll x y)
      · simp [hb] at h1; norm_num at h1
      · rfl
    linarith [hpos htrue]
  · intro h1
    have hfalse : F.evalBool (ipGadgetAll x y) = false := by
      rw [composedFun_apply, ReadOnceFormula.evalSign_eq] at h1
      cases hb : F.evalBool (ipGadgetAll x y)
      · rfl
      · simp [hb] at h1; norm_num at h1
    exact hneg hfalse

/-- **Hybrid protocol upper bound for read-once formulas**: for `2 ≤ n` and `20 log₂ n ≤ b`,
there exists a hybrid protocol `𝒫(0, q)` with `c = 0` classical bits and
`q ≤ 150 * √n * b` qubits computing `F.evalSign ∘ G^n` with error `0.1`. -/
theorem exists_readOnce_hybrid_upper {n b : ℕ} (hn : 2 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) (F : ReadOnceFormula n) :
    ∃ (q : ℕ) (H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) 0 q),
      (q : ℝ) ≤ 150 * √(n : ℝ) * (b : ℝ) ∧
      H.Computes (composedFun F.evalSign) (1 / 10) := by
  obtain ⟨P, hP⟩ := exists_readOnce_quantum_protocol (b := b) F
  let H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) 0 _ :=
    { classical := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      quantum := fun _ => P }
  refine ⟨_, H, ?_, fun x y => hP x y⟩
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast hn
  have hb_ge20 : (20 : ℝ) ≤ (b : ℝ) := by linarith
  have hL_le : (Nat.clog 2 (n + 1) : ℝ) ≤ (b : ℝ) := by
    have hlog2 : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : n + 1 ≤ n * n := by nlinarith
        exact_mod_cast (by simpa [sq] using this : n + 1 ≤ n ^ 2)
      calc Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
        _ = 2 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; norm_num
    have hclog_le : (Nat.clog 2 (n + 1) : ℝ) ≤ Real.logb 2 ((n + 1 : ℕ) : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (n + 1)) with h0 | hpos
      · have hnn : 0 ≤ Real.logb 2 ((n + 1 : ℕ) : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n + 1))
        rw [h0, Nat.cast_zero]; linarith
      · have hlt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 :=
          Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 1)
        have hltR : (2 : ℝ) ^ ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hlt
        have hloglt := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hltR
        have hcast : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (n + 1) : ℝ) - 1 := by
          rw [Nat.cast_sub hpos]; simp
        linarith
    linarith
  have hT_sub : ((Nat.ceil (15 * √(n : ℝ)) - 1 : ℕ) : ℝ) ≤ 15 * √(n : ℝ) := by
    have hTpos : 1 ≤ Nat.ceil (15 * √(n : ℝ)) := by
      have h1 : (0 : ℝ) < 15 * √(n : ℝ) := by positivity
      exact Nat.cast_pos.mp (lt_of_lt_of_le h1 (Nat.le_ceil _))
    rw [Nat.cast_sub hTpos, Nat.cast_one]
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 15 * √(n : ℝ))
    linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  push_cast
  have hM : (4 * (1 + (Nat.clog 2 (n + 1) : ℝ) + (b : ℝ)) + 6 : ℝ) ≤ 9 * (b : ℝ) := by linarith
  have h1 : ((Nat.ceil (15 * √(n : ℝ)) - 1 : ℕ) : ℝ) *
      (4 * (1 + (Nat.clog 2 (n + 1) : ℝ) + (b : ℝ)) + 6) ≤
      (15 * √(n : ℝ)) * (9 * (b : ℝ)) := by
    exact mul_le_mul hT_sub hM (by positivity) (by positivity)
  nlinarith

end Papers.arxiv_2511_17227
