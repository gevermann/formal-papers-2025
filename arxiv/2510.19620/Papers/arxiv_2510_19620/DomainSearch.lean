module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.Complexity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Nat.Log

/-!
# Binary Search over Candidate Quotas for Restricted Domains

This module provides the shared `O(log n)` binary-search routine (`viBinarySearch`) and its
polynomial-time computability certificate (`computableInPolyTime_viBinarySearch`) used by both
the Voter-Interval (Theorem 6.5) and Candidate-Interval (Theorem 6.8) algorithms of Becker and
Frank (`arXiv:2510.19620`).
-/

public section

namespace Papers.arxiv_2510_19620

open Turing.MultiTapeTM ComputableInPolyTime

/-- Binary-search loop shrinking `[lo, hi]` for `fuel` iterations. -/
def viBinarySearchLoop (oracle : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if oracle mid then viBinarySearchLoop oracle fuel lo mid
      else viBinarySearchLoop oracle fuel mid hi
    else lo

/-- Binary search over `s ∈ [0, n]` finding the unique threshold `s*` where `oracle s` flips
from `false` (`s ≤ s*`) to `true` (`s > s*`), performing `Nat.log 2 n + 1` oracle queries. -/
def viBinarySearch (oracle : ℕ → Bool) (n : ℕ) : ℕ :=
  viBinarySearchLoop oracle (Nat.log 2 n + 1) 0 (n + 1)

/-- Correctness of `viBinarySearch`: in `Nat.log 2 n + 1` oracle queries, returns the unique
`s* ≤ n` satisfying `(∀ s, 1 ≤ s → (oracle s = true ↔ s* < s))`. -/
theorem viBinarySearch_eq (oracle : ℕ → Bool) (n s_star : ℕ) (hs : s_star ≤ n)
    (horacle : ∀ s, 1 ≤ s → (oracle s = true ↔ s_star < s)) :
    viBinarySearch oracle n = s_star := by
  have hloop : ∀ (fuel lo hi : ℕ), lo ≤ s_star → s_star < hi → hi - lo ≤ 2 ^ fuel →
      viBinarySearchLoop oracle fuel lo hi = s_star := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo hi hlo hhi hdiff
      dsimp only [viBinarySearchLoop]
      have h1 : hi - lo ≤ 1 := by simpa using hdiff
      omega
    | succ fuel ih =>
      intro lo hi hlo hhi hdiff
      dsimp only [viBinarySearchLoop]
      split_ifs with hlt hmid
      · have hmid_pos : 1 ≤ (lo + hi) / 2 := by omega
        have hlt_star : s_star < (lo + hi) / 2 := (horacle _ hmid_pos).mp hmid
        refine ih lo ((lo + hi) / 2) hlo hlt_star ?_
        rw [Nat.pow_succ] at hdiff; omega
      · have hmid_pos : 1 ≤ (lo + hi) / 2 := by omega
        have hle_star : (lo + hi) / 2 ≤ s_star :=
          not_lt.mp (fun h ↦ hmid ((horacle _ hmid_pos).mpr h))
        refine ih ((lo + hi) / 2) hi hle_star hhi ?_
        rw [Nat.pow_succ] at hdiff; omega
      · omega
  unfold viBinarySearch
  refine hloop (Nat.log 2 n + 1) 0 (n + 1) (Nat.zero_le _) (by omega) ?_
  have hpow := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  omega

/-- Single state transition of `viBinarySearchLoop`. -/
private def viBinarySearchStep (oracle : ℕ → Bool) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 + 1 < st.2 then
    let mid := (st.1 + st.2) / 2
    if oracle mid then (st.1, mid) else (mid, st.2)
  else st

private theorem viBinarySearchStep_fixed (oracle : ℕ → Bool) (t : ℕ) (st : ℕ × ℕ)
    (h : ¬(st.1 + 1 < st.2)) : (viBinarySearchStep oracle)^[t] st = st := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, viBinarySearchStep, ite_eq_right (fun hlt ↦ (h hlt).elim), ih]

private theorem viBinarySearchLoop_eq_iterate (oracle : ℕ → Bool) (fuel lo hi : ℕ) :
    viBinarySearchLoop oracle fuel lo hi =
      ((viBinarySearchStep oracle)^[fuel] (lo, hi)).1 := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [viBinarySearchLoop, viBinarySearchStep]
    split_ifs with hlt hmid
    · exact ih lo ((lo + hi) / 2)
    · exact ih ((lo + hi) / 2) hi
    · rw [viBinarySearchStep_fixed oracle fuel (lo, hi) hlt]

private theorem viBinarySearchStep_fixed_of_pow (oracle : ℕ → Bool) (fuel lo hi : ℕ)
    (h : hi - lo ≤ 2 ^ fuel) :
    ¬(((viBinarySearchStep oracle)^[fuel] (lo, hi)).1 + 1 <
      ((viBinarySearchStep oracle)^[fuel] (lo, hi)).2) := by
  induction fuel generalizing lo hi with
  | zero => simp at h ⊢; omega
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [viBinarySearchStep]
    split_ifs with hlt hmid
    · exact ih lo ((lo + hi) / 2) (by rw [Nat.pow_succ] at h; omega)
    · exact ih ((lo + hi) / 2) hi (by rw [Nat.pow_succ] at h; omega)
    · exact ih lo hi (by rw [Nat.pow_succ] at h; omega)

private theorem viBinarySearch_eq_iterate (oracle : ℕ → Bool) (n : ℕ) :
    viBinarySearch oracle n = ((viBinarySearchStep oracle)^[n + 1] (0, n + 1)).1 := by
  unfold viBinarySearch
  rw [viBinarySearchLoop_eq_iterate]
  have hk : Nat.log 2 n + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.log_le_self 2 n)
  have hpow : (n + 1) - 0 ≤ 2 ^ (Nat.log 2 n + 1) := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n; omega
  have hiter_eq : (viBinarySearchStep oracle)^[n + 1] (0, n + 1) =
      (viBinarySearchStep oracle)^[n + 1 - (Nat.log 2 n + 1)]
        ((viBinarySearchStep oracle)^[Nat.log 2 n + 1] (0, n + 1)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  rw [hiter_eq,
    viBinarySearchStep_fixed oracle _ _ (viBinarySearchStep_fixed_of_pow oracle _ _ _ hpow)]

private theorem unary_div2 {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ f x / 2) enc encUnary := by
  have h := binary_min_unary' hf (binary_shiftRight' (unary_to_binary.comp hf) (const 1))
  refine h.of_enc_eq fun x ↦ ?_
  simp only [Function.comp_def, Nat.shiftRight_one, Nat.min_eq_right (Nat.div_le_self _ _)]

/-- Polynomial-time computability of `viBinarySearch` for any polynomial-time oracle. -/
theorem computableInPolyTime_viBinarySearch {α : Type} {enc : α ↪ List Bool}
    {oracle : α → ℕ → Bool} {nFn : α → ℕ}
    (hOracle : ComputableInPolyTime (fun p : α × ℕ ↦ oracle p.1 p.2) (encPair enc encUnary) encBool)
    (hN : ComputableInPolyTime nFn enc encUnary) :
    ComputableInPolyTime (fun x ↦ viBinarySearch (oracle x) (nFn x)) enc encUnary := by
  let encSt := encPair encUnary encUnary
  let encPSt := encPair enc encSt
  have hlo : ComputableInPolyTime (fun p : α × (ℕ × ℕ) ↦ p.2.1) encPSt encUnary :=
    (fst encUnary encUnary).comp (snd enc encSt)
  have hhi : ComputableInPolyTime (fun p : α × (ℕ × ℕ) ↦ p.2.2) encPSt encUnary :=
    (snd encUnary encUnary).comp (snd enc encSt)
  have hmid : ComputableInPolyTime (fun p : α × (ℕ × ℕ) ↦ (p.2.1 + p.2.2) / 2) encPSt encUnary :=
    unary_div2 (unary_add' hlo hhi)
  have hstep : ComputableInPolyTime (fun p : α × (ℕ × ℕ) ↦ viBinarySearchStep (oracle p.1) p.2)
      encPSt encSt :=
    (ite' (unary_lt' (unary_add' hlo (const 1)) hhi)
      (ite' (hOracle.comp ((fst enc encSt).prod hmid)) (hlo.prod hmid) (hmid.prod hhi))
      (snd enc encSt)).of_enc_eq fun p ↦ by
        simp only [viBinarySearchStep, Function.comp_def, decide_eq_true_eq, encSt]
  have hbound : PolyBounded (fun x ↦ (enc x).length) (fun x ↦ 3 * (nFn x + 1) + 1) :=
    (unary_add' (unary_mul' (const 3) (unary_add' hN (const 1))) (const 1)).polyBounded
  have hinv : ∀ x i,
      ((viBinarySearchStep (oracle x))^[i] (0, nFn x + 1)).1 ≤ nFn x + 1 ∧
      ((viBinarySearchStep (oracle x))^[i] (0, nFn x + 1)).2 ≤ nFn x + 1 := by
    intro x i
    induction i with
    | zero => exact ⟨Nat.zero_le _, le_rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [viBinarySearchStep]
      split_ifs <;> exact ⟨by omega, by omega⟩
  have hiter : ComputableInPolyTime
      (fun x ↦ (viBinarySearchStep (oracle x))^[nFn x + 1] (0, nFn x + 1)) enc encSt :=
    iterateWith (par := id) (step := fun x ↦ viBinarySearchStep (oracle x))
      id' (unary_add' hN (const 1)) ((const 0).prod (unary_add' hN (const 1))) hstep
      hbound fun x i _ ↦ by
        simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, id]
        have := hinv x i; omega
  exact ((fst encUnary encUnary).comp hiter).of_enc_eq fun x ↦
    congrArg encUnary (viBinarySearch_eq_iterate (oracle x) (nFn x))

end Papers.arxiv_2510_19620
