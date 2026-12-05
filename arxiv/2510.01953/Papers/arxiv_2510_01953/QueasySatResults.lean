module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.QueasySatMain

import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 3 (`lemma:pruning`) and Theorem 3 (`thm:infqueasy`)

This module finishes the extend-and-prune machine `pruneFactor`, proves its loop invariant and
sub-exponential runtime contradiction to `FactoringHard ε`, and establishes:
1. **Lemma 3 (`lemma:pruning`)**: `factoring_infinitely_many_high_ic` and
   `factoring_infinitely_many_deltaIc`.
2. **Theorem 3 (`thm:infqueasy`)**: `infinitely_many_queasy_sat` assuming `FactoringHard ε` and
   `FAC ∈ BQP encFAC`.
3. Joint non-vacuity witnesses (`6`, `FAC`, `SAT`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

/-! ### Section 1: Initializer, Finalizer, Ranking, and Finite Exception Lookup -/

/-- Initialize extend-and-prune state from candidate program length bound `Kfn`. -/
@[expose] def pruneInit (Kfn : ℕ → ℕ) (x : ℕ) : PruneState :=
  if x < 2 then none
  else some (x, (encNat x).length + 1, allBitsLe (Kfn (encNat x).length), [[]], 0)

/-- Extract the best candidate factor from a final `PruneState`. -/
@[expose] def pruneFin : PruneState → ℕ
  | some (_, _, _, _, best) => best
  | none => 0

private def pruneRank : PruneState → ℕ
  | some (_, rem, _, _, _) => rem
  | none => 0

private def lookupList (l : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  l.foldl (fun acc p => if p.1 == x then p.2 else acc) 0

private theorem lookupList_tail_eq (x acc : ℕ) : ∀ l : List (ℕ × ℕ),
    (∀ p ∈ l, (p.1 == x) = false) →
    l.foldl (fun a p => if p.1 == x then p.2 else a) acc = acc
  | [], _ => rfl
  | q :: tl, hnot => by
    simp only [List.foldl_cons, hnot q List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact lookupList_tail_eq x acc tl fun p hp => hnot p (List.mem_cons_of_mem q hp)

private theorem lookupList_eq_of_nodup {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {x y : ℕ} (hmem : (x, y) ∈ l) : lookupList l x = y := by
  have hgen : ∀ (l' : List (ℕ × ℕ)) (acc : ℕ),
      (l'.map Prod.fst).Nodup → (x, y) ∈ l' →
      l'.foldl (fun a p => if p.1 == x then p.2 else a) acc = y := by
    intro l' acc hnd' hmem'
    induction l' generalizing acc with
    | nil => cases hmem'
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hmem' with rfl | htl
      · simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte]
        exact lookupList_tail_eq x y tl fun p hp =>
          beq_false_of_ne fun heq => hnd'.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      · exact ih _ hnd'.2 htl
  exact hgen l 0 hnd hmem

private theorem computableInPolyTime_lookupList (l : List (ℕ × ℕ)) :
    ComputableInPolyTime (lookupList l) encNat encNat := by
  let encP := encPair encNat encNat
  let encAcc := encPair encNat encNat
  let M_out := listMax (fun p : ℕ × ℕ => (encNat p.2).length) l
  have hxa := ComputableInPolyTime.fst encAcc encP
  have hx0 := (ComputableInPolyTime.fst encNat encNat).comp hxa
  have hacc0 := (ComputableInPolyTime.snd encNat encNat).comp hxa
  have hp0 := ComputableInPolyTime.snd encAcc encP
  have hp1 := (ComputableInPolyTime.fst encNat encNat).comp hp0
  have hp2 := (ComputableInPolyTime.snd encNat encNat).comp hp0
  have hle1 := ComputableInPolyTime.binary_le' hp1 hx0
  have hle2 := ComputableInPolyTime.binary_le' hx0 hp1
  have heq_fn : (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      if decide (q.2.1 ≤ q.1.1) then decide (q.1.1 ≤ q.2.1) else false) =
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.1) := by
    funext q
    by_cases h1 : q.2.1 ≤ q.1.1 <;> by_cases h2 : q.1.1 ≤ q.2.1 <;> simp [h1, h2] <;> omega
  have heq : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.1)
      (encPair encAcc encP) encBool := by
    rw [← heq_fn]
    exact ComputableInPolyTime.ite' hle1 hle2 (.const false)
  have hstep := ComputableInPolyTime.ite' heq hp2 hacc0
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encNat) (encP := encNat) (encA := encP) (encL := encList encP) (encB := encNat)
    (par := fun x : ℕ => x) (list := fun _ => l) (init := fun _ => 0)
    (step := fun x acc p => if p.1 == x then p.2 else acc)
    .id' (.const l) (.const 0) hstep
    (growth := fun _ => M_out) (PolyBounded.const M_out)
    (fun x acc p hp => by
      split_ifs
      · exact (le_listMax (f := fun q : ℕ × ℕ => (encNat q.2).length) hp).trans
          (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _)
  exact hfold

private theorem computableInPolyTime_pruneFin :
    ComputableInPolyTime pruneFin encPrune encNat := by
  let encB := encPair encNat (encPair encUnary
    (encPair (encList encBits) (encPair (encList encBits) encNat)))
  have hsome := ((ComputableInPolyTime.snd (encList encBits) encNat).comp
    ((ComputableInPolyTime.snd (encList encBits) (encPair (encList encBits) encNat)).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.snd encNat _)))).comp
    (ComputableInPolyTime.snd encPrune encB)
  have hfn : (fun s : PruneState => Option.elim s 0 fun q => q.2.2.2.2) = pruneFin := by
    funext s; cases s <;> rfl
  rw [← hfn]
  exact ComputableInPolyTime.optionElimWithInput .id' (.const 0) hsome

private theorem hlen_encList_bits_le (l : List (List Bool)) (B : ℕ) (hB : ∀ w ∈ l, w.length ≤ B) :
    (encList encBits l).length ≤ l.length * (2 * B + 2) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    have ha := hB a List.mem_cons_self
    have hl := ih fun w hw => hB w (List.mem_cons_of_mem a hw)
    calc 2 * a.length + 1 + (encList encBits tl).length
        ≤ (2 * B + 2) + tl.length * (2 * B + 2) := by omega
      _ = (tl.length + 1) * (2 * B + 2) := by ring

private theorem computableInO_pruneInit {a b : ℕ} (C_pad : ℕ) :
    ∃ D_i D_e : ℕ, 1 ≤ D_i ∧ 1 ≤ D_e ∧
      ComputableInO (pruneInit (fun n => natRootFloor a b (4 * n) + C_pad + 1))
        encNat encPrune
        (fun x => ((encNat x).length + 1) ^ D_i *
          2 ^ (D_e * (natRootFloor a b (4 * (encNat x).length) + C_pad + 1)))
        (fun x => ((encNat x).length + 1) ^ D_i *
          2 ^ (D_e * (natRootFloor a b (4 * (encNat x).length) + C_pad + 1))) := by
  let Kfn : ℕ → ℕ := fun n => natRootFloor a b (4 * n) + C_pad + 1
  have hlen_poly : ComputableInPolyTime (fun x : ℕ => (encNat x).length) encNat encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (encOut := encBits) (f := fun x : ℕ => encNat x) fun _ => rfl)
  have hK_poly : ComputableInPolyTime (fun x : ℕ => Kfn (encNat x).length) encNat encUnary := by
    have h4 : ComputableInPolyTime (fun n : ℕ => 4 * n) encUnary encUnary := by fun_prop
    have hr := (computableInPolyTime_natRootFloor a b).comp (h4.comp hlen_poly)
    have hadd : ComputableInPolyTime (fun k : ℕ => k + C_pad + 1) encUnary encUnary := by fun_prop
    simpa only [Kfn, Function.comp_def] using hadd.comp hr
  obtain ⟨D_k, hK_O⟩ := qMainComputableInO_of_polyTime hK_poly
  obtain ⟨D_e₀, hall_O⟩ := computableInO_allBitsLe
  let D_e := max D_e₀ 1
  have hall_comp := hall_O.comp hK_O
  have hlt2_poly : ComputableInPolyTime (fun x : ℕ => decide (x < 2)) encNat encBool :=
    ComputableInPolyTime.binary_lt.comp (ComputableInPolyTime.id'.prod (.const 2))
  obtain ⟨D_lt, hlt2_O⟩ := qMainComputableInO_of_polyTime hlt2_poly
  have hrem_poly : ComputableInPolyTime (fun x : ℕ => (encNat x).length + 1) encNat encUnary := by
    have h1 : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by fun_prop
    exact h1.comp hlen_poly
  obtain ⟨D_r, hrem_O⟩ := qMainComputableInO_of_polyTime hrem_poly
  let encB := encPair encNat (encPair encUnary
    (encPair (encList encBits) (encPair (encList encBits) encNat)))
  have hsome_O : ComputableInO
      (some ∘ fun a => (a, (encNat a).length + 1, allBitsLe (Kfn (encNat a).length), [[]], 0))
      encNat encPrune _ _ :=
    ((ComputableInDegree.optionSome (enc := encPrune) (enc₁ := encB)).inO_one).comp
      (ComputableInO.id'.prod (hrem_O.prod (hall_comp.prod (.const ([[]], 0)))))
  have hnone_O : ComputableInO (fun _ : ℕ => (none : PruneState))
      encNat encPrune (fun x => (encNat x).length) (fun _ => 0) :=
    ComputableInO.constZero (none : PruneState)
  have hite_O := (hlt2_O.ite hnone_O hsome_O).of_enc_eq (encC := encPrune)
    (g := pruneInit Kfn) fun x => by
      simp only [pruneInit, Kfn, Function.comp_def]
      by_cases hx : x < 2 <;> simp [hx]
  let D_i := max (max D_lt D_r) (max D_k D_e) + 2
  have hK_le (n : ℕ) : Kfn n + 1 ≤ 4 * n + C_pad + 2 := by
    have h1 := natRootFloor_le a b (4 * n)
    dsimp only [Kfn]; omega
  let C_const := 20 * (4 + C_pad + 2) ^ (D_e₀ + 1) + 40
  refine ⟨D_i, D_e, by omega, by omega, hite_O.mono C_const (fun x => ?_) (fun x => ?_)⟩
  all_goals
    · set m := (encNat x).length
      set M := m + 1
      set E := 2 ^ (D_e * Kfn m)
      have hM1 : 1 ≤ M := by omega
      have hE1 : 1 ≤ E := Nat.one_le_pow _ _ two_pos
      have hpow_le (d : ℕ) (hd : d ≤ D_i) : M ^ d ≤ M ^ D_i * E :=
        (Nat.pow_le_pow_right hM1 hd).trans (Nat.le_mul_of_pos_right _ hE1)
      have hM_le : M ≤ M ^ D_i * E :=
        (Nat.le_self_pow (by omega) M).trans (hpow_le 1 (by omega))
      have hK_M : Kfn m + 1 ≤ (4 + C_pad + 2) * M :=
        (hK_le m).trans (by dsimp only [M]; nlinarith)
      have hpowK : (Kfn m + 1) ^ D_e₀ ≤ (4 + C_pad + 2) ^ D_e₀ * M ^ D_i :=
        ((Nat.pow_le_pow_left hK_M D_e₀).trans_eq (Nat.mul_pow _ M D_e₀)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
      have hpow2K : 2 ^ (D_e₀ * Kfn m) ≤ E :=
        Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left D_e₀ 1))
      have hall_pow : (Kfn m + 1) ^ D_e₀ * 2 ^ (D_e₀ * Kfn m) ≤
          (4 + C_pad + 2) ^ D_e₀ * (M ^ D_i * E) :=
        (Nat.mul_le_mul hpowK hpow2K).trans_eq (mul_assoc _ _ _)
      have hencAll_le : (encList encBits (allBitsLe (Kfn m))).length ≤
          4 * (4 + C_pad + 2) * (M ^ D_i * E) := by
        have hlen1 := hlen_encList_bits_le (allBitsLe (Kfn m)) (Kfn m)
          fun _ hw => mem_allBitsLe_length hw
        have hlen2 := length_allBitsLe_le (Kfn m)
        have h2e : 2 ^ (Kfn m + 1) ≤ 2 * E := by
          rw [Nat.pow_succ, Nat.mul_comm _ 2]
          exact Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by omega)))
        have h2k : 2 * Kfn m + 2 ≤ 2 * (4 + C_pad + 2) * M := by
          calc 2 * Kfn m + 2 = 2 * (Kfn m + 1) := by ring
            _ ≤ 2 * ((4 + C_pad + 2) * M) := Nat.mul_le_mul_left 2 hK_M
            _ = 2 * (4 + C_pad + 2) * M := (mul_assoc _ _ _).symm
        calc (encList encBits (allBitsLe (Kfn m))).length
            ≤ 2 ^ (Kfn m + 1) * (2 * Kfn m + 2) :=
              hlen1.trans (Nat.mul_le_mul_right _ hlen2)
          _ ≤ (2 * E) * (2 * (4 + C_pad + 2) * M) := Nat.mul_le_mul h2e h2k
          _ = 4 * (4 + C_pad + 2) * (M * E) := by ring
          _ ≤ 4 * (4 + C_pad + 2) * (M ^ D_i * E) := by
              gcongr; exact Nat.le_self_pow (by omega) M
      have hm_le_M : m ≤ M ^ D_i * E := (Nat.le_succ m).trans hM_le
      have hencSome_le : (encPair encNat (encPair encUnary (encPair (encList encBits)
          (encPair (encList encBits) encNat)))
          (x, m + 1, allBitsLe (Kfn m), [[]], 0)).length ≤
          (8 * (4 + C_pad + 2) + 11) * (M ^ D_i * E) := by
        have hlen_p : 4 * m + 8 ≤ 11 * (M ^ D_i * E) :=
          (show 4 * m + 8 ≤ 11 * M by dsimp only [M]; omega).trans (Nat.mul_le_mul_left 11 hM_le)
        simp only [length_encPair, encUnary_apply, List.length_replicate,
          show (encList encBits ([[]] : List (List Bool))).length = 1 by decide,
          show (encNat 0).length = 0 by decide]
        calc 2 * m + 1 + (2 * (m + 1) + 1 +
              (2 * (encList encBits (allBitsLe (Kfn m))).length + 1 + (2 * 1 + 1 + 0)))
            = (4 * m + 8) + 2 * (encList encBits (allBitsLe (Kfn m))).length := by ring
          _ ≤ 11 * (M ^ D_i * E) + 2 * (4 * (4 + C_pad + 2) * (M ^ D_i * E)) :=
              Nat.add_le_add hlen_p (Nat.mul_le_mul_left 2 hencAll_le)
          _ = (8 * (4 + C_pad + 2) + 11) * (M ^ D_i * E) := by ring
      have hlt_le : M ^ D_lt ≤ M ^ D_i * E := hpow_le D_lt (by omega)
      have hrem_le : M ^ D_r ≤ M ^ D_i * E := hpow_le D_r (by omega)
      have hk_le : M ^ D_k ≤ M ^ D_i * E := hpow_le D_k (by omega)
      have he_le : 1 ≤ (4 + C_pad + 2) ^ D_e₀ := Nat.one_le_pow _ _ (by omega)
      have hC_step : 1 + (16 * (4 + C_pad + 2) + (4 + C_pad + 2) ^ D_e₀ + 26) ≤ C_const := by
        have hp : 4 + C_pad + 2 ≤ (4 + C_pad + 2) ^ (D_e₀ + 1) := by
          simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ D_e₀ + 1)
        have hc2 : (4 + C_pad + 2) ^ D_e₀ ≤ (4 + C_pad + 2) ^ (D_e₀ + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        dsimp only [C_const]; omega
      have hfin_bound {a b : ℕ} (ha : a ≤ M ^ D_i * E)
          (hb : b ≤ (16 * (4 + C_pad + 2) + (4 + C_pad + 2) ^ D_e₀ + 26) * (M ^ D_i * E)) :
          M ^ D_lt + (if decide (x < 2) then a else b) ≤ C_const * (M ^ D_i * E + 1) := by
        have hite : (if decide (x < 2) then a else b) ≤
            (16 * (4 + C_pad + 2) + (4 + C_pad + 2) ^ D_e₀ + 26) * (M ^ D_i * E) := by
          split_ifs
          · exact ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
          · exact hb
        calc M ^ D_lt + (if decide (x < 2) then a else b)
            ≤ M ^ D_i * E + (16 * (4 + C_pad + 2) + (4 + C_pad + 2) ^ D_e₀ + 26) *
                (M ^ D_i * E) := Nat.add_le_add hlt_le hite
          _ = (1 + (16 * (4 + C_pad + 2) + (4 + C_pad + 2) ^ D_e₀ + 26)) * (M ^ D_i * E) := by
                ring
          _ ≤ C_const * (M ^ D_i * E + 1) := Nat.mul_le_mul hC_step (Nat.le_succ _)
      dsimp only [Function.comp_def, Kfn] at *
      dsimp only [encB] at *
      simp only [length_encPair, encUnary_apply, List.length_replicate,
        show (encList encBits ([[]] : List (List Bool))).length = 1 by decide,
        show (encNat 0).length = 0 by decide] at hencSome_le ⊢
      refine hfin_bound (by omega) ?_
      have hb_sum : m + (M ^ D_r + (M ^ D_k + (natRootFloor a b (4 * m) + C_pad + 1 + 1) ^ D_e₀ *
          2 ^ (D_e₀ * (natRootFloor a b (4 * m) + C_pad + 1)) + m + (2 * m + 1 +
          (2 * (m + 1) + 1 + (2 * (encList encBits (allBitsLe
          (natRootFloor a b (4 * m) + C_pad + 1))).length + 1 + (2 * 1 + 1 + 0)))))) ≤
          (16 * (4 + C_pad + 2) + (4 + C_pad + 2) ^ D_e₀ + 26) * (M ^ D_i * E) := by
        have : 1 ≤ M ^ D_i * E := Nat.mul_pos (Nat.pow_pos hM1) hE1
        calc _ ≤ M ^ D_i * E + (M ^ D_i * E + (M ^ D_i * E +
              (4 + C_pad + 2) ^ D_e₀ * (M ^ D_i * E) + M ^ D_i * E +
              (8 * (4 + C_pad + 2) + 11) * (M ^ D_i * E))) := by gcongr
          _ ≤ (16 * (4 + C_pad + 2) + (4 + C_pad + 2) ^ D_e₀ + 26) * (M ^ D_i * E) := by
              have hc1 : 1 ≤ 4 + C_pad + 2 := by omega
              nlinarith
      exact le_trans (by omega) hb_sum

/-! ### Section 2: Extend-and-Prune Loop Invariant and Termination -/

private theorem pruneRank_isLeast (t : ℕ → ℕ) (primeB : ℕ → Bool) (s : PruneState) :
    IsLeast {n | encPrune ((pruneStep t primeB)^[n + 1] s) = []} (pruneRank s) := by
  suffices ∀ k : ℕ, ∀ s₀ : PruneState, pruneRank s₀ = k →
      IsLeast {n | encPrune ((pruneStep t primeB)^[n + 1] s₀) = []} k from
    this (pruneRank s) s rfl
  intro k
  induction k with
  | zero =>
    intro s₀ hs₀
    cases s₀ with
    | none => exact ⟨by simp [pruneStep_eq, encPrune_eq], fun n _ => Nat.zero_le n⟩
    | some q =>
      rcases q with ⟨x, rem, good, pos, best⟩
      have hr : rem = 0 := hs₀
      subst hr
      exact ⟨by simp [pruneStep_eq, encPrune_eq], fun n _ => Nat.zero_le n⟩
  | succ k ih =>
    intro s₀ hs₀
    cases s₀ with
    | none => cases hs₀
    | some q =>
      rcases q with ⟨x, rem, good, pos, best⟩
      have hr : rem = k + 1 := hs₀
      subst hr
      have hst1 : pruneStep t primeB (some (x, k + 1, good, pos, best)) =
          some (x, k,
            good.filter (fun P =>
              (pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty),
            extendBits (pos.filter fun b =>
              ((good.filter (fun P =>
                (pos.filter fun b =>
                  acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty)).find?
                fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome),
            pruneBestStep primeB x best (pos.filter fun b =>
              ((good.filter (fun P =>
                (pos.filter fun b =>
                  acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty)).find?
                fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome)) := by
        simp [pruneStep_eq]
      let next : PruneState := some (x, k,
        good.filter (fun P =>
          (pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty),
        extendBits (pos.filter fun b =>
          ((good.filter (fun P =>
            (pos.filter fun b =>
              acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty)).find?
            fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome),
        pruneBestStep primeB x best (pos.filter fun b =>
          ((good.filter (fun P =>
            (pos.filter fun b =>
              acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty)).find?
            fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome))
      have hst1' : pruneStep t primeB (some (x, k + 1, good, pos, best)) = next := hst1
      have ih1 := ih next rfl
      refine ⟨?_, fun n hn => ?_⟩
      · change encPrune ((pruneStep t primeB)^[k + 1 + 1] (some (x, k + 1, good, pos, best))) = []
        rw [Function.iterate_succ_apply, hst1']
        exact ih1.1
      · cases n with
        | zero =>
          change encPrune ((pruneStep t primeB)^[1] (some (x, k + 1, good, pos, best))) = [] at hn
          rw [Function.iterate_one, hst1'] at hn
          dsimp only [next] at hn; rw [encPrune_eq] at hn
          rw [encOption_some] at hn
          cases hn
        | succ n =>
          change encPrune ((pruneStep t primeB)^[n + 1 + 1]
            (some (x, k + 1, good, pos, best))) = [] at hn
          rw [Function.iterate_succ_apply, hst1'] at hn
          exact Nat.succ_le_succ (ih1.2 hn)

private theorem nodup_extendBits {l : List (List Bool)} (hl : l.Nodup) :
    (extendBits l).Nodup := by
  have hmem : ∀ {b : Bool} {w : List Bool} {l₀ : List (List Bool)},
      (b :: w) ∈ extendBits l₀ ↔ w ∈ l₀ := by
    intro b w l₀
    simp only [extendBits_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil]
    constructor
    · rintro ⟨w', hw', h | h | h⟩
      · cases h; exact hw'
      · cases h; exact hw'
      · cases h
    · intro hw
      cases b
      · exact ⟨w, hw, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr (Or.inl rfl)⟩
  induction l with
  | nil => simp [extendBits_eq]
  | cons w tl ih =>
    have hw : extendBits (w :: tl) = (false :: w) :: (true :: w) :: extendBits tl := rfl
    rw [hw, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih (List.nodup_cons.mp hl).2⟩
    · simp only [List.mem_cons, hmem]
      rintro (h | h)
      · cases h
      · exact (List.nodup_cons.mp hl).1 h
    · simp only [hmem]
      exact (List.nodup_cons.mp hl).1

private theorem pos1_length_le_good {t : ℕ → ℕ} (x : ℕ) (good pos : List (List Bool))
    (hnd : pos.Nodup) :
    let good' := good.filter fun P =>
      (pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty
    let pos1 := pos.filter fun b =>
      (good'.find? fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome
    pos1.length ≤ good'.length := by
  intro good' pos1
  have hnd1 : pos1.Nodup := hnd.sublist List.filter_sublist
  let wit : List Bool → List Bool := fun b =>
    match good'.find? fun P => acceptsInTime t P (encFAC (x, b.reverse)) with
    | some P => P
    | none => []
  have hwit_mem : ∀ b ∈ pos1, wit b ∈ good' ∧
    acceptsInTime t (wit b) (encFAC (x, b.reverse)) = true := by
    intro b hb
    have hb_fil := (List.mem_filter.mp hb).2
    rcases Option.isSome_iff_exists.mp hb_fil with ⟨P, hP⟩
    have hP_mem := List.mem_of_find?_eq_some hP
    have hP_acc := List.find?_some hP
    dsimp only [wit]
    rw [hP]
    exact ⟨hP_mem, hP_acc⟩
  have hinj : ∀ b₁ ∈ pos1, ∀ b₂ ∈ pos1, wit b₁ = wit b₂ → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ heq
    have ⟨_, ha1⟩ := hwit_mem b₁ hb₁
    have ⟨hm2, ha2⟩ := hwit_mem b₂ hb₂
    rw [heq] at ha1
    have hp1 : b₁ ∈ pos.filter fun b => acceptsInTime t (wit b₂) (encFAC (x, b.reverse)) :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hb₁).1, ha1⟩
    have hp2 : b₂ ∈ pos.filter fun b => acceptsInTime t (wit b₂) (encFAC (x, b.reverse)) :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hb₂).1, ha2⟩
    dsimp only [good'] at hm2
    have htail : (pos.filter fun b =>
        acceptsInTime t (wit b₂) (encFAC (x, b.reverse))).tail.isEmpty = true :=
      (List.mem_filter.mp hm2).2
    cases hfl : pos.filter fun b => acceptsInTime t (wit b₂) (encFAC (x, b.reverse)) with
    | nil => rw [hfl] at hp1; cases hp1
    | cons u rest =>
      rw [hfl, List.tail_cons, List.isEmpty_iff] at htail
      subst htail
      rw [hfl] at hp1 hp2
      simp only [List.mem_singleton] at hp1 hp2
      exact hp1.trans hp2.symm
  have hsub_fin : (pos1.toFinset.image wit) ⊆ good'.toFinset := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact List.mem_toFinset.mpr (hwit_mem b (List.mem_toFinset.mp hb)).1
  have hcard1 : pos1.length = pos1.toFinset.card := (List.toFinset_card_of_nodup hnd1).symm
  have hcard2 : pos1.toFinset.card = (pos1.toFinset.image wit).card :=
    (Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ heq =>
      hinj b₁ (List.mem_toFinset.mp hb₁) b₂ (List.mem_toFinset.mp hb₂) heq).symm
  have hcard3 : (pos1.toFinset.image wit).card ≤ good'.toFinset.card :=
    Finset.card_le_card hsub_fin
  have hcard4 : good'.toFinset.card ≤ good'.length := List.toFinset_card_le good'
  omega

private theorem extendBits_length (l : List (List Bool)) : (extendBits l).length =
    2 * l.length := by
  induction l with
  | nil => rfl
  | cons w tl ih =>
    have hw : extendBits (w :: tl) = (false :: w) :: (true :: w) :: extendBits tl := rfl
    rw [hw, List.length_cons, List.length_cons, ih, List.length_cons]
    ring

private structure PruneLoopInv (K : ℕ) (x : ℕ) (i : ℕ) (s : PruneState) : Prop where
  eq_some : ∃ good pos best, s = some (x, (encNat x).length + 1 - i, good, pos, best) ∧
    pos.Nodup ∧ (∀ b ∈ pos, b.length = i) ∧
    (∀ P ∈ good, P ∈ allBitsLe K) ∧
    good.length ≤ (allBitsLe K).length ∧
    pos.length ≤ 2 * (allBitsLe K).length ∧
    best ≤ x ∧ (best = 0 ∨ (best.Prime ∧ best ∣ x))

private theorem pruneStep_invariant {t : ℕ → ℕ} {primeB : ℕ → Bool}
    (hprime : ∀ n, n.Prime ↔ primeB n = true) (K x : ℕ) (hx2 : 2 ≤ x)
    (_ht_mono : Monotone t)
    (hwit : ∀ j ≤ (largestPrimeFactor x).bits.length,
      ∃ P ∈ allBitsLe K, LConsistent (encFAC '' FAC) t P ∧
        (evalInTime P t (encFAC (x, ((largestPrimeFactor x).bits.reverse).take j))).isSome) :
    let s₀ := some (x, (encNat x).length + 1, allBitsLe K, [[]], 0)
    ∀ i ≤ (encNat x).length + 1,
      PruneLoopInv K x i ((pruneStep t primeB)^[i] s₀) ∧
      (∀ P ∈ allBitsLe K, LConsistent (encFAC '' FAC) t P →
        ∃ good pos best, (pruneStep t primeB)^[i] s₀ =
          some (x, (encNat x).length + 1 - i, good, pos, best) ∧ P ∈ good) ∧
      (i ≤ (largestPrimeFactor x).bits.length →
        ∃ good pos best, (pruneStep t primeB)^[i] s₀ =
          some (x, (encNat x).length + 1 - i, good, pos, best) ∧
          (((largestPrimeFactor x).bits.reverse).take i).reverse ∈ pos) ∧
      ((largestPrimeFactor x).bits.length < i →
        ∃ good pos best, (pruneStep t primeB)^[i] s₀ =
          some (x, (encNat x).length + 1 - i, good, pos, best) ∧
          best = largestPrimeFactor x) := by
  intro s₀ i hi
  let p := largestPrimeFactor x
  let lp := p.bits.reverse
  have hp_prime : p.Prime := largestPrimeFactor_prime hx2
  have hp_dvd : p ∣ x := largestPrimeFactor_dvd hx2
  have hp_le_x : p ≤ x := Nat.le_of_dvd (by omega) hp_dvd
  have hlp_len_le : p.bits.length ≤ (encNat x).length := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size hp_le_x
  have hofbits_p : ofBits p.bits = p := by
    rw [← encNat_apply]
    exact ofBits_encNat p
  induction i with
  | zero =>
    refine ⟨⟨allBitsLe K, [[]], 0, rfl, by simp, fun b hb => by simp_all,
      fun _ hP => hP, le_rfl, ?_, Nat.zero_le x, Or.inl rfl⟩,
      fun P hP _ => ⟨allBitsLe K, [[]], 0, rfl, hP⟩,
      fun _ => ⟨allBitsLe K, [[]], 0, rfl, by simp⟩,
      fun h => by omega⟩
    have h1 : 1 ≤ (allBitsLe K).length :=
      List.length_pos_iff.mpr
        (List.ne_nil_of_mem (mem_allBitsLe_of_length_le (k := K) (w := []) (by simp)))
    change 1 ≤ 2 * (allBitsLe K).length
    omega
  | succ i ih =>
    obtain ⟨⟨good, pos, best, hs_eq, hnd, hblen, hgood_sub, hgood_len, hpos_len,
      hbx, hbok⟩, hcons_in, hpref_in, hbest_done⟩ := ih (by omega)
    rw [hs_eq] at hcons_in hpref_in hbest_done
    rw [Function.iterate_succ_apply', hs_eq]
    have hrem_eq : (encNat x).length + 1 - i = ((encNat x).length - i) + 1 := by omega
    have hst : pruneStep t primeB (some (x, (encNat x).length + 1 - i, good, pos, best)) =
        some (x, (encNat x).length + 1 - (i + 1),
          good.filter (fun P =>
            (pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty),
          extendBits (pos.filter fun b =>
            ((good.filter (fun P =>
              (pos.filter fun b =>
                acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty)).find?
              fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome),
          pruneBestStep primeB x best (pos.filter fun b =>
            ((good.filter (fun P =>
              (pos.filter fun b =>
                acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty)).find?
              fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome)) := by
      rw [hrem_eq, show (encNat x).length + 1 - (i + 1) = (encNat x).length - i by omega]
      rfl
    rw [hst]
    set good' := good.filter fun P =>
      (pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty
    set pos1 := pos.filter fun b =>
      (good'.find? fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome
    set pos' := extendBits pos1
    set best' := pruneBestStep primeB x best pos1
    have hnd' : pos'.Nodup := nodup_extendBits (hnd.sublist List.filter_sublist)
    have hblen' : ∀ b ∈ pos', b.length = i + 1 := by
      intro b hb
      simp only [pos', extendBits_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil] at hb
      obtain ⟨w, hw, rfl | rfl | h⟩ := hb
      · simp [hblen w (List.mem_filter.mp hw).1]
      · simp [hblen w (List.mem_filter.mp hw).1]
      · cases h
    have hgood_sub' : ∀ P ∈ good', P ∈ allBitsLe K :=
      fun P hP => hgood_sub P (List.mem_filter.mp hP).1
    have hgood_len' : good'.length ≤ (allBitsLe K).length :=
      (List.length_filter_le _ _).trans hgood_len
    have hpos_len' : pos'.length ≤ 2 * (allBitsLe K).length := by
      rw [extendBits_length]
      exact Nat.mul_le_mul_left 2 ((pos1_length_le_good x good pos hnd).trans hgood_len')
    have hbx' : best' ≤ x := pruneBestStep_le hbx pos1
    have hbok' : best' = 0 ∨ (best'.Prime ∧ best' ∣ x) := pruneBestStep_ok hprime hbok pos1
    have hinv' : PruneLoopInv K x (i + 1)
        (some (x, (encNat x).length + 1 - (i + 1), good', pos', best')) :=
      ⟨good', pos', best', rfl, hnd', hblen', hgood_sub', hgood_len', hpos_len', hbx', hbok'⟩
    have hcons_in' : ∀ P ∈ allBitsLe K, LConsistent (encFAC '' FAC) t P →
        ∃ good0 pos0 best0,
          some (x, (encNat x).length + 1 - (i + 1), good', pos', best') =
            some (x, (encNat x).length + 1 - (i + 1), good0, pos0, best0) ∧ P ∈ good0 := by
      intro P hP hconsP
      obtain ⟨g0, p0, b0, heq0, hPin⟩ := hcons_in P hP hconsP
      simp only [Option.some.injEq, Prod.mk.injEq] at heq0
      rcases heq0 with ⟨_, _, rfl, rfl, rfl⟩
      refine ⟨good', pos', best', rfl, List.mem_filter.mpr ⟨hPin, ?_⟩⟩
      let filt := pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))
      have huniq : ∀ b₁ ∈ filt, ∀ b₂ ∈ filt, b₁ = b₂ := by
        intro b₁ hb₁ b₂ hb₂
        have ⟨hm1, ha1⟩ := List.mem_filter.mp hb₁
        have ⟨hm2, ha2⟩ := List.mem_filter.mp hb₂
        have he1 := (acceptsInTime_iff t P _).mp ha1
        have he2 := (acceptsInTime_iff t P _).mp ha2
        obtain ⟨z₁, hz1, henc1⟩ := (hconsP _ true he1).mp rfl
        obtain ⟨z₂, hz2, henc2⟩ := (hconsP _ true he2).mp rfl
        have hzx1 : z₁ = (x, b₁.reverse) := encFAC.injective henc1
        have hzx2 : z₂ = (x, b₂.reverse) := encFAC.injective henc2
        rw [hzx1] at hz1
        rw [hzx2] at hz2
        obtain ⟨t₁, ht₁⟩ := hz1.2
        obtain ⟨t₂, ht₂⟩ := hz2.2
        have hl1 : b₁.reverse.length = i := by simp [hblen b₁ hm1]
        have hl2 : b₂.reverse.length = i := by simp [hblen b₂ hm2]
        exact List.reverse_injective
          (by rw [← List.take_left' hl1, ht₁, ← ht₂, List.take_left' hl2])
      have hnd_f : filt.Nodup := hnd.sublist List.filter_sublist
      change filt.tail.isEmpty = true
      cases hf : filt with
      | nil => simp
      | cons u rest =>
        cases rest with
        | nil => simp
        | cons v rest2 =>
          exfalso
          have huv : u = v := huniq u (by simp [hf]) v (by simp [hf])
          subst huv
          simp only [hf, List.nodup_cons, List.mem_cons, true_or, not_true_eq_false,
            false_and] at hnd_f
    have hpos1_pref (hi_lp : i ≤ p.bits.length) : (lp.take i).reverse ∈ pos1 := by
      obtain ⟨g0, p0, b0, heq0, hmem0⟩ := hpref_in hi_lp
      simp only [Option.some.injEq, Prod.mk.injEq] at heq0
      rcases heq0 with ⟨_, _, rfl, rfl, rfl⟩
      obtain ⟨P_i, hPi_all, hPi_cons, hPi_dec⟩ := hwit i hi_lp
      obtain ⟨g1, p1, b1, heq1, hPi_good⟩ := hcons_in' P_i hPi_all hPi_cons
      simp only [Option.some.injEq, Prod.mk.injEq] at heq1
      rcases heq1 with ⟨_, _, rfl, rfl, rfl⟩
      refine List.mem_filter.mpr ⟨hmem0, ?_⟩
      have hz_in : (x, lp.take i) ∈ FAC := ⟨hx2, List.take_prefix i lp⟩
      obtain ⟨b_res, hb_res⟩ := Option.isSome_iff_exists.mp hPi_dec
      have hb_true : b_res = true := (hPi_cons _ b_res hb_res).mpr ⟨_, hz_in, rfl⟩
      subst hb_true
      have hacc_i : acceptsInTime t P_i (encFAC (x, ((lp.take i).reverse).reverse)) = true := by
        simpa [acceptsInTime_iff] using hb_res
      exact List.find?_isSome.mpr ⟨P_i, hPi_good, hacc_i⟩
    refine ⟨hinv', hcons_in', ?_, ?_⟩
    · intro hi1
      have hi_lp : i ≤ p.bits.length := by change i + 1 ≤ p.bits.length at hi1; omega
      have hmem1 := hpos1_pref hi_lp
      refine ⟨good', pos', best', rfl, ?_⟩
      have htake : (lp.take (i + 1)).reverse =
          lp[i]'(by simpa [lp] using hi1) :: (lp.take i).reverse := by
        rw [List.take_succ_eq_append_getElem (by simpa [lp] using hi1),
          List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [htake]
      simp only [pos', extendBits_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil]
      refine ⟨(lp.take i).reverse, hmem1, ?_⟩
      cases lp[i]'(by simpa [lp] using hi1) <;> simp
    · intro hi1
      refine ⟨good', pos', best', rfl, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hlt | heq
      · obtain ⟨g0, p0, b0, heq0, hbest0⟩ := hbest_done hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at heq0
        rcases heq0 with ⟨_, _, rfl, rfl, rfl⟩
        have hge : p ≤ best' := by
          change largestPrimeFactor x ≤ best'
          rw [← hbest0]
          exact pruneBestStep_mono_le pos1
        rcases hbok' with h0 | ⟨hb_p, hb_dvd⟩
        · rw [h0] at hge; exact absurd hp_prime.pos (by omega)
        · exact le_antisymm (le_largestPrimeFactor_of_prime_dvd hx2 hb_p hb_dvd) hge
      · have hlen_lp : p.bits.length = i := heq
        have hmem1 := hpos1_pref hlen_lp.symm.le
        have hfull : (lp.take i).reverse = p.bits := by
          rw [← hlen_lp, show p.bits.length = lp.length by simp [lp], List.take_length,
            List.reverse_reverse]
        rw [hfull] at hmem1
        have hge : p ≤ best' := by
          have := pruneBestStep_ge_of_mem hprime (best := best) hx2 pos1 hmem1
            (by simpa [hofbits_p] using hp_prime)
            (by simpa [hofbits_p] using hp_dvd)
          simpa [hofbits_p] using this
        rcases hbok' with h0 | ⟨hb_p, hb_dvd⟩
        · rw [h0] at hge; exact absurd hp_prime.pos (by omega)
        · exact le_antisymm (le_largestPrimeFactor_of_prime_dvd hx2 hb_p hb_dvd) hge

private theorem pruneFactor_eq_largestPrimeFactor {t : ℕ → ℕ} {primeB : ℕ → Bool}
    (hprime : ∀ n, n.Prime ↔ primeB n = true) (K x : ℕ) (hx2 : 2 ≤ x)
    (ht_mono : Monotone t)
    (hwit : ∀ j ≤ (largestPrimeFactor x).bits.length,
      ∃ P ∈ allBitsLe K, LConsistent (encFAC '' FAC) t P ∧
        (evalInTime P t (encFAC (x, ((largestPrimeFactor x).bits.reverse).take j))).isSome) :
    pruneFin ((pruneStep t primeB)^[pruneRank
      (some (x, (encNat x).length + 1, allBitsLe K, [[]], 0))]
      (some (x, (encNat x).length + 1, allBitsLe K, [[]], 0))) = largestPrimeFactor x := by
  let s₀ : PruneState := some (x, (encNat x).length + 1, allBitsLe K, [[]], 0)
  have hr : pruneRank s₀ = (encNat x).length + 1 := rfl
  rw [hr]
  have hlp_le : (largestPrimeFactor x).bits.length ≤ (encNat x).length := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size (Nat.le_of_dvd (by omega) (largestPrimeFactor_dvd hx2))
  have hin := pruneStep_invariant hprime K x hx2 ht_mono hwit
  obtain ⟨_, _, _, hbest_fn⟩ := hin ((encNat x).length + 1) le_rfl
  obtain ⟨good, pos, best, hs_eq, hbest⟩ := hbest_fn (Nat.lt_succ_of_le hlp_le)
  rw [hs_eq]
  exact hbest

/-! ### Section 3: Sub-Exponential Contradiction and Lemma 3 (`lemma:pruning`) -/

theorem factoring_infinitely_many_high_ic_of_tc {ε : ℝ} (hHard : FactoringHard ε)
    {a_K b_K : ℕ} (haK : 1 ≤ a_K) (hbK : 1 ≤ b_K) (habK : a_K ≤ b_K) (hKε : (a_K : ℝ) / b_K < ε)
    {t : ℕ → ℕ} (htc : TimeConstructible t) (ht_mono : Monotone t)
    {r_t : ℝ} (hr_t : 0 < r_t) (hrt_ε : r_t < ε)
    (ht_ev : ∀ᶠ m in Filter.atTop, (t m : ℝ) ≤ 2 ^ ((m : ℝ) ^ r_t))
    (C_pad : ℕ) :
    Set.Infinite {z : ℕ × List Bool | z ∈ FAC ∧
      ↑(natRootFloor a_K b_K (encFAC z).length + C_pad + 1) <
        icTimeBounded (encFAC '' FAC) t (encFAC z)} := by
  by_contra hnot
  have hfin : ({z : ℕ × List Bool | z ∈ FAC ∧
      ↑(natRootFloor a_K b_K (encFAC z).length + C_pad + 1) <
        icTimeBounded (encFAC '' FAC) t (encFAC z)}).Finite :=
    Set.not_infinite.mp hnot
  let L₀ := hfin.toFinset.sup fun z => (encFAC z).length
  let N₀ := max L₀ 1
  have hno_exc : ∀ z ∈ FAC, N₀ < (encFAC z).length →
      icTimeBounded (encFAC '' FAC) t (encFAC z) ≤
        ↑(natRootFloor a_K b_K (encFAC z).length + C_pad + 1) := by
    intro z hzFAC hzlen
    by_contra hlt
    have hmem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hzFAC, lt_of_not_ge hlt⟩
    have hle := Finset.le_sup (f := fun w => (encFAC w).length) hmem
    change (encFAC z).length ≤ L₀ at hle
    omega
  obtain ⟨primeB, hprime_poly, hprime_spec⟩ := mem_P.mp primes_mem_P
  let Kfn : ℕ → ℕ := fun n => natRootFloor a_K b_K (4 * n) + C_pad + 1
  let exList : List (ℕ × ℕ) := (List.range (2 ^ N₀)).map fun y => (y, largestPrimeFactor y)
  let initOrNone : ℕ → PruneState := fun x => if x < 2 ^ N₀ then none else pruneInit Kfn x
  let iterStep : PruneState → PruneState := fun s => (pruneStep t primeB)^[pruneRank s] s
  let solveFac : ℕ → ℕ := fun x =>
    if x < 2 ^ N₀ then lookupList exList x else pruneFin (iterStep (initOrNone x))
  have hx_wit (x : ℕ) (hx : ¬(x < 2 ^ N₀)) : 2 ≤ x ∧
      (∀ j ≤ (largestPrimeFactor x).bits.length,
        ∃ P ∈ allBitsLe (Kfn (encNat x).length), LConsistent (encFAC '' FAC) t P ∧
          (evalInTime P t (encFAC (x, ((largestPrimeFactor x).bits.reverse).take j))).isSome) := by
    have hx_ge : 2 ^ N₀ ≤ x := Nat.le_of_not_lt hx
    have hx2 : 2 ≤ x := (Nat.pow_le_pow_right two_pos (le_max_right L₀ 1)).trans hx_ge
    have hm_gt : N₀ < (encNat x).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (hx_ge.trans_lt (Nat.lt_size_self x))
    refine ⟨hx2, fun j hj => ?_⟩
    let z : ℕ × List Bool := (x, ((largestPrimeFactor x).bits.reverse).take j)
    have hz_fac : z ∈ FAC := ⟨hx2, List.take_prefix j _⟩
    have hz_len_gt : N₀ < (encFAC z).length := by
      simp only [z, encFAC_eq, length_encPair, encBits_apply]; omega
    have hz_len_le : (encFAC z).length ≤ 4 * (encNat x).length := by
      have hlp_le : (largestPrimeFactor x).bits.length ≤ (encNat x).length := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size (Nat.le_of_dvd (by omega) (largestPrimeFactor_dvd hx2))
      have hx_m2 : 2 ≤ (encNat x).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (show 2 = Nat.size 2 by decide) ▸ Nat.size_le_size hx2
      have htj : (((largestPrimeFactor x).bits.reverse).take j).length ≤ (encNat x).length := by
        simp only [List.length_take]
        exact (Nat.min_le_right _ _).trans (List.length_reverse.trans_le hlp_le)
      simp only [z, encFAC_eq, length_encPair, encBits_apply]; omega
    have hK_le_z : natRootFloor a_K b_K (encFAC z).length + C_pad + 1 ≤
        Kfn (encNat x).length := by
      dsimp only [Kfn]
      exact Nat.add_le_add_right
        (Nat.add_le_add_right (natRootFloor_mono haK hbK habK hz_len_le) C_pad) 1
    obtain ⟨P, hPlen, hPcons, hPdec⟩ := icTimeBounded_le_natCast_iff.mp
      ((hno_exc z hz_fac hz_len_gt).trans (Nat.cast_le.mpr hK_le_z))
    exact ⟨P, mem_allBitsLe_of_length_le hPlen, hPcons, hPdec⟩
  have hsolve_eq : solveFac = largestPrimeFactor := by
    funext x
    dsimp only [solveFac]
    by_cases hx : x < 2 ^ N₀
    · rw [ite_eq_left hx]
      have hnd : (exList.map Prod.fst).Nodup := by
        simpa [exList, Function.comp_def] using List.nodup_range (n := 2 ^ N₀)
      exact lookupList_eq_of_nodup hnd (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)
    · rw [ite_eq_right hx]
      obtain ⟨hx2, hwit_x⟩ := hx_wit x hx
      have hinit_x : initOrNone x = pruneInit Kfn x := ite_eq_right hx
      have hinit_p : pruneInit Kfn x = some (x, (encNat x).length + 1,
          allBitsLe (Kfn (encNat x).length), [[]], 0) := by
        simp [pruneInit, show ¬(x < 2) by omega]
      rw [hinit_x, hinit_p]
      exact pruneFactor_eq_largestPrimeFactor hprime_spec (Kfn (encNat x).length) x hx2 ht_mono
        hwit_x
  obtain ⟨D_i, D_e, hDi1, hDe1, hinit_O⟩ := computableInO_pruneInit (a := a_K) (b := b_K) C_pad
  obtain ⟨D_s, hDs1, hstep_O⟩ := computableInO_pruneStep htc ht_mono hprime_poly
  obtain ⟨c_s, hs_comp, _⟩ := hstep_O
  obtain ⟨c_td, htd⟩ := hs_comp.exists_computableTidilyInTimeAndSpace
  obtain ⟨c_it, hit⟩ := htd.iterateWhile (pruneRank_isLeast t primeB)
  have hit_ts := hit.computableInTimeAndSpace
  let costFn : PruneState → ℕ := fun s => match s with
    | none => 1
    | some (x, _, _, pos, _) =>
      ((encPrune s).length + 1) ^ D_s *
        (t (2 * (encNat x).length + 1 + listMax List.length pos) + 1) ^ D_s
  have hiter_O : ComputableInO iterStep encPrune encPrune
      (fun a => (pruneRank a + 1) * ((Finset.Iic (pruneRank a)).sup (fun n =>
        2 * (c_s * (costFn ((pruneStep t primeB)^[n] a) + 1)) +
        3 * (c_s * (costFn ((pruneStep t primeB)^[n] a) + 1)) + c_td) +
        c_it * ((Finset.Iic (pruneRank a)).sup
          (fun n => (encPrune ((pruneStep t primeB)^[n] a)).length) + 1)))
      (fun a => (c_it + 1) * ((Finset.Iic (pruneRank a)).sup (fun n =>
        c_td * (c_s * (costFn ((pruneStep t primeB)^[n] a) + 1) + 1)) +
        (Finset.Iic (pruneRank a)).sup
          (fun n => (encPrune ((pruneStep t primeB)^[n] a)).length) + 1)) :=
    ComputableInO.of_bounds hit_ts 1
      (fun a => by rw [one_mul]; exact Nat.le_add_right _ _)
      (fun a => by
        rw [one_mul]
        exact (Nat.mul_le_mul_right _ (Nat.le_succ c_it)).trans (Nat.le_add_right _ _))
      fun a => by
        have hl : (encPrune (iterStep a)).length ≤
            (Finset.Iic (pruneRank a)).sup
              (fun n => (encPrune ((pruneStep t primeB)^[n] a)).length) :=
          Finset.le_sup (f := fun n => (encPrune ((pruneStep t primeB)^[n] a)).length)
            (Finset.mem_Iic.mpr le_rfl)
        nlinarith
  have hltN0_poly : ComputableInPolyTime (fun x : ℕ => decide (x < 2 ^ N₀)) encNat encBool :=
    ComputableInPolyTime.binary_lt.comp (ComputableInPolyTime.id'.prod (.const (2 ^ N₀)))
  obtain ⟨D_lt, hltN0_O⟩ := qMainComputableInO_of_polyTime hltN0_poly
  obtain ⟨D_lk, hlook_O⟩ := qMainComputableInO_of_polyTime (computableInPolyTime_lookupList exList)
  obtain ⟨D_fin₀, hfin_O₀⟩ := qMainComputableInO_of_polyTime computableInPolyTime_pruneFin
  let D_fin := D_fin₀ + 1
  have hDfin1 : 1 ≤ D_fin := Nat.succ_pos _
  have hfin_O : ComputableInO pruneFin encPrune encNat
      (fun a => ((encPrune a).length + 1) ^ D_fin)
      (fun a => ((encPrune a).length + 1) ^ D_fin) :=
    hfin_O₀.mono 1
      (fun a => by
        rw [one_mul]
        exact (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)).trans (Nat.le_succ _))
      (fun a => by
        rw [one_mul]
        exact (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)).trans (Nat.le_succ _))
  have hnone0 : ComputableInO (fun _ : ℕ => (none : PruneState))
      encNat encPrune (fun x => (encNat x).length) (fun x => (encNat x).length) :=
    ComputableInO.const (none : PruneState)
  have hinitOr_O := (hltN0_O.ite hnone0 hinit_O).of_enc_eq (encC := encPrune)
    (g := initOrNone) fun x => by
      simp only [initOrNone]
      by_cases hx : x < 2 ^ N₀ <;> simp [hx]; rfl
  have hsolve_O := ((hltN0_O.ite hlook_O (hfin_O.comp (hiter_O.comp hinitOr_O))).of_enc_eq
    (encC := encNat) (g := solveFac) fun x => by
      simp only [solveFac, Function.comp_def]
      by_cases hx : x < 2 ^ N₀ <;> simp [hx]).of_enc_eq (encC := encNat)
    (g := largestPrimeFactor) fun x => congrArg encNat (congrFun hsolve_eq x).symm
  let D_all := D_lt + D_lk + D_i + 2 * D_fin + 2 * D_s + 7
  let D_exp := D_e + D_fin + D_s + 2
  let T_raw : ℕ → ℕ := fun m =>
    (m + 1) ^ D_all * 2 ^ (D_exp * natRootFloor a_K b_K (4 * m)) * (t (3 * m + 2) + 1) ^ D_s
  have hfac_in_time : FactoringComputableInTime T_raw := by
    have hK_le (m : ℕ) : Kfn m ≤ 4 * m + C_pad + 1 := by
      have := natRootFloor_le a_K b_K (4 * m)
      dsimp only [Kfn]; omega
    have hloop_inv (x : ℕ) (hx : ¬(x < 2 ^ N₀)) (n : ℕ) (hn : n ≤ (encNat x).length + 1) :
        PruneLoopInv (Kfn (encNat x).length) x n
          ((pruneStep t primeB)^[n] (initOrNone x)) := by
      obtain ⟨hx2, hwit_x⟩ := hx_wit x hx
      have hx2_lt : ¬(x < 2) := by omega
      have hinit_x : initOrNone x = some (x, (encNat x).length + 1,
          allBitsLe (Kfn (encNat x).length), [[]], 0) := by
        dsimp only [initOrNone]; rw [ite_eq_right hx, pruneInit, ite_eq_right hx2_lt]
      rw [hinit_x]
      exact (pruneStep_invariant hprime_spec (Kfn (encNat x).length) x hx2 ht_mono
        hwit_x n hn).1
    let C_pr := 32 * 2 ^ (C_pad + 2) * (C_pad + 10)
    have hstep_len (x : ℕ) (n : ℕ) (hn : n ≤ pruneRank (initOrNone x)) :
        (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length + 1 ≤
          C_pr * ((encNat x).length +
            1) ^ 2 * 2 ^ (natRootFloor a_K b_K (4 * (encNat x).length)) := by
      set m := (encNat x).length
      set u := natRootFloor a_K b_K (4 * m)
      have h1u : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ two_pos
      have h1m : 1 ≤ m + 1 := Nat.succ_pos m
      by_cases hx : x < 2 ^ N₀
      · have h0 : n = 0 := by
          have : initOrNone x = none := ite_eq_left hx
          rw [this] at hn; simpa [pruneRank] using hn
        subst h0
        rw [Function.iterate_zero_apply, show initOrNone x = none from ite_eq_left hx]
        simp only [encPrune_eq, encOption_none, List.length_nil]
        have : 1 ≤ C_pr * (m + 1) ^ 2 * 2 ^ u := by
          have h2p : 1 ≤ 2 ^ (C_pad + 2) := Nat.one_le_pow _ _ two_pos
          dsimp only [C_pr]
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
            (Nat.mul_pos (by omega) h2p) (by omega)) (Nat.pow_pos h1m)) h1u
        omega
      · have hx2 : 2 ≤ x :=
          (Nat.pow_le_pow_right two_pos (le_max_right L₀ 1)).trans (not_lt.mp hx)
        have hx2_lt : ¬(x < 2) := by omega
        have hinit_x : initOrNone x = some (x, m + 1, allBitsLe (Kfn m), [[]], 0) := by
          dsimp only [initOrNone]; rw [ite_eq_right hx, pruneInit, ite_eq_right hx2_lt]
        have hr_eq : pruneRank (initOrNone x) = m + 1 := by rw [hinit_x]; rfl
        rw [hr_eq] at hn
        obtain ⟨good, pos, best, hsn_eq, _, hblen, hgood_sub, hgood_len, hpos_len, hbx, _⟩ :=
          hloop_inv x hx n hn
        rw [hsn_eq]
        have hgl : (encList encBits good).length ≤
            (allBitsLe (Kfn m)).length * (2 * Kfn m + 2) := by
          refine (hlen_encList_bits_le good (Kfn m) fun P hP =>
            mem_allBitsLe_length (hgood_sub P hP)).trans ?_
          exact Nat.mul_le_mul_right _ hgood_len
        have hgl2 : (encList encBits good).length ≤
            2 ^ (Kfn m + 1) * (2 * Kfn m + 2) :=
          hgl.trans (Nat.mul_le_mul_right _ (length_allBitsLe_le (Kfn m)))
        have hpl : (encList encBits pos).length ≤
            2 * (allBitsLe (Kfn m)).length * (2 * (m + 1) + 2) := by
          refine (hlen_encList_bits_le pos (m + 1) fun b hb => by
            have := hblen b hb; omega).trans ?_
          exact Nat.mul_le_mul_right _ hpos_len
        have hpl2 : (encList encBits pos).length ≤
            2 * 2 ^ (Kfn m + 1) * (2 * m + 4) :=
          hpl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (length_allBitsLe_le (Kfn m))))
        have hbest_le : (encNat best).length ≤ m := by
          simpa only [m, encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hbx
        have h2K : 2 ^ (Kfn m + 1) = 2 ^ (C_pad + 2) * 2 ^ u := by
          dsimp only [Kfn]
          rw [show u + C_pad + 1 + 1 = (C_pad + 2) + u by omega, Nat.pow_add]
        have hKm : 2 * Kfn m + 2 ≤ 2 * (C_pad + 5) * (m + 1) := by
          have hKm0 := hK_le m
          have h1 : 4 * m + C_pad + 2 ≤ (C_pad + 5) * (m + 1) := by
            calc 4 * m + C_pad + 2 = (4 * m + 1) + (C_pad + 1) := by ring
              _ ≤ 4 * (m + 1) + (C_pad + 1) * (m + 1) :=
                  Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ h1m)
              _ = (C_pad + 5) * (m + 1) := by ring
          calc 2 * Kfn m + 2 ≤ 2 * (4 * m + C_pad + 2) := by omega
            _ ≤ 2 * ((C_pad + 5) * (m + 1)) := Nat.mul_le_mul_left 2 h1
            _ = 2 * (C_pad + 5) * (m + 1) := (mul_assoc _ _ _).symm
        have hrem_le : (encUnary (m + 1 - n)).length ≤ m + 1 := by
          simp only [encUnary_apply, List.length_replicate]; omega
        have hgl3 : (encList encBits good).length ≤
            2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u := by
          calc (encList encBits good).length
              ≤ 2 ^ (Kfn m + 1) * (2 * Kfn m + 2) := hgl2
            _ ≤ (2 ^ (C_pad + 2) * 2 ^ u) * (2 * (C_pad + 5) * (m + 1)) := by
                rw [h2K]; exact Nat.mul_le_mul_left _ hKm
            _ = 2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u := by ring
        have hpl3 : (encList encBits pos).length ≤
            8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u := by
          have h2m4 : 2 * m + 4 ≤ 4 * (m + 1) := by omega
          calc (encList encBits pos).length
              ≤ 2 * 2 ^ (Kfn m + 1) * (2 * m + 4) := hpl2
            _ ≤ 2 * (2 ^ (C_pad + 2) * 2 ^ u) * (4 * (m + 1)) := by
                rw [h2K]; exact Nat.mul_le_mul_left _ h2m4
            _ = 8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u := by ring
        simp only [encPrune_eq, encOption_some, List.length_cons, length_encPair]
        have hbase_sum :
            2 * m + 1 + (2 * (encUnary (m + 1 - n)).length + 1 +
              (2 * (encList encBits good).length + 1 +
                (2 * (encList encBits pos).length + 1 + (encNat best).length))) + 1 + 1 ≤
              16 * ((m + 1) * 2 ^ u) +
                4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) +
                4 * (8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) := by
          have hm_u : m + 1 ≤ (m + 1) * 2 ^ u := Nat.le_mul_of_pos_right _ h1u
          have h2g : 2 * (encList encBits good).length ≤
              4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) := by
            calc 2 * (encList encBits good).length
                ≤ 2 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) :=
                  Nat.mul_le_mul_left 2 hgl3
              _ ≤ 4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) := by
                  have := Nat.le_mul_of_pos_left
                    (2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) (by decide : 0 < 2)
                  omega
          have h2p : 2 * (encList encBits pos).length ≤
              4 * (8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) := by
            calc 2 * (encList encBits pos).length
                ≤ 2 * (8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) :=
                  Nat.mul_le_mul_left 2 hpl3
              _ ≤ 4 * (8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) := by
                  have := Nat.le_mul_of_pos_left
                    (8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) (by decide : 0 < 2)
                  omega
          have hlin : 2 * m + 1 + (2 * (encUnary (m + 1 - n)).length + 1 +
              (1 + (1 + (encNat best).length))) + 1 + 1 ≤ 16 * ((m + 1) * 2 ^ u) := by
            have hm0 : m ≤ m + 1 := Nat.le_succ m
            have hbl : (encNat best).length ≤ m + 1 := hbest_le.trans hm0
            have hsum5 : 2 * m + 2 * (encUnary (m + 1 - n)).length + (encNat best).length + 6 ≤
                16 * (m + 1) := by omega
            exact (by omega : 2 * m + 1 + (2 * (encUnary (m + 1 - n)).length + 1 +
                (1 + (1 + (encNat best).length))) + 1 + 1 =
              2 * m + 2 * (encUnary (m + 1 - n)).length + (encNat best).length + 6).le.trans
              (hsum5.trans (Nat.mul_le_mul_left 16 hm_u))
          omega
        refine hbase_sum.trans ?_
        have hcoeff : 16 + 4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2)) + 4 * (8 * 2 ^ (C_pad + 2)) ≤
            C_pr := by
          dsimp only [C_pr]
          have h2p : 1 ≤ 2 ^ (C_pad + 2) := Nat.one_le_pow _ _ two_pos
          calc 16 + 4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2)) + 4 * (8 * 2 ^ (C_pad + 2))
              ≤ 16 * 2 ^ (C_pad + 2) +
                  4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2)) + 4 * (8 * 2 ^ (C_pad + 2)) := by
                omega
            _ = (8 * C_pad + 88) * 2 ^ (C_pad + 2) := by ring
            _ ≤ (32 * (C_pad + 10)) * 2 ^ (C_pad + 2) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = 32 * 2 ^ (C_pad + 2) * (C_pad + 10) := by ring
        calc 16 * ((m + 1) * 2 ^ u) +
              4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u) +
              4 * (8 * 2 ^ (C_pad + 2) * (m + 1) * 2 ^ u)
            = (16 + 4 * (2 * (C_pad + 5) * 2 ^ (C_pad + 2)) + 4 * (8 * 2 ^ (C_pad + 2))) *
                ((m + 1) * 2 ^ u) := by ring
          _ ≤ C_pr * ((m + 1) * 2 ^ u) := Nat.mul_le_mul_right _ hcoeff
          _ ≤ C_pr * ((m + 1) ^ 2 * 2 ^ u) := by
              gcongr; exact Nat.le_self_pow (by decide : 2 ≠ 0) (m + 1)
          _ = C_pr * (m + 1) ^ 2 * 2 ^ u := by ring
    let C_step := (c_it + 1) * (2 * c_td * c_s + 2 * c_td + 10 * c_s + c_it + 12) * C_pr ^ D_s
    let C_all := 100 * ((C_pr + 1) ^ D_fin * (C_step + 1) + 1) * 2 ^ (D_e * (C_pad + 1) + 1)
    have hC_all_le : 1 + (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step + 2 * C_pr ^ D_fin) ≤ C_all := by
      dsimp only [C_all]
      set A := 2 ^ (D_e * (C_pad + 1))
      set K := (C_pr + 1) ^ D_fin * (C_step + 1) + 1
      have hA1 : 1 ≤ A := Nat.one_le_pow _ _ two_pos
      have h2p : 1 ≤ (C_pr + 1) ^ D_fin := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hK1 : 1 ≤ K := by omega
      have hcpr_K : C_pr ^ D_fin ≤ K :=
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans (Nat.le_succ _)
      have hstep_K : C_step ≤ K :=
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h2p)).trans (Nat.le_succ _)
      calc 1 + (1 + A + 2 * C_step + 2 * C_pr ^ D_fin)
          ≤ 6 * K + A := by omega
        _ ≤ 6 * (K * A) + K * A := Nat.add_le_add
            (Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_right K hA1)) (Nat.le_mul_of_pos_left A hK1)
        _ = 7 * (K * A) := by ring
        _ ≤ 100 * K * (2 * A) := by
            calc 7 * (K * A) ≤ 200 * (K * A) := Nat.mul_le_mul_right _ (by omega)
              _ = 100 * K * (2 * A) := by ring
        _ = 100 * K * 2 ^ (D_e * (C_pad + 1) + 1) := by rw [Nat.pow_succ, mul_comm A 2]
    have hKfn_mul (m : ℕ) : 2 ^ (D_e * Kfn m) ≤
        2 ^ (D_e * (C_pad + 1)) * 2 ^ (D_e * natRootFloor a_K b_K (4 * m)) := by
      dsimp only [Kfn]
      rw [add_assoc, mul_add, Nat.pow_add, mul_comm (2 ^ (D_e * natRootFloor a_K b_K (4 * m)))]
    have hstep_cost (x n : ℕ) (hn : n ≤ pruneRank (initOrNone x)) :
        costFn ((pruneStep t primeB)^[n] (initOrNone x)) ≤
          C_pr ^ D_s * (((encNat x).length + 1) ^ (2 * D_s) *
            (2 ^ natRootFloor a_K b_K (4 * (encNat x).length)) ^ D_s *
            (t (3 * (encNat x).length + 2) + 1) ^ D_s) := by
      set m := (encNat x).length
      set M := m + 1
      set u := natRootFloor a_K b_K (4 * m)
      set U := 2 ^ u
      set T := t (3 * m + 2) + 1
      have hM1 : 1 ≤ M := Nat.succ_pos m
      have hU1 : 1 ≤ U := Nat.one_le_pow _ _ two_pos
      have hT1 : 1 ≤ T := Nat.succ_pos _
      have h1pow : 1 ≤ C_pr ^ D_s * (M ^ (2 * D_s) * U ^ D_s * T ^ D_s) := by
        have hc : 1 ≤ C_pr := by
          dsimp only [C_pr]
          exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ two_pos)) (by omega)
        exact Nat.mul_pos (Nat.pow_pos hc)
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hM1) (Nat.pow_pos hU1)) (Nat.pow_pos hT1))
      cases hs : (pruneStep t primeB)^[n] (initOrNone x) with
      | none => simpa only [costFn] using h1pow
      | some q =>
        rcases q with ⟨x', rem, good, pos, best⟩
        have hx_ge : ¬(x < 2 ^ N₀) := by
          intro hlt
          have h0 : n = 0 := by
            have : initOrNone x = none := ite_eq_left hlt
            rw [this] at hn; simpa [pruneRank] using hn
          subst h0
          rw [Function.iterate_zero_apply, show initOrNone x = none from ite_eq_left hlt] at hs
          cases hs
        have hx2 : 2 ≤ x :=
          (Nat.pow_le_pow_right two_pos (le_max_right L₀ 1)).trans (not_lt.mp hx_ge)
        have hx2_lt : ¬(x < 2) := by omega
        have hinit_x : initOrNone x = some (x, m + 1, allBitsLe (Kfn m), [[]], 0) := by
          dsimp only [initOrNone]; rw [ite_eq_right hx_ge, pruneInit, ite_eq_right hx2_lt]
        have hr_eq : pruneRank (initOrNone x) = m + 1 := by rw [hinit_x]; rfl
        obtain ⟨g0, p0, b0, hinv_eq, _, hblen, _, _, _, _, _⟩ := hloop_inv x hx_ge n (hr_eq ▸ hn)
        rw [hs] at hinv_eq
        cases hinv_eq
        have hlen_p : ((encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length + 1) ^ D_s ≤
            C_pr ^ D_s * (M ^ (2 * D_s) * U ^ D_s) := by
          have h1 := Nat.pow_le_pow_left (hstep_len x n hn) D_s
          refine h1.trans_eq ?_
          dsimp only [M, m, U, u]
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          ring
        have hpos_le : listMax List.length pos ≤ m + 1 := listMax_le fun b hb => by
          have := hblen b hb; omega
        have ht_le : (t (2 * (encNat x).length + 1 + listMax List.length pos) + 1) ^ D_s ≤
            T ^ D_s :=
          Nat.pow_le_pow_left (Nat.add_le_add_right (ht_mono (by omega)) 1) D_s
        dsimp only [costFn]
        rw [← hs]
        refine (Nat.mul_le_mul hlen_p ht_le).trans_eq ?_
        dsimp only [M, m, U, u, T]; ring
    have hsup_len (x : ℕ) :
        (Finset.Iic (pruneRank (initOrNone x))).sup
          (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) ≤
          C_pr * ((encNat x).length + 1) ^ 2 * 2 ^ natRootFloor a_K b_K (4 * (encNat x).length) :=
      Finset.sup_le fun n hn => by have := hstep_len x n (Finset.mem_Iic.mp hn); omega
    have hcommon (x : ℕ) :
        let m := (encNat x).length
        let M := m + 1
        let U := 2 ^ natRootFloor a_K b_K (4 * m)
        let T := t (3 * m + 2) + 1
        M ^ D_lt ≤ T_raw m ∧ M ^ D_lk ≤ T_raw m ∧ M ≤ T_raw m ∧
        M ^ D_i * 2 ^ (D_e * Kfn m) ≤ 2 ^ (D_e * (C_pad + 1)) * T_raw m ∧
        ((encPrune (iterStep (initOrNone x))).length + 1) ^ D_fin ≤ C_pr ^ D_fin * T_raw m ∧
        M ^ (2 * D_s + 3) * U ^ D_s * T ^ D_s ≤ T_raw m ∧
        M ^ (2 * D_s + 2) * U ^ D_s * T ^ D_s ≤ T_raw m ∧
        pruneRank (initOrNone x) + 1 ≤ 2 * M := by
      set m := (encNat x).length
      set M := m + 1
      set u := natRootFloor a_K b_K (4 * m)
      set U := 2 ^ u
      set T := t (3 * m + 2) + 1
      have hM1 : 1 ≤ M := Nat.succ_pos m
      have hU1 : 1 ≤ U := Nat.one_le_pow _ _ two_pos
      have hT1 : 1 ≤ T := Nat.succ_pos _
      have hTraw_eq : T_raw m = M ^ D_all * U ^ D_exp * T ^ D_s := by
        dsimp only [T_raw, M, U, T, u]
        rw [← Nat.pow_mul, mul_comm u D_exp]
      have hpow_M {k : ℕ} (hk : k ≤ D_all) : M ^ k ≤ T_raw m := by
        rw [hTraw_eq]
        exact ((Nat.pow_le_pow_right hM1 hk).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos hU1))).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos hT1))
      refine ⟨hpow_M (by omega), hpow_M (by omega), (pow_one M).symm.trans_le (hpow_M (by omega)),
          ?_, ?_, ?_, ?_, ?_⟩
      · have hm_i : M ^ D_i ≤ M ^ D_all := Nat.pow_le_pow_right hM1 (by omega)
        have hu_e : U ^ D_e ≤ U ^ D_exp := Nat.pow_le_pow_right hU1 (by omega)
        have h2k : 2 ^ (D_e * Kfn m) ≤ 2 ^ (D_e * (C_pad + 1)) * U ^ D_e := by
          calc 2 ^ (D_e * Kfn m)
              ≤ 2 ^ (D_e * (C_pad + 1)) * 2 ^ (D_e * u) := hKfn_mul m
            _ = 2 ^ (D_e * (C_pad + 1)) * U ^ D_e := by
                dsimp only [U]
                rw [← Nat.pow_mul, mul_comm u D_e]
        calc M ^ D_i * 2 ^ (D_e * Kfn m)
            ≤ M ^ D_i * (2 ^ (D_e * (C_pad + 1)) * U ^ D_e) := Nat.mul_le_mul_left _ h2k
          _ = 2 ^ (D_e * (C_pad + 1)) * (M ^ D_i * U ^ D_e) := by ring
          _ ≤ 2 ^ (D_e * (C_pad + 1)) * (M ^ D_all * U ^ D_exp * T ^ D_s) :=
              Nat.mul_le_mul_left _ ((Nat.mul_le_mul hm_i hu_e).trans
                (Nat.le_mul_of_pos_right _ (Nat.pow_pos hT1)))
          _ = 2 ^ (D_e * (C_pad + 1)) * T_raw m := by rw [hTraw_eq]
      · have h1 := Nat.pow_le_pow_left (hstep_len x (pruneRank (initOrNone x)) le_rfl) D_fin
        have h2 : ((encPrune (iterStep (initOrNone x))).length + 1) ^ D_fin ≤
            C_pr ^ D_fin * M ^ (2 * D_fin) * U ^ D_fin := by
          refine h1.trans_eq ?_
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
        rw [hTraw_eq]
        have hm_p : M ^ (2 * D_fin) ≤ M ^ D_all := Nat.pow_le_pow_right hM1 (by omega)
        have hu_p : U ^ D_fin ≤ U ^ D_exp := Nat.pow_le_pow_right hU1 (by omega)
        calc ((encPrune (iterStep (initOrNone x))).length + 1) ^ D_fin
            ≤ C_pr ^ D_fin * (M ^ (2 * D_fin) * U ^ D_fin) :=
              h2.trans_eq (mul_assoc _ _ _)
          _ ≤ C_pr ^ D_fin * (M ^ D_all * U ^ D_exp * T ^ D_s) :=
              Nat.mul_le_mul_left _ ((Nat.mul_le_mul hm_p hu_p).trans
                (Nat.le_mul_of_pos_right _ (Nat.pow_pos hT1)))
      · rw [hTraw_eq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right hM1 (by omega)) (Nat.pow_le_pow_right hU1 (by omega)))
      · rw [hTraw_eq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right hM1 (by omega)) (Nat.pow_le_pow_right hU1 (by omega)))
      · by_cases hx : x < 2 ^ N₀
        · rw [show initOrNone x = none from ite_eq_left hx]; simp [pruneRank]; omega
        · have hx2 : 2 ≤ x :=
            (Nat.pow_le_pow_right two_pos (le_max_right L₀ 1)).trans (not_lt.mp hx)
          have hx2_lt : ¬(x < 2) := by omega
          rw [show initOrNone x = some (x, m + 1, allBitsLe (Kfn m), [[]], 0) from by
            dsimp only [initOrNone]; rw [ite_eq_right hx, pruneInit, ite_eq_right hx2_lt]]
          simp [pruneRank]
    have hfin_bound_T (x : ℕ) :
        ((encNat x).length + 1) ^ D_lt +
          (if decide (x < 2 ^ N₀) = true then ((encNat x).length + 1) ^ D_lk
          else ((((encNat x).length + 1) ^ D_lt +
            (if decide (x < 2 ^ N₀) = true then (encNat x).length
            else ((encNat x).length + 1) ^ D_i * 2 ^ (D_e * Kfn (encNat x).length))) +
            (pruneRank (initOrNone x) + 1) * ((Finset.Iic (pruneRank (initOrNone x))).sup
              (fun n => 2 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) +
                3 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) + c_td) +
              c_it * ((Finset.Iic (pruneRank (initOrNone x))).sup
                (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) + 1))) +
            ((encPrune (iterStep (initOrNone x))).length + 1) ^ D_fin) ≤
          C_all * (T_raw (encNat x).length + 1) := by
      set m := (encNat x).length; set M := m + 1; set u := natRootFloor a_K b_K (4 * m)
      set U := 2 ^ u; set T := t (3 * m + 2) + 1
      have hM1 : 1 ≤ M := Nat.succ_pos m
      have hU1 : 1 ≤ U := Nat.one_le_pow _ _ two_pos
      have hT1 : 1 ≤ T := Nat.succ_pos _
      obtain ⟨hlt_pow, hlk_pow, hm_traw, hinit_pow, hfin_raw, hiter_m3, _, hrank_le⟩ := hcommon x
      set B := M ^ (2 * D_s) * U ^ D_s * T ^ D_s
      have hB1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hM1) (Nat.pow_pos hU1))
        (Nat.pow_pos hT1)
      have hcpr1 : 1 ≤ C_pr ^ D_s := Nat.one_le_pow _ _ (by dsimp only [C_pr]; positivity)
      have hsup_t :
          (Finset.Iic (pruneRank (initOrNone x))).sup (fun n =>
            2 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) +
            3 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) + c_td) ≤
            (5 * c_s + c_td) * C_pr ^ D_s * B + (5 * c_s + c_td) := Finset.sup_le fun n hn => by
        have hs : costFn ((pruneStep t primeB)^[n] (initOrNone x)) ≤ C_pr ^ D_s * B := by
          simpa [B, M, m, U, u, T, mul_assoc] using hstep_cost x n (Finset.mem_Iic.mp hn)
        calc 2 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) +
              3 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) + c_td
            = 5 * c_s * costFn ((pruneStep t primeB)^[n] (initOrNone x)) + (5 * c_s + c_td) := by
              ring
          _ ≤ (5 * c_s + c_td) * (C_pr ^ D_s * B) + (5 * c_s + c_td) :=
              Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_add_right _ _) hs) _
          _ = (5 * c_s + c_td) * C_pr ^ D_s * B + (5 * c_s + c_td) := by ring
      have hU_B : C_pr * M ^ 2 * U + 1 ≤ C_pr ^ D_s * (M ^ 2 * B) + 1 := by
        have hc1 : C_pr ≤ C_pr ^ D_s := Nat.le_self_pow (by omega) _
        have hU_le : U ≤ U ^ D_s := Nat.le_self_pow (by omega) _
        have hU_B0 : U ≤ B := hU_le.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hM1)).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos hT1)))
        calc C_pr * M ^ 2 * U + 1
            ≤ C_pr ^ D_s * M ^ 2 * B + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc1) hU_B0) 1
          _ = C_pr ^ D_s * (M ^ 2 * B) + 1 := by rw [mul_assoc]
      have h1m2b : 1 ≤ M ^ 2 * B := Nat.mul_pos (Nat.pow_pos hM1) hB1
      have h1cm2b : 1 ≤ C_pr ^ D_s * (M ^ 2 * B) := Nat.mul_pos hcpr1 h1m2b
      have hb_m2 : B ≤ M ^ 2 * B := Nat.le_mul_of_pos_left _ (Nat.pow_pos hM1)
      have hsum_in :
          ((5 * c_s + c_td) * C_pr ^ D_s * B + (5 * c_s + c_td)) +
            c_it * (C_pr ^ D_s * (M ^ 2 * B) + 1) ≤ C_step * (M ^ 2 * B) := by
        have hc_le : 5 * c_s + c_td + (5 * c_s + c_td) + 2 * c_it ≤
            (c_it + 1) * (2 * c_td * c_s + 2 * c_td + 10 * c_s + c_it + 12) := by
          calc 5 * c_s + c_td + (5 * c_s + c_td) + 2 * c_it
              ≤ 1 * (2 * c_td * c_s + 2 * c_td + 10 * c_s) + (c_it + 1) * 2 := by omega
            _ ≤ (c_it + 1) * (2 * c_td * c_s + 2 * c_td + 10 * c_s) + (c_it + 1) * (c_it + 12) :=
                Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_left 1 c_it))
                  (Nat.mul_le_mul_left (c_it + 1) (by omega))
            _ = (c_it + 1) * (2 * c_td * c_s + 2 * c_td + 10 * c_s + c_it + 12) := by ring
        have hm1 : (5 * c_s + c_td) * C_pr ^ D_s * B ≤
            (5 * c_s + c_td) * (C_pr ^ D_s * (M ^ 2 * B)) :=
          (mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb_m2))
        have hm2 : 5 * c_s + c_td ≤ (5 * c_s + c_td) * (C_pr ^ D_s * (M ^ 2 * B)) :=
          Nat.le_mul_of_pos_right _ h1cm2b
        have hm3 : c_it * (C_pr ^ D_s * (M ^ 2 * B) + 1) ≤
            (2 * c_it) * (C_pr ^ D_s * (M ^ 2 * B)) := by
          have h2cb : C_pr ^ D_s * (M ^ 2 * B) + 1 ≤ 2 * (C_pr ^ D_s * (M ^ 2 * B)) := by omega
          calc c_it * (C_pr ^ D_s * (M ^ 2 * B) + 1)
              ≤ c_it * (2 * (C_pr ^ D_s * (M ^ 2 * B))) := Nat.mul_le_mul_left _ h2cb
            _ = 2 * c_it * (C_pr ^ D_s * (M ^ 2 * B)) := by
                rw [← mul_assoc, mul_comm c_it 2]
        have hsum_le : ((5 * c_s + c_td) * C_pr ^ D_s * B + (5 * c_s + c_td)) +
            c_it * (C_pr ^ D_s * (M ^ 2 * B) + 1) ≤
            (5 * c_s + c_td + (5 * c_s + c_td) + 2 * c_it) * (C_pr ^ D_s * (M ^ 2 * B)) := by
          rw [add_mul _ (2 * c_it), add_mul (5 * c_s + c_td) (5 * c_s + c_td)]
          exact Nat.add_le_add (Nat.add_le_add hm1 hm2) hm3
        calc _ ≤ (5 * c_s + c_td + (5 * c_s + c_td) + 2 * c_it) * (C_pr ^ D_s * (M ^ 2 * B)) :=
              hsum_le
          _ ≤ (c_it + 1) * (2 * c_td * c_s + 2 * c_td + 10 * c_s + c_it + 12) *
                (C_pr ^ D_s * (M ^ 2 * B)) := Nat.mul_le_mul_right _ hc_le
          _ = C_step * (M ^ 2 * B) := by dsimp only [C_step]; simp only [mul_assoc]
      have hiter_t :
          (pruneRank (initOrNone x) + 1) * ((Finset.Iic (pruneRank (initOrNone x))).sup (fun n =>
            2 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) +
            3 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) + c_td) +
            c_it * ((Finset.Iic (pruneRank (initOrNone x))).sup
              (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) + 1)) ≤
            2 * C_step * T_raw m := by
        have hsl : (Finset.Iic (pruneRank (initOrNone x))).sup
            (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) ≤
            C_pr * M ^ 2 * U := hsup_len x
        have hlen_u := (Nat.add_le_add_right hsl 1).trans hU_B
        have hmul_eq : (2 * M) * (C_step * (M ^ 2 * B)) =
            2 * C_step * (M ^ (2 * D_s + 3) * U ^ D_s * T ^ D_s) := by
          dsimp only [B]
          rw [show 2 * D_s + 3 = 2 + 1 + 2 * D_s by omega, pow_add, pow_add, pow_one]; ac_rfl
        calc _ ≤ (2 * M) * (C_step * (M ^ 2 * B)) :=
              Nat.mul_le_mul hrank_le ((Nat.add_le_add hsup_t
                (Nat.mul_le_mul_left c_it hlen_u)).trans hsum_in)
          _ = 2 * C_step * (M ^ (2 * D_s + 3) * U ^ D_s * T ^ D_s) := hmul_eq
          _ ≤ 2 * C_step * T_raw m := Nat.mul_le_mul_left _ hiter_m3
      have hTraw_pos : 1 ≤ T_raw m := hM1.trans hm_traw
      have hinit_in :
          M ^ D_lt + M ^ D_i * 2 ^ (D_e * Kfn m) ≤
            (1 + 2 ^ (D_e * (C_pad + 1))) * T_raw m := by
        rw [add_mul 1 (2 ^ (D_e * (C_pad + 1))) (T_raw m), one_mul]
        exact Nat.add_le_add hlt_pow hinit_pow
      have hc_le : 1 + (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step + C_pr ^ D_fin) ≤ C_all :=
        (by omega : 1 + (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step + C_pr ^ D_fin) ≤
          1 + (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step + 2 * C_pr ^ D_fin)).trans hC_all_le
      have hite_b :
          (if decide (x < 2 ^ N₀) = true then M ^ D_lk
          else (M ^ D_lt + (if decide (x < 2 ^ N₀) = true then m else M ^ D_i * 2 ^ (D_e * Kfn m)) +
            ((pruneRank (initOrNone x) + 1) * ((Finset.Iic (pruneRank (initOrNone x))).sup (fun n =>
              2 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) +
              3 * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1)) + c_td) +
              c_it * ((Finset.Iic (pruneRank (initOrNone x))).sup
                (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) + 1))) +
            ((encPrune (iterStep (initOrNone x))).length + 1) ^ D_fin)) ≤
          (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step + C_pr ^ D_fin) * T_raw m := by
        split_ifs
        · exact hlk_pow.trans (Nat.le_mul_of_pos_left _ (by positivity))
        · have hs := Nat.add_le_add (Nat.add_le_add hinit_in hiter_t) hfin_raw
          rw [add_mul (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step) (C_pr ^ D_fin) (T_raw m),
            add_mul (1 + 2 ^ (D_e * (C_pad + 1))) (2 * C_step) (T_raw m)]
          exact hs
      calc M ^ D_lt + _ ≤ (1 + (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step + C_pr ^ D_fin)) *
              T_raw m := by
            rw [add_mul 1 _ (T_raw m), one_mul]
            exact Nat.add_le_add hlt_pow hite_b
        _ ≤ C_all * T_raw m := Nat.mul_le_mul_right _ hc_le
        _ ≤ C_all * (T_raw m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hfin_bound_S (x : ℕ) :
        ((encNat x).length + 1) ^ D_lt +
          (if decide (x < 2 ^ N₀) = true then ((encNat x).length + 1) ^ D_lk
          else ((((encNat x).length + 1) ^ D_lt +
            (if decide (x < 2 ^ N₀) = true then (encNat x).length
            else ((encNat x).length + 1) ^ D_i * 2 ^ (D_e * Kfn (encNat x).length))) +
            (c_it + 1) * ((Finset.Iic (pruneRank (initOrNone x))).sup (fun n =>
              c_td * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1) + 1)) +
              (Finset.Iic (pruneRank (initOrNone x))).sup
                (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) + 1)) +
            ((encPrune (iterStep (initOrNone x))).length + 1) ^ D_fin) ≤
          C_all * (T_raw (encNat x).length + 1) := by
      set m := (encNat x).length; set M := m + 1; set u := natRootFloor a_K b_K (4 * m)
      set U := 2 ^ u; set T := t (3 * m + 2) + 1
      have hM1 : 1 ≤ M := Nat.succ_pos m
      have hU1 : 1 ≤ U := Nat.one_le_pow _ _ two_pos
      have hT1 : 1 ≤ T := Nat.succ_pos _
      obtain ⟨hlt_pow, hlk_pow, hm_traw, hinit_pow, hfin_raw, _, hiter_m2, _⟩ := hcommon x
      set B := M ^ (2 * D_s) * U ^ D_s * T ^ D_s
      have hB1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hM1) (Nat.pow_pos hU1))
        (Nat.pow_pos hT1)
      have hcpr1 : 1 ≤ C_pr ^ D_s := Nat.one_le_pow _ _ (by dsimp only [C_pr]; positivity)
      have hsup_s :
          (Finset.Iic (pruneRank (initOrNone x))).sup (fun n =>
            c_td * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1) + 1)) ≤
            (2 * c_td * c_s + c_td) * (C_pr ^ D_s * B) := Finset.sup_le fun n hn => by
        have hs : costFn ((pruneStep t primeB)^[n] (initOrNone x)) ≤ C_pr ^ D_s * B := by
          simpa [B, M, m, U, u, T, mul_assoc] using hstep_cost x n (Finset.mem_Iic.mp hn)
        have h1cb : 1 ≤ C_pr ^ D_s * B := Nat.mul_pos hcpr1 hB1
        calc c_td * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1) + 1)
            ≤ c_td * (c_s * (C_pr ^ D_s * B + C_pr ^ D_s * B) + C_pr ^ D_s * B) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add
                (Nat.mul_le_mul_left _ (Nat.add_le_add hs h1cb)) h1cb)
          _ = (2 * c_td * c_s + c_td) * (C_pr ^ D_s * B) := by ring
      have hU_B : C_pr * M ^ 2 * U + 1 ≤ C_pr ^ D_s * (M ^ 2 * B) + 1 := by
        have hc1 : C_pr ≤ C_pr ^ D_s := Nat.le_self_pow (by omega) _
        have hU_le : U ≤ U ^ D_s := Nat.le_self_pow (by omega) _
        have hU_B0 : U ≤ B := hU_le.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hM1)).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos hT1)))
        calc C_pr * M ^ 2 * U + 1
            ≤ C_pr ^ D_s * M ^ 2 * B + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc1) hU_B0) 1
          _ = C_pr ^ D_s * (M ^ 2 * B) + 1 := by rw [mul_assoc]
      have h1m2b : 1 ≤ M ^ 2 * B := Nat.mul_pos (Nat.pow_pos hM1) hB1
      have h1cm2b : 1 ≤ C_pr ^ D_s * (M ^ 2 * B) := Nat.mul_pos hcpr1 h1m2b
      have hb_m2 : B ≤ M ^ 2 * B := Nat.le_mul_of_pos_left _ (Nat.pow_pos hM1)
      have hiter_s :
          (c_it + 1) * ((Finset.Iic (pruneRank (initOrNone x))).sup (fun n =>
            c_td * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1) + 1)) +
            (Finset.Iic (pruneRank (initOrNone x))).sup
              (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) + 1) ≤
            C_step * T_raw m := by
        have hm_s1 : (2 * c_td * c_s + c_td) * (C_pr ^ D_s * B) ≤
            (2 * c_td * c_s + c_td) * (C_pr ^ D_s * (M ^ 2 * B)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb_m2)
        have hstep1 : (2 * c_td * c_s + c_td) * (C_pr ^ D_s * B) + C_pr * M ^ 2 * U + 1 ≤
            (2 * c_td * c_s + c_td + 2) * (C_pr ^ D_s * (M ^ 2 * B)) := by
          have h2 : C_pr ^ D_s * (M ^ 2 * B) + 1 ≤ 2 * (C_pr ^ D_s * (M ^ 2 * B)) := by omega
          rw [add_assoc _ (C_pr * M ^ 2 * U) 1,
            add_mul (2 * c_td * c_s + c_td) 2 (C_pr ^ D_s * (M ^ 2 * B))]
          exact Nat.add_le_add hm_s1 (hU_B.trans h2)
        have hcoeff : 2 * c_td * c_s + c_td + 2 ≤
            2 * c_td * c_s + 2 * c_td + 10 * c_s + c_it + 12 := by omega
        have hmul_b : M ^ 2 * B ≤ T_raw m := by
          dsimp only [B]
          rw [← mul_assoc, ← mul_assoc, ← pow_add, add_comm 2 (2 * D_s)]
          exact hiter_m2
        have hsl : (Finset.Iic (pruneRank (initOrNone x))).sup
            (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) ≤
            C_pr * M ^ 2 * U := hsup_len x
        calc _ ≤ (c_it + 1) * ((2 * c_td * c_s + c_td) * (C_pr ^ D_s * B) + C_pr * M ^ 2 * U +
              1) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hsup_s hsl) le_rfl)
          _ ≤ (c_it + 1) * ((2 * c_td * c_s + c_td + 2) * (C_pr ^ D_s * (M ^ 2 * B))) :=
              Nat.mul_le_mul_left _ hstep1
          _ ≤ (c_it + 1) * ((2 * c_td * c_s + 2 * c_td + 10 * c_s + c_it + 12) *
                (C_pr ^ D_s * (M ^ 2 * B))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcoeff)
          _ = C_step * (M ^ 2 * B) := by dsimp only [C_step]; simp only [mul_assoc]
          _ ≤ C_step * T_raw m := Nat.mul_le_mul_left _ hmul_b
      have hTraw_pos : 1 ≤ T_raw m := hM1.trans hm_traw
      have hinit_in :
          M ^ D_lt + M ^ D_i * 2 ^ (D_e * Kfn m) ≤
            (1 + 2 ^ (D_e * (C_pad + 1))) * T_raw m := by
        rw [add_mul 1 (2 ^ (D_e * (C_pad + 1))) (T_raw m), one_mul]
        exact Nat.add_le_add hlt_pow hinit_pow
      have hc_le : 1 + (1 + 2 ^ (D_e * (C_pad + 1)) + C_step + C_pr ^ D_fin) ≤ C_all :=
        (by omega : 1 + (1 + 2 ^ (D_e * (C_pad + 1)) + C_step + C_pr ^ D_fin) ≤
          1 + (1 + 2 ^ (D_e * (C_pad + 1)) + 2 * C_step + 2 * C_pr ^ D_fin)).trans hC_all_le
      have hite_b :
          (if decide (x < 2 ^ N₀) = true then M ^ D_lk
          else (M ^ D_lt + (if decide (x < 2 ^ N₀) = true then m else M ^ D_i * 2 ^ (D_e * Kfn m)) +
            (c_it + 1) * ((Finset.Iic (pruneRank (initOrNone x))).sup (fun n =>
              c_td * (c_s * (costFn ((pruneStep t primeB)^[n] (initOrNone x)) + 1) + 1)) +
              (Finset.Iic (pruneRank (initOrNone x))).sup
                (fun n => (encPrune ((pruneStep t primeB)^[n] (initOrNone x))).length) + 1) +
            ((encPrune (iterStep (initOrNone x))).length + 1) ^ D_fin)) ≤
          (1 + 2 ^ (D_e * (C_pad + 1)) + C_step + C_pr ^ D_fin) * T_raw m := by
        split_ifs
        · exact hlk_pow.trans (Nat.le_mul_of_pos_left _ (by positivity))
        · have hs := Nat.add_le_add (Nat.add_le_add hinit_in hiter_s) hfin_raw
          rw [add_mul (1 + 2 ^ (D_e * (C_pad + 1)) + C_step) (C_pr ^ D_fin) (T_raw m),
            add_mul (1 + 2 ^ (D_e * (C_pad + 1))) C_step (T_raw m)]
          exact hs
      calc M ^ D_lt + _ ≤ (1 + (1 + 2 ^ (D_e * (C_pad + 1)) + C_step + C_pr ^ D_fin)) *
              T_raw m := by
            rw [add_mul 1 _ (T_raw m), one_mul]
            exact Nat.add_le_add hlt_pow hite_b
        _ ≤ C_all * T_raw m := Nat.mul_le_mul_right _ hc_le
        _ ≤ C_all * (T_raw m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact ⟨T_raw,
      hsolve_O.mono C_all
        (fun x => by dsimp only [Function.comp_def]; exact hfin_bound_T x)
        (fun x => by dsimp only [Function.comp_def]; exact hfin_bound_S x)⟩
  have heps_le1 : ε ≤ 1 := factoring_hard_le_one hHard
  let r₁ := max r_t ((a_K : ℝ) / b_K)
  have hr1_pos : 0 < r₁ := lt_of_lt_of_le hr_t (le_max_left _ _)
  have hr1_lt : r₁ < ε := max_lt hrt_ε hKε
  have hr1_lt1 : r₁ < 1 := hr1_lt.trans_le heps_le1
  have hrt_lt1 : r_t < 1 := hrt_ε.trans_le heps_le1
  have hK_lt1 : (a_K : ℝ) / b_K < 1 := hKε.trans_le heps_le1
  have hpoly_ev := poly_mul_two_pow_eventually_le (c₁ := D_all + D_s)
    (c₂ := 4 * D_exp + 5 * D_s) hr1_pos hr1_lt
  have ht_shift : ∀ᶠ m : ℕ in Filter.atTop,
      (t (3 * m + 2) : ℝ) ≤ (2 : ℝ) ^ (((3 * m + 2 : ℕ) : ℝ) ^ r_t) := by
    rw [Filter.eventually_atTop] at ht_ev ⊢
    obtain ⟨M₀, hM₀⟩ := ht_ev
    exact ⟨M₀, fun m hm => hM₀ (3 * m + 2) (by omega)⟩
  have hev : ∀ᶠ m : ℕ in Filter.atTop, (T_raw m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ ε) := by
    filter_upwards [hpoly_ev, ht_shift, Filter.eventually_ge_atTop 1] with m hpm htm hm1
    have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hpow_le_r1 : (m : ℝ) ^ r_t ≤ (m : ℝ) ^ r₁ :=
      Real.rpow_le_rpow_of_exponent_le hmr (le_max_left _ _)
    have hpow_K_r1 : (m : ℝ) ^ ((a_K : ℝ) / b_K) ≤ (m : ℝ) ^ r₁ :=
      Real.rpow_le_rpow_of_exponent_le hmr (le_max_right _ _)
    have h3m2 : (((3 * m + 2 : ℕ) : ℝ)) ≤ 5 * (m : ℝ) := by
      push_cast; linarith
    have h5pow : (5 : ℝ) ^ r_t ≤ 5 := by
      calc (5 : ℝ) ^ r_t ≤ (5 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hrt_lt1.le
        _ = 5 := Real.rpow_one 5
    have ht_bnd : ((t (3 * m + 2) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) ^ r₁) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((3 * m + 2 : ℕ) : ℝ) ^ r_t) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (((3 * m + 2 : ℕ) : ℝ)) ^ r_t ≤ (5 : ℝ) * (m : ℝ) ^ r₁ := by
        calc (((3 * m + 2 : ℕ) : ℝ)) ^ r_t ≤ (5 * (m : ℝ)) ^ r_t :=
              Real.rpow_le_rpow (by positivity) h3m2 hr_t.le
          _ = (5 : ℝ) ^ r_t * (m : ℝ) ^ r_t := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 5 * (m : ℝ) ^ r₁ := mul_le_mul h5pow hpow_le_r1 (by positivity) (by norm_num)
      calc ((t (3 * m + 2) + 1 : ℕ) : ℝ) = (t (3 * m + 2) : ℝ) + 1 := by push_cast; ring
        _ ≤ 2 * (2 : ℝ) ^ (((3 * m + 2 : ℕ) : ℝ) ^ r_t) := by linarith
        _ ≤ 2 * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) ^ r₁) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2)
              (by norm_num)
    have hTDs : (((t (3 * m + 2) + 1 : ℕ) : ℝ) ^ D_s) ≤
        (m + 1 : ℝ) ^ D_s * (2 : ℝ) ^ (((5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁) := by
      have h2m : (2 : ℝ) ^ D_s ≤ (m + 1 : ℝ) ^ D_s :=
        pow_le_pow_left₀ (by norm_num) (by linarith) D_s
      calc (((t (3 * m + 2) + 1 : ℕ) : ℝ) ^ D_s)
          ≤ ((2 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) ^ r₁)) ^ D_s :=
            pow_le_pow_left₀ (by positivity) ht_bnd D_s
        _ = (2 : ℝ) ^ D_s * ((2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) ^ r₁)) ^ D_s := mul_pow _ _ _
        _ ≤ (m + 1 : ℝ) ^ D_s * (2 : ℝ) ^ (((5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁) := by
            refine mul_le_mul h2m ?_ (by positivity) (by positivity)
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
            apply le_of_eq; congr 1; push_cast; ring
    have hu_bnd : (natRootFloor a_K b_K (4 * m) : ℝ) ≤ 4 * (m : ℝ) ^ r₁ := by
      have h1 : (natRootFloor a_K b_K (4 * m) : ℝ) ≤ ((4 * m : ℕ) : ℝ) ^ ((a_K : ℝ) / b_K) :=
        natRootFloor_le_rpow hbK (4 * m)
      have h4pow : (4 : ℝ) ^ ((a_K : ℝ) / b_K) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_lt1.le).trans_eq (Real.rpow_one 4)
      calc (natRootFloor a_K b_K (4 * m) : ℝ)
          ≤ (4 * (m : ℝ)) ^ ((a_K : ℝ) / b_K) := by simpa using h1
        _ = (4 : ℝ) ^ ((a_K : ℝ) / b_K) * (m : ℝ) ^ ((a_K : ℝ) / b_K) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (m : ℝ) ^ r₁ := mul_le_mul h4pow hpow_K_r1 (by positivity) (by norm_num)
    have hU_bnd : (((2 ^ (D_exp * natRootFloor a_K b_K (4 * m)) : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (((4 * D_exp : ℕ) : ℝ) * (m : ℝ) ^ r₁) := by
      have h1 : (((D_exp * natRootFloor a_K b_K (4 * m) : ℕ) : ℝ)) ≤
          ((4 * D_exp : ℕ) : ℝ) * (m : ℝ) ^ r₁ := by push_cast; nlinarith
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) _]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    calc (T_raw m : ℝ)
        = (m + 1 : ℝ) ^ D_all * (((2 ^ (D_exp * natRootFloor a_K b_K (4 * m)) : ℕ) : ℝ)) *
            (((t (3 * m + 2) + 1 : ℕ) : ℝ) ^ D_s) := by
          dsimp only [T_raw]; push_cast; ring
      _ ≤ (m + 1 : ℝ) ^ D_all * (2 : ℝ) ^ (((4 * D_exp : ℕ) : ℝ) * (m : ℝ) ^ r₁) *
            ((m + 1 : ℝ) ^ D_s * (2 : ℝ) ^ (((5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hU_bnd (by positivity)) hTDs
            (by positivity) (by positivity)
      _ = (m + 1 : ℝ) ^ (D_all + D_s) *
            (2 : ℝ) ^ (((4 * D_exp + 5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁) := by
          have hpow1 : (m + 1 : ℝ) ^ D_all * (m + 1 : ℝ) ^ D_s = (m + 1 : ℝ) ^ (D_all + D_s) :=
            (pow_add _ _ _).symm
          have hpow2 : (2 : ℝ) ^ (((4 * D_exp : ℕ) : ℝ) * (m : ℝ) ^ r₁) *
              (2 : ℝ) ^ (((5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁) =
              (2 : ℝ) ^ (((4 * D_exp + 5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁) := by
            rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
          calc (m + 1 : ℝ) ^ D_all * (2 : ℝ) ^ (((4 * D_exp : ℕ) : ℝ) * (m : ℝ) ^ r₁) *
                ((m + 1 : ℝ) ^ D_s * (2 : ℝ) ^ (((5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁))
              = ((m + 1 : ℝ) ^ D_all * (m + 1 : ℝ) ^ D_s) *
                  ((2 : ℝ) ^ (((4 * D_exp : ℕ) : ℝ) * (m : ℝ) ^ r₁) *
                  (2 : ℝ) ^ (((5 * D_s : ℕ) : ℝ) * (m : ℝ) ^ r₁)) := by ring
            _ = _ := by rw [hpow1, hpow2]
      _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ ε) := hpm
  exact hHard.2 T_raw hev hfac_in_time

end Papers.arxiv_2510_01953
