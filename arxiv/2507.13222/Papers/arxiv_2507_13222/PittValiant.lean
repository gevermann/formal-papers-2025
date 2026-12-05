module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.LearningDefs
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pitt–Valiant Theorem (`fact:if RP=NP`)

This module proves **Fact `fact:if RP=NP`** (`intro.tex:253-256`, Pitt–Valiant 1988):
if `NP = RP`, then every `NP`-enumerable concept family `C` over `{0, 1}^{dim(n)}` (with
polynomial-time unary `dim`) is PAC-learnable to any error `ε ∈ (0, 1]` with confidence `2/3` in
polynomial time using `⌈vcSampleSize (vcDim (C n)) ε (1 / 6)⌉₊ = O_ε(vcDim (C n) + 1)` samples.

The proof constructs a genuine polynomial-time `CompPACLearner` in three steps:
1. Amplify the `RP` decider for the enumeration oracle `O ∈ NP ⊆ RP` to error `2 ^ (-(s(n) + Q(n)
   + 10))` so a single random tape `r_sim` makes the deterministic simulation of the oracle
   enumerator exact on all `2 ^ s(n)` seeds simultaneously with probability `≥ 11/12`.
2. Define the `NP` prefix-search language `L_pref` ("there exists a seed extending `pref` whose
   simulated circuit is consistent with sample `S`"), apply `NP ⊆ RP` to obtain an amplified `RP`
   decider for `L_pref`, and reconstruct a consistent seed bit-by-bit in `s(n)` rounds with
   failure probability `≤ 1/12`.
3. Combine with `VCUpperBound` (`measure_pi_not_isEpsNet_le_of_vcSampleSize_le`) at `δ = 1/6`
   on `lossClass (C n)` for total failure probability `≤ 1/6 + 1/12 + 1/12 = 1/3`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.Complexity Cslib.Circuits Cslib.MachineLearning
open Cslib.MachineLearning.PACLearning Cslib.Probability
open _root_.Turing Turing.MultiTapeTM MeasureTheory Finset
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Amplified `RP` evaluation on variable-length queries and adaptive prefix search -/

/-- Amplified one-sided-error evaluation of `V` on `w` using `K` rows of width `B`, taking the
first `p.eval w.length` bits of each row. -/
private def ampRP (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (K B : ℕ) (tape w : List Bool) : Bool :=
  ((BitString.listRows K B tape).map fun row => V (w, row.take (p.eval w.length))).any id

private theorem ampRP_eq_false_of_notMem {p : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    {A : Set (List Bool)} (hRP : DecidesWithOneSidedError encBits p V A)
    {K B : ℕ} {w : List Bool} (hw : w ∉ A) (hB : p.eval w.length ≤ B) (tape : List Bool) :
    ampRP p V K B tape w = false := by
  unfold ampRP
  rw [List.any_eq_false]
  intro b hb
  simp only [List.mem_map] at hb
  obtain ⟨row, hrow, rfl⟩ := hb
  have hrow_len : row.length = B := by
    simp only [BitString.listRows, List.mem_map, List.mem_range] at hrow
    obtain ⟨j, _, rfl⟩ := hrow
    exact BitString.length_listRow B j tape
  have htake_len : (row.take (p.eval w.length)).length = p.eval w.length := by
    rw [List.length_take, hrow_len, Nat.min_eq_left hB]
  have hno := hRP.exists_certificate.2 w hw (row.take (p.eval w.length)) htake_len
  simp [hno]

private theorem two_pow_mul_card_filter_ampRP_false_le {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool} {A : Set (List Bool)}
    (hRP : DecidesWithOneSidedError encBits p V A)
    {K B : ℕ} {w : List Bool} (hw : w ∈ A) (hB : p.eval w.length ≤ B) :
    2 ^ K * #{u : BitString (K * B) | ampRP p V K B (List.ofFn u) w = false} ≤ 2 ^ (K * B) := by
  have hhalf : 2 * #{r : BitString B | V (w, (List.ofFn r).take (p.eval w.length)) = false} ≤
      2 ^ B := by
    rw [BitString.card_filter_take hB (fun s => V (w, s) = false)]
    have hacc := (hRP w).1 hw
    simp only [encBits_apply] at hacc
    have hsum := acceptCount_add_card_filter_eq_false (V := V) (a := w) (n := p.eval w.length)
    have hpow : 2 ^ B = 2 ^ (B - p.eval w.length) * 2 ^ (p.eval w.length) := by
      rw [← pow_add, Nat.sub_add_cancel hB]
    rw [hpow]
    calc 2 * (2 ^ (B - p.eval w.length) *
            #{r : Fin (p.eval w.length) → Bool | V (w, List.ofFn r) = false})
        = 2 ^ (B - p.eval w.length) *
            (2 * #{r : Fin (p.eval w.length) → Bool | V (w, List.ofFn r) = false}) := by ring
      _ ≤ 2 ^ (B - p.eval w.length) * 2 ^ (p.eval w.length) :=
          Nat.mul_le_mul_left _ (by omega)
  have hblk := BitString.two_pow_mul_card_filter_forall_block_le (k := K) (m := B)
    (g := fun r => V (w, (List.ofFn r).take (p.eval w.length)) = false) hhalf
  refine (Nat.mul_le_mul_left (2 ^ K) (Finset.card_le_card fun u hu => ?_)).trans hblk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  intro j
  unfold ampRP at hu
  rw [List.any_eq_false] at hu
  have hrow : List.ofFn (BitString.block u j) ∈ BitString.listRows K B (List.ofFn u) := by
    rw [BitString.listRows_ofFn, List.mem_ofFn]
    exact ⟨j, rfl⟩
  have := hu _ (List.mem_map_of_mem hrow)
  simpa using this

/-- Adaptive `s`-round random-block failure bound: if round `j < s` uses a fresh `M`-bit block and
advances `Inv j` to `Inv (j + 1)` except on at most `E` block choices (with `2 ^ K * E ≤ 2 ^ M`),
then the `s`-round iteration violates `Inv s` on at most `s * 2 ^ (s * M) / 2 ^ K` random tapes. -/
private theorem two_pow_mul_card_filter_adaptive_le {β : Type} (M K : ℕ)
    (step : β → List Bool → β) (Inv : ℕ → β → Prop) [∀ j, DecidablePred (Inv j)] :
    ∀ (s : ℕ) (b₀ : β), Inv 0 b₀ →
      (∀ j < s, ∀ b, Inv j b →
        2 ^ K * #{blk : BitString M | ¬ Inv (j + 1) (step b (List.ofFn blk))} ≤ 2 ^ M) →
      2 ^ K * #{r : BitString (s * M) |
        ¬ Inv s ((List.range s).foldl (fun b j =>
          step b (BitString.listRow M j (List.ofFn r))) b₀)} ≤
        s * 2 ^ (s * M) := by
  intro s
  induction s with
  | zero =>
    intro b₀ hb₀ _
    simp [hb₀]
  | succ s ih =>
    intro b₀ hb₀ hstep
    have hsplit : (s + 1) * M = s * M + M := Nat.succ_mul s M
    let equiv : BitString ((s + 1) * M) ≃ BitString (s * M + M) :=
      Equiv.arrowCongr (finCongr hsplit) (Equiv.refl Bool)
    have hcard_eq :
        #{r : BitString ((s + 1) * M) |
          ¬ Inv (s + 1) ((List.range (s + 1)).foldl (fun b j =>
            step b (BitString.listRow M j (List.ofFn r))) b₀)} =
        #{r : BitString (s * M + M) |
          let bS := (List.range s).foldl (fun b j =>
            step b (BitString.listRow M j ((List.ofFn r).take (s * M)))) b₀
          ¬ Inv (s + 1) (step bS ((List.ofFn r).drop (s * M)))} := by
      refine Finset.card_equiv equiv fun r => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hof : List.ofFn (equiv r) = List.ofFn r := by
        apply List.ext_getElem (by simp [hsplit])
        intro i hi1 hi2
        simp [equiv]
      rw [hof, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpref_eq : ∀ j ∈ List.range s,
          BitString.listRow M j (List.ofFn r) =
            BitString.listRow M j ((List.ofFn r).take (s * M)) := by
        intro j hj
        have hjs : j < s := List.mem_range.mp hj
        apply List.ext_getElem (by simp [BitString.length_listRow])
        intro t ht1 ht2
        rw [BitString.length_listRow] at ht1
        rw [BitString.getElem_listRow ht1, BitString.getElem_listRow ht1]
        have hlt : j * M + t < s * M := by
          have : (j + 1) * M ≤ s * M := Nat.mul_le_mul_right M hjs
          rw [Nat.succ_mul] at this; omega
        have hlt2 : j * M + t < (List.ofFn r).length := by
          rw [List.length_ofFn, hsplit]; omega
        rw [List.getD_eq_getElem _ _ hlt2,
          List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_ofFn, hsplit]; omega),
          List.getElem_take]
      have hfold_eq :
          (List.range s).foldl (fun b j => step b (BitString.listRow M j (List.ofFn r))) b₀ =
          (List.range s).foldl
            (fun b j => step b (BitString.listRow M j ((List.ofFn r).take (s * M)))) b₀ := by
        suffices ∀ l : List ℕ, (∀ j ∈ l, j < s) → ∀ b,
            l.foldl (fun b j => step b (BitString.listRow M j (List.ofFn r))) b =
            l.foldl (fun b j => step b (BitString.listRow M j ((List.ofFn r).take (s * M)))) b from
          this (List.range s) (fun j hj => List.mem_range.mp hj) b₀
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons j js ihL =>
          intro hjs b
          simp only [List.foldl_cons]
          rw [hpref_eq j (List.mem_range.mpr (hjs j (List.mem_cons_self ..)))]
          exact ihL (fun k hk => hjs k (List.mem_cons_of_mem _ hk)) _
      have hlast : BitString.listRow M s (List.ofFn r) = (List.ofFn r).drop (s * M) := by
        apply List.ext_getElem (by simp [BitString.length_listRow, hsplit])
        intro t ht1 ht2
        rw [BitString.length_listRow] at ht1
        rw [BitString.getElem_listRow ht1, List.getElem_drop,
          List.getD_eq_getElem _ _ (by rw [List.length_ofFn, hsplit]; omega)]
      rw [hfold_eq, hlast]
    rw [hcard_eq, BitString.card_filter_ofFn_add (s * M) M
      (fun u v => ¬ Inv (s + 1) (step ((List.range s).foldl
        (fun b j => step b (BitString.listRow M j u)) b₀) v))]
    rw [Finset.mul_sum]
    have hsplit_sum :
        ∑ u : BitString (s * M),
          2 ^ K * #{v : BitString M | ¬ Inv (s + 1) (step ((List.range s).foldl
            (fun b j => step b (BitString.listRow M j (List.ofFn u))) b₀) (List.ofFn v))} ≤
        ∑ u : BitString (s * M),
          ((if Inv s ((List.range s).foldl
              (fun b j => step b (BitString.listRow M j (List.ofFn u))) b₀)
            then 0 else 2 ^ K * 2 ^ M) + 2 ^ M) := by
      refine Finset.sum_le_sum fun u _ => ?_
      set bS := (List.range s).foldl
        (fun b j => step b (BitString.listRow M j (List.ofFn u))) b₀
      by_cases hbS : Inv s bS
      · rw [ite_eq_left hbS, zero_add]
        exact hstep s (Nat.lt_succ_self s) bS hbS
      · rw [ite_eq_right hbS]
        have hle : #{v : BitString M | ¬ Inv (s + 1) (step bS (List.ofFn v))} ≤ 2 ^ M := by
          calc #{v : BitString M | ¬ Inv (s + 1) (step bS (List.ofFn v))}
              ≤ (Finset.univ : Finset (BitString M)).card :=
                Finset.card_le_card (Finset.filter_subset ..)
            _ = 2 ^ M := by simp
        exact (Nat.mul_le_mul_left (2 ^ K) hle).trans (Nat.le_add_right ..)
    refine hsplit_sum.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    have hbad :
        (∑ u : BitString (s * M),
          if Inv s ((List.range s).foldl
              (fun b j => step b (BitString.listRow M j (List.ofFn u))) b₀)
          then 0 else 2 ^ K * 2 ^ M) =
        2 ^ K * #{u : BitString (s * M) | ¬ Inv s ((List.range s).foldl
            (fun b j => step b (BitString.listRow M j (List.ofFn u))) b₀)} * 2 ^ M := by
      rw [Finset.card_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hbad]
    have hih := ih b₀ hb₀ (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    calc 2 ^ K * #{u : BitString (s * M) | ¬ Inv s ((List.range s).foldl
            (fun b j => step b (BitString.listRow M j (List.ofFn u))) b₀)} * 2 ^ M +
          2 ^ (s * M) * 2 ^ M
        ≤ (s * 2 ^ (s * M)) * 2 ^ M + 2 ^ (s * M) * 2 ^ M :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hih) _
      _ = (s + 1) * (2 ^ (s * M) * 2 ^ M) := by ring
      _ = (s + 1) * 2 ^ ((s + 1) * M) := by rw [← pow_add, ← hsplit]

/-! ### 2. Prefix-search encoding and decoder -/

private abbrev PrefIn := ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool

private abbrev encPrefIn : PrefIn ↪ List Bool :=
  encPair (encPair (encPair encUnary encBits) encSample) encBits

private def prefInDecoder : Decoder encPrefIn :=
  .pair (.pair (.pair .unary .bits) (.list (.pair .bits .bool))) .bits

private theorem length_encPrefIn_le {n R m d s : ℕ} {rSim pref : List Bool}
    {S : List (List Bool × Bool)} (hr : rSim.length ≤ R) (hS : S.length ≤ m)
    (hdim : ∀ e ∈ S, e.1.length ≤ d) (hpref : pref.length ≤ s) :
    (encPrefIn (((n, rSim), S), pref)).length ≤
      8 * n + 4 * R + 2 * m * (4 * d + 5) + s + 7 := by
  have hS_len : (encSample S).length ≤ m * (4 * d + 5) := by
    refine (length_encList_le encExample S (b := 2 * d + 2) (fun e he => ?_)).trans ?_
    · have := hdim e he
      rw [length_encExample]
      omega
    · have h45 : 2 * (2 * d + 2) + 1 = 4 * d + 5 := by omega
      rw [h45]
      exact Nat.mul_le_mul_right _ hS
  have hmul2 : 2 * m * (4 * d + 5) = 2 * (m * (4 * d + 5)) := by ring
  simp only [encPrefIn, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  omega

/-! ### 3. Main theorem: `fact_if_RP_eq_NP` (Pitt–Valiant 1988) -/

/-- **Fact `fact:if RP=NP`** (`intro.tex:253-256`, Pitt–Valiant 1988): if `NP = RP` (equivalently
`NP encBits ⊆ RP encBits`), then every `NP`-enumerable concept family `C` over `{0, 1}^{dim(n)}`
(with polynomial-time unary `dim`) is PAC-learnable in polynomial time to any error `ε ∈ (0, 1]`
with confidence `2/3` (`δ = 1/3`) using `⌈vcSampleSize (vcDim (C n)) ε (1 / 6)⌉₊` samples
(which is `O_ε(vcDim (C n) + 1)`). -/
theorem fact_if_RP_eq_NP {dim : ℕ → ℕ} {C : ConceptFamily dim}
    (hRPNP : NP encBits ⊆ RP encBits)
    (hdim : ComputableInPolyTime dim encUnary encUnary)
    (henum : IsNPEnumerable C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L : CompPACLearner dim,
      L.RunsInPolyTime ∧
      (∀ n, L.samples n = ⌈vcSampleSize (vcDim (C n)) ε (1 / 6)⌉₊) ∧
      L.LearnsPAC C ε (1 / 3) := by
  classical
  -- Unpack `IsNPEnumerable C` and `O ∈ RP encBits`
  obtain ⟨O, hO_NP, sPoly, enum, ⟨prog, hcert, hprog⟩, hsound, hsurj⟩ := henum
  have hO_RP : O ∈ RP encBits := hRPNP hO_NP
  obtain ⟨pO, V_O, hVO_pt, hVO_rp⟩ := hO_RP
  obtain ⟨k, m, machine, c_m, d_m, hrun⟩ := hcert.exists_fin_run_pure_false
  -- Polynomial upper bound `QPoly` on the clock of `machine` on `((n, n), s)` with `|s| = sPoly(n)`
  let encEnumIn : (ℕ × ℕ) × List Bool ↪ List Bool := encPair (encPair encUnary encUnary) encBits
  let QPoly : Polynomial ℕ :=
    Polynomial.C c_m * (Polynomial.C 6 * Polynomial.X + Polynomial.C 4 + sPoly) ^ d_m
  have hfuel_le : ∀ n (s : List Bool), s.length = sPoly.eval n →
      c_m * ((encEnumIn ((n, n), s)).length + 1) ^ d_m ≤ QPoly.eval n := by
    intro n s hs
    have hlen : (encEnumIn ((n, n), s)).length + 1 = 6 * n + 4 + sPoly.eval n := by
      simp only [encEnumIn, length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
        hs]
      omega
    rw [hlen]
    simp only [QPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, le_rfl]
  -- Amplified oracle simulation parameters
  let K_OPoly : Polynomial ℕ := sPoly + QPoly + Polynomial.C 10
  let B_OPoly : Polynomial ℕ := pO.comp QPoly
  let oracleSim (n : ℕ) (rSim w : List Bool) : Bool :=
    ampRP pO V_O (K_OPoly.eval n) (B_OPoly.eval n) rSim w
  have horacleSim_pt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => oracleSim p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool := by
    let E := encPair (encPair encUnary encBits) encBits
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) E encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hw : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E encBits :=
      ComputableInPolyTime.snd _ _
    have hK : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => K_OPoly.eval p.1.1)
        E encUnary := (ComputableInPolyTime.unary_eval K_OPoly).comp hn
    have hB : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => B_OPoly.eval p.1.1)
        E encUnary := (ComputableInPolyTime.unary_eval B_OPoly).comp hn
    have hrows : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          BitString.listRows (K_OPoly.eval p.1.1) (B_OPoly.eval p.1.1) p.1.2)
        E (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput hK hB hr
    have htest : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          V_O (q.1.2, q.2.take (pO.eval q.1.2.length)))
        (encPair E encBits) encBool := by
      have hw' := hw.comp (ComputableInPolyTime.fst E encBits)
      have hrow := ComputableInPolyTime.snd E encBits
      have hplen := (ComputableInPolyTime.unary_eval pO).comp
        ((ComputableInPolyTime.encoding_length encBits).comp hw')
      exact hVO_pt.comp (hw'.prod (ComputableInPolyTime.bitsTakeWithInput hrow hplen))
    have hmap := ComputableInPolyTime.mapWithInput (encA := encBits) (encB := encBool)
      (f := fun p row => V_O (p.2, row.take (pO.eval p.2.length))) hrows htest
    have hany : ComputableInPolyTime (fun l : List Bool => l.any id) (encList encBool) encBool := by
      have hlistToBits := ComputableInPolyTime.listToBits
      exact (ComputableInPolyTime.anyWithEncoding (encA := encBool) (encL := encBits)
        (test := fun p : Bool × Bool => p.2) (par := fun _ => false)
        (ComputableInPolyTime.snd encBool encBool) (ComputableInPolyTime.const false)
        hlistToBits).of_enc_eq fun _ => rfl
    exact hany.comp hmap
  -- Deterministic simulation `simEnum` of `machine` against `oracleSim n rSim`
  let simEnum (n : ℕ) (rSim s : List Bool) : CircuitCode :=
    let inp := encEnumIn ((n, n), s)
    let fuel := c_m * (inp.length + 1) ^ d_m
    let cfg := (machine.answerStep fun q => [oracleSim n rSim q.2])^[fuel]
      (MultiTapeMachine.FiniteConfig.init machine.initial inp)
    circuitCodeDecoder.decode cfg.tapes.output
  have hsimEnum_pt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => simEnum p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) Boolean.encCode := by
    let E := encPair (encPair encUnary encBits) encBits
    let EPar := encPair encUnary encBits
    have hpar : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1) E EPar :=
      ComputableInPolyTime.fst _ _
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp hpar
    have hs : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E encBits :=
      ComputableInPolyTime.snd _ _
    have hinp : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => encEnumIn ((p.1.1, p.1.1), p.2)) E encBits :=
      ((hn.prod hn).prod hs).of_enc_eq fun _ => rfl
    have hfuel : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          c_m * ((encEnumIn ((p.1.1, p.1.1), p.2)).length + 1) ^ d_m) E encUnary :=
      ((ComputableInPolyTime.unary_eval (Polynomial.C c_m * (Polynomial.X + 1) ^ d_m)).comp
        ((ComputableInPolyTime.encoding_length encBits).comp hinp)).of_enc_eq fun p => by
        simp [encBits_apply]
    have hinit : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit) machine.initial
            (encEnumIn ((p.1.1, p.1.1), p.2))) E encFiniteConfig :=
      ComputableInPolyTime.finiteConfig_init hinp machine.initial
    have hstep : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × MultiTapeMachine.FiniteConfig k Bool (Fin m) Unit =>
          machine.answerStep (fun req => [oracleSim q.1.1 q.1.2 req.2]) q.2)
        (encPair EPar encFiniteConfig) encFiniteConfig := by
      let ECfg := encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)
      have hcfg := ComputableInPolyTime.snd EPar ECfg
      have hq1 := ComputableInPolyTime.fst EPar ECfg
      have hcond : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × MultiTapeMachine.FiniteConfig k Bool (Fin m) Unit =>
            (machine.pendingQuery q.2).isSome) (encPair EPar encFiniteConfig) encBool :=
        ((ComputableInPolyTime.of_finite (encIn := encFinite (Option (Unit × Fin m)))
          (encOut := encBool) (fun o : Option (Unit × Fin m) => o.isSome)).comp
          machine.pendingQuery_pt).comp hcfg
      have hreq := machine.pendingRequest_pt.comp hcfg
      have hbit := horacleSim_pt.comp (hq1.prod hreq)
      have hrecv := machine.receiveBit_pt.comp (hcfg.prod hbit)
      have hloc := machine.localStep_pt.comp hcfg
      exact (ComputableInPolyTime.ite hcond hrecv hloc).of_enc_eq fun q =>
        congrArg encFiniteConfig (machine.answerStep_bit (oracleSim q.1.1 q.1.2) q.2)
    obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
    have hit := (ComputableInPolyTime.iterateWith_spec
      (step := fun par cfg => machine.answerStep (fun req => [oracleSim par.1 par.2 req.2]) cfg)
      hpar hfuel hinit hstep
      (fun p i cfg => MultiTapeMachine.FiniteConfig.SpaceBound
        (encEnumIn ((p.1.1, p.1.1), p.2)).length i 1 cfg)
      (fun p => MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
      (fun p i cfg _ hsp => machine.spaceBound_answerStep (oracleSim p.1.1 p.1.2) hsp)
      (size := fun p => cf * ((encEnumIn ((p.1.1, p.1.1), p.2)).length +
        c_m * ((encEnumIn ((p.1.1, p.1.1), p.2)).length + 1) ^ d_m + 1 + 1))
      (by
        have h1 : PolyBounded (fun p : (ℕ × List Bool) × List Bool => (E p).length)
            (fun p => (encEnumIn ((p.1.1, p.1.1), p.2)).length) := hinp.polyBounded_length
        have h2 : PolyBounded (fun p : (ℕ × List Bool) × List Bool => (E p).length)
            (fun p => c_m * ((encEnumIn ((p.1.1, p.1.1), p.2)).length + 1) ^ d_m) :=
          hfuel.polyBounded
        exact (PolyBounded.const cf).mul (((h1.add h2).add (.const 1)).add (.const 1)))
      (fun p i cfg hi hsp =>
        (hcf _ _ _ _ hsp).trans (Nat.mul_le_mul_left cf (by omega)))).1
    have hout : ComputableInPolyTime
        (fun cfg : MultiTapeMachine.FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output)
        encFiniteConfig encBits :=
      ComputableInPolyTime.finiteCfg_output.comp ComputableInPolyTime.finiteConfig_tapes
    exact (circuitCodeDecoder.computableInPolyTime.comp (hout.comp hit)).of_enc_eq fun _ => rfl
  -- Good simulation event `GoodSim n rSim`: exact on all seeds of length `sPoly.eval n`
  let GoodSim (n : ℕ) (rSim : BitString (K_OPoly.eval n * B_OPoly.eval n)) : Prop :=
    ∀ s : BitString (sPoly.eval n),
      simEnum n (List.ofFn rSim) (List.ofFn s) = enum ((n, n), List.ofFn s)
  have hGoodSim_bound : ∀ n,
      12 * #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim} ≤
        2 ^ (K_OPoly.eval n * B_OPoly.eval n) := by
    intro n
    let trueCfg (s : BitString (sPoly.eval n)) (t : ℕ) :
        MultiTapeMachine.FiniteConfig k Bool (Fin m) Unit :=
      (machine.answerStep (languageOracle O))^[t]
        (MultiTapeMachine.FiniteConfig.init machine.initial (encEnumIn ((n, n), List.ofFn s)))
    let reqOf (s : BitString (sPoly.eval n)) (t : Fin (QPoly.eval n)) : List Bool :=
      machine.pendingRequest (trueCfg s t.val)
    have hreq_len : ∀ s t, (reqOf s t).length ≤ QPoly.eval n := fun s t => by
      have hsp : MultiTapeMachine.FiniteConfig.SpaceBound
          (encEnumIn ((n, n), List.ofFn s)).length t.val 1 (trueCfg s t.val) := by
        induction t.val with
        | zero => exact MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _
        | succ j ih =>
          rw [show trueCfg s (j + 1) = machine.answerStep (languageOracle O) (trueCfg s j) from
            Function.iterate_succ_apply' ..]
          exact machine.spaceBound_answerStep (fun w => decide (w ∈ O)) ih
      exact (machine.length_pendingRequest_le hsp).trans (Nat.le_of_lt t.isLt)
    have hsim_exact : ∀ rSim : BitString (K_OPoly.eval n * B_OPoly.eval n),
        (∀ s (t : Fin (QPoly.eval n)),
          oracleSim n (List.ofFn rSim) (reqOf s t) = decide (reqOf s t ∈ O)) →
        GoodSim n rSim := by
      intro rSim hall s
      set inp := encEnumIn ((n, n), List.ofFn s)
      set fuel := c_m * (inp.length + 1) ^ d_m
      have hfuelQ : fuel ≤ QPoly.eval n := hfuel_le n (List.ofFn s) (List.length_ofFn ..)
      have hcfg_eq : ∀ j ≤ fuel,
          (machine.answerStep fun q => [oracleSim n (List.ofFn rSim) q.2])^[j]
            (MultiTapeMachine.FiniteConfig.init machine.initial inp) = trueCfg s j := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          rw [Function.iterate_succ_apply', ih (by omega)]
          rw [show trueCfg s (j + 1) = machine.answerStep (languageOracle O) (trueCfg s j) from
            Function.iterate_succ_apply' ..]
          rw [show languageOracle O = fun q => [decide (q.2 ∈ O)] from rfl,
            machine.answerStep_bit (oracleSim n (List.ofFn rSim)),
            machine.answerStep_bit (fun w => decide (w ∈ O))]
          split_ifs with hq
          · have hreq_eq := hall s ⟨j, by omega⟩
            dsimp only [reqOf] at hreq_eq
            rw [hreq_eq]
          · rfl
      have hout_eq :
          ((machine.answerStep fun q => [oracleSim n (List.ofFn rSim) q.2])^[fuel]
            (MultiTapeMachine.FiniteConfig.init machine.initial inp)).tapes.output =
          Boolean.encCode (enum ((n, n), List.ofFn s)) := by
        rw [hcfg_eq fuel le_rfl]
        have hr := hrun ((n, n), List.ofFn s) (languageOracle O)
        rw [machine.interpret_run_pure_false (languageOracle O) fuel inp, hprog] at hr
        exact hr
      change circuitCodeDecoder.decode _ = _
      rw [hout_eq, circuitCodeDecoder.decode_enc]
    have hsub :
        ({rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim} :
          Finset _) ⊆
        (Finset.univ : Finset (BitString (sPoly.eval n) × Fin (QPoly.eval n))).biUnion
          fun p => Finset.univ.filter fun rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) =>
            oracleSim n (List.ofFn rSim) (reqOf p.1 p.2) ≠ decide (reqOf p.1 p.2 ∈ O) := by
      intro rSim hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_contra hnot
      apply hr
      apply hsim_exact
      intro s t
      by_contra hne
      exact hnot (Finset.mem_biUnion.mpr ⟨(s, t), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
    have hper : ∀ p : BitString (sPoly.eval n) × Fin (QPoly.eval n),
        2 ^ K_OPoly.eval n *
          #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) |
            oracleSim n (List.ofFn rSim) (reqOf p.1 p.2) ≠ decide (reqOf p.1 p.2 ∈ O)} ≤
          2 ^ (K_OPoly.eval n * B_OPoly.eval n) := by
      intro p
      have hB : pO.eval (reqOf p.1 p.2).length ≤ B_OPoly.eval n := by
        simp only [B_OPoly, Polynomial.eval_comp]
        exact Polynomial.eval_mono pO (hreq_len p.1 p.2)
      by_cases hmem : reqOf p.1 p.2 ∈ O
      · have hfilt :
            ({rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) |
              oracleSim n (List.ofFn rSim) (reqOf p.1 p.2) ≠ decide (reqOf p.1 p.2 ∈ O)} :
              Finset _) =
            ({rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) |
              ampRP pO V_O (K_OPoly.eval n) (B_OPoly.eval n) (List.ofFn rSim) (reqOf p.1 p.2) =
                false} : Finset _) := by
          ext rSim
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, decide_true,
            Bool.not_eq_true]
          rfl
        rw [hfilt]
        exact two_pow_mul_card_filter_ampRP_false_le hVO_rp hmem hB
      · have hempty :
            ({rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) |
              oracleSim n (List.ofFn rSim) (reqOf p.1 p.2) ≠ decide (reqOf p.1 p.2 ∈ O)} :
              Finset _) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro rSim hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false hmem] at hr
          exact hr (ampRP_eq_false_of_notMem hVO_rp hmem hB (List.ofFn rSim))
        simp [hempty]
    have hunion :
        2 ^ K_OPoly.eval n *
          #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim} ≤
        2 ^ sPoly.eval n * QPoly.eval n * 2 ^ (K_OPoly.eval n * B_OPoly.eval n) := by
      calc 2 ^ K_OPoly.eval n *
            #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim}
          ≤ 2 ^ K_OPoly.eval n *
              ∑ p : BitString (sPoly.eval n) × Fin (QPoly.eval n),
                #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) |
                  oracleSim n (List.ofFn rSim) (reqOf p.1 p.2) ≠ decide (reqOf p.1 p.2 ∈ O)} :=
            Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ p : BitString (sPoly.eval n) × Fin (QPoly.eval n),
              2 ^ K_OPoly.eval n *
                #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) |
                  oracleSim n (List.ofFn rSim) (reqOf p.1 p.2) ≠ decide (reqOf p.1 p.2 ∈ O)} :=
            Finset.mul_sum ..
        _ ≤ ∑ _p : BitString (sPoly.eval n) × Fin (QPoly.eval n),
              2 ^ (K_OPoly.eval n * B_OPoly.eval n) := Finset.sum_le_sum fun p _ => hper p
        _ = 2 ^ sPoly.eval n * QPoly.eval n * 2 ^ (K_OPoly.eval n * B_OPoly.eval n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    have hK_eq : 2 ^ K_OPoly.eval n = 2 ^ sPoly.eval n * 2 ^ QPoly.eval n * 1024 := by
      simp only [K_OPoly, Polynomial.eval_add, Polynomial.eval_C, pow_add]
      norm_num
    have hQ_le : QPoly.eval n ≤ 2 ^ QPoly.eval n := Nat.le_of_lt Nat.lt_two_pow_self
    have h12 : 12 * (2 ^ sPoly.eval n * 2 ^ QPoly.eval n) ≤ 2 ^ K_OPoly.eval n := by
      rw [hK_eq]; omega
    have hmul :
        (2 ^ sPoly.eval n * 2 ^ QPoly.eval n) *
          (12 * #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim}) ≤
        (2 ^ sPoly.eval n * 2 ^ QPoly.eval n) * 2 ^ (K_OPoly.eval n * B_OPoly.eval n) := by
      calc (2 ^ sPoly.eval n * 2 ^ QPoly.eval n) *
              (12 * #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim})
          = (12 * (2 ^ sPoly.eval n * 2 ^ QPoly.eval n)) *
              #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim} := by ring
        _ ≤ 2 ^ K_OPoly.eval n *
              #{rSim : BitString (K_OPoly.eval n * B_OPoly.eval n) | ¬ GoodSim n rSim} :=
            Nat.mul_le_mul_right _ h12
        _ ≤ 2 ^ sPoly.eval n * QPoly.eval n * 2 ^ (K_OPoly.eval n * B_OPoly.eval n) := hunion
        _ ≤ 2 ^ sPoly.eval n * 2 ^ QPoly.eval n * 2 ^ (K_OPoly.eval n * B_OPoly.eval n) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ_le)
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  -- Prefix-search language `L_pref ∈ NP encBits`, hence `∈ RP encBits`
  let L_pref : Set (List Bool) :=
    {w | ∃ inst : PrefIn, w = encPrefIn inst ∧ inst.2.length ≤ sPoly.eval inst.1.1.1 ∧
      ∃ suf : List Bool, suf.length = sPoly.eval inst.1.1.1 - inst.2.length ∧
        ∀ e ∈ inst.1.2,
          (evalCircuitOutputs (simEnum inst.1.1.1 inst.1.1.2 (inst.2 ++ suf)) e.1).headD false =
            e.2}
  have hLpref_NP : L_pref ∈ NP encBits := by
    let V_pref : List Bool × List Bool → Bool := fun p =>
      let inst := prefInDecoder.decode p.1
      let n := inst.1.1.1
      let rSim := inst.1.1.2
      let S := inst.1.2
      let pref := inst.2
      (encPrefIn inst == p.1) &&
      decide (pref.length ≤ sPoly.eval n) &&
      let suf := p.2.take (sPoly.eval n - pref.length)
      let code := simEnum n rSim (pref ++ suf)
      S.all fun e => (evalCircuitOutputs code e.1).headD false == e.2
    have hVpref_pt : ComputableInPolyTime V_pref (encPair encBits encBits) encBool := by
      let E := encPair encBits encBits
      have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) E encBits :=
        ComputableInPolyTime.fst _ _
      have hcert_in : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) E encBits :=
        ComputableInPolyTime.snd _ _
      have hinst : ComputableInPolyTime (fun p : List Bool × List Bool => prefInDecoder.decode p.1)
          E encPrefIn := prefInDecoder.computableInPolyTime.comp hw
      have hfst1 := (ComputableInPolyTime.fst
        (encPair (encPair encUnary encBits) encSample) encBits).comp hinst
      have hpref := (ComputableInPolyTime.snd
        (encPair (encPair encUnary encBits) encSample) encBits).comp hinst
      have hnr := (ComputableInPolyTime.fst (encPair encUnary encBits) encSample).comp hfst1
      have hS := (ComputableInPolyTime.snd (encPair encUnary encBits) encSample).comp hfst1
      have hn := (ComputableInPolyTime.fst encUnary encBits).comp hnr
      have hre := (ComputableInPolyTime.snd encUnary encBits).comp hnr
      have hsN := (ComputableInPolyTime.unary_eval sPoly).comp hn
      have hprefLen := (ComputableInPolyTime.encoding_length encBits).comp hpref
      have hencCheck : ComputableInPolyTime
          (fun p : List Bool × List Bool => encPrefIn (prefInDecoder.decode p.1) == p.1)
          E encBool :=
        ComputableInPolyTime.beq (hinst.of_enc_eq fun _ => rfl) hw
      have hlenCheck := ComputableInPolyTime.unary_le' hprefLen hsN
      have hsufLen := ComputableInPolyTime.unary_sub.comp (hsN.prod hprefLen)
      have hsuf := ComputableInPolyTime.bitsTakeWithInput hcert_in hsufLen
      have hseed := hpref.bitsAppend hsuf
      have hcode := hsimEnum_pt.comp (hnr.prod hseed)
      have hall : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            let inst := prefInDecoder.decode p.1
            let suf := p.2.take (sPoly.eval inst.1.1.1 - inst.2.length)
            let code := simEnum inst.1.1.1 inst.1.1.2 (inst.2 ++ suf)
            inst.1.2.all fun e => (evalCircuitOutputs code e.1).headD false == e.2)
          E encBool := by
        have hcheck : ComputableInPolyTime
            (fun q : CircuitCode × (List Bool × Bool) =>
              (evalCircuitOutputs q.1 q.2.1).headD false == q.2.2)
            (encPair Boolean.encCode encExample) encBool := by
          have hc := ComputableInPolyTime.fst Boolean.encCode encExample
          have he := ComputableInPolyTime.snd Boolean.encCode encExample
          have hx := (ComputableInPolyTime.fst encBits encBool).comp he
          have hy := (ComputableInPolyTime.snd encBits encBool).comp he
          have heval := computableInPolyTime_evalCircuitOutputs hc hx
          have hhead : ComputableInPolyTime (fun l : List Bool => l.headD false) encBits encBool :=
            Decoder.bool.computableInPolyTime
          exact ComputableInPolyTime.beq (hhead.comp heval) hy
        exact ComputableInPolyTime.allWithEncoding hcheck hcode hS
      exact (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hencCheck hlenCheck) hall).of_enc_eq fun _ => rfl
    refine ⟨sPoly, V_pref, hVpref_pt, fun w => ?_⟩
    constructor
    · rintro ⟨inst, rfl, hlen, suf, hsuf_len, hagree⟩
      have hn_le : inst.1.1.1 ≤ (encPrefIn inst).length := by
        simp only [encPrefIn, length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hs_le : sPoly.eval inst.1.1.1 ≤ sPoly.eval (encPrefIn inst).length :=
        Polynomial.eval_mono sPoly hn_le
      refine ⟨suf ++ List.replicate (sPoly.eval (encPrefIn inst).length - suf.length) false,
        by rw [List.length_append, List.length_replicate, encBits_apply]; omega, ?_⟩
      simp only [V_pref, prefInDecoder.decode_enc, beq_self_eq_true, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hlen, fun e he => ?_⟩
      have htake : (suf ++ List.replicate (sPoly.eval (encPrefIn inst).length - suf.length)
          false).take (sPoly.eval inst.1.1.1 - inst.2.length) = suf := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [htake]
      exact beq_iff_eq.mpr (hagree e he)
    · rintro ⟨cert, hcert_len, hV⟩
      simp only [V_pref, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hV
      obtain ⟨⟨hdec, hlen⟩, hall⟩ := hV
      set inst := prefInDecoder.decode w
      have hn_le : inst.1.1.1 ≤ w.length := by
        rw [← hdec]
        simp only [encPrefIn, length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hs_le : sPoly.eval inst.1.1.1 ≤ cert.length := by
        rw [hcert_len]
        exact Polynomial.eval_mono sPoly hn_le
      refine ⟨inst, hdec.symm, hlen, cert.take (sPoly.eval inst.1.1.1 - inst.2.length),
        by rw [List.length_take, Nat.min_eq_left (by omega)], fun e he => hall e he⟩
  have hLpref_RP : L_pref ∈ RP encBits := hRPNP hLpref_NP
  obtain ⟨pP, V_P, hVP_pt, hVP_rp⟩ := hLpref_RP
  -- Polynomial upper bounds on `dim n`, `vcDim (C n)`, `samples n`, and `encPrefIn` length
  have hvc_le : ∀ n, PACLearning.vcDim (C n) ≤ sPoly.eval n := by
    intro n
    let img : Finset ((Fin (dim n) → Bool) → Bool) :=
      Finset.univ.image fun s : BitString (sPoly.eval n) =>
        circuitConcept (dim n) (enum ((n, n), List.ofFn s))
    have hsub : C n ⊆ (img : Set ((Fin (dim n) → Bool) → Bool)) := by
      intro f hf
      obtain ⟨s, hs, rfl⟩ := hsurj n f hf
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i => s[i.val]'(hs.symm ▸ i.isLt),
        Finset.mem_univ _, ?_⟩)
      congr 2
      refine Prod.ext rfl (List.ext_getElem (by simp [hs]) fun i _ _ => by simp)
    have hfin : (C n).Finite := img.finite_toSet.subset hsub
    rcases (C n).eq_empty_or_nonempty with hemp | hneC
    · have hzero : PACLearning.vcDim (C n) = 0 := by
        rw [hemp]
        change sSup {m : ℕ | ∃ W : Finset (Fin (dim n) → Bool), W.card = m ∧
          SetShatters (∅ : ConceptClass (Fin (dim n) → Bool) Bool) (W : Set _)} = 0
        have : {m : ℕ | ∃ W : Finset (Fin (dim n) → Bool), W.card = m ∧
            SetShatters (∅ : ConceptClass (Fin (dim n) → Bool) Bool) (W : Set _)} = ∅ := by
          ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          rintro W ⟨-, hW⟩
          obtain ⟨c, hc, -⟩ := hW ∅ (Set.empty_subset _)
          exact hc
        rw [this]; simp
      omega
    have hcard_le : hfin.toFinset.card ≤ 2 ^ sPoly.eval n := by
      have h1 : hfin.toFinset ⊆ img := fun f hf =>
        Finset.mem_coe.mp (hsub (hfin.mem_toFinset.mp hf))
      calc hfin.toFinset.card ≤ img.card := Finset.card_le_card h1
        _ ≤ (Finset.univ : Finset (BitString (sPoly.eval n))).card := Finset.card_image_le
        _ = 2 ^ sPoly.eval n := by simp
    have h2 : 2 ^ PACLearning.vcDim (C n) ≤ 2 ^ sPoly.eval n :=
      (two_pow_vcDim_le_card hfin hneC).2.trans hcard_le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  -- Linear upper bound on `samples n = ⌈vcSampleSize (vcDim (C n)) ε (1 / 6)⌉₊`
  let samplesFn (n : ℕ) : ℕ := ⌈vcSampleSize (PACLearning.vcDim (C n)) ε (1 / 6)⌉₊
  let cVC : ℕ := ⌈(8 / ε) * (Real.log (48 / ε) + Real.log 24 + 1)⌉₊ + 1
  have hsamples_le : ∀ n, samplesFn n ≤ cVC * (sPoly.eval n + 1) := by
    intro n
    have hlog1 : 0 ≤ Real.log (48 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    have hlog2 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
    have hvcR : (PACLearning.vcDim (C n) : ℝ) ≤ ((sPoly.eval n : ℕ) : ℝ) := by
      exact_mod_cast hvc_le n
    have hval : vcSampleSize (PACLearning.vcDim (C n)) ε (1 / 6) ≤
        ((8 / ε) * (Real.log (48 / ε) + Real.log 24 + 1)) * (((sPoly.eval n : ℕ) : ℝ) + 1) := by
      unfold vcSampleSize
      rw [show (4 : ℝ) / (1 / 6) = 24 by norm_num]
      have h8 : 0 < 8 / ε := by positivity
      have hinner : (PACLearning.vcDim (C n) : ℝ) * Real.log (48 / ε) + Real.log 24 ≤
          (Real.log (48 / ε) + Real.log 24 + 1) * (((sPoly.eval n : ℕ) : ℝ) + 1) := by
        nlinarith [hvcR, hlog1, hlog2]
      calc 8 / ε * ((PACLearning.vcDim (C n) : ℝ) * Real.log (48 / ε) + Real.log 24)
          ≤ 8 / ε * ((Real.log (48 / ε) + Real.log 24 + 1) * (((sPoly.eval n : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hinner h8.le
        _ = (8 / ε * (Real.log (48 / ε) + Real.log 24 + 1)) *
            (((sPoly.eval n : ℕ) : ℝ) + 1) := by ring
    have hceil_le : (8 / ε) * (Real.log (48 / ε) + Real.log 24 + 1) ≤ (cVC : ℝ) := by
      have : (8 / ε) * (Real.log (48 / ε) + Real.log 24 + 1) ≤
          (⌈(8 / ε) * (Real.log (48 / ε) + Real.log 24 + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have : ((⌈(8 / ε) * (Real.log (48 / ε) + Real.log 24 + 1)⌉₊ : ℕ) : ℝ) ≤ (cVC : ℝ) := by
        exact_mod_cast Nat.le_succ _
      linarith
    have hfin_le : vcSampleSize (PACLearning.vcDim (C n)) ε (1 / 6) ≤
        ((cVC * (sPoly.eval n + 1) : ℕ) : ℝ) := by
      push_cast
      exact hval.trans (mul_le_mul_of_nonneg_right hceil_le (by positivity))
    exact Nat.ceil_le.mpr hfin_le
  obtain ⟨cDim, dDim, hdim_le⟩ := hdim.polyBounded.exists_le
  let dimPoly : Polynomial ℕ := Polynomial.C cDim * (Polynomial.X + 1) ^ dDim
  have hdim_poly : ∀ n, dim n ≤ dimPoly.eval n := fun n => by
    have := hdim_le n
    simp only [encUnary_apply, List.length_replicate] at this
    simpa only [dimPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using this
  let sampPoly : Polynomial ℕ := Polynomial.C cVC * (sPoly + 1)
  have hsamp_poly : ∀ n, samplesFn n ≤ sampPoly.eval n := fun n => by
    simpa only [sampPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one] using hsamples_le n
  let L_PPoly : Polynomial ℕ :=
    Polynomial.C 8 * Polynomial.X +
    Polynomial.C 4 * (K_OPoly * B_OPoly) +
    Polynomial.C 2 * sampPoly * (Polynomial.C 4 * dimPoly + Polynomial.C 5) +
    sPoly + Polynomial.C 7
  let K_PPoly : Polynomial ℕ := sPoly + Polynomial.C 10
  let B_PPoly : Polynomial ℕ := pP.comp L_PPoly
  let M_PPoly : Polynomial ℕ := K_PPoly * B_PPoly
  let coinsPoly : Polynomial ℕ := K_OPoly * B_OPoly + sPoly * M_PPoly
  -- Construct the polynomial-time learner `L`
  let prefStep (par : (ℕ × List Bool) × List (List Bool × Bool))
      (pref : List Bool) (slice : List Bool) : List Bool :=
    let n := par.1.1
    let rSim := par.1.2
    let S := par.2
    let w := encPrefIn (((n, rSim), S), pref ++ [false])
    if ampRP pP V_P (K_PPoly.eval n) (B_PPoly.eval n) slice w then
      pref ++ [false]
    else pref ++ [true]
  let learnFn (inp : (ℕ × List (List Bool × Bool)) × List Bool) : List Bool :=
    let n := inp.1.1
    let S := inp.1.2
    let r := inp.2
    let rSim := r.take (K_OPoly.eval n * B_OPoly.eval n)
    let rPref := r.drop (K_OPoly.eval n * B_OPoly.eval n)
    let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
      prefStep ((n, rSim), S) pref (BitString.listRow (M_PPoly.eval n) j rPref)) []
    Boolean.encCode (simEnum n rSim seed)
  let evalFn (inp : (ℕ × List Bool) × List Bool) : Bool :=
    (evalCircuitOutputs (circuitCodeDecoder.decode inp.1.2) inp.2).headD false
  let L : CompPACLearner dim :=
    { samples := samplesFn
      coins := fun n => coinsPoly.eval n
      learn := learnFn
      evalHyp := evalFn }
  -- Prove polynomial-time computability of `L.coins`, `L.learn`, `L.evalHyp`
  have hcoins_pt : ComputableInPolyTime L.coins encUnary encUnary :=
    ComputableInPolyTime.unary_eval coinsPoly
  have hlearn_pt : ComputableInPolyTime L.learn encLearnIn encBits := by
    let E := encLearnIn
    have hn : ComputableInPolyTime (fun inp : (ℕ × List (List Bool × Bool)) × List Bool =>
        inp.1.1) E encUnary :=
      (ComputableInPolyTime.fst encUnary encSample).comp (ComputableInPolyTime.fst _ _)
    have hS : ComputableInPolyTime (fun inp : (ℕ × List (List Bool × Bool)) × List Bool =>
        inp.1.2) E encSample :=
      (ComputableInPolyTime.snd encUnary encSample).comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun inp : (ℕ × List (List Bool × Bool)) × List Bool =>
        inp.2) E encBits := ComputableInPolyTime.snd _ _
    have hsimLen : ComputableInPolyTime
        (fun inp : (ℕ × List (List Bool × Bool)) × List Bool =>
          K_OPoly.eval inp.1.1 * B_OPoly.eval inp.1.1) E encUnary :=
      ((ComputableInPolyTime.unary_eval (K_OPoly * B_OPoly)).comp hn).of_enc_eq fun inp => by
        simp [Polynomial.eval_mul]
    have hrSim := ComputableInPolyTime.bitsTakeWithInput hr hsimLen
    have hrPref := ComputableInPolyTime.bitsDropWithInput hr hsimLen
    have hpar_pt : ComputableInPolyTime
        (fun inp : (ℕ × List (List Bool × Bool)) × List Bool =>
          (((inp.1.1, inp.2.take (K_OPoly.eval inp.1.1 * B_OPoly.eval inp.1.1)), inp.1.2),
            inp.2.drop (K_OPoly.eval inp.1.1 * B_OPoly.eval inp.1.1)))
        E (encPair (encPair (encPair encUnary encBits) encSample) encBits) :=
      ((hn.prod hrSim).prod hS).prod hrPref
    have hrange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.unary_eval sPoly).comp hn)
    let EPar := encPair (encPair (encPair encUnary encBits) encSample) encBits
    let EStep := encPair (encPair EPar encBits) encUnary
    have hstep_pt : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ =>
          prefStep q.1.1.1 q.1.2
            (BitString.listRow (M_PPoly.eval q.1.1.1.1.1) q.2 q.1.1.2))
        EStep encBits := by
      have hq1 := ComputableInPolyTime.fst (encPair EPar encBits) encUnary
      have hj := ComputableInPolyTime.snd (encPair EPar encBits) encUnary
      have hpar_q := (ComputableInPolyTime.fst EPar encBits).comp hq1
      have hpref_q := (ComputableInPolyTime.snd EPar encBits).comp hq1
      have hpar1 := (ComputableInPolyTime.fst
        (encPair (encPair encUnary encBits) encSample) encBits).comp hpar_q
      have hrPref_q := (ComputableInPolyTime.snd
        (encPair (encPair encUnary encBits) encSample) encBits).comp hpar_q
      have hnr_q := (ComputableInPolyTime.fst (encPair encUnary encBits) encSample).comp hpar1
      have hn_q := (ComputableInPolyTime.fst encUnary encBits).comp hnr_q
      have hM_q := (ComputableInPolyTime.unary_eval M_PPoly).comp hn_q
      have hslice := ComputableInPolyTime.bitsRowWithInput hM_q hj hrPref_q
      have hpref0 := hpref_q.bitsAppend (ComputableInPolyTime.const [false])
      have hpref1 := hpref_q.bitsAppend (ComputableInPolyTime.const [true])
      have hw_q : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ =>
            encPrefIn (q.1.1.1, q.1.2 ++ [false])) EStep encBits :=
        (hpar1.prod hpref0).of_enc_eq fun _ => rfl
      have hKP : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ =>
            K_PPoly.eval q.1.1.1.1.1) EStep encUnary :=
        (ComputableInPolyTime.unary_eval K_PPoly).comp hn_q
      have hBP : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ =>
            B_PPoly.eval q.1.1.1.1.1) EStep encUnary :=
        (ComputableInPolyTime.unary_eval B_PPoly).comp hn_q
      have hrows : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ =>
            BitString.listRows (K_PPoly.eval q.1.1.1.1.1) (B_PPoly.eval q.1.1.1.1.1)
              (BitString.listRow (M_PPoly.eval q.1.1.1.1.1) q.2 q.1.1.2))
          EStep (encList encBits) :=
        ComputableInPolyTime.bitsRowsWithInput hKP hBP hslice
      have htest : ComputableInPolyTime
          (fun u : (((((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ) ×
              List Bool =>
            V_P (encPrefIn (u.1.1.1.1, u.1.1.2 ++ [false]),
              u.2.take (pP.eval (encPrefIn (u.1.1.1.1, u.1.1.2 ++ [false])).length)))
          (encPair EStep encBits) encBool := by
        have hw' := hw_q.comp (ComputableInPolyTime.fst EStep encBits)
        have hrow := ComputableInPolyTime.snd EStep encBits
        have hplen := (ComputableInPolyTime.unary_eval pP).comp
          ((ComputableInPolyTime.encoding_length encBits).comp hw')
        exact (hVP_pt.comp (hw'.prod (ComputableInPolyTime.bitsTakeWithInput hrow hplen))).of_enc_eq
          fun u => by simp only [Function.comp_apply, encBits_apply]
      have hmap := ComputableInPolyTime.mapWithInput (encIn := EStep) (encA := encBits)
        (encB := encBool)
        (f := fun q row =>
          V_P (encPrefIn (q.1.1.1, q.1.2 ++ [false]),
            row.take (pP.eval (encPrefIn (q.1.1.1, q.1.2 ++ [false])).length))) hrows htest
      have hany : ComputableInPolyTime (fun l : List Bool => l.any id)
          (encList encBool) encBool :=
        (ComputableInPolyTime.anyWithEncoding (encA := encBool) (encL := encBits)
          (test := fun p : Bool × Bool => p.2) (par := fun _ => false)
          (ComputableInPolyTime.snd encBool encBool) (ComputableInPolyTime.const false)
          ComputableInPolyTime.listToBits).of_enc_eq fun _ => rfl
      refine (ComputableInPolyTime.ite (hany.comp hmap) hpref0 hpref1).of_enc_eq fun q =>
        congrArg encBits ?_
      simp only [Function.comp_apply, prefStep, ampRP]
      rfl
    have hseed_pt := ComputableInPolyTime.foldlWith_of_bounded_growth
      (encIn := E) (encP := EPar) (encA := encUnary) (encL := encList encUnary) (encB := encBits)
      (step := fun par state j =>
        prefStep par.1 state (BitString.listRow (M_PPoly.eval par.1.1.1) j par.2))
      hpar_pt hrange (ComputableInPolyTime.const []) hstep_pt
      (growth := fun _ => 1) (.const 1) (fun _ state _ _ => by
        unfold prefStep
        simp only [encBits_apply]
        split_ifs <;> simp)
    exact (hsimEnum_pt.comp ((hn.prod hrSim).prod hseed_pt)).of_enc_eq fun inp => by
      simp only [Function.comp_apply, L, learnFn]
      rfl
  have heval_pt : ComputableInPolyTime L.evalHyp encEvalIn encBool := by
    have hh := (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hx := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hcode := circuitCodeDecoder.computableInPolyTime.comp hh
    have hout := computableInPolyTime_evalCircuitOutputs hcode hx
    exact Decoder.bool.computableInPolyTime.comp hout
  -- Derive `L.RunsInPolyTime` from polynomial-time computability of `coins`, `learn`, `evalHyp`
  have hL_poly : L.RunsInPolyTime := by
    obtain ⟨dc, _, hc_deg⟩ := hcoins_pt.exists_degree
    obtain ⟨dl, el, hl_deg⟩ := hlearn_pt.exists_degree
    obtain ⟨de, _, he_deg⟩ := heval_pt.exists_degree
    let learnInBound : Polynomial ℕ :=
      Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 +
        sampPoly * (Polynomial.C 4 * dimPoly + Polynomial.C 5)) + Polynomial.C 1 + coinsPoly
    have hlearnIn_le : ∀ n (S : List (List Bool × Bool)) (r : List Bool),
        S.length = L.samples n → (∀ e ∈ S, e.1.length = dim n) → r.length = L.coins n →
        (encLearnIn ((n, S), r)).length ≤ learnInBound.eval n := by
      intro n S r hS hdimS hr
      have hS_len : (encSample S).length ≤ sampPoly.eval n * (4 * dimPoly.eval n + 5) := by
        refine (length_encList_le encExample S (b := 2 * dimPoly.eval n + 2)
          (fun e he => ?_)).trans ?_
        · have := hdimS e he
          have := hdim_poly n
          rw [length_encExample]
          omega
        · have h45 : 2 * (2 * dimPoly.eval n + 2) + 1 = 4 * dimPoly.eval n + 5 := by omega
          rw [h45]
          exact Nat.mul_le_mul_right _ (hS.le.trans (hsamp_poly n))
      simp only [length_encLearnIn, hr, L, learnInBound, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    obtain ⟨cl, hcl⟩ := hl_deg.2
    let hypBound : Polynomial ℕ := Polynomial.C cl * (learnInBound + 1) ^ el
    let evalInBound : Polynomial ℕ :=
      Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + hypBound) +
        Polynomial.C 1 + dimPoly
    let q : Polynomial ℕ :=
      sampPoly + coinsPoly + (Polynomial.X + 1) ^ dc +
        (learnInBound + 1) ^ dl + hypBound + (evalInBound + 1) ^ de + 1
    refine ⟨q, 1, _, _, _, _, _, _, hc_deg.inO, hl_deg.inO, he_deg.inO, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have := hsamp_poly n
      simp only [L, q, Polynomial.eval_add, Polynomial.eval_one, one_mul]
      omega
    · intro n
      simp only [L, q, Polynomial.eval_add, Polynomial.eval_one, one_mul]
      omega
    · intro n
      simp only [encUnary_apply, List.length_replicate, q, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, one_mul]
      omega
    · intro n S r hS hdimS hr
      have h1 := hlearnIn_le n S r hS hdimS hr
      have h2 : ((encLearnIn ((n, S), r)).length + 1) ^ dl ≤ (learnInBound.eval n + 1) ^ dl :=
        Nat.pow_le_pow_left (by omega) dl
      have h3 : (L.learn ((n, S), r)).length ≤ hypBound.eval n := by
        have hlen := hcl ((n, S), r)
        simp only [encBits_apply] at hlen
        refine hlen.trans ?_
        simp only [hypBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_one]
        exact Nat.mul_le_mul_left cl (Nat.pow_le_pow_left (by omega) el)
      simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, one_mul]
      omega
    · intro n S r x hS hdimS hr hx
      have h1 := hlearnIn_le n S r hS hdimS hr
      have h3 : (L.learn ((n, S), r)).length ≤ hypBound.eval n := by
        have hlen := hcl ((n, S), r)
        simp only [encBits_apply] at hlen
        refine hlen.trans ?_
        simp only [hypBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_one]
        exact Nat.mul_le_mul_left cl (Nat.pow_le_pow_left (by omega) el)
      have h4 : (encEvalIn ((n, L.learn ((n, S), r)), x)).length ≤ evalInBound.eval n := by
        have := hdim_poly n
        simp only [length_encEvalIn, hx, evalInBound, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      have h5 : ((encEvalIn ((n, L.learn ((n, S), r)), x)).length + 1) ^ de ≤
          (evalInBound.eval n + 1) ^ de := Nat.pow_le_pow_left (by omega) de
      have h6 : (evalInBound.eval n + 1) ^ de ≤ q.eval n := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one]
        omega
      have h7 : q.eval n ≤ (q.eval n + 1) * (Nat.log 2 (q.eval n + 1) + 1) :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      simp only [one_mul]
      omega
  -- Prove `L.LearnsPAC C ε (1 / 3)`
  refine ⟨L, hL_poly, fun _ => rfl, fun n D f hf => ?_⟩
  set mS := L.samples n
  set Df : Measure ((Fin (dim n) → Bool) × Bool) := (D.map fun x => (x, f x)).toMeasure
  have : IsProbabilityMeasure Df := PMF.toMeasure.isProbabilityMeasure _
  -- Bad sample event `BadS`: sample fails to be an `ε`-net for `lossClass (C n)`
  let BadS : Set (Fin mS → Fin (dim n) → Bool) :=
    {xs | ¬ IsEpsNet Df (lossClass (C n)) ε (fun i => (xs i, f (xs i)))}
  have hBadS : (PMF.pi (fun _ : Fin mS => D)).toOuterMeasure BadS ≤ ENNReal.ofReal (1 / 6) := by
    have hmap_eq :
        (PMF.pi (fun _ : Fin mS => D)).toOuterMeasure BadS =
        Measure.pi (fun _ : Fin mS => Df) {S | ¬ IsEpsNet Df (lossClass (C n)) ε S} := by
      have hpi : Measure.pi (fun _ : Fin mS => Df) =
          ((PMF.pi (fun _ : Fin mS => D)).map (fun xs i => (xs i, f (xs i)))).toMeasure := by
        rw [← PMF.toMeasure_pi (fun _ : Fin mS => D.map fun x => (x, f x))]
        exact congrArg PMF.toMeasure
          (PMF.pi_map (fun _ : Fin mS => D) (fun _ x => (x, f x)))
      rw [hpi, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
        PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap_eq]
    have hloss_vc : ∀ W : Finset ((Fin (dim n) → Bool) × Bool),
        SetShatters (lossClass (C n)) ↑W → W.card ≤ PACLearning.vcDim (C n) := by
      intro W hW
      have hfinVC : HasFiniteVCDim (C n) :=
        (two_pow_vcDim_le_card (Set.toFinite (C n)) ⟨f, hf⟩).1
      exact card_le_of_setShatters_lossClass (fun V hV => le_csSup hfinVC ⟨V, rfl, hV⟩) W hW
    exact measure_pi_not_isEpsNet_le_of_vcSampleSize_le Df hloss_vc hε0 hε1
      (by norm_num) (by norm_num) (Nat.le_ceil _)
  -- Bad coin event `BadR xs`: either `rSim` fails `GoodSim n` or prefix search fails
  let simBits := K_OPoly.eval n * B_OPoly.eval n
  let prefBits := sPoly.eval n * M_PPoly.eval n
  have hcoins_eq : L.coins n = simBits + prefBits := by
    simp only [L, coinsPoly, simBits, prefBits, Polynomial.eval_add, Polynomial.eval_mul]
  let GoodCoins (xs : Fin mS → Fin (dim n) → Bool) (r : BitString (L.coins n)) : Prop :=
    let rList := List.ofFn r
    let rSim := rList.take simBits
    let rPref := rList.drop simBits
    (∀ s : BitString (sPoly.eval n), simEnum n rSim (List.ofFn s) = enum ((n, n), List.ofFn s)) ∧
    let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
      prefStep ((n, rSim), L.sampleList n f xs) pref
        (BitString.listRow (M_PPoly.eval n) j rPref)) []
    seed.length = sPoly.eval n ∧
      ∀ e ∈ L.sampleList n f xs,
        (evalCircuitOutputs (simEnum n rSim seed) e.1).headD false = e.2
  let BadR (xs : Fin mS → Fin (dim n) → Bool) : Set (BitString (L.coins n)) :=
    {r | ¬ GoodCoins xs r}
  have hBadR : ∀ xs, xs ∉ BadS →
      (PMF.uniformOfFintype (BitString (L.coins n))).toOuterMeasure (BadR xs) ≤
        ENNReal.ofReal (1 / 6) := by
    intro xs _
    -- Count failing coin strings via `card_filter_ofFn_add`
    have hcount_le : 6 * #{r : BitString (L.coins n) | ¬ GoodCoins xs r} ≤ 2 ^ L.coins n := by
      let equiv : BitString (L.coins n) ≃ BitString (simBits + prefBits) :=
        Equiv.arrowCongr (finCongr hcoins_eq) (Equiv.refl Bool)
      have hcard_eq :
          #{r : BitString (L.coins n) | ¬ GoodCoins xs r} =
          #{r : BitString (simBits + prefBits) |
            ¬ ((∀ s : BitString (sPoly.eval n),
                  simEnum n ((List.ofFn r).take simBits) (List.ofFn s) =
                    enum ((n, n), List.ofFn s)) ∧
                let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
                  prefStep ((n, (List.ofFn r).take simBits), L.sampleList n f xs) pref
                    (BitString.listRow (M_PPoly.eval n) j ((List.ofFn r).drop simBits))) []
                seed.length = sPoly.eval n ∧
                  ∀ e ∈ L.sampleList n f xs,
                    (evalCircuitOutputs (simEnum n ((List.ofFn r).take simBits) seed) e.1).headD
                      false = e.2)} := by
        refine Finset.card_equiv equiv fun r => ?_
        have hof : List.ofFn (equiv r) = List.ofFn r := by
          apply List.ext_getElem (by simp [hcoins_eq])
          intro i _ _
          simp [equiv]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodCoins, hof]
      rw [hcard_eq, hcoins_eq, BitString.card_filter_ofFn_add simBits prefBits
        (fun u v =>
          ¬ ((∀ s : BitString (sPoly.eval n),
                simEnum n u (List.ofFn s) = enum ((n, n), List.ofFn s)) ∧
              let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
                prefStep ((n, u), L.sampleList n f xs) pref
                  (BitString.listRow (M_PPoly.eval n) j v)) []
              seed.length = sPoly.eval n ∧
                ∀ e ∈ L.sampleList n f xs,
                  (evalCircuitOutputs (simEnum n u seed) e.1).headD false = e.2))]
      -- Bound for each `u : BitString simBits`
      have hper_u : ∀ u : BitString simBits,
          12 * #{v : BitString prefBits |
            ¬ ((∀ s : BitString (sPoly.eval n),
                  simEnum n (List.ofFn u) (List.ofFn s) = enum ((n, n), List.ofFn s)) ∧
                let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
                  prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                    (BitString.listRow (M_PPoly.eval n) j (List.ofFn v))) []
                seed.length = sPoly.eval n ∧
                  ∀ e ∈ L.sampleList n f xs,
                    (evalCircuitOutputs (simEnum n (List.ofFn u) seed) e.1).headD false = e.2)} ≤
            (if GoodSim n u then 0 else 12 * 2 ^ prefBits) + 2 ^ prefBits := by
        intro u
        by_cases hu : GoodSim n u
        · rw [ite_eq_left hu, zero_add]
          -- Define step-indexed extensibility invariant for prefix search
          let Ext (j : ℕ) (pref : List Bool) : Prop :=
            pref.length = j ∧ j ≤ sPoly.eval n ∧
            ∃ suf : List Bool, suf.length = sPoly.eval n - j ∧
              ∀ e ∈ L.sampleList n f xs,
                (evalCircuitOutputs (simEnum n (List.ofFn u) (pref ++ suf)) e.1).headD false = e.2
          have hExt0 : Ext 0 [] := by
            obtain ⟨s0, hs0, hcf0⟩ := hsurj n f hf
            refine ⟨rfl, Nat.zero_le _, s0, by simp [hs0], fun e he => ?_⟩
            simp only [List.nil_append]
            have hs0_ofFn : s0 = List.ofFn (fun i : Fin (sPoly.eval n) =>
                s0[i.val]'(hs0.symm ▸ i.isLt)) := by
              apply List.ext_getElem (by simp [hs0]); intro i _ _; simp
            rw [hs0_ofFn, hu]
            rw [CompPACLearner.mem_sampleList_iff] at he
            obtain ⟨i, rfl⟩ := he
            have := congrFun hcf0 (xs i)
            rw [← hs0_ofFn]
            exact this
          have hstep_inv : ∀ j < sPoly.eval n, ∀ pref, Ext j pref →
              2 ^ K_PPoly.eval n * #{blk : BitString (M_PPoly.eval n) |
                ¬ Ext (j + 1) (prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                  (List.ofFn blk))} ≤
                2 ^ M_PPoly.eval n := by
            intro j hj pref hpref
            obtain ⟨hplen, -, suf, hsuf, hagree⟩ := hpref
            set w0 := encPrefIn (((n, List.ofFn u), L.sampleList n f xs), pref ++ [false])
            have hw0_len : w0.length ≤ L_PPoly.eval n := by
              have hle := length_encPrefIn_le
                (n := n) (R := K_OPoly.eval n * B_OPoly.eval n)
                (m := sampPoly.eval n) (d := dimPoly.eval n) (s := sPoly.eval n)
                (rSim := List.ofFn u) (S := L.sampleList n f xs) (pref := pref ++ [false])
                (by simp [simBits])
                (by rw [L.length_sampleList]; exact hsamp_poly n)
                (fun e he => (L.sampleList_mem_length n f xs he).le.trans (hdim_poly n))
                (by simp; omega)
              simpa only [L_PPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X] using hle
            have hBP : pP.eval w0.length ≤ B_PPoly.eval n := by
              simp only [B_PPoly, Polynomial.eval_comp]
              exact Polynomial.eval_mono pP hw0_len
            by_cases h0 : Ext (j + 1) (pref ++ [false])
            · have hw0_mem : w0 ∈ L_pref := by
                obtain ⟨hplen0, hle0, suf0, hsuf0, hagree0⟩ := h0
                exact ⟨(((n, List.ofFn u), L.sampleList n f xs), pref ++ [false]), rfl,
                  by dsimp only; omega, suf0, by dsimp only; omega, hagree0⟩
              have hMeq : M_PPoly.eval n = K_PPoly.eval n * B_PPoly.eval n := by
                simp only [M_PPoly, Polynomial.eval_mul]
              have hblk := two_pow_mul_card_filter_ampRP_false_le (K := K_PPoly.eval n)
                hVP_rp hw0_mem hBP
              have hcard_m :
                  #{blk : BitString (M_PPoly.eval n) |
                    ¬ Ext (j + 1) (prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                      (List.ofFn blk))} ≤
                  #{blk : BitString (K_PPoly.eval n * B_PPoly.eval n) |
                    ampRP pP V_P (K_PPoly.eval n) (B_PPoly.eval n) (List.ofFn blk) w0 = false} := by
                let eqM : BitString (M_PPoly.eval n) ≃
                    BitString (K_PPoly.eval n * B_PPoly.eval n) :=
                  Equiv.arrowCongr (finCongr hMeq) (Equiv.refl Bool)
                have hce :
                    #{blk : BitString (M_PPoly.eval n) |
                      ¬ Ext (j + 1) (prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                        (List.ofFn blk))} =
                    #{blk : BitString (K_PPoly.eval n * B_PPoly.eval n) |
                      ¬ Ext (j + 1) (prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                        (List.ofFn blk))} := by
                  refine Finset.card_equiv eqM fun blk => ?_
                  have hof : List.ofFn (eqM blk) = List.ofFn blk := by
                    apply List.ext_getElem (by simp [hMeq]); intro i _ _; simp [eqM]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hof]
                rw [hce]
                refine Finset.card_le_card fun blk hblk_mem => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hblk_mem ⊢
                by_contra htrue
                have ht : ampRP pP V_P (K_PPoly.eval n) (B_PPoly.eval n) (List.ofFn blk) w0 =
                    true := Bool.eq_true_of_not_eq_false htrue
                apply hblk_mem
                simpa only [prefStep, w0, ht, ↓reduceIte] using h0
              exact ((Nat.mul_le_mul_left _ hcard_m).trans hblk).trans_eq (by rw [hMeq])
            · have hw0_not : w0 ∉ L_pref := by
                rintro ⟨inst, heq, -, suf0, hsuf0, hagree0⟩
                have hinst_eq := encPrefIn.injective heq
                subst hinst_eq
                exact h0 ⟨by simp [hplen], by omega, suf0, by simp [hplen] at hsuf0; omega, hagree0⟩
              have h1 : Ext (j + 1) (pref ++ [true]) := by
                cases suf with
                | nil => simp at hsuf; omega
                | cons b bs =>
                  cases b
                  · exfalso
                    exact h0 ⟨by simp [hplen], by omega, bs, by simp at hsuf ⊢; omega, by
                      simpa only [List.append_assoc, List.singleton_append] using hagree⟩
                  · exact ⟨by simp [hplen], by omega, bs, by simp at hsuf ⊢; omega, by
                      simpa only [List.append_assoc, List.singleton_append] using hagree⟩
              have hempty :
                  ({blk : BitString (M_PPoly.eval n) |
                    ¬ Ext (j + 1) (prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                      (List.ofFn blk))} : Finset _) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro blk hblk_mem
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hblk_mem
                have hf_amp := ampRP_eq_false_of_notMem (K := K_PPoly.eval n) hVP_rp hw0_not hBP
                  (List.ofFn blk)
                apply hblk_mem
                simpa only [prefStep, w0, hf_amp, Bool.false_eq_true, ↓reduceIte] using h1
              simp [hempty]
          have hadap := two_pow_mul_card_filter_adaptive_le (M_PPoly.eval n) (K_PPoly.eval n)
            (prefStep ((n, List.ofFn u), L.sampleList n f xs)) Ext (sPoly.eval n) [] hExt0
            hstep_inv
          have hsub_v :
              ({v : BitString prefBits |
                ¬ ((∀ s : BitString (sPoly.eval n),
                      simEnum n (List.ofFn u) (List.ofFn s) = enum ((n, n), List.ofFn s)) ∧
                    let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
                      prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                        (BitString.listRow (M_PPoly.eval n) j (List.ofFn v))) []
                    seed.length = sPoly.eval n ∧
                      ∀ e ∈ L.sampleList n f xs,
                        (evalCircuitOutputs (simEnum n (List.ofFn u) seed) e.1).headD false =
                          e.2)} : Finset _) ⊆
              ({v : BitString prefBits |
                ¬ Ext (sPoly.eval n) ((List.range (sPoly.eval n)).foldl (fun pref j =>
                  prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                    (BitString.listRow (M_PPoly.eval n) j (List.ofFn v))) [])} : Finset _) := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            intro hExtFinal
            apply hv
            obtain ⟨hseed_len, -, suf, hsuf, hagree⟩ := hExtFinal
            rw [Nat.sub_self, List.length_eq_zero_iff] at hsuf
            subst hsuf
            simp only [List.append_nil] at hagree
            exact ⟨hu, hseed_len, hagree⟩
          have h12K : 12 * sPoly.eval n ≤ 2 ^ K_PPoly.eval n := by
            have hKP_eq : 2 ^ K_PPoly.eval n = 2 ^ sPoly.eval n * 1024 := by
              simp only [K_PPoly, Polynomial.eval_add, Polynomial.eval_C, pow_add]; norm_num
            have : sPoly.eval n ≤ 2 ^ sPoly.eval n := Nat.le_of_lt Nat.lt_two_pow_self
            rw [hKP_eq]; omega
          have hmul :
              sPoly.eval n * (12 * #{v : BitString prefBits |
                ¬ ((∀ s : BitString (sPoly.eval n),
                      simEnum n (List.ofFn u) (List.ofFn s) = enum ((n, n), List.ofFn s)) ∧
                    let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
                      prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                        (BitString.listRow (M_PPoly.eval n) j (List.ofFn v))) []
                    seed.length = sPoly.eval n ∧
                      ∀ e ∈ L.sampleList n f xs,
                        (evalCircuitOutputs (simEnum n (List.ofFn u) seed) e.1).headD false =
                          e.2)}) ≤
              sPoly.eval n * 2 ^ prefBits := by
            calc sPoly.eval n * (12 * _)
                = (12 * sPoly.eval n) * _ := by ring
              _ ≤ 2 ^ K_PPoly.eval n * _ := Nat.mul_le_mul_right _ h12K
              _ ≤ 2 ^ K_PPoly.eval n * #{v : BitString prefBits |
                    ¬ Ext (sPoly.eval n) ((List.range (sPoly.eval n)).foldl (fun pref j =>
                      prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                        (BitString.listRow (M_PPoly.eval n) j (List.ofFn v))) [])} :=
                  Nat.mul_le_mul_left _ (Finset.card_le_card hsub_v)
              _ ≤ sPoly.eval n * 2 ^ prefBits := hadap
          rcases Nat.eq_zero_or_pos (sPoly.eval n) with hs0 | hspos
          · have hzero :
                #{v : BitString prefBits |
                  ¬ ((∀ s : BitString (sPoly.eval n),
                        simEnum n (List.ofFn u) (List.ofFn s) = enum ((n, n), List.ofFn s)) ∧
                      let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
                        prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                          (BitString.listRow (M_PPoly.eval n) j (List.ofFn v))) []
                      seed.length = sPoly.eval n ∧
                        ∀ e ∈ L.sampleList n f xs,
                          (evalCircuitOutputs (simEnum n (List.ofFn u) seed) e.1).headD false =
                            e.2)} = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              apply hv
              refine ⟨hu, ?_⟩
              simp only [hs0, List.range_zero, List.foldl_nil, List.length_nil, true_and]
              obtain ⟨-, -, suf, hsuf, hagree⟩ := hExt0
              rw [hs0, Nat.sub_zero, List.length_eq_zero_iff] at hsuf
              subst hsuf
              simpa using hagree
            rw [hzero]
            simp
          · exact Nat.le_of_mul_le_mul_left hmul hspos
        · rw [ite_eq_right hu]
          refine (Nat.mul_le_mul_left 12 ?_).trans (Nat.le_add_right ..)
          calc _ ≤ (Finset.univ : Finset (BitString prefBits)).card :=
                Finset.card_le_card (Finset.filter_subset ..)
            _ = 2 ^ prefBits := by simp
      have h12_sum :
          12 * ∑ u : BitString simBits,
            #{v : BitString prefBits |
              ¬ ((∀ s : BitString (sPoly.eval n),
                    simEnum n (List.ofFn u) (List.ofFn s) = enum ((n, n), List.ofFn s)) ∧
                  let seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
                    prefStep ((n, List.ofFn u), L.sampleList n f xs) pref
                      (BitString.listRow (M_PPoly.eval n) j (List.ofFn v))) []
                  seed.length = sPoly.eval n ∧
                    ∀ e ∈ L.sampleList n f xs,
                      (evalCircuitOutputs (simEnum n (List.ofFn u) seed) e.1).headD false =
                        e.2)} ≤
          2 * 2 ^ (simBits + prefBits) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun u _ => hper_u u).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
        have hbad_sim :
            (∑ u : BitString simBits, if GoodSim n u then 0 else 12 * 2 ^ prefBits) =
              12 * #{u : BitString simBits | ¬ GoodSim n u} * 2 ^ prefBits := by
          rw [Finset.card_filter, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
        rw [hbad_sim, pow_add]
        have hgs := hGoodSim_bound n
        calc 12 * #{u : BitString simBits | ¬ GoodSim n u} * 2 ^ prefBits +
              2 ^ simBits * 2 ^ prefBits
            ≤ 2 ^ simBits * 2 ^ prefBits + 2 ^ simBits * 2 ^ prefBits :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hgs) _
          _ = 2 * (2 ^ simBits * 2 ^ prefBits) := by ring
      refine Nat.le_of_mul_le_mul_left (c := 2) ?_ (by decide : 0 < 2)
      calc 2 * (6 * _) = 12 * _ := by ring
        _ ≤ 2 * 2 ^ (simBits + prefBits) := h12_sum
    -- Convert `6 * card ≤ 2 ^ coins` to `PMF.toOuterMeasure ≤ ENNReal.ofReal (1 / 6)`
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum_eq :
        (∑ r : BitString (L.coins n), (BadR xs).indicator
          (PMF.uniformOfFintype (BitString (L.coins n))) r) =
        (#{r : BitString (L.coins n) | ¬ GoodCoins xs r} : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ L.coins n)⁻¹ := by
      simp only [Set.indicator_apply, BadR, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have h6 : ENNReal.ofReal (1 / 6) = (6 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h6]
    have hpow_ne0 : (2 : ℝ≥0∞) ^ L.coins n ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpow_top : (2 : ℝ≥0∞) ^ L.coins n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.mul_inv_le_iff hpow_ne0 hpow_top, mul_comm (6 : ℝ≥0∞)⁻¹, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have hcount_en :
        (6 : ℝ≥0∞) * (#{r : BitString (L.coins n) | ¬ GoodCoins xs r} : ℝ≥0∞) ≤
          (2 : ℝ≥0∞) ^ L.coins n := by exact_mod_cast hcount_le
    calc (#{r : BitString (L.coins n) | ¬ GoodCoins xs r} : ℝ≥0∞) * 6
        = 6 * (#{r : BitString (L.coins n) | ¬ GoodCoins xs r} : ℝ≥0∞) := mul_comm ..
      _ ≤ (2 : ℝ≥0∞) ^ L.coins n := hcount_en
  -- Combine `BadS` (`≤ 1/6`) and `BadR` (`≤ 1/6`) via `failProb_le_of_events`
  have hgood : ∀ xs r, xs ∉ BadS → r ∉ BadR xs →
      conceptError D f (L.hyp n f xs r) ≤ ENNReal.ofReal ε := by
    intro xs r hxs hr
    simp only [BadS, BadR, Set.mem_ofPred_eq, not_not] at hxs hr
    obtain ⟨hsim_ok, hseed_len, hagree⟩ := hr
    set rList := List.ofFn r
    set rSim := rList.take simBits
    set rPref := rList.drop simBits
    set seed := (List.range (sPoly.eval n)).foldl (fun pref j =>
      prefStep ((n, rSim), L.sampleList n f xs) pref
        (BitString.listRow (M_PPoly.eval n) j rPref)) []
    have hhyp_eq : L.hyp n f xs r = circuitConcept (dim n) (simEnum n rSim seed) := by
      funext x
      simp only [CompPACLearner.hyp_eq_eval, L, learnFn, evalFn, circuitConcept_eq_eval,
        circuitCodeDecoder.decode_enc]
      rfl
    have hseed_ofFn : seed = List.ofFn (fun i : Fin (sPoly.eval n) =>
        seed[i.val]'(hseed_len.symm ▸ i.isLt)) := by
      apply List.ext_getElem (by simp [hseed_len]); intro i _ _; simp
    have hcode_eq : simEnum n rSim seed = enum ((n, n), seed) := by
      rw [hseed_ofFn]; exact hsim_ok _
    have hmem_C : L.hyp n f xs r ∈ C n := by
      rw [hhyp_eq, hcode_eq]
      exact hsound n seed hseed_len
    by_contra hgt
    have hlt : ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r) := lt_of_not_ge hgt
    rw [conceptError_eq_pacError] at hlt
    obtain ⟨i, hi⟩ := hxs (fun p => decide (L.hyp n f xs r p.1 ≠ p.2))
      (mem_lossClass.mpr ⟨L.hyp n f xs r, hmem_C, rfl⟩)
      (by
        have hle : ENNReal.ofReal ε ≤ (D.map fun x => (x, f x)).toMeasure
            {p | L.hyp n f xs r p.1 ≠ p.2} := le_of_lt hlt
        simpa only [decide_eq_true_eq] using hle)
    have hmem_S : (List.ofFn (xs i), f (xs i)) ∈ L.sampleList n f xs := by
      rw [CompPACLearner.mem_sampleList_iff]
      exact ⟨i, rfl⟩
    have hag := hagree _ hmem_S
    have heq : L.hyp n f xs r (xs i) = f (xs i) := by
      rw [hhyp_eq, circuitConcept_eq_eval]
      exact hag
    simp [heq] at hi
  refine (L.failProb_le_of_events n D f ε BadS BadR hBadS hBadR hgood).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_2507_13222
