module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09091.EDF
public import Papers.arxiv_2501_09091.Laminar
public import Papers.arxiv_2501_09091.Runtime
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Formalization Notes: Compiling Counterexamples (`arXiv:2501.09091`)

This module provides compiling counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the literal source discrepancies documented in
`Papers/arxiv_2501_09091/README.md` (`## Formalization Notes`):

1. **Proposition 1 (`prop:unique`, `main.tex:512-515`)** — `prop_unique_literal_false`:
   witnesses all three failure modes of the literal Section 3.2 statement:
   - the maximum level `laminarMaxLevel t ρ` can exceed `ρ` (`t = 64, n = 2^64, q = 2`,
     where `ρ = 7` but `laminarMaxLevel 64 7 = 10 > 7`);
   - existence fails even for an unguessed job trapped into a length-1 level-1 interval
     (`Fin 8`, `m = 2, q = 2, T = 4`);
   - uniqueness fails under Section 3.2's literal cumulative guess sets: boundary-slot jobs
     in `G^(1)` trap `Prop1Job.star ∈ J_top^(0)` into a single level-2 interval where it remains
     flexible, placing `Prop1Job.star ∈ J_top^(0) ∩ J_top^(2)` (`m = 3, q = 2, T = 2^20`).
2. **Lemma 7 (`lemma:waste`, `main.tex:724-728`)** — `lemma_waste_literal_false`:
   a concrete 2-job top chain on meta-interval `[0, 2)` inside `[0, 128)` (`m = 2, q = 2, n = 128`)
   whose chain length `2` is strictly below Section 3.2's threshold `4`, satisfies all
   meta-interval and pending-job hypotheses, yet has an idle machine on both slots of `[0, 2)`
   (`2 > 2 * (1 / 2) / (2 * log₂ 128)`).
3. **Lemma 8 (`lem:non-deg`, `main.tex:761-763`)** — `lemma_non_deg_literal_false`:
   a concrete strict partial order `NonDegJob` (`m = 5, q = 4, T = 2^15 = 32768`,
   `n = 114688`, `ρ = 7`, `B = 128`, `L = 256`) consisting of a disconnected full spine chain
   `fullSpine` (setting `optMakespan = 32768`) plus `32` pairwise incomparable 4-interval blocks
   `(blkSpine, blkV, blkC, blkU)`. Every chain in `J_top` has length `≤ 101 < 102.4` (strictly
   below Section 3.2's level-0 threshold), every job in `J_top` is non-degenerate, yet `edfRun`
   discards at least `6336` non-degenerate jobs in `J_top`, strictly exceeding Lemma 8's claimed
   bound `5 * 32768 * (2 * (1/4) / (log₂ n)^2 + (1/4) / log₂ n) < 2880`.
4. **Theorem 1 vs Lemma 1 runtime exponent (`main.tex:916-918` vs `main.tex:406-416`)** —
   `algorithm_branches_exceed_theorem_exponent`: for every `m ≥ 1, q ≥ 1` and constant `C : ℕ`,
   Section 2's single-node branching count `(1 + n * T)^(paramK m q n)` (and `solveFixedTWork`)
   eventually exceeds `n ^ (C * (Nat.log 2 n)^(m * q))`.

See `Laminar.lean` (`laminarNumLevels_literal_counterexample`) for the fifth note on Lemma 2's
0-based level count (`main.tex:442-456`).

## Main definitions

* `literalIsFlexible`, `literalJTop`: literal Section 3.2 flexibility and level-`ℓ` top-job sets.
* `Prop1Job`, `prop1Prec`: concrete strict partial order refuting uniqueness in Proposition 1.
* `wastePrec`: concrete 2-job top chain refuting literal Lemma 7.
* `NonDegJob`, `nonDegPrec`: concrete strict partial order refuting literal Lemma 8.

## Main results

* `prop_unique_literal_false`: disproof of literal Proposition 1 (`prop:unique`).
* `lemma_waste_literal_false`: disproof of literal Lemma 7 (`lemma:waste`).
* `lemma_non_deg_literal_false`: disproof of literal Lemma 8 (`lem:non-deg`).
* `algorithm_branches_exceed_theorem_exponent`: proof that Section 2's branching count exceeds
  `n ^ (C * (Nat.log 2 n)^(m * q))` for every constant `C`.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### Helper: exact `Real.logb 2 (2 ^ k)` evaluation -/

private theorem real_logb_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  push_cast
  exact (Real.logb_pow (b := 2) (x := 2) (k := k)).trans (by
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one])

/-! ### 1. Counterexample to literal Proposition 1 (`prop:unique`, `main.tex:489-515`) -/

section Prop1Counterexample

/-- Literal Section 3.2 flexibility (`main.tex:493-498`): relative to cumulative guess sets
`G_prev` (levels `< ℓ`) and `G_cum` (levels `≤ ℓ`), job `j` is flexible at level `ℓ` inside
`I = laminarInterval t ρ ℓ i` iff `|I| > 1`, `j` is forced into `I` by `G_prev`, `j ∉ G_cum`,
and `j` is not forced into any single level-`(ℓ+1)` subinterval by `G_cum`. -/
@[expose] def literalIsFlexible {J : Type*} (prec : J → J → Prop)
    [DecidableRel prec] (t ρ ℓ : ℕ) (G_prev G_cum : Finset J) (sOpt : J → ℕ) (j : J) : Prop :=
  1 < laminarLevelLen t ρ ℓ ∧
  j ∉ G_cum ∧
  (∃ i < 2 ^ t / laminarLevelLen t ρ ℓ,
    isForcedInto prec ⟨0, 2 ^ t⟩ G_prev sOpt j (laminarInterval t ρ ℓ i)) ∧
  (∀ i' < 2 ^ t / laminarLevelLen t ρ (ℓ + 1),
    ¬ isForcedInto prec ⟨0, 2 ^ t⟩ G_cum sOpt j (laminarInterval t ρ (ℓ + 1) i'))

/-- Literal Section 3.2 `J_top^(ℓ)` (`main.tex:509-511`) given per-level guess sets
`G : ℕ → Finset J`. -/
noncomputable def literalJTop {J : Type*} [Fintype J] [DecidableEq J] (prec : J → J → Prop)
    [DecidableRel prec] (t ρ : ℕ) (G : ℕ → Finset J) (sOpt : J → ℕ) (ℓ : ℕ) : Finset J := by
  classical
  exact Finset.univ.filter fun j =>
    literalIsFlexible prec t ρ ℓ ((Finset.range ℓ).biUnion G) ((Finset.range (ℓ + 1)).biUnion G)
      sOpt j

private theorem mem_literalJTop {J : Type*} [Fintype J] [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] {t ρ : ℕ} {G : ℕ → Finset J} {sOpt : J → ℕ} {ℓ : ℕ} {j : J} :
    j ∈ literalJTop prec t ρ G sOpt ℓ ↔
      literalIsFlexible prec t ρ ℓ ((Finset.range ℓ).biUnion G) ((Finset.range (ℓ + 1)).biUnion G)
        sOpt j := by
  classical
  unfold literalJTop
  simp

/-- Small 8-job DAG on `Fin 8` witnessing failure of existence in literal Proposition 1
(even for unguessed job `4`). -/
@[expose] def prop1ExistPrec (u v : Fin 8) : Prop :=
  (u.val < v.val ∧ u.val < 4 ∧ v.val < 4) ∨
  (u = 0 ∧ v = 4) ∨
  (u = 4 ∧ (v = 2 ∨ v = 3))

instance instDecidableRelProp1ExistPrec : DecidableRel prop1ExistPrec := fun u v => by
  unfold prop1ExistPrec; infer_instance

/-- Concrete job type for the uniqueness counterexample to literal Proposition 1 (`m = 3, q = 2`,
`T = 2^20`, `n = 2^20 + 601`, `ρ = 6`, `L_1 = 2^14 = 16384`, `L_2 = 2^8 = 256`, `L_3 = 4`). -/
inductive Prop1Job where
  | c0 (i : Fin (2 ^ 20))
  | cL (i : Fin 300)
  | cR (i : Fin 300)
  | star
  deriving DecidableEq

/-- Explicit `Equiv` showing `Prop1Job` is finite of cardinality `2^20 + 601`. -/
def prop1JobEquiv : Prop1Job ≃ Fin (2 ^ 20) ⊕ Fin 300 ⊕ Fin 300 ⊕ Unit where
  toFun
    | .c0 i => Sum.inl i
    | .cL i => Sum.inr (Sum.inl i)
    | .cR i => Sum.inr (Sum.inr (Sum.inl i))
    | .star => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl i => .c0 i
    | Sum.inr (Sum.inl i) => .cL i
    | Sum.inr (Sum.inr (Sum.inl i)) => .cR i
    | Sum.inr (Sum.inr (Sum.inr ())) => .star
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

instance instFintypeProp1Job : Fintype Prop1Job :=
  Fintype.ofEquiv _ prop1JobEquiv.symm

/-- Transitive irreflexive strict partial order on `Prop1Job`. -/
@[expose] def prop1Prec : Prop1Job → Prop1Job → Prop
  | .c0 a, .c0 b => a.val < b.val
  | .c0 a, .cL _ => a.val = 0
  | .c0 a, .cR _ => a.val ≤ 16384
  | .c0 a, .star => a.val = 0
  | .cL a, .cL b => a.val < b.val
  | .cL _, .star => True
  | .cL _, .cR _ => True
  | .cL _, .c0 b => 16384 ≤ b.val
  | .star, .cR _ => True
  | .star, .c0 b => 32767 ≤ b.val
  | .cR a, .cR b => a.val < b.val
  | .cR _, .c0 b => 32767 ≤ b.val
  | _, _ => False

instance instDecidableRelProp1Prec : DecidableRel prop1Prec := fun x y => by
  cases x <;> cases y <;> unfold prop1Prec <;> infer_instance

/-- Optimal schedule `sOpt` on `Prop1Job` using `m = 3` machines on `[0, 2^20)`. -/
@[expose] def prop1Opt : Prop1Job → ℕ
  | .c0 i => i.val
  | .cL i => 16084 + i.val
  | .cR i => 16640 + i.val
  | .star => 16385

/-- Boolean decision predicate for `prop1Guess`. -/
@[expose] def prop1GuessBool (ℓ : ℕ) (j : Prop1Job) : Bool :=
  match ℓ, j with
  | 0, .c0 i => decide (i.val % 16384 = 0 ∨ i.val % 16384 = 16383)
  | 1, .c0 i => decide (i.val % 256 = 0 ∨ i.val % 256 = 255)
  | 1, .cL i => decide (i.val = 0 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 299)
  | 1, .cR i => decide (i.val = 0 ∨ i.val = 255 ∨ i.val = 256 ∨ i.val = 299)
  | 2, .c0 i => decide (i.val % 4 = 0 ∨ i.val % 4 = 3)
  | _, _ => false

/-- Exact level-`ℓ` guess sets produced by Section 3.2's chain-breaking procedure on `Prop1Job`. -/
def prop1Guess (ℓ : ℕ) : Finset Prop1Job :=
  Finset.univ.filter fun j => prop1GuessBool ℓ j = true

private theorem isStrictOrder_prop1Prec : IsStrictOrder Prop1Job prop1Prec where
  irrefl x := by cases x <;> simp [prop1Prec]
  trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [prop1Prec] at h1 h2 ⊢ <;> omega

private theorem isFeasible_prop1Opt :
    IsFeasible 3 prop1Prec unitProc prop1Opt ∧ optMakespan 3 prop1Prec = 2 ^ 20 := by
  have hfeas : IsFeasible 3 prop1Prec unitProc prop1Opt := by
    rw [isFeasible_unit_iff]
    refine ⟨fun u v huv => ?_, fun τ => ?_⟩
    · cases u <;> cases v <;> simp [prop1Prec, prop1Opt] at huv ⊢ <;> omega
    · let A0 : Finset Prop1Job :=
        if h : τ < 2 ^ 20 then {Prop1Job.c0 ⟨τ, h⟩} else ∅
      let AL : Finset Prop1Job :=
        if h : 16084 ≤ τ ∧ τ < 16384 then {Prop1Job.cL ⟨τ - 16084, by omega⟩} else ∅
      let AR : Finset Prop1Job :=
        if h : 16640 ≤ τ ∧ τ < 16940 then {Prop1Job.cR ⟨τ - 16640, by omega⟩} else ∅
      have hsub : (Finset.univ.filter fun j : Prop1Job => prop1Opt j = τ) ⊆
          A0 ∪ AL ∪ AR ∪ {Prop1Job.star} := by
        intro j hj
        have hEq : prop1Opt j = τ := (Finset.mem_filter.mp hj).2
        cases j with
        | c0 i =>
          have hlt : τ < 2 ^ 20 := by dsimp only [prop1Opt] at hEq; omega
          have hi : i = ⟨τ, hlt⟩ := Fin.ext (by dsimp only [prop1Opt] at hEq ⊢; exact hEq)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rw [show A0 = {Prop1Job.c0 ⟨τ, hlt⟩} by simp only [A0, hlt, ↓reduceDIte], hi]
          exact Finset.mem_singleton_self _
        | cL i =>
          have hrg : 16084 ≤ τ ∧ τ < 16384 := by
            have := i.isLt; dsimp only [prop1Opt] at hEq; omega
          have hi : i = ⟨τ - 16084, by omega⟩ := Fin.ext (by dsimp only [prop1Opt] at hEq ⊢; omega)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          rw [show AL = {Prop1Job.cL ⟨τ - 16084, by omega⟩} by simp [AL, hrg], hi]
          exact Finset.mem_singleton_self _
        | cR i =>
          have hrg : 16640 ≤ τ ∧ τ < 16940 := by
            have := i.isLt; dsimp only [prop1Opt] at hEq; omega
          have hi : i = ⟨τ - 16640, by omega⟩ := Fin.ext (by dsimp only [prop1Opt] at hEq ⊢; omega)
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [show AR = {Prop1Job.cR ⟨τ - 16640, by omega⟩} by simp [AR, hrg], hi]
          exact Finset.mem_singleton_self _
        | star => simp
      refine (Finset.card_le_card hsub).trans ?_
      have hc0 : #A0 ≤ 1 := by dsimp [A0]; split_ifs <;> simp
      have hcL : #AL ≤ 1 := by dsimp [AL]; split_ifs <;> simp
      have hcR : #AR ≤ 1 := by dsimp [AR]; split_ifs <;> simp
      have hcLR : #AL + #AR ≤ 1 := by
        dsimp [AL, AR]
        by_cases hL : 16084 ≤ τ ∧ τ < 16384
        · have hR : ¬(16640 ≤ τ ∧ τ < 16940) := by omega
          simp [hL, hR]
        · simp only [hL, ↓reduceDIte, Finset.card_empty, Nat.zero_add]
          split_ifs <;> simp
      calc #(A0 ∪ AL ∪ AR ∪ {Prop1Job.star})
          ≤ #(A0 ∪ AL ∪ AR) + #({Prop1Job.star} : Finset Prop1Job) := Finset.card_union_le _ _
        _ ≤ #(A0 ∪ AL) + #AR + 1 := by
            simp only [Finset.card_singleton]
            exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ #A0 + #AL + #AR + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) 1
        _ ≤ 3 := by omega
  have hmk_le : makespan unitProc prop1Opt ≤ 2 ^ 20 := by
    rw [makespan_unit_le_iff]
    intro j
    cases j <;> simp [prop1Opt] <;> omega
  have hopt_le : optMakespan 3 prop1Prec ≤ 2 ^ 20 := (optMakespan_le hfeas).trans hmk_le
  have hopt_ge : 2 ^ 20 ≤ optMakespan 3 prop1Prec := by
    obtain ⟨s, hs, hmk⟩ := exists_optMakespan (m := 3) (by omega) isStrictOrder_prop1Prec
    have hprec_s := (isFeasible_unit_iff.mp hs).1
    have hchain : ∀ k (hk : k < 2 ^ 20), k ≤ s (.c0 ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hprec_s (.c0 ⟨k, by omega⟩) (.c0 ⟨k + 1, hk⟩) (by simp [prop1Prec])
        omega
    have hlast := hchain (2 ^ 20 - 1) (by norm_num)
    have hfin := le_makespan_unit s (.c0 ⟨2 ^ 20 - 1, by norm_num⟩)
    omega
  exact ⟨hfeas, le_antisymm hopt_le hopt_ge⟩

/-- **Disproof of literal Proposition 1 (`prop:unique`, `main.tex:512-515`)**:
1. The upper level bound `ρ` in `{0, ..., ρ}` can be strictly exceeded
   (`laminarMaxLevel 64 7 = 10 > 7 = laminarRho (2^64) 2`).
2. Existence fails on a concrete 8-job DAG (`m = 2, q = 2, T = 4`): even the unguessed job
   `4 : Fin 8` belongs to `literalJTop ℓ` for NO level `ℓ : ℕ`.
3. Uniqueness fails on the transitive strict partial order `Prop1Job` (`m = 3, q = 2, T = 2^20`,
   `n = 2^20 + 601`, `laminarRho n 2 = 6`): under Section 3.2's literal cumulative guess sets
   `prop1Guess`, boundary jobs `cL 299 ∈ prop1Guess 1` (slot `16383`) and `cR 0 ∈ prop1Guess 1`
   (slot `16640`) trap `Prop1Job.star` into level-2 interval `[16384, 16640)`, placing
   `Prop1Job.star ∈ literalJTop 0 ∩ literalJTop 2`. -/
theorem prop_unique_literal_false :
    (laminarRho (2 ^ 64) 2 < laminarMaxLevel 64 (laminarRho (2 ^ 64) 2)) ∧
    (IsStrictOrder (Fin 8) prop1ExistPrec ∧
      laminarRho 8 2 = 3 ∧
      let G0 : ℕ → Finset (Fin 8) := fun ℓ => if ℓ = 0 then {0, 1, 2, 3} else ∅
      let s0 : Fin 8 → ℕ := ![0, 1, 2, 3, 1, 0, 2, 3]
      IsFeasible 2 prop1ExistPrec unitProc s0 ∧
      (4 : Fin 8) ∉ G0 0 ∧
      ∀ ℓ : ℕ, (4 : Fin 8) ∉ literalJTop prop1ExistPrec 2 3 G0 s0 ℓ) ∧
    (IsStrictOrder Prop1Job prop1Prec ∧
      optMakespan 3 prop1Prec = 2 ^ 20 ∧
      laminarRho (Fintype.card Prop1Job) 2 = 6 ∧
      Prop1Job.star ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt 0 ∧
      Prop1Job.star ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrho : laminarRho (2 ^ 64) 2 = 7 := by
      refine laminarRho_eq_of_bounds (by omega) ?_ ?_
      · rw [real_logb_two_pow 64]; norm_num
      · rw [real_logb_two_pow 64]; norm_num
    rw [hrho]; decide
  · have hord8 : IsStrictOrder (Fin 8) prop1ExistPrec :=
      { irrefl := by decide
        trans := by decide }
    have hrho8 : laminarRho 8 2 = 3 := by
      refine laminarRho_eq_of_bounds (by omega) ?_ ?_
      · have h8 : ((8 : ℕ) : ℝ) = ((2 ^ 3 : ℕ) : ℝ) := by norm_num
        rw [h8, real_logb_two_pow 3]; norm_num
      · have h8 : ((8 : ℕ) : ℝ) = ((2 ^ 3 : ℕ) : ℝ) := by norm_num
        rw [h8, real_logb_two_pow 3]; norm_num
    refine ⟨hord8, hrho8, ?_⟩
    dsimp only
    let G0 : ℕ → Finset (Fin 8) := fun ℓ => if ℓ = 0 then {0, 1, 2, 3} else ∅
    let s0 : Fin 8 → ℕ := ![0, 1, 2, 3, 1, 0, 2, 3]
    have hs0 : IsFeasible 2 prop1ExistPrec unitProc s0 := by
      rw [isFeasible_unit_iff]
      refine ⟨by decide, fun τ => ?_⟩
      by_cases hτ : τ < 4
      · interval_cases τ <;> decide
      · have hemp : (Finset.univ.filter fun j : Fin 8 => s0 j = τ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          fin_cases j <;> simp [s0] <;> omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le 2
    refine ⟨hs0, by decide, fun ℓ hmem => ?_⟩
    have hflex := mem_literalJTop.mp hmem
    cases ℓ with
    | zero =>
      have hnot := hflex.2.2.2 1 (by decide)
      apply hnot
      have hI1 : laminarInterval 2 3 1 1 = ⟨1, 2⟩ := by
        have hlen : laminarLevelLen 2 3 1 = 1 := by decide
        ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen]
      rw [hI1]
      have hGcum : (Finset.range 1).biUnion G0 = {0, 1, 2, 3} := by simp [G0]
      rw [hGcum]
      refine ⟨by dsimp; omega, ?_, ?_⟩
      · exact le_earliestSlot_iff.mpr (Or.inr ⟨0, by decide, by decide, by simp⟩)
      · exact latestSlot_le_iff.mpr (Or.inr ⟨2, by decide, by decide, by simp⟩)
    | succ ℓ' =>
      have hlen1 : laminarLevelLen 2 3 (ℓ' + 1) = 1 :=
        laminarLevelLen_eq_one_of_gt (by omega)
      have h1 := hflex.1
      rw [hlen1] at h1
      omega
  · have hcard : Fintype.card Prop1Job = 2 ^ 20 + 601 := by
      rw [Fintype.card_congr prop1JobEquiv]
      simp [Fintype.card_sum, Fintype.card_fin]
    have hrho20 : laminarRho (Fintype.card Prop1Job) 2 = 6 := by
      rw [hcard]
      refine laminarRho_eq_of_bounds (by omega) ?_ ?_
      · have hgt : ((2 ^ 20 : ℕ) : ℝ) < ((2 ^ 20 + 601 : ℕ) : ℝ) := by norm_num
        have h20 : (20 : ℝ) = Real.logb 2 ((2 ^ 20 : ℕ) : ℝ) := by
          rw [real_logb_two_pow]; norm_num
        have hlog : (20 : ℝ) < Real.logb 2 ((2 ^ 20 + 601 : ℕ) : ℝ) := by
          rw [h20]; exact Real.logb_lt_logb (by norm_num) (by positivity) hgt
        norm_num at hlog ⊢; linarith
      · have hlt : ((2 ^ 20 + 601 : ℕ) : ℝ) ≤ ((2 ^ 21 : ℕ) : ℝ) := by norm_num
        have h21 : Real.logb 2 ((2 ^ 21 : ℕ) : ℝ) = (21 : ℝ) := by
          rw [real_logb_two_pow]; norm_num
        have hlog : Real.logb 2 ((2 ^ 20 + 601 : ℕ) : ℝ) ≤ (21 : ℝ) := by
          rw [← h21]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt
        norm_num at hlog ⊢; linarith
    refine ⟨isStrictOrder_prop1Prec, isFeasible_prop1Opt.2, hrho20, ?_, ?_⟩
    · rw [mem_literalJTop]
      have hG0 : (Finset.range 1).biUnion prop1Guess = prop1Guess 0 := by simp
      have hGprev0 : (Finset.range 0).biUnion prop1Guess = ∅ := by simp
      refine ⟨by decide, ?_, ?_, ?_⟩
      · rw [hG0]; simp [prop1Guess, prop1GuessBool]
      · refine ⟨0, by decide, ?_⟩
        rw [hGprev0]
        have hI0 : laminarInterval 20 6 0 0 = ⟨0, 2 ^ 20⟩ := by
          have hlen : laminarLevelLen 20 6 0 = 2 ^ 20 := by decide
          ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen] <;> omega
        rw [hI0]
        exact ⟨by positivity, Nat.zero_le _, latestSlot_le_iff.mpr (Or.inl le_rfl)⟩
      · intro i' _ hforced
        rw [hG0] at hforced
        have hearl : earliestSlot prop1Prec ⟨0, 2 ^ 20⟩ (prop1Guess 0) prop1Opt .star ≤ 1 := by
          rw [earliestSlot_le_iff]
          refine ⟨Nat.zero_le 1, fun g hg hprec => ?_⟩
          cases g with
          | c0 a => have ha : a.val = 0 := hprec; simp [prop1Opt, ha]
          | cL _ => simp [prop1Guess, prop1GuessBool] at hg
          | cR _ => simp [prop1Guess, prop1GuessBool] at hg
          | star => simp [prop1Prec] at hprec
        have hlate : 32767 ≤ latestSlot prop1Prec ⟨0, 2 ^ 20⟩ (prop1Guess 0) prop1Opt .star := by
          rw [le_latestSlot_iff]
          refine ⟨by norm_num, fun g hg hprec => ?_⟩
          cases g with
          | c0 b => have hb : 32767 ≤ b.val := hprec; simpa [prop1Opt] using hb
          | cL _ => simp [prop1Guess, prop1GuessBool] at hg
          | cR _ => simp [prop1Guess, prop1GuessBool] at hg
          | star => simp [prop1Prec] at hprec
        have hlen1 : laminarLevelLen 20 6 1 = 16384 := by decide
        have hlo : i' * 16384 ≤ 1 := by
          have := hforced.2.1; rw [laminarInterval_lo, hlen1] at this; omega
        have hhi : 32767 ≤ (i' + 1) * 16384 := by
          have := hforced.2.2; rw [laminarInterval_hi, hlen1] at this; omega
        omega
    · rw [mem_literalJTop]
      have hlen2 : laminarLevelLen 20 6 2 = 256 := by decide
      have hlen3 : laminarLevelLen 20 6 3 = 4 := by decide
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro hmem
        obtain ⟨ℓ, hℓ, hstar⟩ := Finset.mem_biUnion.mp hmem
        have hlt3 : ℓ < 3 := Finset.mem_range.mp hℓ
        interval_cases ℓ <;> simp [prop1Guess, prop1GuessBool] at hstar
      · refine ⟨64, by decide, ?_⟩
        have hI2 : laminarInterval 20 6 2 64 = ⟨16384, 16640⟩ := by
          ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen2]
        rw [hI2]
        refine ⟨by dsimp; omega, ?_, ?_⟩
        · refine le_earliestSlot_iff.mpr (Or.inr ⟨.cL ⟨299, by omega⟩, ?_, by simp [prop1Prec],
            by simp [prop1Opt]⟩)
          exact Finset.mem_biUnion.mpr
            ⟨1, Finset.mem_range.mpr (by omega), by simp [prop1Guess, prop1GuessBool]⟩
        · refine latestSlot_le_iff.mpr (Or.inr ⟨.cR ⟨0, by omega⟩, ?_, by simp [prop1Prec],
            by simp [prop1Opt]⟩)
          exact Finset.mem_biUnion.mpr
            ⟨1, Finset.mem_range.mpr (by omega), by simp [prop1Guess, prop1GuessBool]⟩
      · intro i' _ hforced
        have hearl : earliestSlot prop1Prec ⟨0, 2 ^ 20⟩
            ((Finset.range (2 + 1)).biUnion prop1Guess) prop1Opt .star ≤ 16384 := by
          rw [earliestSlot_le_iff]
          refine ⟨Nat.zero_le _, fun g _ hprec => ?_⟩
          cases g with
          | c0 a => have ha : a.val = 0 := hprec; simp [prop1Opt, ha]
          | cL a => have := a.isLt; dsimp [prop1Opt]; omega
          | cR _ => simp [prop1Prec] at hprec
          | star => simp [prop1Prec] at hprec
        have hlate : 16640 ≤ latestSlot prop1Prec ⟨0, 2 ^ 20⟩
            ((Finset.range (2 + 1)).biUnion prop1Guess) prop1Opt .star := by
          rw [le_latestSlot_iff]
          refine ⟨by norm_num, fun g _ hprec => ?_⟩
          cases g with
          | c0 b => have hb : 32767 ≤ b.val := hprec; dsimp [prop1Opt]; omega
          | cL _ => simp [prop1Prec] at hprec
          | cR b => dsimp [prop1Opt]; omega
          | star => simp [prop1Prec] at hprec
        have hlo : i' * 4 ≤ 16384 := by
          have := hforced.2.1; rw [laminarInterval_lo, hlen3] at this; omega
        have hhi : 16640 ≤ (i' + 1) * 4 := by
          have := hforced.2.2; rw [laminarInterval_hi, hlen3] at this; omega
        omega

end Prop1Counterexample

/-! ### 2. Counterexample to literal Lemma 7 (`lemma:waste`, `main.tex:724-756`) -/

section Lemma7Counterexample

/-- Concrete 2-job top chain (`0 ≺ 1`) on `[0, 2)` for the Lemma 7 counterexample. -/
@[expose] def wastePrec (u v : Fin 2) : Prop := u = 0 ∧ v = 1

instance instDecidableRelWastePrec : DecidableRel wastePrec := fun u v => by
  unfold wastePrec; infer_instance

/-- **Disproof of literal Lemma 7 (`lemma:waste`, `main.tex:724-728`)**:
On `m = 2` machines, `q = 2` (`ε = 1 / 2`), ambient instance size `n = 128` (`|Ī| = 128`,
Section 3.2 chain-breaking threshold `ε |Ī| / (m * 2^⌈log₂ log₂ n⌉) = 4`), consider the 2-job
top chain `0 ≺ 1` with `r = 0, d = 2` on the meta-interval `Î = [0, 2)` with `busy = 0`.
Both slots `0, 1 ∈ [0, 2)` have a pending job and an idle machine, giving `2` idle slots while
Lemma 7 claims at most `2 * (1 / 2) / (2 * 7) = 1 / 14`. -/
theorem lemma_waste_literal_false :
    let m : ℕ := 2
    let q : ℕ := 2
    let n : ℕ := 128
    let Î : TimeInterval := ⟨0, 2⟩
    let res := edfRun m wastePrec (fun _ => 0) Finset.univ (fun _ => 0) (fun _ => 2) Î
    IsStrictOrder (Fin 2) wastePrec ∧
    (2 : ℝ) < ((1 : ℝ) / (q : ℝ)) * (n : ℝ) /
      ((m : ℝ) * ((2 ^ Nat.clog 2 (Nat.log 2 n) : ℕ) : ℝ)) ∧
    res.1 = Finset.univ ∧ res.2 0 = 0 ∧ res.2 1 = 1 ∧
    #(Î.toFinset.filter fun t => #(res.1.filter fun j => res.2 j = t) < m) = 2 ∧
    ((Î.len : ℝ) * ((1 : ℝ) / (q : ℝ)) / ((m : ℝ) * Real.logb 2 (n : ℝ))) <
      (#(Î.toFinset.filter fun t => #(res.1.filter fun j => res.2 j = t) < m) : ℝ) := by
  intro m q n Î res
  have hord : IsStrictOrder (Fin 2) wastePrec :=
    { irrefl := by decide
      trans := by decide }
  have hinv : EdfInv 2 wastePrec (fun _ => 0) Finset.univ (fun _ => 0) (fun _ => 2)
      0 2 res.1 res.2 :=
    edfRun_inv (m := 2) (prec := wastePrec) (busy := fun _ => 0)
      (fun _ => Nat.zero_le 2) (topSet := Finset.univ) (r := fun _ => 0) (d := fun _ => 2)
      (I := Î) (Nat.zero_le 2)
  have h0_mem : (0 : Fin 2) ∈ res.1 ∧ res.2 0 = 0 := by
    by_contra hnot
    have hor : (0 : Fin 2) ∉ res.1 ∨ 0 < res.2 0 := by
      by_cases hm0 : (0 : Fin 2) ∈ res.1
      · right
        have hne : res.2 0 ≠ 0 := fun heq => hnot ⟨hm0, heq⟩
        omega
      · exact Or.inl hm0
    have hpr := hinv.priority 0 le_rfl (show (0 : ℕ) < 2 by omega) 0 (Finset.mem_univ 0) hor
      le_rfl (by omega) (fun u _ hu => by simp [wastePrec] at hu)
    have h1_not0 : (1 : Fin 2) ∉ res.1.filter fun x => res.2 x = 0 ∧ 2 ≤ 2 := by
      intro h1m
      have h1s : (1 : Fin 2) ∈ res.1 := (Finset.mem_filter.mp h1m).1
      have h1t : res.2 1 = 0 := (Finset.mem_filter.mp h1m).2.1
      rcases hinv.pred_done 0 (Finset.mem_univ 0) 1 h1s ⟨rfl, rfl⟩ with ⟨_, hlt⟩ | hdu <;> omega
    have h0_not0 : (0 : Fin 2) ∉ res.1.filter fun x => res.2 x = 0 ∧ 2 ≤ 2 := by
      intro h0m
      have h0s := (Finset.mem_filter.mp h0m).1
      have h0t := (Finset.mem_filter.mp h0m).2.1
      rcases hor with hnm | hgt
      · exact hnm h0s
      · omega
    have hemp : (res.1.filter fun x => res.2 x = 0 ∧ 2 ≤ 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      fin_cases x
      · exact h0_not0 hx
      · exact h1_not0 hx
    rw [hemp, Finset.card_empty] at hpr
    omega
  have h1_mem : (1 : Fin 2) ∈ res.1 ∧ res.2 1 = 1 := by
    have h1_not0 : res.2 1 = 0 → (1 : Fin 2) ∉ res.1 := by
      intro h10 h1s
      have hlt := hinv.prec_le h0_mem.1 h1s ⟨rfl, rfl⟩
      omega
    by_contra hnot
    have hor : (1 : Fin 2) ∉ res.1 ∨ 1 < res.2 1 := by
      by_cases hm1 : (1 : Fin 2) ∈ res.1
      · have hne0 : res.2 1 ≠ 0 := fun h0 => h1_not0 h0 hm1
        have hne1 : res.2 1 ≠ 1 := fun h1 => hnot ⟨hm1, h1⟩
        omega
      · exact Or.inl hm1
    have hpr := hinv.priority 1 (show (0 : ℕ) ≤ 1 by omega) (show (1 : ℕ) < 2 by omega) 1
      (Finset.mem_univ 1) hor (by omega) (by omega) (fun u _ hu => by
        have hu0 : u = 0 := hu.1
        subst hu0
        exact Or.inl ⟨h0_mem.1, by omega⟩)
    have hemp : (res.1.filter fun x => res.2 x = 1 ∧ 2 ≤ 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxs := (Finset.mem_filter.mp hx).1
      have hxt := (Finset.mem_filter.mp hx).2.1
      fin_cases x
      · have h0 := h0_mem.2; change res.2 0 = 1 at hxt; omega
      · change (1 : Fin 2) ∈ res.1 at hxs
        change res.2 1 = 1 at hxt
        rcases hor with hnm | hgt
        · exact hnm hxs
        · omega
    rw [hemp, Finset.card_empty] at hpr
    omega
  have hres1 : res.1 = Finset.univ := by
    ext x; fin_cases x <;> simp [h0_mem.1, h1_mem.1]
  have hidle_eq : #(Î.toFinset.filter fun t => #(res.1.filter fun j => res.2 j = t) < m) = 2 := by
    have hset : (Î.toFinset.filter fun t => #(res.1.filter fun j => res.2 j = t) < m) =
        ({0, 1} : Finset ℕ) := by
      ext t
      simp only [Î, Finset.mem_filter, TimeInterval.mem_toFinset, TimeInterval.contains_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ht; omega
      · rintro (rfl | rfl)
        · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
          have hf0 : (res.1.filter fun j => res.2 j = 0) = {0} := by
            ext j; fin_cases j <;> simp [hres1, h0_mem.2, h1_mem.2]
          rw [hf0]; decide
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hf1 : (res.1.filter fun j => res.2 j = 1) = {1} := by
            ext j; fin_cases j <;> simp [hres1, h0_mem.2, h1_mem.2]
          rw [hf1]; decide
    rw [hset]; decide
  have hlog128 : Real.logb 2 (128 : ℝ) = 7 := by
    have h128 : (128 : ℝ) = ((2 ^ 7 : ℕ) : ℝ) := by norm_num
    rw [h128, real_logb_two_pow 7]; norm_num
  have hclog : 2 ^ Nat.clog 2 (Nat.log 2 128) = 8 := by decide
  refine ⟨hord, ?_, hres1, h0_mem.2, h1_mem.2, hidle_eq, ?_⟩
  · dsimp only [m, q, n]; rw [hclog]; norm_num
  · rw [hidle_eq, show Î.len = 2 by decide]; dsimp only [m, q, n]; push_cast; rw [hlog128]; norm_num

end Lemma7Counterexample

/-! ### 3. Counterexample to literal Lemma 8 (`lem:non-deg`, `main.tex:761-824`) -/

section Lemma8Counterexample

/-- Concrete job type for the Lemma 8 (`lem:non-deg`) counterexample (`m = 5, q = 4, ε = 1/4`,
`T = 2^15 = 32768`, `n = 114688`, `ρ = 7`, `B = 128`, `L = 256`, `32` pairwise incomparable
4-interval blocks `[1024*s, 1024*(s+1))`):
- `fullSpine τ`: disconnected full chain of length `32768` on machine 5 (`optMakespan = 32768`);
- `blkSpine s τ`: length-`1024` block spine chain on machine 1 (broken at level 0);
- `blkC s i`: length-`100` chain `C_s` on machine 2 (`r = 1024*s + 256, d = 1024*s + 768`);
- `blkU s i`: `412` independent successors `U_s` (`C_s ≺ u`, `r = 1024*s + 256, d = 1024*s + 768`);
- `blkV s i`: `1024` earlier-deadline independent jobs `V_s`
  (`r = 1024*s + 256, d = 1024*s + 512`). -/
inductive NonDegJob where
  | fullSpine (τ : Fin 32768)
  | blkSpine (s : Fin 32) (τ : Fin 1024)
  | blkC (s : Fin 32) (i : Fin 100)
  | blkU (s : Fin 32) (i : Fin 412)
  | blkV (s : Fin 32) (i : Fin 1024)
  deriving DecidableEq

/-- Explicit `Equiv` showing `NonDegJob` is finite of cardinality `114688`. -/
def nonDegJobEquiv :
    NonDegJob ≃
      Fin 32768 ⊕
      (Fin 32 × Fin 1024) ⊕
      (Fin 32 × Fin 100) ⊕
      (Fin 32 × Fin 412) ⊕
      (Fin 32 × Fin 1024) where
  toFun
    | .fullSpine τ => .inl τ
    | .blkSpine s τ => .inr (.inl (s, τ))
    | .blkC s i => .inr (.inr (.inl (s, i)))
    | .blkU s i => .inr (.inr (.inr (.inl (s, i))))
    | .blkV s i => .inr (.inr (.inr (.inr (s, i))))
  invFun
    | .inl τ => .fullSpine τ
    | .inr (.inl (s, τ)) => .blkSpine s τ
    | .inr (.inr (.inl (s, i))) => .blkC s i
    | .inr (.inr (.inr (.inl (s, i)))) => .blkU s i
    | .inr (.inr (.inr (.inr (s, i)))) => .blkV s i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Canonical injective `ℕ` encoding for `NonDegJob` inducing a computable `LinearOrder`. -/
@[expose] def nonDegCode : NonDegJob → ℕ
  | .fullSpine τ => τ.val
  | .blkSpine s τ => 32768 + s.val * 1024 + τ.val
  | .blkC s i => 65536 + s.val * 100 + i.val
  | .blkU s i => 68736 + s.val * 412 + i.val
  | .blkV s i => 81920 + s.val * 1024 + i.val

/-- Injectivity of `nonDegCode`. -/
theorem nonDegCode_injective : Function.Injective nonDegCode := by
  intro x y h
  cases x <;> cases y <;> simp only [nonDegCode] at h <;> try omega
  · congr 1; exact Fin.ext h
  · exact congrArg₂ NonDegJob.blkSpine (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg₂ NonDegJob.blkC (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg₂ NonDegJob.blkU (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg₂ NonDegJob.blkV (Fin.ext (by omega)) (Fin.ext (by omega))

instance instFintypeNonDegJob : Fintype NonDegJob :=
  Fintype.ofEquiv _ nonDegJobEquiv.symm

instance instLinearOrderNonDegJob : LinearOrder NonDegJob :=
  LinearOrder.lift' nonDegCode nonDegCode_injective

/-- Transitive irreflexive strict partial order on `NonDegJob`: `fullSpine` and each 4-interval
block `s ∈ Fin 32` are pairwise incomparable, so every chain in `J_top` lies inside one block
and has length at most `101`. -/
@[expose] def nonDegPrec : NonDegJob → NonDegJob → Prop
  | .fullSpine a, .fullSpine b => a.val < b.val
  | .blkSpine s a, .blkSpine s' b => s = s' ∧ a.val < b.val
  | .blkSpine s a, .blkC s' _ => s = s' ∧ a.val = 0
  | .blkSpine s a, .blkU s' _ => s = s' ∧ a.val = 0
  | .blkSpine s a, .blkV s' _ => s = s' ∧ a.val = 0
  | .blkC s a, .blkC s' b => s = s' ∧ a.val < b.val
  | .blkC s _, .blkU s' _ => s = s'
  | .blkC s _, .blkSpine s' b => s = s' ∧ b.val = 1023
  | .blkU s _, .blkSpine s' b => s = s' ∧ b.val = 1023
  | .blkV s _, .blkSpine s' b => s = s' ∧ 767 ≤ b.val
  | _, _ => False

instance instDecidableRelNonDegPrec : DecidableRel nonDegPrec := fun x y => by
  cases x <;> cases y <;> unfold nonDegPrec <;> infer_instance

/-- Optimal schedule `nonDegOpt` on `m = 5` machines in `[0, 32768)`. -/
@[expose] def nonDegOpt : NonDegJob → ℕ
  | .fullSpine τ => τ.val
  | .blkSpine s τ => 1024 * s.val + τ.val
  | .blkC s i => 1024 * s.val + 1 + i.val
  | .blkU s i => 1024 * s.val + 101 + i.val
  | .blkV s i => 1024 * s.val + 1 + i.val / 2

/-- Boolean decision predicate for `nonDegGuess0`. -/
@[expose] def nonDegGuess0Bool : NonDegJob → Bool
  | .fullSpine τ => decide (τ.val % 256 = 0 ∨ τ.val % 256 = 255)
  | .blkSpine _ τ => decide (τ.val % 256 = 0 ∨ τ.val % 256 = 255)
  | _ => false

/-- Level-0 guess set `G^(0)` produced by Section 3.2: first and last jobs of `fullSpine` and
every `blkSpine s` in every level-1 interval `[b * 256, (b + 1) * 256)`. -/
def nonDegGuess0 : Finset NonDegJob :=
  Finset.univ.filter fun j => nonDegGuess0Bool j = true

private theorem isStrictOrder_nonDegPrec : IsStrictOrder NonDegJob nonDegPrec where
  irrefl x := by cases x <;> simp [nonDegPrec]
  trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp only [nonDegPrec] at h1 h2 ⊢ <;> grind

private theorem isFeasible_nonDegOpt :
    IsFeasible 5 nonDegPrec unitProc nonDegOpt ∧ optMakespan 5 nonDegPrec = 32768 := by
  have hfeas : IsFeasible 5 nonDegPrec unitProc nonDegOpt := by
    rw [isFeasible_unit_iff]
    refine ⟨fun u v huv => ?_, fun τ => ?_⟩
    · cases u <;> cases v <;> simp only [nonDegPrec, nonDegOpt] at huv ⊢ <;> grind
    · by_cases hτ : τ < 32768
      · set s₀ := τ / 1024
        set r₀ := τ % 1024
        have hs₀ : s₀ < 32 := by omega
        have hr₀ : r₀ < 1024 := Nat.mod_lt τ (by omega)
        have hdm : 1024 * s₀ + r₀ = τ := Nat.div_add_mod τ 1024
        let Ssp : Finset NonDegJob :=
          {NonDegJob.fullSpine ⟨τ, hτ⟩, NonDegJob.blkSpine ⟨s₀, hs₀⟩ ⟨r₀, hr₀⟩}
        let SC : Finset NonDegJob :=
          if hr : 1 ≤ r₀ ∧ r₀ < 101 then {NonDegJob.blkC ⟨s₀, hs₀⟩ ⟨r₀ - 1, by omega⟩} else ∅
        let SU : Finset NonDegJob :=
          if hr : 101 ≤ r₀ ∧ r₀ < 513 then {NonDegJob.blkU ⟨s₀, hs₀⟩ ⟨r₀ - 101, by omega⟩} else ∅
        let SV : Finset NonDegJob :=
          if hr : 1 ≤ r₀ ∧ r₀ < 513 then
            {NonDegJob.blkV ⟨s₀, hs₀⟩ ⟨2 * (r₀ - 1), by omega⟩,
             NonDegJob.blkV ⟨s₀, hs₀⟩ ⟨2 * (r₀ - 1) + 1, by omega⟩} else ∅
        have hsub : (Finset.univ.filter fun j : NonDegJob => nonDegOpt j = τ) ⊆
            Ssp ∪ SC ∪ SU ∪ SV := by
          intro j hj
          have hEq : nonDegOpt j = τ := (Finset.mem_filter.mp hj).2
          cases j with
          | fullSpine a =>
            have ha : a = ⟨τ, hτ⟩ := Fin.ext (by simpa [nonDegOpt] using hEq)
            simp [Ssp, ha]
          | blkSpine s a =>
            have hs_lt := s.isLt; have ha_lt := a.isLt
            dsimp only [nonDegOpt] at hEq
            have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
            have ha' : a = ⟨r₀, hr₀⟩ := Fin.ext (by dsimp only; omega)
            simp [Ssp, hs', ha']
          | blkC s i =>
            have hs_lt := s.isLt; have hi_lt := i.isLt
            dsimp only [nonDegOpt] at hEq
            have hr : 1 ≤ r₀ ∧ r₀ < 101 := by omega
            have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
            have hi' : i = ⟨r₀ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [SC, hr, hs', hi']
          | blkU s i =>
            have hs_lt := s.isLt; have hi_lt := i.isLt
            dsimp only [nonDegOpt] at hEq
            have hr : 101 ≤ r₀ ∧ r₀ < 513 := by omega
            have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
            have hi' : i = ⟨r₀ - 101, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [SU, hr, hs', hi']
          | blkV s i =>
            have hs_lt := s.isLt; have hi_lt := i.isLt
            dsimp only [nonDegOpt] at hEq
            have hr : 1 ≤ r₀ ∧ r₀ < 513 := by omega
            have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
            have hi_or : i = ⟨2 * (r₀ - 1), by omega⟩ ∨ i = ⟨2 * (r₀ - 1) + 1, by omega⟩ := by
              rcases Nat.even_or_odd' i.val with ⟨k, hk | hk⟩
              · left; exact Fin.ext (by dsimp only; omega)
              · right; exact Fin.ext (by dsimp only; omega)
            refine Finset.mem_union_right _ ?_
            simp only [SV, hr, hs']
            rcases hi_or with h | h <;> simp [h]
        refine (Finset.card_le_card hsub).trans ?_
        have hsp : #Ssp ≤ 2 := Finset.card_le_two
        have hCU : #SC + #SU ≤ 1 := by
          dsimp [SC, SU]
          by_cases hr1 : 1 ≤ r₀ ∧ r₀ < 101
          · have hr2 : ¬(101 ≤ r₀ ∧ r₀ < 513) := by omega
            simp [hr1, hr2]
          · simp only [hr1, ↓reduceDIte, Finset.card_empty, Nat.zero_add]
            split_ifs <;> simp
        have hV : #SV ≤ 2 := by dsimp [SV]; split_ifs <;> [exact Finset.card_le_two; simp]
        calc #(Ssp ∪ SC ∪ SU ∪ SV)
            ≤ #(Ssp ∪ SC ∪ SU) + #SV := Finset.card_union_le _ _
          _ ≤ #(Ssp ∪ SC) + #SU + #SV := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ #Ssp + #SC + #SU + #SV :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
          _ ≤ 5 := by omega
      · have hemp : (Finset.univ.filter fun j : NonDegJob => nonDegOpt j = τ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          cases j <;> dsimp [nonDegOpt] <;> omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le 5
  have hmk_le : makespan unitProc nonDegOpt ≤ 32768 := by
    rw [makespan_unit_le_iff]
    intro j
    cases j <;> simp [nonDegOpt] <;> omega
  have hopt_le : optMakespan 5 nonDegPrec ≤ 32768 := (optMakespan_le hfeas).trans hmk_le
  have hopt_ge : 32768 ≤ optMakespan 5 nonDegPrec := by
    obtain ⟨s, hs, hmk⟩ := exists_optMakespan (m := 5) (by omega) isStrictOrder_nonDegPrec
    have hprec_s := (isFeasible_unit_iff.mp hs).1
    have hchain : ∀ k (hk : k < 32768), k ≤ s (.fullSpine ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hprec_s (.fullSpine ⟨k, by omega⟩) (.fullSpine ⟨k + 1, hk⟩)
          (by simp [nonDegPrec])
        omega
    have hlast := hchain 32767 (by omega)
    have hfin := le_makespan_unit s (.fullSpine ⟨32767, by omega⟩)
    omega
  exact ⟨hfeas, le_antisymm hopt_le hopt_ge⟩

private theorem chain_length_le_101_of_top (c : List NonDegJob)
    (hch : c.IsChain nonDegPrec)
    (htop : ∀ z ∈ c, (∃ s i, z = .blkC s i) ∨ (∃ s i, z = .blkU s i) ∨ (∃ s i, z = .blkV s i)) :
    c.length ≤ 101 := by
  let rk : NonDegJob → ℕ
    | .blkC _ i => i.val
    | _ => 100
  have hrk_lt : ∀ x y, nonDegPrec x y →
      ((∃ s i, x = .blkC s i) ∨ (∃ s i, x = .blkU s i) ∨ (∃ s i, x = .blkV s i)) →
      ((∃ s i, y = .blkC s i) ∨ (∃ s i, y = .blkU s i) ∨ (∃ s i, y = .blkV s i)) →
      rk x < rk y := by
    intro x y hxy hx hy
    rcases hx with ⟨sx, ix, rfl⟩ | ⟨sx, ix, rfl⟩ | ⟨sx, ix, rfl⟩ <;>
      rcases hy with ⟨sy, iy, rfl⟩ | ⟨sy, iy, rfl⟩ | ⟨sy, iy, rfl⟩ <;>
      simp only [nonDegPrec] at hxy
    · exact hxy.2
    · dsimp [rk]; exact ix.isLt
  have haux : ∀ (l : List NonDegJob), l.IsChain nonDegPrec →
      (∀ z ∈ l, (∃ s i, z = .blkC s i) ∨ (∃ s i, z = .blkU s i) ∨ (∃ s i, z = .blkV s i)) →
      ∀ x, l.head? = some x → rk x + l.length ≤ 101 := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons a t ih =>
      intro hch_l htop_l x hx
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      cases t with
      | nil =>
        have ha : rk a ≤ 100 := by cases a <;> dsimp [rk] <;> omega
        simp; omega
      | cons b rest =>
        rw [List.isChain_cons_cons] at hch_l
        have hlt := hrk_lt a b hch_l.1 (htop_l a List.mem_cons_self)
          (htop_l b (List.mem_cons_of_mem a List.mem_cons_self))
        have hrec := ih hch_l.2 (fun z hz => htop_l z (List.mem_cons_of_mem a hz)) b rfl
        simp only [List.length_cons] at hrec ⊢
        omega
  cases c with
  | nil => simp
  | cons a t =>
    have := haux (a :: t) hch htop a rfl
    omega

/-- **Disproof of literal Lemma 8 (`lem:non-deg`, `main.tex:761-763`)**:
On `NonDegJob` (`m = 5`, `q = 4`, `ε = 1/4`, `T = 2^15 = 32768`, `n = 114688`, `ρ = 7`,
`B = 128`, `L = 256`), relative to Section 3.2's level-0 guess set `nonDegGuess0` and the
level-1 uniform partition `P`:
1. `IsStrictOrder NonDegJob nonDegPrec`, `optMakespan 5 nonDegPrec = 32768`, and
   `laminarRho (Fintype.card NonDegJob) 4 = 7`.
2. Every chain in `J_top = topJobs nonDegPrec P nonDegGuess0 nonDegOpt univ` has length `≤ 101`,
   strictly below Section 3.2's level-0 chain threshold `ε * T / (m * 2^⌈log₂ log₂ n⌉) = 102.4`,
   and every job in `J_top` is non-degenerate (`rf j < df j`).
3. When `comb` schedules all guessed and bottom jobs at `nonDegOpt`, `edfRun` discards at least
   `6336` non-degenerate jobs in `J_top`, strictly exceeding Lemma 8's claimed upper bound
   `5 * 32768 * (2 * (1/4) / (log₂ n)^2 + (1/4) / log₂ n) < 2880`. -/
theorem lemma_non_deg_literal_false :
    let m := 5
    let q := 4
    let T := 32768
    let P := IntervalPartition.uniform 0 128 256 (by omega : 0 < 128)
    let Jtop := topJobs nonDegPrec P nonDegGuess0 nonDegOpt Finset.univ
    let baseJobs := nonDegGuess0 ∪ bottomJobs nonDegPrec P nonDegGuess0 nonDegOpt Finset.univ
    let busy := fun τ => #(baseJobs.filter fun u => nonDegOpt u = τ)
    let rf := releaseDate nonDegPrec P nonDegGuess0 nonDegOpt Finset.univ
    let df := deadline nonDegPrec P nonDegGuess0 nonDegOpt Finset.univ
    let edf := edfRun m nonDegPrec busy Jtop rf df ⟨0, T⟩
    IsStrictOrder NonDegJob nonDegPrec ∧
    optMakespan m nonDegPrec = T ∧
    laminarRho (Fintype.card NonDegJob) q = 7 ∧
    (∀ c : List NonDegJob, c.IsChain nonDegPrec → (∀ z ∈ c, z ∈ Jtop) → c.length ≤ 101) ∧
    (101 : ℝ) < ((1 : ℝ) / (q : ℝ)) * (T : ℝ) /
      ((m : ℝ) * ((2 ^ Nat.clog 2 (Nat.log 2 (Fintype.card NonDegJob)) : ℕ) : ℝ)) ∧
    (∀ j ∈ Jtop, rf j < df j) ∧
    6336 ≤ #(Jtop \ edf.1) ∧
    ((m : ℝ) * (T : ℝ) *
      ((2 * ((1 : ℝ) / (q : ℝ))) / (Real.logb 2 (Fintype.card NonDegJob : ℝ)) ^ 2 +
        ((1 : ℝ) / (q : ℝ)) / Real.logb 2 (Fintype.card NonDegJob : ℝ))) <
      (#(Jtop \ edf.1) : ℝ) := by
  intro m q T P Jtop baseJobs busy rf df edf
  have hcard : Fintype.card NonDegJob = 114688 := by
    rw [Fintype.card_congr nonDegJobEquiv]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hlog_gt16 : (16 : ℝ) < Real.logb 2 (114688 : ℝ) := by
    have hgt : ((2 ^ 16 : ℕ) : ℝ) < (114688 : ℝ) := by norm_num
    have h16 : (16 : ℝ) = Real.logb 2 ((2 ^ 16 : ℕ) : ℝ) := by
      rw [real_logb_two_pow]; norm_num
    rw [h16]
    exact Real.logb_lt_logb (by norm_num) (by positivity) hgt
  have hlog_lt17 : Real.logb 2 (114688 : ℝ) < (17 : ℝ) := by
    have hlt : (114688 : ℝ) < ((2 ^ 17 : ℕ) : ℝ) := by norm_num
    have h17 : Real.logb 2 ((2 ^ 17 : ℕ) : ℝ) = (17 : ℝ) := by
      rw [real_logb_two_pow]; norm_num
    rw [← h17]
    exact Real.logb_lt_logb (by norm_num) (by positivity) hlt
  have hrho7 : laminarRho (Fintype.card NonDegJob) q = 7 := by
    rw [hcard]
    refine laminarRho_eq_of_bounds (by omega) ?_ ?_
    · change ((2 ^ 6 : ℕ) : ℝ) < Real.logb 2 ((114688 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)
      norm_num; linarith
    · change Real.logb 2 ((114688 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) ≤ ((2 ^ 7 : ℕ) : ℝ)
      norm_num; linarith
  -- Spine jobs are either guessed or forced into a single level-1 segment.
  have hfull_forced : ∀ τ : Fin 32768,
      .fullSpine τ ∈ nonDegGuess0 ∨
      ∃ i : Fin P.numSegs, isForcedInto nonDegPrec ⟨0, 0 + 128 * 256⟩ nonDegGuess0 nonDegOpt
        (.fullSpine τ) (P.seg i) := by
    intro τ
    by_cases hmod : τ.val % 256 = 0 ∨ τ.val % 256 = 255
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hmod⟩)
    · right
      set b := τ.val / 256
      have hb : b < P.numSegs := by rw [IntervalPartition.numSegs_uniform]; omega
      refine ⟨⟨b, hb⟩, ?_⟩
      rw [IntervalPartition.seg_uniform]
      refine ⟨by dsimp; omega, ?_, ?_⟩
      · refine le_earliestSlot_iff.mpr (Or.inr ⟨.fullSpine ⟨b * 256, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (Or.inl (by dsimp only; omega))⟩,
          by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
      · refine latestSlot_le_iff.mpr (Or.inr ⟨.fullSpine ⟨b * 256 + 255, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (Or.inr (by dsimp only; omega))⟩,
          by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
  have hblkS_forced : ∀ (s : Fin 32) (τ : Fin 1024),
      .blkSpine s τ ∈ nonDegGuess0 ∨
      ∃ i : Fin P.numSegs, isForcedInto nonDegPrec ⟨0, 0 + 128 * 256⟩ nonDegGuess0 nonDegOpt
        (.blkSpine s τ) (P.seg i) := by
    intro s τ
    by_cases hmod : τ.val % 256 = 0 ∨ τ.val % 256 = 255
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hmod⟩)
    · right
      set off := τ.val / 256
      set b := 4 * s.val + off
      have hb : b < P.numSegs := by rw [IntervalPartition.numSegs_uniform]; omega
      refine ⟨⟨b, hb⟩, ?_⟩
      rw [IntervalPartition.seg_uniform]
      refine ⟨by dsimp; omega, ?_, ?_⟩
      · refine le_earliestSlot_iff.mpr (Or.inr ⟨.blkSpine s ⟨off * 256, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (Or.inl (by dsimp only; omega))⟩,
          by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
      · refine latestSlot_le_iff.mpr (Or.inr ⟨.blkSpine s ⟨off * 256 + 255, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (Or.inr (by dsimp only; omega))⟩,
          by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
  -- Helper: any top job in block `s` whose guessed preds are at slot `1024*s` and succs `≥ +767`.
  have hnot_forced_blk : ∀ (s : Fin 32) (j : NonDegJob),
      j ∉ nonDegGuess0 →
      (∀ a : Fin 32768, ¬ nonDegPrec (.fullSpine a) j) →
      (∀ (s' : Fin 32) (a : Fin 1024), nonDegPrec (.blkSpine s' a) j → s' = s ∧ a.val = 0) →
      (∀ b : Fin 32768, ¬ nonDegPrec j (.fullSpine b)) →
      (∀ (s' : Fin 32) (b : Fin 1024), nonDegPrec j (.blkSpine s' b) → s' = s ∧ 767 ≤ b.val) →
      (j ∈ Finset.univ ∧ j ∉ nonDegGuess0) ∧
      ¬ ((j ∈ Finset.univ ∧ j ∉ nonDegGuess0) ∧
          ∃ idx : Fin P.numSegs, isForcedInto nonDegPrec ⟨0, 0 + 128 * 256⟩ nonDegGuess0 nonDegOpt
            j (P.seg idx)) := by
    intro s j hng hpf hpb hsf hsb
    refine ⟨⟨Finset.mem_univ _, hng⟩, fun ⟨_, idx, hf⟩ => ?_⟩
    have he : earliestSlot nonDegPrec ⟨0, 0 + 128 * 256⟩ nonDegGuess0 nonDegOpt j ≤
        1024 * s.val + 1 := by
      rw [earliestSlot_le_iff]
      refine ⟨Nat.zero_le _, fun g hg hprec => ?_⟩
      cases g with
      | fullSpine a => exact (hpf a hprec).elim
      | blkSpine s' a => rcases hpb s' a hprec with ⟨rfl, ha⟩; simp [nonDegOpt, ha]
      | blkC _ _ => simp [nonDegGuess0, nonDegGuess0Bool] at hg
      | blkU _ _ => simp [nonDegGuess0, nonDegGuess0Bool] at hg
      | blkV _ _ => simp [nonDegGuess0, nonDegGuess0Bool] at hg
    have hl : 1024 * s.val + 767 ≤
        latestSlot nonDegPrec ⟨0, 0 + 128 * 256⟩ nonDegGuess0 nonDegOpt j := by
      rw [le_latestSlot_iff]
      refine ⟨by dsimp; omega, fun g hg hprec => ?_⟩
      cases g with
      | fullSpine b => exact (hsf b hprec).elim
      | blkSpine s' b => rcases hsb s' b hprec with ⟨rfl, hb⟩; dsimp only [nonDegOpt]; omega
      | blkC _ _ => simp [nonDegGuess0, nonDegGuess0Bool] at hg
      | blkU _ _ => simp [nonDegGuess0, nonDegGuess0Bool] at hg
      | blkV _ _ => simp [nonDegGuess0, nonDegGuess0Bool] at hg
    rw [IntervalPartition.seg_uniform] at hf
    have h1 := hf.2.1; have h2 := hf.2.2
    dsimp only [TimeInterval.lo, TimeInterval.hi] at h1 h2; omega
  have hmem_Jtop : ∀ j : NonDegJob, j ∈ Jtop ↔
      (∃ s i, j = .blkC s i) ∨ (∃ s i, j = .blkU s i) ∨ (∃ s i, j = .blkV s i) := by
    intro j
    rw [mem_topJobs, Finset.mem_sdiff, mem_bottomJobs, Finset.mem_sdiff]
    cases j with
    | fullSpine τ =>
      exact ⟨fun ⟨⟨_, hng⟩, hnb⟩ =>
          absurd ⟨⟨Finset.mem_univ _, hng⟩, (hfull_forced τ).resolve_left hng⟩ hnb,
        by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h⟩
    | blkSpine s τ =>
      exact ⟨fun ⟨⟨_, hng⟩, hnb⟩ =>
          absurd ⟨⟨Finset.mem_univ _, hng⟩, (hblkS_forced s τ).resolve_left hng⟩ hnb,
        by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h⟩
    | blkC s i =>
      exact ⟨fun _ => Or.inl ⟨s, i, rfl⟩, fun _ =>
        hnot_forced_blk s _ (by simp [nonDegGuess0, nonDegGuess0Bool])
          (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩)⟩
    | blkU s i =>
      exact ⟨fun _ => Or.inr (Or.inl ⟨s, i, rfl⟩), fun _ =>
        hnot_forced_blk s _ (by simp [nonDegGuess0, nonDegGuess0Bool])
          (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩)⟩
    | blkV s i =>
      exact ⟨fun _ => Or.inr (Or.inr ⟨s, i, rfl⟩), fun _ =>
        hnot_forced_blk s _ (by simp [nonDegGuess0, nonDegGuess0Bool])
          (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2⟩)⟩
  have hmem_base : ∀ j : NonDegJob, j ∈ baseJobs ↔
      (∃ τ, j = .fullSpine τ) ∨ (∃ s τ, j = .blkSpine s τ) := by
    intro j
    have hcomp : j ∈ baseJobs ↔ j ∉ Jtop := by
      constructor
      · intro hb ht
        obtain ⟨h1, h2⟩ := mem_topJobs.mp ht
        rcases Finset.mem_union.mp hb with hg | hbot
        · exact (Finset.mem_sdiff.mp h1).2 hg
        · exact h2 hbot
      · intro hnt
        by_cases hg : j ∈ nonDegGuess0
        · exact Finset.mem_union_left _ hg
        · by_cases hbot : j ∈ bottomJobs nonDegPrec P nonDegGuess0 nonDegOpt Finset.univ
          · exact Finset.mem_union_right _ hbot
          · exact absurd (mem_topJobs.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hg⟩, hbot⟩) hnt
    rw [hcomp, hmem_Jtop]
    cases j <;> simp
  -- Validity of `nonDegGuess0` and exact `busy τ = 2` on `[0, 32768)`.
  have hopt_on : IsFeasibleOn 5 nonDegPrec ⟨0, 0 + 128 * 256⟩ Finset.univ nonDegOpt :=
    isFeasibleOn_of_isFeasible isFeasible_nonDegOpt.1
      (by rw [makespan_unit_le_iff]; intro j; cases j <;> simp [nonDegOpt] <;> omega)
      Finset.univ
  have hval0 : IsValidGuess m nonDegPrec ⟨0, 0 + 128 * 256⟩ nonDegGuess0 nonDegOpt Finset.univ := by
    refine ⟨⟨fun g _ => hopt_on.slot_mem g (Finset.mem_univ g),
      fun u _ v _ huv => hopt_on.prec_le u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
      fun τ => (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ _))).trans (hopt_on.card_le τ)⟩, fun j _ => ?_⟩
    have hwin := earliestSlot_le_and_lt_latestSlot hopt_on (Finset.subset_univ nonDegGuess0)
      (fun _ _ => rfl) (Finset.mem_univ j)
    omega
  have hbusy_eq : ∀ τ < 32768, busy τ = 2 := by
    intro τ hτ
    have hdm : 1024 * (τ / 1024) + τ % 1024 = τ := Nat.div_add_mod τ 1024
    have hset : (baseJobs.filter fun u => nonDegOpt u = τ) =
        {.fullSpine ⟨τ, hτ⟩,
         .blkSpine ⟨τ / 1024, by omega⟩ ⟨τ % 1024, Nat.mod_lt τ (by omega)⟩} := by
      ext u
      simp only [Finset.mem_filter, hmem_base, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, rfl⟩ | ⟨s, a, rfl⟩, hEq⟩
        · exact Or.inl (congrArg NonDegJob.fullSpine
            (Fin.ext (by dsimp only [nonDegOpt] at hEq ⊢; exact hEq)))
        · right
          have hs_lt := s.isLt; have ha_lt := a.isLt
          dsimp only [nonDegOpt] at hEq
          exact congrArg₂ NonDegJob.blkSpine
            (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl ⟨_, rfl⟩, rfl⟩
        · exact ⟨Or.inr ⟨_, _, rfl⟩, by dsimp [nonDegOpt]; omega⟩
    dsimp only [busy]
    rw [hset, Finset.card_pair (by intro h; cases h)]
  have hbusy_le : ∀ τ, busy τ ≤ 5 := fun τ =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (hopt_on.card_le τ)
  -- Exact segment of any `blkSpine s τ`: `4*s + τ/256`.
  have hseg_blkS : ∀ (s : Fin 32) (τ : Fin 1024),
      P.seg (fixedSegIdx nonDegPrec P nonDegGuess0 nonDegOpt (.blkSpine s τ)) =
        ⟨(4 * s.val + τ.val / 256) * 256, (4 * s.val + τ.val / 256 + 1) * 256⟩ := by
    intro s τ
    have hmem : NonDegJob.blkSpine s τ ∈ baseJobs := (hmem_base _).mpr (Or.inr ⟨s, τ, rfl⟩)
    have hopt_s := opt_mem_fixedSeg (Finset.subset_univ nonDegGuess0) (fun _ _ => rfl)
      hopt_on hval0 hmem
    have hidx : fixedSegIdx nonDegPrec P nonDegGuess0 nonDegOpt (.blkSpine s τ) =
        ⟨4 * s.val + τ.val / 256, by rw [IntervalPartition.numSegs_uniform]; omega⟩ := by
      have hu : (⟨0, 0 + 128 * 256⟩ : TimeInterval).contains (nonDegOpt (.blkSpine s τ)) :=
        hopt_on.slot_mem _ (Finset.mem_univ _)
      refine (P.existsUnique_seg_contains hu).unique hopt_s ?_
      rw [IntervalPartition.seg_uniform, TimeInterval.contains_iff]
      simp only [nonDegOpt]
      omega
    rw [hidx, IntervalPartition.seg_uniform]
    ext <;> dsimp <;> omega
  -- Exact release dates and deadlines for `blkC`, `blkU`, `blkV`.
  have hrf_top : ∀ s : Fin 32,
      (∀ i : Fin 100, rf (.blkC s i) = 1024 * s.val + 256) ∧
      (∀ i : Fin 412, rf (.blkU s i) = 1024 * s.val + 256) ∧
      (∀ i : Fin 1024, rf (.blkV s i) = 1024 * s.val + 256) := by
    intro s
    have hrf_of : ∀ j : NonDegJob,
        (∀ a : Fin 32768, ¬ nonDegPrec (.fullSpine a) j) →
        (∀ (s' : Fin 32) (a : Fin 1024), nonDegPrec (.blkSpine s' a) j ↔ s' = s ∧ a.val = 0) →
        rf j = 1024 * s.val + 256 := by
      intro j hpf hpb
      refine le_antisymm ?_ ?_
      · rw [releaseDate_le_iff]
        refine ⟨Nat.zero_le _, fun u hu hprec => ?_⟩
        rcases (hmem_base u).mp hu with ⟨a, rfl⟩ | ⟨s', a, rfl⟩
        · exact (hpf a hprec).elim
        · rcases (hpb s' a).mp hprec with ⟨rfl, ha⟩
          rw [hseg_blkS s' a]; dsimp only [TimeInterval.hi]; omega
      · by_contra hlt
        push Not at hlt
        have hle := releaseDate_le_iff.mp (le_rfl : rf j ≤ rf j)
        have hmem0 : NonDegJob.blkSpine s ⟨0, by omega⟩ ∈ baseJobs :=
          (hmem_base _).mpr (Or.inr ⟨s, ⟨0, by omega⟩, rfl⟩)
        have hhi := hle.2 _ hmem0 ((hpb s ⟨0, by omega⟩).mpr ⟨rfl, rfl⟩)
        rw [hseg_blkS s ⟨0, by omega⟩] at hhi
        dsimp only [TimeInterval.hi] at hhi; omega
    exact ⟨fun i => hrf_of (.blkC s i) (fun _ h => h) (fun _ _ => Iff.rfl),
           fun i => hrf_of (.blkU s i) (fun _ h => h) (fun _ _ => Iff.rfl),
           fun i => hrf_of (.blkV s i) (fun _ h => h) (fun _ _ => Iff.rfl)⟩
  have hdf_top : ∀ s : Fin 32,
      (∀ i : Fin 100, df (.blkC s i) = 1024 * s.val + 768) ∧
      (∀ i : Fin 412, df (.blkU s i) = 1024 * s.val + 768) ∧
      (∀ i : Fin 1024, df (.blkV s i) = 1024 * s.val + 512) := by
    intro s
    have hdf_of : ∀ (j : NonDegJob) (dval : ℕ) (b₀ : Fin 1024),
        nonDegPrec j (.blkSpine s b₀) →
        (4 * s.val + b₀.val / 256) * 256 = dval →
        dval ≤ 32768 →
        (∀ a : Fin 32768, ¬ nonDegPrec j (.fullSpine a)) →
        (∀ (s' : Fin 32) (a : Fin 1024), nonDegPrec j (.blkSpine s' a) →
          dval ≤ (4 * s'.val + a.val / 256) * 256) →
        df j = dval := by
      intro j dval b₀ hprec₀ hlo₀ hdle hsf hsb
      refine le_antisymm ?_ ?_
      · by_contra hgt
        push Not at hgt
        have hge := le_deadline_iff.mp (le_rfl : df j ≤ df j)
        have hle := hge.2 (.blkSpine s b₀) ((hmem_base _).mpr (Or.inr ⟨s, b₀, rfl⟩)) hprec₀
        rw [hseg_blkS] at hle
        dsimp only [TimeInterval.lo] at hle; omega
      · rw [le_deadline_iff]
        refine ⟨show dval ≤ 0 + 128 * 256 by omega, fun w hw hprec => ?_⟩
        rcases (hmem_base w).mp hw with ⟨a, rfl⟩ | ⟨s', a, rfl⟩
        · exact (hsf a hprec).elim
        · rw [hseg_blkS]; exact hsb s' a hprec
    exact ⟨fun i => hdf_of (.blkC s i) (1024 * s.val + 768) ⟨1023, by omega⟩ ⟨rfl, rfl⟩
             (by dsimp only; omega) (by omega) (fun _ h => h)
             (fun _ _ ⟨h1, h2⟩ => by subst h1; omega),
           fun i => hdf_of (.blkU s i) (1024 * s.val + 768) ⟨1023, by omega⟩ ⟨rfl, rfl⟩
             (by dsimp only; omega) (by omega) (fun _ h => h)
             (fun _ _ ⟨h1, h2⟩ => by subst h1; omega),
           fun i => hdf_of (.blkV s i) (1024 * s.val + 512) ⟨767, by omega⟩ ⟨rfl, le_rfl⟩
             (by dsimp only; omega) (by omega) (fun _ h => h)
             (fun _ _ ⟨h1, h2⟩ => by subst h1; omega)⟩
  -- Non-degeneracy of every `j ∈ Jtop`.
  have hnondeg : ∀ j ∈ Jtop, rf j < df j := by
    intro j hj
    rcases (hmem_Jtop j).mp hj with ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩
    · rw [(hrf_top s).1 i, (hdf_top s).1 i]; omega
    · rw [(hrf_top s).2.1 i, (hdf_top s).2.1 i]; omega
    · rw [(hrf_top s).2.2 i, (hdf_top s).2.2 i]; omega
  -- Per-block discard lower bound `198 ≤ #(blkTop s \ edf.1)` via `EdfInv`.
  have hinv := edfRun_inv (m := 5) (prec := nonDegPrec) hbusy_le (topSet := Jtop)
    (r := rf) (d := df) (I := ⟨0, 32768⟩) (Nat.zero_le 32768)
  change EdfInv 5 nonDegPrec busy Jtop rf df 0 32768 edf.1 edf.2 at hinv
  let blkTop : Fin 32 → Finset NonDegJob := fun s =>
    ((Finset.univ : Finset (Fin 100)).image (NonDegJob.blkC s)) ∪
    ((Finset.univ : Finset (Fin 412)).image (NonDegJob.blkU s)) ∪
    ((Finset.univ : Finset (Fin 1024)).image (NonDegJob.blkV s))
  have hblk_sub : ∀ s : Fin 32, blkTop s ⊆ Jtop := by
    intro s j hj
    rw [hmem_Jtop]
    simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hj
    rcases hj with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl ⟨s, i, rfl⟩
    · exact Or.inr (Or.inl ⟨s, i, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, i, rfl⟩)
  have hblk_card : ∀ s : Fin 32, #(blkTop s) = 1536 := by
    intro s
    have hd1 : Disjoint ((Finset.univ : Finset (Fin 100)).image (NonDegJob.blkC s))
        ((Finset.univ : Finset (Fin 412)).image (NonDegJob.blkU s)) := by
      rw [Finset.disjoint_left]; intro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    have hd2 : Disjoint (((Finset.univ : Finset (Fin 100)).image (NonDegJob.blkC s)) ∪
        ((Finset.univ : Finset (Fin 412)).image (NonDegJob.blkU s)))
        ((Finset.univ : Finset (Fin 1024)).image (NonDegJob.blkV s)) := by
      rw [Finset.disjoint_left]; intro _ h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1 <;>
        rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩ <;> cases h
    dsimp only [blkTop]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    simp
  have hblk_disc : ∀ s : Fin 32, 198 ≤ #(blkTop s \ edf.1) := by
    intro s
    by_cases hC99 : NonDegJob.blkC s ⟨99, by omega⟩ ∈ edf.1
    · have hCall : ∀ k (hk : k < 100), NonDegJob.blkC s ⟨k, hk⟩ ∈ edf.1 := by
        intro k hk
        by_cases hkeq : k = 99
        · subst hkeq; exact hC99
        · have hprec : nonDegPrec (.blkC s ⟨k, hk⟩) (.blkC s ⟨99, by omega⟩) := by
            simp [nonDegPrec]; omega
          rcases hinv.pred_done _ ((hmem_Jtop _).mpr (Or.inl ⟨s, _, rfl⟩)) _ hC99 hprec with
            ⟨hm, _⟩ | hd
          · exact hm
          · have hrg := (hinv.slot_range _ hC99).2.2.2
            rw [(hdf_top s).1 ⟨k, hk⟩] at hd
            rw [(hdf_top s).1 ⟨99, by omega⟩] at hrg
            omega
      have hCmono : ∀ (a b : Fin 100), a.val < b.val →
          edf.2 (.blkC s a) < edf.2 (.blkC s b) := fun a b hab => by
        have hstep := hinv.prec_le (hCall a.val a.isLt) (hCall b.val b.isLt)
          (by simp [nonDegPrec, hab])
        simp only [Fin.eta] at hstep
        omega
      let W : Finset ℕ := Finset.Ico (1024 * s.val + 256) (1024 * s.val + 768)
      let S99 : Finset ℕ := (Finset.Ico 1 100).image fun k =>
        if hk : k < 100 then edf.2 (.blkC s ⟨k, hk⟩) else 0
      have hS99_sub : S99 ⊆ W := by
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hτ
        have hklt : k < 100 := (Finset.mem_Ico.mp hk).2
        simp only [hklt, ↓reduceDIte]
        have hrg := hinv.slot_range _ (hCall k hklt)
        rw [(hrf_top s).1 ⟨k, hklt⟩, (hdf_top s).1 ⟨k, hklt⟩] at hrg
        exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, hrg.2.2.2⟩
      have hS99_card : #S99 = 99 := by
        have hinj : Set.InjOn (fun k => if hk : k < 100 then edf.2 (.blkC s ⟨k, hk⟩) else 0)
            ((Finset.Ico 1 100 : Finset ℕ) : Set ℕ) := by
          intro a ha b hb heq
          have ha' := (Finset.mem_Ico.mp ha).2
          have hb' := (Finset.mem_Ico.mp hb).2
          simp only [ha', hb', ↓reduceDIte] at heq
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd heq (ne_of_lt (hCmono ⟨a, ha'⟩ ⟨b, hb'⟩ hlt))
          · rfl
          · exact absurd heq.symm (ne_of_lt (hCmono ⟨b, hb'⟩ ⟨a, ha'⟩ hgt))
        rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      have hS99_le1 : ∀ τ ∈ S99, #((blkTop s ∩ edf.1).filter fun j => edf.2 j = τ) ≤ 1 := by
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hτ
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk100 : k < 100 := (Finset.mem_Ico.mp hk).2
        simp only [hk100, ↓reduceDIte]
        have hsub1 : ((blkTop s ∩ edf.1).filter fun j =>
            edf.2 j = edf.2 (.blkC s ⟨k, hk100⟩)) ⊆ {.blkC s ⟨k, hk100⟩} := by
          intro j hj
          rw [Finset.mem_singleton]
          obtain ⟨hjBI, hjSlot⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjB, hjE⟩ := Finset.mem_inter.mp hjBI
          simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hjB
          rcases hjB with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
          · rcases lt_trichotomy i.val k with hlt | heq | hgt
            · exact absurd hjSlot (ne_of_lt (hCmono i ⟨k, hk100⟩ hlt))
            · exact congrArg (NonDegJob.blkC s) (Fin.ext heq)
            · exact absurd hjSlot.symm (ne_of_lt (hCmono ⟨k, hk100⟩ i hgt))
          · have hlt := hinv.prec_le (hCall k hk100) hjE (by simp [nonDegPrec])
            omega
          · have hτ0_lt : edf.2 (.blkC s ⟨0, by omega⟩) < edf.2 (.blkC s ⟨k, hk100⟩) :=
              hCmono ⟨0, by omega⟩ ⟨k, hk100⟩ (by dsimp only; omega)
            have hrgV := hinv.slot_range _ hjE
            rw [(hrf_top s).2.2 i, (hdf_top s).2.2 i] at hrgV
            have hrg0 := hinv.slot_range _ (hCall 0 (by omega))
            rw [(hrf_top s).1 ⟨0, by omega⟩, (hdf_top s).1 ⟨0, by omega⟩] at hrg0
            have hpr := hinv.priority (edf.2 (.blkC s ⟨0, by omega⟩)) hrg0.1 hrg0.2.1
              (.blkV s i) ((hmem_Jtop _).mpr (Or.inr (Or.inr ⟨s, i, rfl⟩)))
              (Or.inr (by omega)) (by rw [(hrf_top s).2.2 i]; omega)
              (by rw [(hdf_top s).2.2 i]; omega) (fun u hu hprec => by
                rcases (hmem_Jtop u).mp hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                  simp [nonDegPrec] at hprec)
            have hssub : (edf.1.filter fun x =>
                edf.2 x = edf.2 (.blkC s ⟨0, by omega⟩) ∧ df x ≤ df (.blkV s i)) ⊂
                (edf.1.filter fun x => edf.2 x = edf.2 (.blkC s ⟨0, by omega⟩)) := by
              rw [Finset.ssubset_iff_of_subset (fun x hx => by
                rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)]
              refine ⟨.blkC s ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨hCall 0 (by omega), rfl⟩, ?_⟩
              rw [Finset.mem_filter]
              intro hmem
              have hle := hmem.2.2
              rw [(hdf_top s).1 ⟨0, by omega⟩, (hdf_top s).2.2 i] at hle
              omega
            have hstrict := Finset.card_lt_card hssub
            have hcap := hinv.cap_le (edf.2 (.blkC s ⟨0, by omega⟩))
            omega
        exact (Finset.card_le_card hsub1).trans (by simp)
      have hcard_inter : #(blkTop s ∩ edf.1) =
          ∑ τ ∈ W, #((blkTop s ∩ edf.1).filter fun j => edf.2 j = τ) := by
        rw [← Finset.card_biUnion]
        · refine congrArg Finset.card ?_; ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hjB, hjE⟩
            have hrg := hinv.slot_range j hjE
            have hW : edf.2 j ∈ W := by
              simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and] at hjB
              rcases hjB with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
              · rw [(hrf_top s).1 i, (hdf_top s).1 i] at hrg
                exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, hrg.2.2.2⟩
              · rw [(hrf_top s).2.1 i, (hdf_top s).2.1 i] at hrg
                exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, hrg.2.2.2⟩
              · rw [(hrf_top s).2.2 i, (hdf_top s).2.2 i] at hrg
                exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, by omega⟩
            exact ⟨edf.2 j, hW, ⟨hjB, hjE⟩, rfl⟩
          · rintro ⟨_, _, hj, _⟩; exact hj
        · intro τ₁ _ τ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro j h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hW_le3 : ∀ τ ∈ W, #((blkTop s ∩ edf.1).filter fun j => edf.2 j = τ) ≤ 3 := by
        intro τ hτ
        have hτ_lt : τ < 32768 := by have := (Finset.mem_Ico.mp hτ).2; omega
        have hb2 := hbusy_eq τ hτ_lt
        have hcap := hinv.cap_le τ
        have hsub : ((blkTop s ∩ edf.1).filter fun j => edf.2 j = τ) ⊆
            (edf.1.filter fun j => edf.2 j = τ) :=
          Finset.filter_subset_filter _ Finset.inter_subset_right
        have := Finset.card_le_card hsub
        omega
      have hsum_le : #(blkTop s ∩ edf.1) ≤ 1338 := by
        rw [hcard_inter, ← Finset.sum_sdiff hS99_sub]
        have h1 : ∑ τ ∈ S99, #((blkTop s ∩ edf.1).filter fun j => edf.2 j = τ) ≤ 99 := by
          calc _ ≤ ∑ _τ ∈ S99, 1 := Finset.sum_le_sum hS99_le1
            _ = #S99 := by simp
            _ = 99 := hS99_card
        have h2 : ∑ τ ∈ W \ S99, #((blkTop s ∩ edf.1).filter fun j => edf.2 j = τ) ≤ 1239 := by
          have hcW : #(W \ S99) = 413 := by
            rw [Finset.card_sdiff_of_subset hS99_sub, hS99_card]
            dsimp only [W]; rw [Nat.card_Ico]; omega
          calc _ ≤ ∑ _τ ∈ W \ S99, 3 :=
                Finset.sum_le_sum fun τ hτ => hW_le3 τ (Finset.mem_sdiff.mp hτ).1
            _ = #(W \ S99) * 3 := by simp
            _ = 1239 := by rw [hcW]
        omega
      have hsdiff : #(blkTop s \ edf.1) = #(blkTop s) - #(blkTop s ∩ edf.1) := by
        have h := Finset.card_sdiff_add_card_inter (blkTop s) edf.1
        omega
      rw [hsdiff, hblk_card s]
      omega
    · have hU_disc : (Finset.univ : Finset (Fin 412)).image (NonDegJob.blkU s) ⊆
          blkTop s \ edf.1 := by
        intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        refine Finset.mem_sdiff.mpr ⟨?_, fun hjE => ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        · rcases hinv.pred_done _ ((hmem_Jtop _).mpr (Or.inl ⟨s, ⟨99, by omega⟩, rfl⟩))
              _ hjE (by simp [nonDegPrec]) with ⟨hm, _⟩ | hd
          · exact hC99 hm
          · have hrg := (hinv.slot_range _ hjE).2.2.2
            rw [(hdf_top s).1 ⟨99, by omega⟩] at hd
            rw [(hdf_top s).2.1 i] at hrg
            omega
      have hU_card : #((Finset.univ : Finset (Fin 412)).image (NonDegJob.blkU s)) = 412 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
        simp
      have := Finset.card_le_card hU_disc
      omega
  have hdisc_tot : 6336 ≤ #(Jtop \ edf.1) := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 32)) : Set (Fin 32))
        (fun s => blkTop s \ edf.1) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j h1 h2
      have h1' := (Finset.mem_sdiff.mp h1).1
      have h2' := (Finset.mem_sdiff.mp h2).1
      simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1' h2'
      rcases h1' with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
        rcases h2' with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> cases h <;> exact hne rfl
    have hsub_all : (Finset.univ.biUnion fun s : Fin 32 => blkTop s \ edf.1) ⊆ Jtop \ edf.1 := by
      intro j hj
      obtain ⟨s, _, hjs⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hjB, hjN⟩ := Finset.mem_sdiff.mp hjs
      exact Finset.mem_sdiff.mpr ⟨hblk_sub s hjB, hjN⟩
    calc 6336 = ∑ _s : Fin 32, 198 := by simp
      _ ≤ ∑ s : Fin 32, #(blkTop s \ edf.1) := Finset.sum_le_sum fun s _ => hblk_disc s
      _ = #(Finset.univ.biUnion fun s : Fin 32 => blkTop s \ edf.1) :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ #(Jtop \ edf.1) := Finset.card_le_card hsub_all
  have hclog16 : 2 ^ Nat.clog 2 (Nat.log 2 (Fintype.card NonDegJob)) = 16 := by
    rw [hcard]; decide
  refine ⟨isStrictOrder_nonDegPrec, isFeasible_nonDegOpt.2, hrho7,
    fun c hch hmem => chain_length_le_101_of_top c hch fun z hz => (hmem_Jtop z).mp (hmem z hz),
    ?_, hnondeg, hdisc_tot, ?_⟩
  · rw [hclog16]; dsimp only [m, q, T]; norm_num
  · rw [hcard]
    have hinv1 : (1 : ℝ) / Real.logb 2 (114688 : ℝ) < 1 / 16 :=
      one_div_lt_one_div_of_lt (by norm_num) hlog_gt16
    have hsq : (16 : ℝ) ^ 2 < (Real.logb 2 (114688 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlog_gt16 (by norm_num) (by norm_num)
    have hinv2 : (1 : ℝ) / (Real.logb 2 (114688 : ℝ)) ^ 2 < 1 / 16 ^ 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hsq
    have hdiscR : (6336 : ℝ) ≤ (#(Jtop \ edf.1) : ℝ) := by
      rw [← Nat.cast_ofNat (n := 6336)]
      exact Nat.cast_le.mpr hdisc_tot
    have h1 : (2 * ((1 : ℝ) / 4)) / (Real.logb 2 (114688 : ℝ)) ^ 2 < (1 / 2) * (1 / 16 ^ 2) := by
      calc (2 * ((1 : ℝ) / 4)) / (Real.logb 2 (114688 : ℝ)) ^ 2
          = (1 / 2) * (1 / (Real.logb 2 (114688 : ℝ)) ^ 2) := by ring
        _ < (1 / 2) * (1 / 16 ^ 2) := mul_lt_mul_of_pos_left hinv2 (by norm_num)
    have h2 : ((1 : ℝ) / 4) / Real.logb 2 (114688 : ℝ) < (1 / 4) * (1 / 16) := by
      calc ((1 : ℝ) / 4) / Real.logb 2 (114688 : ℝ)
          = (1 / 4) * (1 / Real.logb 2 (114688 : ℝ)) := by ring
        _ < (1 / 4) * (1 / 16) := mul_lt_mul_of_pos_left hinv1 (by norm_num)
    dsimp only [m, q, T]
    norm_num at h1 h2 ⊢
    linarith

end Lemma8Counterexample

/-! ### 4. Theorem 1 vs Lemma 1 runtime exponent (`main.tex:916-918` vs `main.tex:406-416`) -/

section Theorem1RuntimeNote

/-- **Theorem 1 vs Lemma 1 runtime comparison (`main.tex:917` vs `main.tex:408`)**:
For every `m ≥ 1`, `q ≥ 1`, and every constant `C : ℕ`, once `n ≥ max 4 (2 ^ (C + 1))` and
`T ≥ 1`, Section 2's single-node job-guessing branching factor `(1 + n * T)^(paramK m q n)`
(and hence `solveFixedTWork m q n T`) strictly exceeds `n ^ (C * (Nat.log 2 n) ^ (m * q))`,
confirming that the `O_{m,ε}` constant belongs inside the exponent as in Lemma 1 (`main.tex:408`)
rather than outside as written in Theorem 1 (`main.tex:917`). -/
theorem algorithm_branches_exceed_theorem_exponent {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (C : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T ≥ 1,
      n ^ (C * (Nat.log 2 n) ^ (m * q)) < (1 + n * T) ^ (paramK m q n) ∧
      n ^ (C * (Nat.log 2 n) ^ (m * q)) < solveFixedTWork m q n T := by
  refine ⟨max 4 (2 ^ (C + 1)), fun n hn T hT => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnC : 2 ^ (C + 1) ≤ n := le_trans (le_max_right _ _) hn
  set L := Nat.log 2 n
  have hL_ge : C + 1 ≤ L :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hnC
  have hL2 : 2 ≤ L :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 2 ≤ n)
  have hk_ge : L ^ (m * q + 1) ≤ paramK m q n :=
    log_pow_le_paramK hm hq (by omega)
  have hexp_lt : C * L ^ (m * q) < paramK m q n := by
    have hpow_pos : 0 < L ^ (m * q) := Nat.pow_pos (by omega)
    calc C * L ^ (m * q) < L * L ^ (m * q) := Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
      _ = L ^ (m * q + 1) := by rw [pow_succ']
      _ ≤ paramK m q n := hk_ge
  have hbase_lt : n < 1 + n * T := by
    have : n ≤ n * T := Nat.le_mul_of_pos_right n hT
    omega
  have hbr : n ^ (C * L ^ (m * q)) < (1 + n * T) ^ (paramK m q n) := by
    calc n ^ (C * L ^ (m * q))
        < n ^ (paramK m q n) := Nat.pow_lt_pow_right (by omega) hexp_lt
      _ ≤ (1 + n * T) ^ (paramK m q n) := Nat.pow_le_pow_left hbase_lt.le _
  exact ⟨hbr, lt_of_lt_of_le hbr (branch_le_solveFixedTWork m q n T)⟩

end Theorem1RuntimeNote

end Papers.arxiv_2501_09091
