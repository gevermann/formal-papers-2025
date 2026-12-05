module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youzhi Zhang, "Co-opetition Equilibrium in
   Adversarial Team Games with Heterogeneous Utilities", arXiv:2512.18989,
   https://arxiv.org/abs/2512.18989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18989.Reduction
import Papers.arxiv_2512_18989.Existence
public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Computing a TMCoE in Three-Player Zero-Sum Games (Corollary 3)

Formalizes Corollary 3 (`\label{theorem_nphard}`, `main.tex:757-759, 1278-1330`) unconditionally
from `Cslib.Complexity.CookLevin.SAT_npHard`:

1. Given any CNF formula `φ : CNF ℕ`, `padCNF φ` prepends a tautological clause
   `[(0, true), (0, false)]` so that `k = (padCNF φ).distinctVars.length ≥ 1` while preserving
   satisfiability (`padCNF_satisfiable_iff`).
2. `satBimatrixCode φ` builds the revised Conitzer–Sandholm symmetric two-player game `G(φ)`
   (`main.tex:1296-1308`, correcting the `l₁ ≠ l₂` typo at `main.tex:1297` to `l₁ ≠ ¬l₂`) with
   action set `L ∪ V ∪ C ∪ {f}` of size `3 * k + m + 1`.
3. `satGame_nash_iff`: `(f, f)` is always a Nash equilibrium of `G(φ)` with payoff `2` per player;
   `G(φ)` admits a Nash equilibrium with player-2 payoff `< 2` (in fact `= 1`) if and only if `φ`
   is satisfiable.
4. Embedding `satBimatrixCode φ` via Theorem 2 (`ThreePlayerZeroSumCode.ofBimatrix`) yields a
   polynomial-time many-one reduction `satThreePlayerCode : CNF ℕ → ThreePlayerZeroSumCode` from
   `SAT` to `ThreePlayerZeroSumTMCoEAtLeastNegOne`, proving
   `threePlayerZeroSumTMCoE_npHard :`
   `NPHard encThreePlayerZeroSum ThreePlayerZeroSumTMCoEAtLeastNegOne`.
-/

public section

namespace Papers.arxiv_2512_18989

open Cslib.GameTheory Cslib.Complexity Cslib.Logic.PL Finset Function Matrix
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### CNF padding and symmetric Conitzer–Sandholm payoff construction -/

/-- Prepend the tautological clause `x₀ ∨ ¬x₀` so every formula has at least one variable and at
least one clause without altering satisfiability. -/
@[expose] def padCNF (φ : CNF ℕ) : CNF ℕ :=
  [(0, true), (0, false)] :: φ

theorem padCNF_eval (σ : ℕ → Bool) (φ : CNF ℕ) :
    (padCNF φ).eval σ = φ.eval σ := by
  have hcl : Clause.eval σ [(0, true), (0, false)] = true := by
    cases h : σ 0 <;> simp [Clause.eval, Literal.eval, h]
  simp [padCNF, hcl]

theorem padCNF_satisfiable_iff (φ : CNF ℕ) :
    (padCNF φ).Satisfiable ↔ φ.Satisfiable := by
  simp only [CNF.Satisfiable, padCNF_eval]

theorem padCNF_distinctVars_pos (φ : CNF ℕ) :
    0 < (CNF.distinctVars (padCNF φ)).length := by
  have hmem : (0 : ℕ) ∈ CNF.vars (padCNF φ) := by
    rw [CNF.mem_vars]
    exact ⟨[(0, true), (0, false)], List.mem_cons_self, true, List.mem_cons_self⟩
  have hd : (0 : ℕ) ∈ CNF.distinctVars (padCNF φ) := CNF.mem_distinctVars.2 hmem
  exact List.length_pos_of_mem hd

theorem padCNF_length_pos (φ : CNF ℕ) : 0 < (padCNF φ).length := by
  simp [padCNF]

@[fun_prop]
theorem computableInPolyTime_padCNF : ComputableInPolyTime padCNF encCNF encCNF := by
  unfold padCNF encCNF
  fun_prop

/-- Player 1's integer payoff entry `u₁(i, j)` in the revised Conitzer–Sandholm symmetric game
`G(ψ)` (`main.tex:1296-1308`), with actions indexed as:
* `0 ≤ i < k`: positive literals `(vars[i], true)`,
* `k ≤ i < 2 * k`: negative literals `(vars[i - k], false)`,
* `2 * k ≤ i < 3 * k`: variables `vars[i - 2 * k]`,
* `3 * k ≤ i < 3 * k + m`: clauses `ψ[i - 3 * k]`,
* `i = 3 * k + m`: special action `f`. -/
def satPayoffInt (ψ : CNF ℕ) (vars : List ℕ) (i j : ℕ) : ℤ :=
  let k := vars.length
  let m := ψ.length
  if i < 2 * k then
    if j < 2 * k then
      if (i < k ∧ j = i + k) ∨ (k ≤ i ∧ i = j + k) then -2 else 1
    else -2
  else if i < 3 * k then
    if j < 2 * k then
      if j = i - 2 * k ∨ j = i - k then 2 - (k : ℤ) else 2
    else -2
  else if i < 3 * k + m then
    if j < 2 * k then
      let v := if j < k then vars.getD j 0 else vars.getD (j - k) 0
      let b := decide (j < k)
      if (ψ.getD (i - 3 * k) []).any (fun l ↦ decide (l.1 = v) && decide (l.2 = b)) then
        2 - (k : ℤ)
      else 2
    else -2
  else
    if j = 3 * k + m then 2 else 1

/-- Construct the symmetric two-player rational bimatrix game `G(φ)` (`main.tex:1296-1308`). -/
@[expose] def satBimatrixCode (φ : CNF ℕ) : BimatrixCode :=
  let ψ := padCNF φ
  let vars := CNF.distinctVars ψ
  let n := 3 * vars.length + ψ.length + 1
  let matA := (List.range n).map fun i ↦
    (List.range n).map fun j ↦ (Int.cast (satPayoffInt ψ vars i j) : ℚ)
  let matB := (List.range n).map fun i ↦
    (List.range n).map fun j ↦ (Int.cast (satPayoffInt ψ vars j i) : ℚ)
  ⟨matA, matB⟩

/-- Construct the zero-sum three-player adversarial team game `G_T(φ)` via Theorem 2
(`main.tex:1285-1330`). -/
@[expose] def satThreePlayerCode (φ : CNF ℕ) : ThreePlayerZeroSumCode :=
  ThreePlayerZeroSumCode.ofBimatrix (satBimatrixCode φ)

/-! ### Polynomial-time computability of `satBimatrixCode` and `satThreePlayerCode` -/

private theorem pt_satPayoffInt_of
    {iFn jFn : ((CNF ℕ × List ℕ) × ℕ) × ℕ → ℕ}
    (hi : ComputableInPolyTime iFn
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary)
    (hj : ComputableInPolyTime jFn
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ satPayoffInt p.1.1.1 p.1.1.2 (iFn p) (jFn p))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encIntBin := by
  have hk : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ p.1.1.2.length)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ p.1.1.1.length)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary := by
    unfold encCNF; fun_prop
  have h2subk : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ (2 : ℤ) - (p.1.1.2.length : ℤ))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.intBin_natCast_unary.comp hk)
  have hlit_v : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        if jFn p < p.1.1.2.length then p.1.1.2.getD (jFn p) 0
        else p.1.1.2.getD (jFn p - p.1.1.2.length) 0)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encNat := by
    fun_prop
  have hlit_b : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ decide (jFn p < p.1.1.2.length))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encBool := by
    fun_prop
  have hcl : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ p.1.1.1.getD (iFn p - 3 * p.1.1.2.length) [])
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
      (encList (encPair encNat encBool)) := by
    unfold encCNF; fun_prop
  have hmem_cl : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        (p.1.1.1.getD (iFn p - 3 * p.1.1.2.length) []).any fun l ↦
          decide (l.1 = (if jFn p < p.1.1.2.length then p.1.1.2.getD (jFn p) 0
            else p.1.1.2.getD (jFn p - p.1.1.2.length) 0)) &&
          decide (l.2 = decide (jFn p < p.1.1.2.length)))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encBool := by
    have hpred : ComputableInPolyTime
        (fun q : (((CNF ℕ × List ℕ) × ℕ) × ℕ) × (ℕ × Bool) ↦
          decide (q.2.1 = (if jFn q.1 < q.1.1.1.2.length then q.1.1.1.2.getD (jFn q.1) 0
            else q.1.1.1.2.getD (jFn q.1 - q.1.1.1.2.length) 0)) &&
          decide (q.2.2 = decide (jFn q.1 < q.1.1.1.2.length)))
        (encPair (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
          (encPair encNat encBool)) encBool := by
      have hv := hlit_v.comp (ComputableInPolyTime.fst
        (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encNat encBool))
      have hb := hlit_b.comp (ComputableInPolyTime.fst
        (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
        (encPair encNat encBool))
      fun_prop
    exact ComputableInPolyTime.anyWithInput hcl hpred
  have hbr1 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        if jFn p < 2 * p.1.1.2.length then
          if (iFn p < p.1.1.2.length ∧ jFn p = iFn p + p.1.1.2.length) ∨
              (p.1.1.2.length ≤ iFn p ∧ iFn p = jFn p + p.1.1.2.length) then (-2 : ℤ) else 1
        else -2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.ite_decide (by fun_prop)
      (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
      (by fun_prop)
  have hbr2 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        if jFn p < 2 * p.1.1.2.length then
          if jFn p = iFn p - 2 * p.1.1.2.length ∨ jFn p = iFn p - p.1.1.2.length then
            (2 : ℤ) - (p.1.1.2.length : ℤ)
          else 2
        else -2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.ite_decide (by fun_prop)
      (ComputableInPolyTime.ite_decide (by fun_prop) h2subk (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const (-2))
  have hbr3 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        if jFn p < 2 * p.1.1.2.length then
          if (p.1.1.1.getD (iFn p - 3 * p.1.1.2.length) []).any (fun l ↦
              decide (l.1 = (if jFn p < p.1.1.2.length then p.1.1.2.getD (jFn p) 0
                else p.1.1.2.getD (jFn p - p.1.1.2.length) 0)) &&
              decide (l.2 = decide (jFn p < p.1.1.2.length))) then
            (2 : ℤ) - (p.1.1.2.length : ℤ)
          else 2
        else -2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.ite_decide (by fun_prop)
      (hmem_cl.ite h2subk (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const (-2))
  have hbr4 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        if jFn p = 3 * p.1.1.2.length + p.1.1.1.length then (2 : ℤ) else 1)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.ite_decide (by fun_prop)
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
  have hhc1 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ decide (iFn p < 2 * p.1.1.2.length))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encBool := by fun_prop
  have hhc2 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ decide (iFn p < 3 * p.1.1.2.length))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encBool := by fun_prop
  have hhc3 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        decide (iFn p < 3 * p.1.1.2.length + p.1.1.1.length))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encBool := by fun_prop
  unfold satPayoffInt
  dsimp only
  exact ComputableInPolyTime.ite_decide hhc1 hbr1
    (ComputableInPolyTime.ite_decide hhc2 hbr2
      (ComputableInPolyTime.ite_decide hhc3 hbr3 hbr4))

private theorem pt_satMat_of
    {iFn jFn : ((CNF ℕ × List ℕ) × ℕ) × ℕ → ℕ}
    (hi : ComputableInPolyTime iFn
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary)
    (hj : ComputableInPolyTime jFn
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary) :
    ComputableInPolyTime
      (fun pv : CNF ℕ × List ℕ ↦
        (List.range (3 * pv.2.length + pv.1.length + 1)).map fun i ↦
          (List.range (3 * pv.2.length + pv.1.length + 1)).map fun j ↦
            (Int.cast (satPayoffInt pv.1 pv.2 (iFn ((pv, i), j)) (jFn ((pv, i), j))) : ℚ))
      (encPair encCNF (encList encNat)) (encList (encList encRat)) := by
  have hn : ComputableInPolyTime
      (fun pv : CNF ℕ × List ℕ ↦ 3 * pv.2.length + pv.1.length + 1)
      (encPair encCNF (encList encNat)) encUnary := by
    have hm : ComputableInPolyTime (fun pv : CNF ℕ × List ℕ ↦ pv.1.length)
        (encPair encCNF (encList encNat)) encUnary := by
      unfold encCNF; fun_prop
    fun_prop
  have hentry : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦
        (Int.cast (satPayoffInt p.1.1.1 p.1.1.2 (iFn p) (jFn p)) : ℚ))
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encRat :=
    ComputableInPolyTime.rat_intCast.comp (pt_satPayoffInt_of hi hj)
  have hrow : ComputableInPolyTime
      (fun q : (CNF ℕ × List ℕ) × ℕ ↦
        (List.range (3 * q.1.2.length + q.1.1.length + 1)).map fun j ↦
          (Int.cast (satPayoffInt q.1.1 q.1.2 (iFn (q, j)) (jFn (q, j))) : ℚ))
      (encPair (encPair encCNF (encList encNat)) encUnary) (encList encRat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst _ _))) hentry
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) hrow

private theorem pt_congr_fun {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (h : ComputableInPolyTime f encA encB) (heq : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  (funext heq) ▸ h

private theorem pt_satMatA :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ (satBimatrixCode φ).matA)
      encCNF (encList (encList encRat)) := by
  have hpair : ComputableInPolyTime (fun φ : CNF ℕ ↦ (padCNF φ, CNF.distinctVars (padCNF φ)))
      encCNF (encPair encCNF (encList encNat)) :=
    computableInPolyTime_padCNF.prod
      (SAT.computableInPolyTime_distinctVars.comp computableInPolyTime_padCNF)
  have hi : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd (encPair encCNF (encList encNat)) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
  have hj : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ p.2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair (encPair encCNF (encList encNat)) encUnary) encUnary
  exact pt_congr_fun ((pt_satMat_of hi hj).comp' hpair) fun _ ↦ rfl

private theorem pt_satMatB :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ (satBimatrixCode φ).matB)
      encCNF (encList (encList encRat)) := by
  have hpair : ComputableInPolyTime (fun φ : CNF ℕ ↦ (padCNF φ, CNF.distinctVars (padCNF φ)))
      encCNF (encPair encCNF (encList encNat)) :=
    computableInPolyTime_padCNF.prod
      (SAT.computableInPolyTime_distinctVars.comp computableInPolyTime_padCNF)
  have hi : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ p.2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair (encPair encCNF (encList encNat)) encUnary) encUnary
  have hj : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd (encPair encCNF (encList encNat)) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encPair encCNF (encList encNat)) encUnary) encUnary)
  exact pt_congr_fun ((pt_satMat_of hi hj).comp' hpair) fun _ ↦ rfl

private theorem pt_bimatrix_mk :
    ComputableInPolyTime (fun p : List (List ℚ) × List (List ℚ) ↦ BimatrixCode.mk p.1 p.2)
      (encPair (encList (encList encRat)) (encList (encList encRat))) encBimatrix := by
  fun_prop

@[fun_prop]
theorem computableInPolyTime_satBimatrixCode :
    ComputableInPolyTime satBimatrixCode encCNF encBimatrix :=
  pt_congr_fun (pt_bimatrix_mk.comp' (pt_satMatA.prod pt_satMatB)) fun _ ↦ rfl

/-- Constructing the three-player zero-sum game `satThreePlayerCode φ` from `φ : CNF ℕ` is
polynomial-time (`ComputableInPolyTime`). -/
@[fun_prop]
theorem computableInPolyTime_satThreePlayerCode :
    ComputableInPolyTime satThreePlayerCode encCNF encThreePlayerZeroSum :=
  ThreePlayerZeroSumCode.computableInPolyTime_ofBimatrix.comp computableInPolyTime_satBimatrixCode

/-! ### Structural properties of `satBimatrixCode φ` -/

theorem satBimatrixCode_rows (φ : CNF ℕ) :
    (satBimatrixCode φ).rows =
      3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 := by
  simp [satBimatrixCode, BimatrixCode.rows]

theorem satBimatrixCode_cols (φ : CNF ℕ) :
    (satBimatrixCode φ).cols =
      3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 := by
  have hpos : 0 < 3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 := by omega
  simp only [satBimatrixCode, BimatrixCode.cols]
  cases h : 3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 with
  | zero => omega
  | succ n => simp [List.range_succ_eq_map]

theorem satBimatrixCode_wellFormed (φ : CNF ℕ) : (satBimatrixCode φ).WellFormed := by
  rw [BimatrixCode.WellFormed, satBimatrixCode_rows, satBimatrixCode_cols]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · simp [satBimatrixCode]
  · intro r hr
    simp only [satBimatrixCode, List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro r hr
    simp only [satBimatrixCode, List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp

theorem satThreePlayerCode_wellFormed (φ : CNF ℕ) : (satThreePlayerCode φ).WellFormed :=
  (ThreePlayerZeroSumCode.wellFormed_ofBimatrix_iff _).2 (satBimatrixCode_wellFormed φ)

private theorem satBimatrixCode_toGame_A (φ : CNF ℕ)
    (i : Fin (satBimatrixCode φ).rows) (j : Fin (satBimatrixCode φ).cols) :
    (satBimatrixCode φ).toGame.A i j =
      ((satPayoffInt (padCNF φ) (CNF.distinctVars (padCNF φ)) i.1 j.1 : ℤ) : ℝ) := by
  have hi : i.1 < 3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 := by
    simpa [satBimatrixCode_rows] using i.2
  have hj : j.1 < 3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 := by
    simpa [satBimatrixCode_cols] using j.2
  change (((((satBimatrixCode φ).matA.getD i.1 []).getD j.1 0) : ℚ) : ℝ) = _
  simp [satBimatrixCode, List.getD_eq_getElem?_getD, hi, hj]

private theorem satBimatrixCode_toGame_B (φ : CNF ℕ)
    (i : Fin (satBimatrixCode φ).rows) (j : Fin (satBimatrixCode φ).cols) :
    (satBimatrixCode φ).toGame.B i j =
      ((satPayoffInt (padCNF φ) (CNF.distinctVars (padCNF φ)) j.1 i.1 : ℤ) : ℝ) := by
  have hi : i.1 < 3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 := by
    simpa [satBimatrixCode_rows] using i.2
  have hj : j.1 < 3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length + 1 := by
    simpa [satBimatrixCode_cols] using j.2
  change (((((satBimatrixCode φ).matB.getD i.1 []).getD j.1 0) : ℚ) : ℝ) = _
  simp [satBimatrixCode, List.getD_eq_getElem?_getD, hi, hj]

/-! ### Exact Nash equilibrium characterization of `G(φ)` (`main.tex:1309-1329`) -/

private theorem satBimatrixCode_with_dims (φ : CNF ℕ) {P : Prop}
    (h : let ψ := padCNF φ
      let vars := CNF.distinctVars ψ
      let k := vars.length
      let m := ψ.length
      vars.length = k → ψ.length = m → 0 < k → (0 : ℝ) < k →
      (satBimatrixCode φ).rows = 3 * k + m + 1 →
      (satBimatrixCode φ).cols = 3 * k + m + 1 →
      (∀ i j, (satBimatrixCode φ).toGame.A i j = (satPayoffInt ψ vars i.1 j.1 : ℝ)) →
      (∀ i j, (satBimatrixCode φ).toGame.B i j = (satPayoffInt ψ vars j.1 i.1 : ℝ)) →
      P) : P :=
  h rfl rfl (padCNF_distinctVars_pos φ) (Nat.cast_pos.2 (padCNF_distinctVars_pos φ))
    (satBimatrixCode_rows φ) (satBimatrixCode_cols φ)
    (satBimatrixCode_toGame_A φ) (satBimatrixCode_toGame_B φ)

/-- `(f, f)` is always a Nash equilibrium of `(satBimatrixCode φ).toGame` with payoff `2` for
each player (`main.tex:1310`). -/
theorem satBimatrixCode_ff_isNash (φ : CNF ℕ) :
    let G := (satBimatrixCode φ).toGame
    let fR : Fin (satBimatrixCode φ).rows :=
      ⟨3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length,
        by rw [satBimatrixCode_rows]; omega⟩
    let fC : Fin (satBimatrixCode φ).cols :=
      ⟨3 * (CNF.distinctVars (padCNF φ)).length + (padCNF φ).length,
        by rw [satBimatrixCode_cols]; omega⟩
    G.IsNash (Pi.single fR 1) (Pi.single fC 1) ∧
      G.payoff₂ (Pi.single fR 1) (Pi.single fC 1) = 2 := by
  apply satBimatrixCode_with_dims φ
  intro ψ vars k m hk_def hm_def _ _ hrows hcols hA_eq hB_eq
  let fR : Fin (satBimatrixCode φ).rows := ⟨3 * k + m, by rw [hrows]; omega⟩
  let fC : Fin (satBimatrixCode φ).cols := ⟨3 * k + m, by rw [hcols]; omega⟩
  change (satBimatrixCode φ).toGame.IsNash (Pi.single fR 1) (Pi.single fC 1) ∧
    (satBimatrixCode φ).toGame.payoff₂ (Pi.single fR 1) (Pi.single fC 1) = 2
  have hA : ∀ i : Fin (satBimatrixCode φ).rows,
      (satBimatrixCode φ).toGame.A i fC = if i.1 = 3 * k + m then 2 else -2 := fun i ↦ by
    rw [hA_eq]
    have hi : i.1 < 3 * k + m + 1 := hrows ▸ i.2
    simp only [satPayoffInt, hk_def, hm_def, fC]
    split_ifs <;> norm_num <;> omega
  have hB : ∀ j : Fin (satBimatrixCode φ).cols,
      (satBimatrixCode φ).toGame.B fR j = if j.1 = 3 * k + m then 2 else -2 := fun j ↦ by
    rw [hB_eq]
    have hj : j.1 < 3 * k + m + 1 := hcols ▸ j.2
    simp only [satPayoffInt, hk_def, hm_def, fR]
    split_ifs <;> norm_num <;> omega
  have hmv : ∀ i, ((satBimatrixCode φ).toGame.A *ᵥ Pi.single fC (1 : ℝ)) i =
      (satBimatrixCode φ).toGame.A i fC := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hvm : ∀ j, (Pi.single fR (1 : ℝ) ᵥ* (satBimatrixCode φ).toGame.B) j =
      (satBimatrixCode φ).toGame.B fR j := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpay1 : (satBimatrixCode φ).toGame.payoff₁ (Pi.single fR 1) (Pi.single fC 1) = 2 := by
    rw [BimatrixGame.payoff₁_eq_dotProduct]
    simp only [dotProduct, hmv, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hA, fR, ↓reduceIte]
  have hpay2 : (satBimatrixCode φ).toGame.payoff₂ (Pi.single fR 1) (Pi.single fC 1) = 2 := by
    rw [BimatrixGame.payoff₂_eq_dotProduct]
    simp only [dotProduct, hvm, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hB, fC, ↓reduceIte]
  refine ⟨BimatrixGame.isNash_iff.2 ⟨?_, ?_⟩, hpay2⟩
  · rw [BimatrixGame.isBestResponse₁_iff_le_payoff₁, hpay1]
    refine ⟨isMixedStrategy_single fR, fun i ↦ ?_⟩
    rw [hmv i, hA i]
    split_ifs <;> norm_num
  · rw [BimatrixGame.isBestResponse₂_iff_le_payoff₂, hpay2]
    refine ⟨isMixedStrategy_single fC, fun j ↦ ?_⟩
    rw [hvm j, hB j]
    split_ifs <;> norm_num

/-- **Forward direction (`main.tex:1312-1315`)**: if `φ` is satisfiable,
`(satBimatrixCode φ).toGame` admits a symmetric Nash equilibrium with expected payoff `1`
for each player. -/
theorem satBimatrixCode_exists_nash_payoff_one {φ : CNF ℕ} (hsat : φ.Satisfiable) :
    ∃ x y, (satBimatrixCode φ).toGame.IsNash x y ∧
      (satBimatrixCode φ).toGame.payoff₂ x y = 1 := by
  obtain ⟨σ, hσ⟩ := (padCNF_satisfiable_iff φ).2 hsat
  apply satBimatrixCode_with_dims φ
  intro ψ vars k m hk_def hm_def hk_pos hkR hrows hcols hA_eq hB_eq
  let sel : ℕ → ℝ := fun idx ↦
    if idx < k then if σ (vars.getD idx 0) then (k : ℝ)⁻¹ else 0
    else if idx < 2 * k then if !σ (vars.getD (idx - k) 0) then (k : ℝ)⁻¹ else 0
    else 0
  let x : Fin (satBimatrixCode φ).rows → ℝ := fun i ↦ sel i.1
  let y : Fin (satBimatrixCode φ).cols → ℝ := fun j ↦ sel j.1
  have hsel_nn : ∀ idx, 0 ≤ sel idx := fun idx ↦ by
    dsimp only [sel]; split_ifs <;> positivity
  have hsel_sum : ∀ {N : ℕ} (hN : 2 * k ≤ N), ∑ idx ∈ Finset.range N, sel idx = 1 := by
    intro N hN
    have hfilt : ∑ idx ∈ Finset.range N, sel idx = ∑ idx ∈ Finset.range (2 * k), sel idx := by
      refine (Finset.sum_subset (Finset.range_mono hN) fun idx _ hnot ↦ ?_).symm
      rw [Finset.mem_range] at hnot
      have h1 : ¬(idx < k) := by omega
      have h2 : ¬(idx < 2 * k) := hnot
      simp [sel, h1, h2]
    rw [hfilt, show 2 * k = k + k by omega, Finset.sum_range_add]
    have hpair : ∑ r ∈ Finset.range k, sel r + ∑ r ∈ Finset.range k, sel (k + r) =
        ∑ r ∈ Finset.range k, (sel r + sel (k + r)) := (Finset.sum_add_distrib).symm
    rw [hpair]
    have hterm : ∀ r ∈ Finset.range k, sel r + sel (k + r) = (k : ℝ)⁻¹ := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      have h1 : ¬(k + r < k) := by omega
      have h2 : k + r < 2 * k := by omega
      have hsub : k + r - k = r := by omega
      simp only [sel, hr, ↓reduceIte, h1, h2, hsub]
      cases σ (vars.getD r 0) <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ hkR.ne']
  have hx_mix : IsMixedStrategy x := by
    rw [isMixedStrategy_iff]
    refine ⟨fun i ↦ hsel_nn i.1, ?_⟩
    rw [Fin.sum_univ_eq_sum_range sel]
    exact hsel_sum (by omega)
  have hy_mix : IsMixedStrategy y := by
    rw [isMixedStrategy_iff]
    refine ⟨fun j ↦ hsel_nn j.1, ?_⟩
    rw [Fin.sum_univ_eq_sum_range sel]
    exact hsel_sum (by omega)
  -- Compute expected payoff `∑_j satPayoffInt ψ vars i j * sel j` for any row `i < 3k + m + 1`.
  have hrow_le : ∀ i < 3 * k + m + 1,
      ∑ j ∈ Finset.range (3 * k + m + 1), (satPayoffInt ψ vars i j : ℝ) * sel j ≤ 1 := by
    intro i hi
    have hcut : ∑ j ∈ Finset.range (3 * k + m + 1), (satPayoffInt ψ vars i j : ℝ) * sel j =
        ∑ j ∈ Finset.range (2 * k), (satPayoffInt ψ vars i j : ℝ) * sel j := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_).symm
      rw [Finset.mem_range] at hnot
      have h1 : ¬(j < k) := by omega
      simp [sel, h1, hnot]
    rw [hcut]
    by_cases hi1 : i < 2 * k
    · -- Literal row: every entry against `j < 2k` is `≤ 1`.
      have hle : ∑ j ∈ Finset.range (2 * k), (satPayoffInt ψ vars i j : ℝ) * sel j ≤
          ∑ j ∈ Finset.range (2 * k), 1 * sel j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        refine mul_le_mul_of_nonneg_right ?_ (hsel_nn j)
        simp only [satPayoffInt, hk_def, hi1, hj, ↓reduceIte]
        split_ifs <;> norm_num
      exact hle.trans_eq (by simpa using hsel_sum (le_refl (2 * k)))
    · by_cases hi2 : i < 3 * k
      · -- Variable row `r = i - 2k`: exactly one of `r, k + r` has weight `1/k`.
        let r := i - 2 * k
        have hr : r < k := by omega
        have hdecomp : ∑ j ∈ Finset.range (2 * k), (satPayoffInt ψ vars i j : ℝ) * sel j =
            2 * (∑ j ∈ Finset.range (2 * k), sel j) - (k : ℝ) * (sel r + sel (k + r)) := by
          have hterm : ∀ j ∈ Finset.range (2 * k),
              (satPayoffInt ψ vars i j : ℝ) * sel j =
                2 * sel j - (if j = r ∨ j = k + r then (k : ℝ) * sel j else 0) := fun j hj ↦ by
            rw [Finset.mem_range] at hj
            simp only [satPayoffInt, hk_def, hi1, hi2, hj, ↓reduceIte]
            have hcond : (j = i - 2 * k ∨ j = i - k) ↔ (j = r ∨ j = k + r) := by
              constructor <;> intro h <;> omega
            by_cases hc : j = r ∨ j = k + r
            · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc]; push_cast; ring
            · rw [ite_eq_right (fun h ↦ hc (hcond.1 h)), ite_eq_right hc]; push_cast; ring
          have hpair : ∑ j ∈ Finset.range (2 * k),
              (if j = r ∨ j = k + r then (k : ℝ) * sel j else 0) =
              (k : ℝ) * sel r + (k : ℝ) * sel (k + r) := by
            have hsplit : ∀ j ∈ Finset.range (2 * k),
                (if j = r ∨ j = k + r then (k : ℝ) * sel j else 0) =
                (if j = r then (k : ℝ) * sel j else 0) +
                (if j = k + r then (k : ℝ) * sel j else 0) := fun j _ ↦ by
              by_cases h1 : j = r
              · simp [h1, hk_pos.ne']
              · by_cases h2 : j = k + r <;> simp [h1, h2, hk_pos.ne']
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)),
              ite_eq_left (Finset.mem_range.2 (by omega))]
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hpair]
          ring
        have hsel_pair : sel r + sel (k + r) = (k : ℝ)⁻¹ := by
          have h1 : ¬(k + r < k) := by omega
          have h2 : k + r < 2 * k := by omega
          have hsub : k + r - k = r := by omega
          simp only [sel, hr, ↓reduceIte, h1, h2, hsub]
          cases σ (vars.getD r 0) <;> simp
        rw [hdecomp, hsel_sum (le_refl (2 * k)), hsel_pair, mul_inv_cancel₀ hkR.ne']
        norm_num
      · by_cases hi3 : i < 3 * k + m
        · -- Clause row `t = i - 3k`: satisfied by `σ`, so some literal in `ψ[t]` has weight `1/k`.
          let t := i - 3 * k
          have ht : t < m := by omega
          have hcl_mem : ψ.getD t [] ∈ ψ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
            exact List.getElem_mem ht
          have hcl_true : (ψ.getD t []).eval σ = true :=
            (CNF.eval_eq_true_iff σ ψ).1 hσ _ hcl_mem
          obtain ⟨⟨v, b⟩, hvb_mem, hσv⟩ := (Clause.eval_eq_true_iff σ _).1 hcl_true
          have hv_mem : v ∈ vars := CNF.mem_distinctVars.2
            (CNF.mem_vars.2 ⟨ψ.getD t [], hcl_mem, b, hvb_mem⟩)
          obtain ⟨r, hr, hvr⟩ := List.getElem_of_mem hv_mem
          have hrk : r < k := hr
          let j₀ := if b then r else k + r
          have hj₀_lt : j₀ < 2 * k := by dsimp only [j₀]; split_ifs <;> omega
          have hj₀_sel : sel j₀ = (k : ℝ)⁻¹ := by
            dsimp only [j₀]
            cases b with
            | true =>
              simp only [↓reduceIte, sel, hrk, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hr, Option.getD_some, hvr, hσv]
            | false =>
              have h1 : ¬(k + r < k) := by omega
              have h2 : k + r < 2 * k := by omega
              have hsub : k + r - k = r := by omega
              simp only [Bool.false_eq_true, ↓reduceIte, sel, h1, h2, hsub,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some, hvr,
                hσv, Bool.not_false]
          have hj₀_pay : satPayoffInt ψ vars i j₀ = 2 - (k : ℤ) := by
            simp only [satPayoffInt, hk_def, hm_def, hi1, hi2, hi3, hj₀_lt, ↓reduceIte]
            have hany : ((ψ.getD (i - 3 * k) []).any fun l ↦
                decide (l.1 = (if j₀ < k then vars.getD j₀ 0 else vars.getD (j₀ - k) 0)) &&
                decide (l.2 = decide (j₀ < k))) = true := by
              rw [List.any_eq_true]
              refine ⟨(v, b), hvb_mem, ?_⟩
              dsimp only [j₀]
              cases b with
              | true =>
                simp [hrk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, hvr]
              | false =>
                have h1 : ¬(k + r < k) := by omega
                have hsub : k + r - k = r := by omega
                simp [h1, hsub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, hvr]
            rw [ite_eq_left hany]
          have hle : ∑ j ∈ Finset.range (2 * k), (satPayoffInt ψ vars i j : ℝ) * sel j ≤
              ∑ j ∈ Finset.range (2 * k),
                (if j = j₀ then (2 - (k : ℝ)) * sel j else 2 * sel j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            by_cases hjj : j = j₀
            · subst hjj; simp [hj₀_pay]
            · rw [ite_eq_right hjj]
              refine mul_le_mul_of_nonneg_right ?_ (hsel_nn j)
              simp only [satPayoffInt, hk_def, hm_def, hi1, hi2, hi3, hj, ↓reduceIte]
              split_ifs <;> (push_cast; linarith)
          have hsum_ub : ∑ j ∈ Finset.range (2 * k),
              (if j = j₀ then (2 - (k : ℝ)) * sel j else 2 * sel j) = 1 := by
            have hrew : ∀ j ∈ Finset.range (2 * k),
                (if j = j₀ then (2 - (k : ℝ)) * sel j else 2 * sel j) =
                2 * sel j - (if j = j₀ then (k : ℝ) * sel j else 0) := fun j _ ↦ by
              split_ifs <;> ring
            rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hsel_sum (le_refl (2 * k)), Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_range.2 hj₀_lt), hj₀_sel, mul_inv_cancel₀ hkR.ne']
            norm_num
          exact hle.trans_eq hsum_ub
        · -- Special row `f`: payoff `1` against all `j < 2k`.
          have hterm : ∀ j ∈ Finset.range (2 * k),
              (satPayoffInt ψ vars i j : ℝ) * sel j = sel j := fun j hj ↦ by
            rw [Finset.mem_range] at hj
            have hne : j ≠ 3 * k + m := by omega
            simp [satPayoffInt, hk_def, hm_def, hi1, hi2, hi3, hne]
          rw [Finset.sum_congr rfl hterm, hsel_sum (le_refl (2 * k))]
  -- On every `i` with `sel i > 0`, expected payoff against `sel` equals `1`.
  have hrow_eq_one : ∀ i < 2 * k, 0 < sel i →
      ∑ j ∈ Finset.range (3 * k + m + 1), (satPayoffInt ψ vars i j : ℝ) * sel j = 1 := by
    intro i hi hpos
    have hcut : ∑ j ∈ Finset.range (3 * k + m + 1), (satPayoffInt ψ vars i j : ℝ) * sel j =
        ∑ j ∈ Finset.range (2 * k), (satPayoffInt ψ vars i j : ℝ) * sel j := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_).symm
      rw [Finset.mem_range] at hnot
      have h1 : ¬(j < k) := by omega
      simp [sel, h1, hnot]
    rw [hcut]
    have hterm : ∀ j ∈ Finset.range (2 * k),
        (satPayoffInt ψ vars i j : ℝ) * sel j = sel j := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp only [satPayoffInt, hk_def, hi, hj, ↓reduceIte]
      split_ifs with hcomp
      · -- Complementary literal has `sel j = 0`.
        have hsel_j : sel j = 0 := by
          rcases hcomp with ⟨hik, rfl⟩ | ⟨hki, rfl⟩
          · have h1 : ¬(i + k < k) := by omega
            have h2 : i + k < 2 * k := by omega
            have hsub : i + k - k = i := by omega
            simp only [sel, hik, ↓reduceIte] at hpos
            have htrue : σ (vars.getD i 0) = true := by
              cases h : σ (vars.getD i 0)
              · rw [h] at hpos; simp at hpos
              · rfl
            simp only [sel, h1, h2, hsub, ↓reduceIte, htrue, Bool.not_true, Bool.false_eq_true]
          · have hjk : j < k := by omega
            have h1 : ¬(j + k < k) := by omega
            have h2 : j + k < 2 * k := by omega
            have hsub : j + k - k = j := by omega
            simp only [sel, h1, h2, hsub, ↓reduceIte] at hpos
            have hfalse : σ (vars.getD j 0) = false := by
              cases h : σ (vars.getD j 0)
              · rfl
              · rw [h] at hpos; simp at hpos
            simp only [sel, hjk, ↓reduceIte, hfalse, Bool.false_eq_true]
        simp [hsel_j]
      · norm_num
    rw [Finset.sum_congr rfl hterm, hsel_sum (le_refl (2 * k))]
  -- Deduce `payoff₁ = 1`, `payoff₂ = 1`, and `IsNash x y`.
  have hmv : ∀ i : Fin (satBimatrixCode φ).rows,
      ((satBimatrixCode φ).toGame.A *ᵥ y) i =
        ∑ j ∈ Finset.range (3 * k + m + 1), (satPayoffInt ψ vars i.1 j : ℝ) * sel j := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, hA_eq]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (satPayoffInt ψ vars i.1 j : ℝ) * sel j), hcols]
  have hvm : ∀ j : Fin (satBimatrixCode φ).cols,
      (x ᵥ* (satBimatrixCode φ).toGame.B) j =
        ∑ i ∈ Finset.range (3 * k + m + 1), (satPayoffInt ψ vars j.1 i : ℝ) * sel i := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct, hB_eq]
    have hcomm : ∀ i : Fin (satBimatrixCode φ).rows,
        x i * (satPayoffInt ψ vars j.1 i.1 : ℝ) = (satPayoffInt ψ vars j.1 i.1 : ℝ) * sel i.1 :=
      fun i ↦ mul_comm _ _
    simp_rw [hcomm]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (satPayoffInt ψ vars j.1 i : ℝ) * sel i), hrows]
  have hpay1 : (satBimatrixCode φ).toGame.payoff₁ x y = 1 := by
    rw [BimatrixGame.payoff₁_eq_dotProduct, dotProduct]
    have hterm : ∀ i : Fin (satBimatrixCode φ).rows,
        x i * ((satBimatrixCode φ).toGame.A *ᵥ y) i = x i := fun i ↦ by
      rcases eq_or_lt_of_le (hsel_nn i.1) with h0 | hpos
      · simp [x, ← h0]
      · have hi2k : i.1 < 2 * k := by
          by_contra hge
          have h1 : ¬(i.1 < k) := by omega
          simp [sel, h1, hge] at hpos
        rw [hmv i, hrow_eq_one i.1 hi2k hpos, mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hx_mix.sum_eq_one]
  have hpay2 : (satBimatrixCode φ).toGame.payoff₂ x y = 1 := by
    rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct]
    have hterm : ∀ j : Fin (satBimatrixCode φ).cols,
        y j * (x ᵥ* (satBimatrixCode φ).toGame.B) j = y j := fun j ↦ by
      rcases eq_or_lt_of_le (hsel_nn j.1) with h0 | hpos
      · simp [y, ← h0]
      · have hj2k : j.1 < 2 * k := by
          by_contra hge
          have h1 : ¬(j.1 < k) := by omega
          simp [sel, h1, hge] at hpos
        rw [hvm j, hrow_eq_one j.1 hj2k hpos, mul_one]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, hy_mix.sum_eq_one]
  refine ⟨x, y, BimatrixGame.isNash_iff.2 ⟨?_, ?_⟩, hpay2⟩
  · rw [BimatrixGame.isBestResponse₁_iff_le_payoff₁, hpay1]
    exact ⟨hx_mix, fun i ↦ hmv i ▸ hrow_le i.1 (hrows ▸ i.2)⟩
  · rw [BimatrixGame.isBestResponse₂_iff_le_payoff₂, hpay2]
    exact ⟨hy_mix, fun j ↦ hvm j ▸ hrow_le j.1 (hcols ▸ j.2)⟩

/-- Support and payoff characterization for any Nash equilibrium of `(satBimatrixCode φ).toGame`
with player-2 payoff `< 2`. -/
private theorem satBimatrixCode_nash_lt_two_support {φ : CNF ℕ}
    {x : Fin (satBimatrixCode φ).rows → ℝ} {y : Fin (satBimatrixCode φ).cols → ℝ}
    (hnash : (satBimatrixCode φ).toGame.IsNash x y)
    (hlt : (satBimatrixCode φ).toGame.payoff₂ x y < 2) :
    let k := (CNF.distinctVars (padCNF φ)).length
    (satBimatrixCode φ).toGame.payoff₁ x y = 1 ∧
    (satBimatrixCode φ).toGame.payoff₂ x y = 1 ∧
    (∀ i, 0 < x i → i.1 < 2 * k) ∧
    (∀ j, 0 < y j → j.1 < 2 * k) ∧
    (∀ (r : Fin k),
      ¬(0 < x ⟨r.1, by rw [satBimatrixCode_rows]; omega⟩ ∧
        0 < y ⟨k + r.1, by rw [satBimatrixCode_cols]; omega⟩) ∧
      ¬(0 < x ⟨k + r.1, by rw [satBimatrixCode_rows]; omega⟩ ∧
        0 < y ⟨r.1, by rw [satBimatrixCode_cols]; omega⟩)) := by
  apply satBimatrixCode_with_dims φ
  intro ψ vars k m hk_def hm_def hk_pos hkR hrows hcols hA_eq hB_eq
  let fIdx := 3 * k + m
  let fR : Fin (satBimatrixCode φ).rows := ⟨fIdx, by rw [hrows]; omega⟩
  let fC : Fin (satBimatrixCode φ).cols := ⟨fIdx, by rw [hcols]; omega⟩
  obtain ⟨hbr1, hbr2⟩ := BimatrixGame.isNash_iff.1 hnash
  have hx_mix := hbr1.isMixedStrategy
  have hy_mix := hbr2.isMixedStrategy
  set pf := x fR
  set qf := y fC
  have hpf0 : 0 ≤ pf := hx_mix.nonneg fR
  have hqf0 : 0 ≤ qf := hy_mix.nonneg fC
  have hpf1 : pf ≤ 1 := by
    have hle := Finset.single_le_sum (fun i _ ↦ hx_mix.nonneg i) (Finset.mem_univ fR)
    linarith [hx_mix.sum_eq_one]
  have hqf1 : qf ≤ 1 := by
    have hle := Finset.single_le_sum (fun j _ ↦ hy_mix.nonneg j) (Finset.mem_univ fC)
    linarith [hy_mix.sum_eq_one]
  -- Lower bounds from deviating to `f`.
  have hu1_ge : 1 + qf ≤ (satBimatrixCode φ).toGame.payoff₁ x y := by
    have hf := hbr1.le_payoff₁ fR
    have hcalc : ((satBimatrixCode φ).toGame.A *ᵥ y) fR = 1 + qf := by
      simp only [Matrix.mulVec, dotProduct, hA_eq]
      have hterm : ∀ j : Fin (satBimatrixCode φ).cols,
          (satPayoffInt ψ vars fR.1 j.1 : ℝ) * y j = y j + if j = fC then y j else 0 := fun j ↦ by
        have h1 : ¬(fR.1 < 2 * k) := by dsimp [fR, fIdx]; omega
        have h2 : ¬(fR.1 < 3 * k) := by dsimp [fR, fIdx]; omega
        have h3 : ¬(fR.1 < 3 * k + m) := by dsimp [fR, fIdx]; omega
        simp only [satPayoffInt, hk_def, hm_def, h1, h2, h3, ↓reduceIte]
        by_cases hj : j = fC
        · subst hj; simp [fC, fIdx]; ring
        · have hne : j.1 ≠ 3 * k + m := fun h ↦ hj (Fin.ext h)
          simp [hj, hne]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, hy_mix.sum_eq_one,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ fC)]
    rwa [hcalc] at hf
  have hu2_ge : 1 + pf ≤ (satBimatrixCode φ).toGame.payoff₂ x y := by
    have hf := hbr2.le_payoff₂ fC
    have hcalc : (x ᵥ* (satBimatrixCode φ).toGame.B) fC = 1 + pf := by
      simp only [Matrix.vecMul, dotProduct, hB_eq]
      have hterm : ∀ i : Fin (satBimatrixCode φ).rows,
          x i * (satPayoffInt ψ vars fC.1 i.1 : ℝ) = x i + if i = fR then x i else 0 := fun i ↦ by
        have h1 : ¬(fC.1 < 2 * k) := by dsimp [fC, fIdx]; omega
        have h2 : ¬(fC.1 < 3 * k) := by dsimp [fC, fIdx]; omega
        have h3 : ¬(fC.1 < 3 * k + m) := by dsimp [fC, fIdx]; omega
        simp only [satPayoffInt, hk_def, hm_def, h1, h2, h3, ↓reduceIte]
        by_cases hi : i = fR
        · subst hi; simp [fR, fIdx]; ring
        · have hne : i.1 ≠ 3 * k + m := fun h ↦ hi (Fin.ext h)
          simp [hi, hne]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, hx_mix.sum_eq_one,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ fR)]
    rwa [hcalc] at hf
  -- Social welfare identity & exact entrywise bound.
  let sw : Fin (satBimatrixCode φ).rows → Fin (satBimatrixCode φ).cols → ℝ := fun i j ↦
    (satBimatrixCode φ).toGame.A i j + (satBimatrixCode φ).toGame.B i j
  let swBound : Fin (satBimatrixCode φ).rows → Fin (satBimatrixCode φ).cols → ℝ := fun i j ↦
    if i = fR ∧ j = fC then 4
    else if i = fR ∨ j = fC then -1
    else 2
  have hsw_le : ∀ i j, sw i j ≤ swBound i j := fun i j ↦ by
    dsimp only [sw, swBound]
    rw [hA_eq, hB_eq]
    have hi : i.1 < 3 * k + m + 1 := hrows ▸ i.2
    have hj : j.1 < 3 * k + m + 1 := hcols ▸ j.2
    by_cases hif : i = fR <;> by_cases hjf : j = fC
    · subst hif hjf
      simp only [and_self, ↓reduceIte, satPayoffInt, hk_def, hm_def, fR, fC, fIdx]
      have h1 : ¬(3 * k + m < 2 * k) := by omega
      have h2 : ¬(3 * k + m < 3 * k) := by omega
      simp [h1, h2]; norm_num
    · subst hif
      have hjne : j.1 ≠ 3 * k + m := fun h ↦ hjf (Fin.ext h)
      have hjlt : j.1 < 3 * k + m := by omega
      simp only [true_and, hjf, ↓reduceIte, true_or, satPayoffInt, hk_def, hm_def, fR, fIdx]
      have h1 : ¬(3 * k + m < 2 * k) := by omega
      have h2 : ¬(3 * k + m < 3 * k) := by omega
      have h3 : ¬(3 * k + m < 3 * k + m) := by omega
      simp only [h1, h2, h3, hjne, ↓reduceIte]
      split_ifs <;> norm_num
    · subst hjf
      have hine : i.1 ≠ 3 * k + m := fun h ↦ hif (Fin.ext h)
      have hilt : i.1 < 3 * k + m := by omega
      simp only [hif, false_and, ↓reduceIte, or_true, satPayoffInt, hk_def, hm_def, fC, fIdx]
      have h1 : ¬(3 * k + m < 2 * k) := by omega
      have h2 : ¬(3 * k + m < 3 * k) := by omega
      have h3 : ¬(3 * k + m < 3 * k + m) := by omega
      simp only [h1, h2, h3, hine, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hif, hjf, and_self, or_self, ↓reduceIte, satPayoffInt, hk_def, hm_def]
      have hilt : i.1 < 3 * k + m := by
        have hine : i.1 ≠ 3 * k + m := fun h ↦ hif (Fin.ext h); omega
      have hjlt : j.1 < 3 * k + m := by
        have hjne : j.1 ≠ 3 * k + m := fun h ↦ hjf (Fin.ext h); omega
      split_ifs <;> norm_num <;> linarith
  have hsw_sum : (satBimatrixCode φ).toGame.payoff₁ x y + (satBimatrixCode φ).toGame.payoff₂ x y =
      ∑ i, ∑ j, x i * y j * sw i j := by
    rw [BimatrixGame.payoff₁_eq_dotProduct, BimatrixGame.payoff₂_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, sw, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ y j * (x i * (satBimatrixCode φ).toGame.B i j))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hbound_sum : ∑ i, ∑ j, x i * y j * swBound i j =
      (2 + pf + qf) - 4 * pf * (1 - qf) - 4 * (1 - pf) * qf := by
    have hsplit : ∀ i j, x i * y j * swBound i j =
        2 * (x i * y j) + (if i = fR then -3 * (x i * y j) else 0) +
        (if j = fC then -3 * (x i * y j) else 0) +
        (if i = fR ∧ j = fC then 8 * (x i * y j) else 0) := fun i j ↦ by
      dsimp only [swBound]
      by_cases hi : i = fR <;> by_cases hj : j = fC <;> simp [hi, hj] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ i, ∑ j, 2 * (x i * y j) = 2 := by
      have : ∀ i, ∑ j, 2 * (x i * y j) = 2 * x i * ∑ j, y j := fun i ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [this, hy_mix.sum_eq_one, mul_one, ← Finset.mul_sum, hx_mix.sum_eq_one, mul_one]
    have hs2 : ∑ i, ∑ j, (if i = fR then -3 * (x i * y j) else 0) = -3 * pf := by
      have : ∀ i, ∑ j, (if i = fR then -3 * (x i * y j) else 0) =
          if i = fR then -3 * x i * ∑ j, y j else 0 := fun i ↦ by
        by_cases hi : i = fR
        · simp only [hi, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · simp [hi]
      simp_rw [this, hy_mix.sum_eq_one, mul_one, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ fR)]
      rfl
    have hs3 : ∑ i, ∑ j, (if j = fC then -3 * (x i * y j) else 0) = -3 * qf := by
      have : ∀ i, ∑ j, (if j = fC then -3 * (x i * y j) else 0) = -3 * (x i * qf) := fun i ↦ by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ fC)]
      simp_rw [this]
      have : ∑ i, -3 * (x i * qf) = -3 * qf * ∑ i, x i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, hx_mix.sum_eq_one, mul_one]
    have hs4 : ∑ i, ∑ j, (if i = fR ∧ j = fC then 8 * (x i * y j) else 0) = 8 * pf * qf := by
      have : ∀ i, ∑ j, (if i = fR ∧ j = fC then 8 * (x i * y j) else 0) =
          if i = fR then 8 * (x i * qf) else 0 := fun i ↦ by
        by_cases hi : i = fR
        · simp only [hi, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
        · simp [hi]
      simp_rw [this, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ fR)]
      ring
    rw [hs1, hs2, hs3, hs4]; ring
  have hdiff_nonneg : 0 ≤ ∑ i, ∑ j, x i * y j * (swBound i j - sw i j) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (mul_nonneg (hx_mix.nonneg i) (hy_mix.nonneg j)) (sub_nonneg.2 (hsw_le i j))
  have hdiff_eq : ∑ i, ∑ j, x i * y j * (swBound i j - sw i j) =
      ((2 + pf + qf) - 4 * pf * (1 - qf) - 4 * (1 - pf) * qf) -
      ((satBimatrixCode φ).toGame.payoff₁ x y + (satBimatrixCode φ).toGame.payoff₂ x y) := by
    rw [← hbound_sum, hsw_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hpf_qf_1 : pf * (1 - qf) = 0 := by nlinarith
  have hpf_qf_2 : (1 - pf) * qf = 0 := by nlinarith
  -- Since `payoff₂ x y < 2`, `pf < 1`, hence `pf = 0` and `qf = 0`.
  have hpf_lt : pf < 1 := by linarith
  have hqf0_eq : qf = 0 := (mul_eq_zero.1 hpf_qf_2).resolve_left (by linarith)
  have hpf0_eq : pf = 0 := (mul_eq_zero.1 hpf_qf_1).resolve_right (by linarith)
  have hu1_eq : (satBimatrixCode φ).toGame.payoff₁ x y = 1 := by nlinarith
  have hu2_eq : (satBimatrixCode φ).toGame.payoff₂ x y = 1 := by nlinarith
  -- Zero slack forces `sw i j = swBound i j` on every pair in `supp(x) × supp(y)`.
  have hslack_zero : ∑ i, ∑ j, x i * y j * (swBound i j - sw i j) = 0 := by
    rw [hdiff_eq, hpf0_eq, hqf0_eq, hu1_eq, hu2_eq]; ring
  have hsupp_tight : ∀ i j, 0 < x i → 0 < y j → sw i j = 2 := fun i j hxi hyj ↦ by
    have hrow0 : ∑ j', x i * y j' * (swBound i j' - sw i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (hx_mix.nonneg i') (hy_mix.nonneg j'))
          (sub_nonneg.2 (hsw_le i' j'))).1 hslack_zero i (Finset.mem_univ i)
    have hterm0 : x i * y j * (swBound i j - sw i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (hx_mix.nonneg i) (hy_mix.nonneg j'))
          (sub_nonneg.2 (hsw_le i j'))).1 hrow0 j (Finset.mem_univ j)
    have hsub0 : swBound i j - sw i j = 0 :=
      (mul_eq_zero.1 hterm0).resolve_left (mul_pos hxi hyj).ne'
    have hne_i : i ≠ fR := fun h ↦ by subst h; linarith
    have hne_j : j ≠ fC := fun h ↦ by subst h; linarith
    have hsb : swBound i j = 2 := by simp [swBound, hne_i, hne_j]
    linarith
  -- Deduce support lies strictly inside `L` (`< 2k`) and no complementary pair is supported.
  have hsupp_L_x : ∀ i, 0 < x i → i.1 < 2 * k := fun i hxi ↦ by
    obtain ⟨j, hyj⟩ := hy_mix.exists_pos
    have hsw2 := hsupp_tight i j hxi hyj
    by_contra hge
    have hne_i : i ≠ fR := fun h ↦ by subst h; linarith
    have hne_j : j ≠ fC := fun h ↦ by subst h; linarith
    have hilt : i.1 < 3 * k + m := by
      have : i.1 < 3 * k + m + 1 := hrows ▸ i.2
      have : i.1 ≠ 3 * k + m := fun h ↦ hne_i (Fin.ext h); omega
    have hjlt : j.1 < 3 * k + m := by
      have : j.1 < 3 * k + m + 1 := hcols ▸ j.2
      have : j.1 ≠ 3 * k + m := fun h ↦ hne_j (Fin.ext h); omega
    dsimp only [sw] at hsw2
    rw [hA_eq, hB_eq] at hsw2
    simp only [satPayoffInt, hk_def, hm_def, hge, ↓reduceIte] at hsw2
    split_ifs at hsw2 <;> norm_num at hsw2 <;> linarith
  have hsupp_L_y : ∀ j, 0 < y j → j.1 < 2 * k := fun j hyj ↦ by
    obtain ⟨i, hxi⟩ := hx_mix.exists_pos
    have hsw2 := hsupp_tight i j hxi hyj
    by_contra hge
    have hne_i : i ≠ fR := fun h ↦ by subst h; linarith
    have hne_j : j ≠ fC := fun h ↦ by subst h; linarith
    have hilt : i.1 < 3 * k + m := by
      have : i.1 < 3 * k + m + 1 := hrows ▸ i.2
      have : i.1 ≠ 3 * k + m := fun h ↦ hne_i (Fin.ext h); omega
    have hjlt : j.1 < 3 * k + m := by
      have : j.1 < 3 * k + m + 1 := hcols ▸ j.2
      have : j.1 ≠ 3 * k + m := fun h ↦ hne_j (Fin.ext h); omega
    dsimp only [sw] at hsw2
    rw [hA_eq, hB_eq] at hsw2
    simp only [satPayoffInt, hk_def, hm_def, hge, ↓reduceIte] at hsw2
    split_ifs at hsw2 <;> norm_num at hsw2 <;> linarith
  have hno_comp : ∀ (r : Fin k),
      ¬(0 < x ⟨r.1, by omega⟩ ∧ 0 < y ⟨k + r.1, by omega⟩) ∧
      ¬(0 < x ⟨k + r.1, by omega⟩ ∧ 0 < y ⟨r.1, by omega⟩) := fun r ↦ by
    constructor
    · rintro ⟨hx, hy⟩
      have hsw2 := hsupp_tight ⟨r.1, by omega⟩ ⟨k + r.1, by omega⟩ hx hy
      dsimp only [sw] at hsw2
      rw [hA_eq, hB_eq] at hsw2
      have h1 : r.1 < 2 * k := by omega
      have h2 : r.1 + k < 2 * k := by omega
      have h3 : r.1 < k := r.2
      have h4 : k + r.1 = r.1 + k := by omega
      have h5 : k ≤ r.1 + k := by omega
      simp only [satPayoffInt, hk_def, h4, h1, h2, h3, h5, true_and, true_or, or_true,
        ↓reduceIte] at hsw2
      norm_num at hsw2
    · rintro ⟨hx, hy⟩
      have hsw2 := hsupp_tight ⟨k + r.1, by omega⟩ ⟨r.1, by omega⟩ hx hy
      dsimp only [sw] at hsw2
      rw [hA_eq, hB_eq] at hsw2
      have h1 : r.1 < 2 * k := by omega
      have h2 : r.1 + k < 2 * k := by omega
      have h3 : r.1 < k := r.2
      have h4 : k + r.1 = r.1 + k := by omega
      have h5 : k ≤ r.1 + k := by omega
      simp only [satPayoffInt, hk_def, h4, h1, h2, h3, h5, true_and, true_or, or_true,
        ↓reduceIte] at hsw2
      norm_num at hsw2
  exact ⟨hu1_eq, hu2_eq, hsupp_L_x, hsupp_L_y, hno_comp⟩

/-- **Converse direction (`main.tex:1316-1329`)**: every Nash equilibrium `(x, y)` of
`(satBimatrixCode φ).toGame` with player-2 payoff `< 2` witnesses `φ.Satisfiable`. -/
theorem satisfiable_of_satBimatrixCode_nash_lt_two {φ : CNF ℕ}
    {x : Fin (satBimatrixCode φ).rows → ℝ} {y : Fin (satBimatrixCode φ).cols → ℝ}
    (hnash : (satBimatrixCode φ).toGame.IsNash x y)
    (hlt : (satBimatrixCode φ).toGame.payoff₂ x y < 2) :
    φ.Satisfiable := by
  apply satBimatrixCode_with_dims φ
  intro ψ vars k m hk_def hm_def hk_pos hkR hrows hcols hA_eq hB_eq
  obtain ⟨hbr1, hbr2⟩ := BimatrixGame.isNash_iff.1 hnash
  have hx_mix := hbr1.isMixedStrategy
  have hy_mix := hbr2.isMixedStrategy
  obtain ⟨hu1_eq, hu2_eq, hsupp_L_x, hsupp_L_y, hno_comp⟩ :=
    satBimatrixCode_nash_lt_two_support hnash hlt
  change ∀ i, 0 < x i → i.1 < 2 * k at hsupp_L_x
  change ∀ j, 0 < y j → j.1 < 2 * k at hsupp_L_y
  -- Deviation to each variable `2k + r` forces `y(r) + y(k+r) ≥ 1/k` and `x(r) + x(k+r) ≥ 1/k`.
  have hy_pair_ge : ∀ r : Fin k,
      (k : ℝ)⁻¹ ≤ y ⟨r.1, by omega⟩ + y ⟨k + r.1, by omega⟩ := fun r ↦ by
    let vR : Fin (satBimatrixCode φ).rows := ⟨2 * k + r.1, by rw [hrows]; omega⟩
    have hle := hbr1.le_payoff₁ vR
    rw [hu1_eq] at hle
    have hcalc : ((satBimatrixCode φ).toGame.A *ᵥ y) vR =
        2 - (k : ℝ) * (y ⟨r.1, by omega⟩ + y ⟨k + r.1, by omega⟩) := by
      simp only [Matrix.mulVec, dotProduct, hA_eq]
      have hterm : ∀ j : Fin (satBimatrixCode φ).cols,
          (satPayoffInt ψ vars vR.1 j.1 : ℝ) * y j =
            2 * y j - (if j = ⟨r.1, by omega⟩ then (k : ℝ) * y j else 0) -
              (if j = ⟨k + r.1, by omega⟩ then (k : ℝ) * y j else 0) := fun j ↦ by
        rcases eq_or_lt_of_le (hy_mix.nonneg j) with h0 | hypos
        · simp [← h0]
        · have hj2k := hsupp_L_y j hypos
          have h1 : ¬(vR.1 < 2 * k) := by dsimp [vR]; omega
          have h2 : vR.1 < 3 * k := by dsimp [vR]; omega
          simp only [satPayoffInt, hk_def, h1, h2, hj2k, ↓reduceIte]
          have hsub1 : vR.1 - 2 * k = r.1 := by dsimp [vR]; omega
          have hsub2 : vR.1 - k = k + r.1 := by dsimp [vR]; omega
          rw [hsub1, hsub2]
          by_cases hj1 : j = ⟨r.1, by omega⟩
          · simp [hj1, hk_pos.ne']; ring
          · by_cases hj2 : j = ⟨k + r.1, by omega⟩
            · simp [hj2, hk_pos.ne']; ring
            · have hne1 : j.1 ≠ r.1 := fun h ↦ hj1 (Fin.ext h)
              have hne2 : j.1 ≠ k + r.1 := fun h ↦ hj2 (Fin.ext h)
              simp [hj1, hj2, hne1, hne2]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hy_mix.sum_eq_one, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
      ring
    rw [hcalc] at hle
    have hmul : 1 ≤ (k : ℝ) * (y ⟨r.1, by omega⟩ + y ⟨k + r.1, by omega⟩) := by linarith
    exact (inv_le_iff_one_le_mul₀' hkR).2 hmul
  have hx_pair_ge : ∀ r : Fin k,
      (k : ℝ)⁻¹ ≤ x ⟨r.1, by omega⟩ + x ⟨k + r.1, by omega⟩ := fun r ↦ by
    let vC : Fin (satBimatrixCode φ).cols := ⟨2 * k + r.1, by rw [hcols]; omega⟩
    have hle := hbr2.le_payoff₂ vC
    rw [hu2_eq] at hle
    have hcalc : (x ᵥ* (satBimatrixCode φ).toGame.B) vC =
        2 - (k : ℝ) * (x ⟨r.1, by omega⟩ + x ⟨k + r.1, by omega⟩) := by
      simp only [Matrix.vecMul, dotProduct, hB_eq]
      have hterm : ∀ i : Fin (satBimatrixCode φ).rows,
          x i * (satPayoffInt ψ vars vC.1 i.1 : ℝ) =
            2 * x i - (if i = ⟨r.1, by omega⟩ then (k : ℝ) * x i else 0) -
              (if i = ⟨k + r.1, by omega⟩ then (k : ℝ) * x i else 0) := fun i ↦ by
        rcases eq_or_lt_of_le (hx_mix.nonneg i) with h0 | hxpos
        · simp [← h0]
        · have hi2k := hsupp_L_x i hxpos
          have h1 : ¬(vC.1 < 2 * k) := by dsimp [vC]; omega
          have h2 : vC.1 < 3 * k := by dsimp [vC]; omega
          simp only [satPayoffInt, hk_def, h1, h2, hi2k, ↓reduceIte]
          have hsub1 : vC.1 - 2 * k = r.1 := by dsimp [vC]; omega
          have hsub2 : vC.1 - k = k + r.1 := by dsimp [vC]; omega
          rw [hsub1, hsub2]
          by_cases hi1 : i = ⟨r.1, by omega⟩
          · simp [hi1, hk_pos.ne']; ring
          · by_cases hi2 : i = ⟨k + r.1, by omega⟩
            · simp [hi2, hk_pos.ne']; ring
            · have hne1 : i.1 ≠ r.1 := fun h ↦ hi1 (Fin.ext h)
              have hne2 : i.1 ≠ k + r.1 := fun h ↦ hi2 (Fin.ext h)
              simp [hi1, hi2, hne1, hne2]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hx_mix.sum_eq_one, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
      ring
    rw [hcalc] at hle
    have hmul : 1 ≤ (k : ℝ) * (x ⟨r.1, by omega⟩ + x ⟨k + r.1, by omega⟩) := by linarith
    exact (inv_le_iff_one_le_mul₀' hkR).2 hmul
  -- For each variable `r`, at most one of `y(r)` and `y(k + r)` is positive!
  have hy_excl : ∀ r : Fin k,
      ¬(0 < y ⟨r.1, by rw [hcols]; omega⟩ ∧ 0 < y ⟨k + r.1, by rw [hcols]; omega⟩) := by
    rintro r ⟨hp, hn⟩
    have hxp0 : x ⟨r.1, by rw [hrows]; omega⟩ = 0 :=
      le_antisymm (not_lt.1 fun h ↦ (hno_comp r).1 ⟨h, hn⟩) (hx_mix.nonneg _)
    have hxn0 : x ⟨k + r.1, by rw [hrows]; omega⟩ = 0 :=
      le_antisymm (not_lt.1 fun h ↦ (hno_comp r).2 ⟨h, hp⟩) (hx_mix.nonneg _)
    have hge := hx_pair_ge r
    rw [hxp0, hxn0, add_zero] at hge
    have : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 hkR
    linarith
  -- Construct the Boolean assignment `σ` from `y` on `vars`.
  classical
  let σ : ℕ → Bool := fun v ↦
    if h : vars.idxOf v < k then decide (0 < y ⟨vars.idxOf v, by rw [hcols]; omega⟩) else false
  have hσ_pos : ∀ r : Fin k, 0 < y ⟨r.1, by rw [hcols]; omega⟩ →
      σ (vars.getD r.1 0) = true := by
    intro r hypos
    have hr_v : r.1 < vars.length := r.2
    have hget : vars.getD r.1 0 = vars[r.1]'hr_v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_v]; rfl
    have hidx : vars.idxOf (vars[r.1]'hr_v) = r.1 :=
      (CNF.nodup_distinctVars ψ).idxOf_getElem r.1 hr_v
    rw [hget]
    simp only [σ, hidx, r.2, ↓reduceDIte, hypos, decide_true]
  have hσ_neg : ∀ r : Fin k, 0 < y ⟨k + r.1, by rw [hcols]; omega⟩ →
      σ (vars.getD r.1 0) = false := by
    intro r hypos
    have hr_v : r.1 < vars.length := r.2
    have hget : vars.getD r.1 0 = vars[r.1]'hr_v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_v]; rfl
    have hidx : vars.idxOf (vars[r.1]'hr_v) = r.1 :=
      (CNF.nodup_distinctVars ψ).idxOf_getElem r.1 hr_v
    have hnot : ¬(0 < y ⟨r.1, by rw [hcols]; omega⟩) := fun hp ↦ hy_excl r ⟨hp, hypos⟩
    rw [hget]
    simp only [σ, hidx, r.2, ↓reduceDIte, hnot, decide_false]
  -- Every clause `c ∈ ψ` is satisfied by `σ`, via player 1's deviation to clause `3k + t`.
  have hψ_eval : ψ.eval σ = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
    let cR : Fin (satBimatrixCode φ).rows := ⟨3 * k + t, by rw [hrows]; omega⟩
    let P : Fin (satBimatrixCode φ).cols → Prop := fun j ↦
      j.1 < 2 * k ∧
        (ψ[t].any fun l ↦
          decide (l.1 = (if j.1 < k then vars.getD j.1 0 else vars.getD (j.1 - k) 0)) &&
          decide (l.2 = decide (j.1 < k))) = true
    have hle := hbr1.le_payoff₁ cR
    rw [hu1_eq] at hle
    have hcalc : ((satBimatrixCode φ).toGame.A *ᵥ y) cR =
        2 - (k : ℝ) * ∑ j : Fin (satBimatrixCode φ).cols, if P j then y j else 0 := by
      simp only [Matrix.mulVec, dotProduct, hA_eq]
      have hget : ψ.getD (cR.1 - 3 * k) [] = ψ[t] := by
        have hsub : cR.1 - 3 * k = t := by dsimp [cR]; omega
        rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
      have hterm : ∀ j : Fin (satBimatrixCode φ).cols,
          (satPayoffInt ψ vars cR.1 j.1 : ℝ) * y j =
            2 * y j - (k : ℝ) * (if P j then y j else 0) := fun j ↦ by
        rcases eq_or_lt_of_le (hy_mix.nonneg j) with h0 | hypos
        · simp [← h0]
        · have hj2k := hsupp_L_y j hypos
          have h1 : ¬(cR.1 < 2 * k) := by dsimp [cR]; omega
          have h2 : ¬(cR.1 < 3 * k) := by dsimp [cR]; omega
          have h3 : cR.1 < 3 * k + m := by dsimp [cR]; omega
          dsimp only [P]
          simp only [satPayoffInt, hk_def, hm_def, h1, h2, h3, hj2k, hget, ↓reduceIte, true_and]
          split_ifs <;> (push_cast; ring)
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hy_mix.sum_eq_one, mul_one]
    rw [hcalc] at hle
    have hsum_pos : 0 < ∑ j : Fin (satBimatrixCode φ).cols, if P j then y j else 0 := by
      have h1 : 1 ≤ (k : ℝ) * ∑ j : Fin (satBimatrixCode φ).cols, if P j then y j else 0 := by
        linarith
      exact pos_of_mul_pos_right (by linarith) hkR.le
    have hex : ∃ j : Fin (satBimatrixCode φ).cols, 0 < if P j then y j else 0 := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ j : Fin (satBimatrixCode φ).cols, (if P j then y j else 0) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    obtain ⟨j, hjpos⟩ := hex
    split_ifs at hjpos with hcond
    · obtain ⟨hj2k, hany⟩ := hcond
      obtain ⟨l, hl_mem, hleq⟩ := List.any_eq_true.1 hany
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hleq
      rw [Clause.eval_eq_true_iff]
      refine ⟨l, hl_mem, ?_⟩
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceIte, decide_true] at hleq
        have hyj : 0 < y ⟨j.1, j.2⟩ := hjpos
        rw [hleq.1, hleq.2, hσ_pos ⟨j.1, hjk⟩ hyj]
      · simp only [hjk, ↓reduceIte, decide_false] at hleq
        have hr : j.1 - k < k := by omega
        have hkr : k + (j.1 - k) = j.1 := by omega
        have hyj : 0 < y ⟨k + (j.1 - k), hkr.symm ▸ j.2⟩ := by
          have heq : (⟨k + (j.1 - k), hkr.symm ▸ j.2⟩ : Fin (satBimatrixCode φ).cols) = j :=
            Fin.ext hkr
          exact heq.symm ▸ hjpos
        rw [hleq.1, hleq.2, hσ_neg ⟨j.1 - k, hr⟩ hyj]
    · linarith
  exact (padCNF_satisfiable_iff φ).1 ⟨σ, hψ_eval⟩

/-! ### Corollary 3 (`\label{theorem_nphard}`, `main.tex:757-759, 1278-1330`) -/

/-- Decision version of computing a Team-Maximizing Co-opetition Equilibrium (TMCoE) in a
three-player zero-sum adversarial team game: does a well-formed game admit a TMCoE with team
total utility at least `-1`? -/
def ThreePlayerZeroSumTMCoEAtLeastNegOne : Set ThreePlayerZeroSumCode :=
  {c | c.WellFormed ∧ ∃ xT xn, c.toGame.IsTMCoE xT xn ∧
    (-1 : ℝ) ≤ c.toGame.expectedTeamTotalUtility xT xn}

/-- Equivalence between the TMCoE threshold decision problem and the CoE threshold decision
problem (since every finite nonempty game has a TMCoE by `exists_isTMCoE`). -/
theorem mem_threePlayerZeroSumTMCoEAtLeastNegOne_iff_exists_coe (c : ThreePlayerZeroSumCode) :
    c ∈ ThreePlayerZeroSumTMCoEAtLeastNegOne ↔
      c.WellFormed ∧ ∃ xT xn, c.toGame.IsCoE xT xn ∧
        (-1 : ℝ) ≤ c.toGame.expectedTeamTotalUtility xT xn := by
  constructor
  · rintro ⟨hwf, xT, xn, htm, hge⟩
    exact ⟨hwf, xT, xn, ((AdversarialTeamGame.isTMCoE_iff _).1 htm).1, hge⟩
  · rintro ⟨hwf, xT, xn, hcoe, hge⟩
    have : Nonempty (Fin c.dim1) := ⟨⟨0, c.dim1_pos⟩⟩
    have : Nonempty (Fin c.dim2) := ⟨⟨0, hwf.1.1⟩⟩
    have : Nonempty (Fin c.dim3) := ⟨⟨0, hwf.1.2.1⟩⟩
    have : ∀ i : Fin 2, Nonempty (threePlayerActions c.dim1 c.dim2 i) := fun
      | ⟨0, _⟩ => inferInstance
      | ⟨1, _⟩ => inferInstance
    obtain ⟨xT', xn', htm'⟩ := c.toGame.exists_isTMCoE
    have hmax := ((AdversarialTeamGame.isTMCoE_iff _).1 htm').2 xT xn hcoe
    exact ⟨hwf, xT', xn', htm', hge.trans hmax⟩

/-- Exact reduction equivalence: `φ ∈ SAT` iff `satThreePlayerCode φ` has a TMCoE of team total
utility at least `-1` (`main.tex:1329`). -/
theorem mem_SAT_iff_satThreePlayerCode_mem (φ : CNF ℕ) :
    φ ∈ SAT ↔ satThreePlayerCode φ ∈ ThreePlayerZeroSumTMCoEAtLeastNegOne := by
  rw [mem_SAT, mem_threePlayerZeroSumTMCoEAtLeastNegOne_iff_exists_coe, satThreePlayerCode,
    ThreePlayerZeroSumCode.exists_isCoE_ofBimatrix_iff_exists_isNash]
  constructor
  · intro hsat
    obtain ⟨x, y, hnash, hpay2⟩ := satBimatrixCode_exists_nash_payoff_one hsat
    exact ⟨satThreePlayerCode_wellFormed φ, x, y, hnash, by linarith⟩
  · rintro ⟨_, x, y, hnash, hle⟩
    exact satisfiable_of_satBimatrixCode_nash_lt_two hnash (by linarith)

/-- Polynomial-time many-one reduction from `SAT` to `ThreePlayerZeroSumTMCoEAtLeastNegOne`. -/
theorem polyTimeReducible_SAT_threePlayerZeroSumTMCoE :
    PolyTimeReducible encCNF encThreePlayerZeroSum SAT ThreePlayerZeroSumTMCoEAtLeastNegOne :=
  ⟨satThreePlayerCode, computableInPolyTime_satThreePlayerCode, mem_SAT_iff_satThreePlayerCode_mem⟩

/-- **Corollary 3 (`\label{theorem_nphard}`, `main.tex:757-759, 1278-1330`)**: computing a TMCoE
(deciding whether the TMCoE team utility reaches `-1`) is **NP-hard**, even for zero-sum
three-player adversarial team games. Proved unconditionally from `CookLevin.SAT_npHard`. -/
theorem threePlayerZeroSumTMCoE_npHard :
    NPHard encThreePlayerZeroSum ThreePlayerZeroSumTMCoEAtLeastNegOne :=
  fun _ enc A hA ↦
    (CookLevin.SAT_npHard enc A hA).trans polyTimeReducible_SAT_threePlayerZeroSumTMCoE

end Papers.arxiv_2512_18989
