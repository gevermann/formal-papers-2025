module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Krahl, Matthias Güdemann, Stefan
   Wallentowitz, "parSAT: Parallel Solving of Floating-Point Satisfiability", arXiv:2509.16237,
   https://arxiv.org/abs/2509.16237, DOI: https://doi.org/10.4204/EPTCS.427.8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16237.FPArithmeticEval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parallel Portfolio Soundness, SMT Combination, and Listing 1 (`ExP(1)`)

Formalizes:

1. **Parallel GO portfolio semi-decision procedure** (`main.tex:378-390`, `main.tex:474-485`):
   soundness on `SAT` (`parSATPortfolio_sound`), impossibility of false `UNSAT`
   (`parSATPortfolio_never_unsat`), and bounded-evaluation incompleteness
   (`parSATPortfolio_incomplete_witness`).
2. **Combining parSAT with a complete SMT solver** (`main.tex:849-856`):
   soundness on both `SAT` and `UNSAT`, completeness whenever the SMT solver terminates, and
   resolution of SMT timeouts whenever parSAT locates a root.
3. **Exemplary Execution of parSAT — Listing 1 and `ExP(1)`** (`main.tex:509-564`):
   exact IEEE-754 binary32 (`(_ FloatingPoint 8 24)`, RNE) formalization of
   `t(x) = -1 * (x + 2)^2 - 2` with the exact hex constants `#xbf800000`, `#x40000000`,
   `#xc0000000`, proving `t(-2.0) = -2.0`, `ExP(1)` satisfaction, `G(-2.0) = 0`, and
   falsification with `G(0.0) > 0` at `x = 0.0`.
4. **Full-language joint non-vacuity witness** exercising `ite`, user-defined `FunSym`,
   `not`, `and`, `or`, `comp`, and `Float64` simultaneously.

## Main definitions

* `SolverVerdict`, `objectiveNat`, `goThreadSearch`, `parSATPortfolio`: computable portfolio
  model of parSAT's concurrent GO threads.
* `combineParSATWithSMT`: concurrent combination of parSAT with an SMT solver.
* `exA`, `exXs`, `exYs`, `exMaxY`, `exT`, `exFormula`: exact binary32 encoding of Listing 1.

## Main results

* `parSATPortfolio_sound`, `parSATPortfolio_never_unsat`, `parSATPortfolio_incomplete_witness`,
  `parSATPortfolio_sat_of_thread_finds`.
* `combineParSATWithSMT_sound_sat`, `combineParSATWithSMT_sound_unsat`,
  `combineParSATWithSMT_complete_of_smt_decides`, `combineParSATWithSMT_solves_smt_timeout`.
* `exT_at_negTwo`, `exFormula_satisfied_at_negTwo`, `exT_at_posZero`,
  `exFormula_not_satisfied_at_posZero`: Listing 1 (`ExP(1)`) positive and negative witnesses.
* `fullLanguage_nonvacuity_witness`: unconditional non-degenerate witness exercising all
  `L_{FP-SMT}` constructors.
-/

public section

namespace Papers.arxiv_2509_16237

open IEEE754
open Cslib.Logic.PL

universe u v

/-! ### Parallel GO portfolio semi-decision procedure (`main.tex:378-390, 474-485`) -/

/-- Outcome of an SMT solver or semi-decision procedure on a formula over assignment type `α`. -/
inductive SolverVerdict (α : Type*)
  /-- Formula proven satisfiable with concrete witness assignment. -/
  | sat (witness : α)
  /-- Formula proven unsatisfiable. -/
  | unsat
  /-- Solver reached its evaluation limit or timeout without deciding satisfiability. -/
  | unknown
deriving DecidableEq, Repr

section Portfolio

variable {eb sb : ℕ} {Var : Type u} {FunSym : Type v} {arity : FunSym → ℕ}

/-- Exact natural-number objective value `∑ᵢ ∏ⱼ compDistNat(⋈ᵢ,ⱼ,ₙ, eᵢ,ⱼ, e'ᵢ,ⱼ)`
(computable counterpart of `objective` whose cast to `ℝ` equals `objective`). -/
def objectiveNat (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) : ℕ :=
  ((toCNF F).map fun c ↦
    (c.map fun l ↦
      compDistNat l.1.op (!l.2) (evalFP interp env l.1.lhs) (evalFP interp env l.1.rhs)).prod).sum

/-- Casting `objectiveNat` to `ℝ` recovers the real-valued objective function `objective`. -/
theorem natCast_objectiveNat
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    (objectiveNat interp F env : ℝ) = objective interp F env := by
  have hClause : ∀ c : Clause (CompAtom eb sb Var FunSym arity),
      (((c.map fun l ↦
          compDistNat l.1.op (!l.2) (evalFP interp env l.1.lhs) (evalFP interp env l.1.rhs)).prod :
          ℕ) : ℝ) = clauseObjective interp env c := by
    intro c
    induction c with
    | nil =>
      rw [clauseObjective_nil]
      simp
    | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [ih, clauseObjective_cons, litObjective_eq_compDist, compDist_eq_natCast]
  unfold objectiveNat
  rw [objective_eq_cnfObjective]
  induction toCNF F with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, cnfObjective_cons]
    rw [hClause c, ih]

/-- `objectiveNat = 0` iff `objective = 0`. -/
theorem objectiveNat_eq_zero_iff
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    objectiveNat interp F env = 0 ↔ objective interp F env = 0 := by
  rw [← natCast_objectiveNat interp F env, Nat.cast_eq_zero]

/-- A single GO thread evaluates `objectiveNat interp F` on at most `evalLimit` candidate
vectors and returns `.sat z` upon finding a zero minimum, or `.unknown` upon reaching
`evalLimit` (`main.tex:480-485`). -/
def goThreadSearch (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (evalLimit : ℕ)
    (candidates : List (Var → IEEE754 eb sb)) : SolverVerdict (Var → IEEE754 eb sb) :=
  match (candidates.take evalLimit).find? (fun x ↦ objectiveNat interp F x == 0) with
  | some z => .sat z
  | none => .unknown

/-- Parallel portfolio execution of parSAT across a list of concurrent GO thread runs
`(evalLimit, candidates)`: terminates with `.sat z` as soon as any thread locates a zero root,
or `.unknown` when all threads exhaust their evaluation limits (`main.tex:474-485`). -/
def parSATPortfolio (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity)
    (threads : List (ℕ × List (Var → IEEE754 eb sb))) : SolverVerdict (Var → IEEE754 eb sb) :=
  match threads with
  | [] => .unknown
  | (lim, cands) :: rest =>
    match goThreadSearch interp F lim cands with
    | .sat z => .sat z
    | _ => parSATPortfolio interp F rest

/-- Soundness of a single GO thread (`main.tex:380-382`): any returned witness is an exact root
of `G` and satisfies `F`. -/
theorem goThreadSearch_sound (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (evalLimit : ℕ)
    (candidates : List (Var → IEEE754 eb sb)) (z : Var → IEEE754 eb sb)
    (hSat : goThreadSearch interp F evalLimit candidates = .sat z) :
    objective interp F z = 0 ∧ Satisfies interp F z ∧ IsSatisfiable interp F := by
  unfold goThreadSearch at hSat
  cases hFind : (candidates.take evalLimit).find? (fun x ↦ objectiveNat interp F x == 0) with
  | none => simp [hFind] at hSat
  | some w =>
    simp only [hFind, SolverVerdict.sat.injEq] at hSat
    subst hSat
    have hZeroNat : objectiveNat interp F w = 0 := by
      simpa using List.find?_some hFind
    have hZero : objective interp F w = 0 := (objectiveNat_eq_zero_iff interp F w).mp hZeroNat
    have hModel : Satisfies interp F w := satisfies_of_objective_eq_zero heb interp F w hZero
    exact ⟨hZero, hModel, (isSatisfiable_iff interp F).mpr ⟨w, hModel⟩⟩

/-- **parSAT Portfolio Soundness** (`main.tex:380-382`, `main.tex:480-484`): whenever any thread
in the parallel GO portfolio returns `.sat z`, `z` is a zero minimum of `G` and a valid
satisfying assignment for `F`. -/
theorem parSATPortfolio_sound (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity)
    (threads : List (ℕ × List (Var → IEEE754 eb sb))) (z : Var → IEEE754 eb sb)
    (hSat : parSATPortfolio interp F threads = .sat z) :
    objective interp F z = 0 ∧ Satisfies interp F z ∧ IsSatisfiable interp F := by
  induction threads with
  | nil => simp [parSATPortfolio] at hSat
  | cons hd tl ih =>
    rcases hd with ⟨lim, cands⟩
    unfold parSATPortfolio at hSat
    cases hRes : goThreadSearch interp F lim cands with
    | sat w =>
      simp only [hRes, SolverVerdict.sat.injEq] at hSat
      subst hSat
      exact goThreadSearch_sound heb interp F lim cands w hRes
    | unsat =>
      simp only [hRes] at hSat
      exact ih hSat
    | unknown =>
      simp only [hRes] at hSat
      exact ih hSat

/-- **parSAT never proves unsatisfiability** (`main.tex:388-390`): `parSATPortfolio` never
outputs `.unsat`. -/
theorem parSATPortfolio_never_unsat
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity)
    (threads : List (ℕ × List (Var → IEEE754 eb sb))) :
    parSATPortfolio interp F threads ≠ .unsat := by
  induction threads with
  | nil => simp [parSATPortfolio]
  | cons hd tl ih =>
    rcases hd with ⟨lim, cands⟩
    unfold parSATPortfolio
    cases goThreadSearch interp F lim cands
    · simp
    · exact ih
    · exact ih

/-- If any thread encounters a satisfying assignment within its evaluation limit,
`parSATPortfolio` is guaranteed to return `.sat z` for some satisfying assignment `z`. -/
theorem parSATPortfolio_sat_of_thread_finds (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity)
    (threads : List (ℕ × List (Var → IEEE754 eb sb)))
    (hHit : ∃ t ∈ threads, ∃ x ∈ t.2.take t.1, Satisfies interp F x) :
    ∃ z, parSATPortfolio interp F threads = .sat z ∧ Satisfies interp F z := by
  induction threads with
  | nil =>
    obtain ⟨_, hMem, _⟩ := hHit
    cases hMem
  | cons hd tl ih =>
    rcases hd with ⟨lim, cands⟩
    unfold parSATPortfolio
    cases hRes : goThreadSearch interp F lim cands with
    | sat w =>
      exact ⟨w, rfl, (goThreadSearch_sound heb interp F lim cands w hRes).2.1⟩
    | unsat =>
      unfold goThreadSearch at hRes
      cases hF : (cands.take lim).find? (fun x ↦ objectiveNat interp F x == 0) with
      | none => simp [hF] at hRes
      | some _ => simp [hF] at hRes
    | unknown =>
      obtain ⟨t, htMem, x, hxTake, hxSat⟩ := hHit
      rcases List.mem_cons.mp htMem with rfl | htTail
      · exfalso
        have hZeroNat : objectiveNat interp F x = 0 :=
          (objectiveNat_eq_zero_iff interp F x).mpr
            (objective_eq_zero_of_satisfies heb interp F x hxSat)
        unfold goThreadSearch at hRes
        cases hFind : (cands.take lim).find? (fun y ↦ objectiveNat interp F y == 0) with
        | some w => simp [hFind] at hRes
        | none =>
          have hNe := List.find?_eq_none.mp hFind x hxTake
          exact hNe (by simp [hZeroNat])
      · exact ih ⟨t, htTail, x, hxTake, hxSat⟩

/-- **Incompleteness witness** (`main.tex:383-390`): on the satisfiable `Float64` formula
`x == 1.0`, a portfolio thread that only evaluates `+0.0` returns `.unknown`. -/
theorem parSATPortfolio_incomplete_witness :
    let F : BoolExpr 11 53 Unit Empty Empty.elim := .comp .eq (.var ()) (.const one)
    IsSatisfiable emptyInterp F ∧
    parSATPortfolio emptyInterp F [(1, [fun _ ↦ posZero])] = .unknown := by
  have hSat : Satisfies emptyInterp
      (.comp .eq (.var ()) (.const one) : BoolExpr 11 53 Unit Empty Empty.elim)
      (fun _ ↦ one) := by
    rw [satisfies_iff, evalBool_comp, evalFP_var, evalFP_const, evalComp_eq]
    exact fpEq_refl_of_not_isNaN (isNaN_one (eb := 11) (sb := 53) (by omega))
  have hNotZero : fpEq (posZero : Float64) one = false := by
    rw [Bool.eq_false_iff, ne_eq, fpEq_iff_toEReal (by omega)]
    intro ⟨_, _, hER⟩
    rw [toEReal_posZero (by omega), toEReal_of_isFinite (isFinite_one (by omega)),
      toRat_one (by omega)] at hER
    simp at hER
  have hPosNat : objectiveNat emptyInterp
      (.comp .eq (.var ()) (.const one) : BoolExpr 11 53 Unit Empty Empty.elim)
      (fun _ ↦ posZero) ≠ 0 := by
    intro h0
    have hZ := (objectiveNat_eq_zero_iff _ _ _).mp h0
    have hS := satisfies_of_objective_eq_zero (by omega) _ _ _ hZ
    rw [satisfies_iff] at hS
    simp [hNotZero] at hS
  refine ⟨(isSatisfiable_iff _ _).mpr ⟨fun _ ↦ one, hSat⟩, ?_⟩
  simp [parSATPortfolio, goThreadSearch, hPosNat]

end Portfolio

/-! ### Combining parSAT with a complete SMT solver (`main.tex:849-856`) -/

/-- Theoretical concurrent combination of parSAT with a complete SMT solver (`main.tex:849-856`):
returns `.sat` if either solver locates a satisfying assignment, and falls back to the SMT
solver's `.unsat`/`.unknown` verdict when parSAT exits with `.unknown`. -/
def combineParSATWithSMT {α : Type*} (parSATRes smtRes : SolverVerdict α) : SolverVerdict α :=
  match parSATRes with
  | .sat z => .sat z
  | .unknown => smtRes
  | .unsat => smtRes

/-- SAT soundness of the parSAT + SMT combination (`main.tex:851-856`). -/
theorem combineParSATWithSMT_sound_sat {α : Type*} {P : α → Prop}
    {parSATRes smtRes : SolverVerdict α}
    (hPar : ∀ z, parSATRes = .sat z → P z)
    (hSMT : ∀ z, smtRes = .sat z → P z)
    {z : α} (hComb : combineParSATWithSMT parSATRes smtRes = .sat z) :
    P z := by
  cases parSATRes with
  | sat w =>
    simp only [combineParSATWithSMT, SolverVerdict.sat.injEq] at hComb
    subst hComb
    exact hPar w rfl
  | unknown =>
    exact hSMT z hComb
  | unsat =>
    exact hSMT z hComb

/-- UNSAT soundness of the parSAT + SMT combination (`main.tex:854-856`). -/
theorem combineParSATWithSMT_sound_unsat {α : Type*} {P : α → Prop}
    {parSATRes smtRes : SolverVerdict α}
    (hSMT : smtRes = .unsat → ¬∃ x, P x)
    (hComb : combineParSATWithSMT parSATRes smtRes = .unsat) :
    ¬∃ x, P x := by
  cases parSATRes with
  | sat _ => simp [combineParSATWithSMT] at hComb
  | unknown => exact hSMT hComb
  | unsat => exact hSMT hComb

/-- Completeness preservation (`main.tex:854-856`): whenever the SMT solver terminates without
timing out (`smtRes ≠ .unknown`), the combined solver decides satisfiability soundly. -/
theorem combineParSATWithSMT_complete_of_smt_decides {α : Type*} {P : α → Prop}
    {parSATRes smtRes : SolverVerdict α}
    (hPar : ∀ z, parSATRes = .sat z → P z)
    (hSMTSat : ∀ z, smtRes = .sat z → P z)
    (hSMTUnsat : smtRes = .unsat → ¬∃ x, P x)
    (hTerm : smtRes ≠ .unknown) :
    (∃ z, combineParSATWithSMT parSATRes smtRes = .sat z ∧ P z) ∨
      (combineParSATWithSMT parSATRes smtRes = .unsat ∧ ¬∃ x, P x) := by
  cases parSATRes with
  | sat w => exact Or.inl ⟨w, rfl, hPar w rfl⟩
  | unknown =>
    cases smtRes with
    | sat w => exact Or.inl ⟨w, rfl, hSMTSat w rfl⟩
    | unsat => exact Or.inr ⟨rfl, hSMTUnsat rfl⟩
    | unknown => exact absurd rfl hTerm
  | unsat =>
    cases smtRes with
    | sat w => exact Or.inl ⟨w, rfl, hSMTSat w rfl⟩
    | unsat => exact Or.inr ⟨rfl, hSMTUnsat rfl⟩
    | unknown => exact absurd rfl hTerm

/-- Solving SMT timeouts (`main.tex:852, 898-900`): if the SMT solver times out (`unknown`)
while parSAT finds a witness `z`, the combined solver returns `.sat z`. -/
theorem combineParSATWithSMT_solves_smt_timeout {α : Type*} (z : α) :
    combineParSATWithSMT (.sat z) .unknown = .sat z := by rfl

/-! ### Exemplary Execution of parSAT — Listing 1 and `ExP(1)` (`main.tex:509-564`) -/

/-- Listing 1 constant `a := -1.0` (`#xbf800000` in binary32, `main.tex:536`). -/
def exA : Float32 := ofBits32 0xbf800000#32

/-- Listing 1 constant `x_s := 2.0` (`#x40000000` in binary32, `main.tex:537`). -/
def exXs : Float32 := ofBits32 0x40000000#32

/-- Listing 1 constant `y_s := -2.0` (`#xc0000000` in binary32, `main.tex:538`). -/
def exYs : Float32 := ofBits32 0xc0000000#32

/-- Listing 1 constant `max_y := -2.0` (`#xc0000000` in binary32, `main.tex:539`). -/
def exMaxY : Float32 := ofBits32 0xc0000000#32

/-- Binary32 value `-6.0` (`#xc0c00000`), equal to `t(0.0)`. -/
def exNegSix : Float32 := ofBits32 0xc0c00000#32

/-- Binary32 value `4.0` (`#x40800000`), intermediate `(0.0 + 2.0)^2`. -/
def exFour : Float32 := ofBits32 0x40800000#32

/-- Binary32 value `-4.0` (`#xc0800000`), intermediate `-1.0 * 4.0`. -/
def exNegFour : Float32 := ofBits32 0xc0800000#32

/-- Listing 1 expression `x2_1 := fp.add RNE x x_s` (`main.tex:540`). -/
def exX21 : FPExpr 8 24 Unit Empty Empty.elim :=
  .binOp .add (.var ()) (.const exXs)

/-- Listing 1 expression `x2_2 := fp.mul RNE x2_1 x2_1` (`main.tex:541`). -/
def exX22 : FPExpr 8 24 Unit Empty Empty.elim :=
  .binOp .mul exX21 exX21

/-- Listing 1 expression `x2_3 := fp.mul RNE a x2_2` (`main.tex:542`). -/
def exX23 : FPExpr 8 24 Unit Empty Empty.elim :=
  .binOp .mul (.const exA) exX22

/-- Listing 1 expression `t(x) = x2_4 := fp.add RNE x2_3 y_s` (`main.tex:513, 543`). -/
def exT : FPExpr 8 24 Unit Empty Empty.elim :=
  .binOp .add exX23 (.const exYs)

/-- Listing 1 constraint **ExP(1)**: `(assert (fp.geq x2_4 max_y))` (`main.tex:517, 545`). -/
def exFormula : BoolExpr 8 24 Unit Empty Empty.elim :=
  .comp .ge exT (.const exMaxY)

private theorem exFloat32_fields (b : BitVec 32) (s : Bool) (e m : ℕ)
    (hs : decide (b.toNat / 2 ^ 31 = 1) = s)
    (he : (b.toNat / 2 ^ 23) % 2 ^ 8 = e)
    (hm : b.toNat % 2 ^ 23 = m) :
    (ofBits32 b).sign = s ∧ (ofBits32 b).exp.toNat = e ∧ (ofBits32 b).sig.toNat = m := by
  obtain ⟨h1, h2, h3⟩ := ofBits32_fields b
  refine ⟨h1.trans hs, ?_, ?_⟩
  · rw [h2, BitVec.toNat_ofNat]; exact he
  · rw [h3, BitVec.toNat_ofNat]; exact hm

private theorem exFloat32_toRat_normal (f : Float32) (s : Bool) (e m : ℕ) (hePos : e ≠ 0)
    (hs : f.sign = s) (he : f.exp.toNat = e) (hm : f.sig.toNat = m) :
    f.toRat = (if s then -1 else 1) *
      (((2 ^ 23 + m : ℕ) : ℚ) * (2 : ℚ) ^ ((e : ℤ) - 127 - 23)) := by
  have hb8 : bias 8 = 127 := by rw [bias_eq]; norm_num
  rw [toRat_eq_if, hs, magRat_of_exp_ne_zero (by rw [he]; exact hePos), he, hm, hb8]
  cases s <;> simp

/-- `#xbf800000` decodes to `-1.0` in IEEE-754 binary32 (`main.tex:536`). -/
theorem exA_toRat : exA.toRat = -1 ∧ exA.isFinite = true ∧ exA.isZero = false := by
  have ⟨hs, he, hm⟩ := exFloat32_fields 0xbf800000#32 true 127 0 rfl rfl rfl
  have hRat : exA.toRat = -1 := by
    rw [exFloat32_toRat_normal exA true 127 0 (by omega) hs he hm]; norm_num
  have hFin : exA.isFinite = true :=
    (isFinite_iff_toNat exA).mpr (by unfold exA; rw [he]; norm_num)
  have hNZ : exA.isZero = false := by
    rw [Bool.eq_false_iff, ne_eq, isZero_iff_toNat]; intro ⟨h0, _⟩; unfold exA at h0; omega
  exact ⟨hRat, hFin, hNZ⟩

/-- `#x40000000` decodes to `+2.0` in IEEE-754 binary32 (`main.tex:537`). -/
theorem exXs_toRat : exXs.toRat = 2 ∧ exXs.isFinite = true ∧ exXs.isZero = false := by
  have ⟨hs, he, hm⟩ := exFloat32_fields 0x40000000#32 false 128 0 rfl rfl rfl
  have hRat : exXs.toRat = 2 := by
    rw [exFloat32_toRat_normal exXs false 128 0 (by omega) hs he hm]; norm_num
  have hFin : exXs.isFinite = true :=
    (isFinite_iff_toNat exXs).mpr (by unfold exXs; rw [he]; norm_num)
  have hNZ : exXs.isZero = false := by
    rw [Bool.eq_false_iff, ne_eq, isZero_iff_toNat]; intro ⟨h0, _⟩; unfold exXs at h0; omega
  exact ⟨hRat, hFin, hNZ⟩

/-- `#xc0000000` decodes to `-2.0` in IEEE-754 binary32 (`main.tex:538-539`). -/
theorem exYs_toRat : exYs.toRat = -2 ∧ exYs.isFinite = true ∧ exYs.isZero = false := by
  have ⟨hs, he, hm⟩ := exFloat32_fields 0xc0000000#32 true 128 0 rfl rfl rfl
  have hRat : exYs.toRat = -2 := by
    rw [exFloat32_toRat_normal exYs true 128 0 (by omega) hs he hm]; norm_num
  have hFin : exYs.isFinite = true :=
    (isFinite_iff_toNat exYs).mpr (by unfold exYs; rw [he]; norm_num)
  have hNZ : exYs.isZero = false := by
    rw [Bool.eq_false_iff, ne_eq, isZero_iff_toNat]; intro ⟨h0, _⟩; unfold exYs at h0; omega
  exact ⟨hRat, hFin, hNZ⟩

private theorem exFour_toRat :
    exFour.toRat = 4 ∧ exFour.isFinite = true ∧ exFour.isZero = false := by
  have ⟨hs, he, hm⟩ := exFloat32_fields 0x40800000#32 false 129 0 rfl rfl rfl
  have hRat : exFour.toRat = 4 := by
    rw [exFloat32_toRat_normal exFour false 129 0 (by omega) hs he hm]; norm_num
  have hFin : exFour.isFinite = true :=
    (isFinite_iff_toNat exFour).mpr (by unfold exFour; rw [he]; norm_num)
  have hNZ : exFour.isZero = false := by
    rw [Bool.eq_false_iff, ne_eq, isZero_iff_toNat]; intro ⟨h0, _⟩; unfold exFour at h0; omega
  exact ⟨hRat, hFin, hNZ⟩

private theorem exNegFour_toRat :
    exNegFour.toRat = -4 ∧ exNegFour.isFinite = true ∧ exNegFour.isZero = false := by
  have ⟨hs, he, hm⟩ := exFloat32_fields 0xc0800000#32 true 129 0 rfl rfl rfl
  have hRat : exNegFour.toRat = -4 := by
    rw [exFloat32_toRat_normal exNegFour true 129 0 (by omega) hs he hm]; norm_num
  have hFin : exNegFour.isFinite = true :=
    (isFinite_iff_toNat exNegFour).mpr (by unfold exNegFour; rw [he]; norm_num)
  have hNZ : exNegFour.isZero = false := by
    rw [Bool.eq_false_iff, ne_eq, isZero_iff_toNat]; intro ⟨h0, _⟩; unfold exNegFour at h0; omega
  exact ⟨hRat, hFin, hNZ⟩

/-- `#xc0c00000` decodes to `-6.0` in IEEE-754 binary32. -/
theorem exNegSix_toRat :
    exNegSix.toRat = -6 ∧ exNegSix.isFinite = true ∧ exNegSix.isZero = false := by
  have ⟨hs, he, hm⟩ := exFloat32_fields 0xc0c00000#32 true 129 (2 ^ 22) rfl rfl rfl
  have hRat : exNegSix.toRat = -6 := by
    rw [exFloat32_toRat_normal exNegSix true 129 (2 ^ 22) (by omega) hs he hm]; norm_num
  have hFin : exNegSix.isFinite = true :=
    (isFinite_iff_toNat exNegSix).mpr (by unfold exNegSix; rw [he]; norm_num)
  have hNZ : exNegSix.isZero = false := by
    rw [Bool.eq_false_iff, ne_eq, isZero_iff_toNat]; intro ⟨h0, _⟩; unfold exNegSix at h0; omega
  exact ⟨hRat, hFin, hNZ⟩

/-- At `x = -2.0`, Listing 1 evaluates `t(-2.0) = -2.0` (`main.tex:560`). -/
theorem exT_at_negTwo : evalFP emptyInterp (fun _ ↦ exYs) exT = exYs := by
  have ⟨_, hAFin, _⟩ := exA_toRat
  have ⟨hXsRat, hXsFin, _⟩ := exXs_toRat
  have ⟨hYsRat, hYsFin, hYsNZ⟩ := exYs_toRat
  have hZFin : (posZero : Float32).isFinite = true := by
    rw [← zero_false_eq_posZero]; exact isFinite_zero (by omega) false
  have hNZFin : (negZero : Float32).isFinite = true := by
    rw [← zero_true_eq_negZero]; exact isFinite_zero (by omega) true
  have hZRat : (posZero : Float32).toRat = 0 := by
    rw [← zero_false_eq_posZero]; exact toRat_zero false
  have hNZRat : (negZero : Float32).toRat = 0 := by
    rw [← zero_true_eq_negZero]; exact toRat_zero true
  have h1 : fpAdd exYs exXs = posZero := by
    rw [fpAdd_of_isFinite hYsFin hXsFin, hYsRat, hXsRat]
    simp only [hYsNZ, Bool.false_and, Bool.false_eq_true, ↓reduceIte, neg_add_cancel, roundRNE_zero]
    exact zero_false_eq_posZero
  have h2 : fpMul (posZero : Float32) posZero = posZero := by
    rw [fpMul_of_isFinite hZFin hZFin, hZRat, zero_mul, sign_posZero, Bool.xor_self, roundRNE_zero]
    exact zero_false_eq_posZero
  have h3 : fpMul exA posZero = negZero := by
    have hAs : exA.sign = true := (exFloat32_fields 0xbf800000#32 true 127 0 rfl rfl rfl).1
    rw [fpMul_of_isFinite hAFin hZFin, hZRat, mul_zero, hAs, sign_posZero, Bool.xor_false,
      roundRNE_zero]
    exact zero_true_eq_negZero
  have h4 : fpAdd negZero exYs = exYs := by
    rw [fpAdd_of_isFinite hNZFin hYsFin, hNZRat, zero_add]
    exact roundRNE_toRat_of_finite (by omega) (by omega) _ hYsFin hYsNZ
  unfold exT exX23 exX22 exX21
  simp only [evalFP_binOp, evalFP_var, evalFP_const, evalArith_add, evalArith_mul]
  rw [h1, h2, h3, h4]

/-- **Section 4.3 (`main.tex:558-563`)**: `x = -2.0` satisfies **ExP(1)**, yields objective
`G(-2.0) = 0`, and witnesses satisfiability of Listing 1 (`lst:smt-equation`). -/
theorem exFormula_satisfied_at_negTwo :
    Satisfies emptyInterp exFormula (fun _ ↦ exYs) ∧
    objective emptyInterp exFormula (fun _ ↦ exYs) = 0 ∧
    IsSatisfiable emptyInterp exFormula := by
  have hYsNaN : exYs.isNaN = false := ((isFinite_iff exYs).mp exYs_toRat.2.1).1
  have hSat : Satisfies emptyInterp exFormula (fun _ ↦ exYs) := by
    rw [satisfies_iff]
    unfold exFormula
    rw [evalBool_comp, exT_at_negTwo, evalFP_const, evalComp_ge]
    have hEqMax : exMaxY = exYs := rfl
    rw [hEqMax]
    exact fpGe_of_fpEq (fpEq_refl_of_not_isNaN hYsNaN)
  have hObj : objective emptyInterp exFormula (fun _ ↦ exYs) = 0 :=
    objective_eq_zero_of_satisfies (by omega) _ _ _ hSat
  exact ⟨hSat, hObj, (isSatisfiable_iff _ _).mpr ⟨fun _ ↦ exYs, hSat⟩⟩

/-- At `x = +0.0`, Listing 1 evaluates `t(0.0) = -6.0`. -/
theorem exT_at_posZero : evalFP emptyInterp (fun _ ↦ posZero) exT = exNegSix := by
  have ⟨hARat, hAFin, _⟩ := exA_toRat
  have ⟨hXsRat, hXsFin, hXsNZ⟩ := exXs_toRat
  have ⟨hYsRat, hYsFin, _⟩ := exYs_toRat
  have ⟨h4Rat, h4Fin, h4NZ⟩ := exFour_toRat
  have ⟨hN4Rat, hN4Fin, hN4NZ⟩ := exNegFour_toRat
  have ⟨hN6Rat, hN6Fin, hN6NZ⟩ := exNegSix_toRat
  have hZFin : (posZero : Float32).isFinite = true := by
    rw [← zero_false_eq_posZero]; exact isFinite_zero (by omega) false
  have hZRat : (posZero : Float32).toRat = 0 := by
    rw [← zero_false_eq_posZero]; exact toRat_zero false
  have h1 : fpAdd posZero exXs = exXs := by
    rw [fpAdd_of_isFinite hZFin hXsFin, hZRat, zero_add]
    exact roundRNE_toRat_of_finite (by omega) (by omega) _ hXsFin hXsNZ
  have h2 : fpMul exXs exXs = exFour := by
    rw [fpMul_of_isFinite hXsFin hXsFin, hXsRat]
    have hEq : (2 : ℚ) * 2 = exFour.toRat := by rw [h4Rat]; norm_num
    rw [hEq]
    exact roundRNE_toRat_of_finite (by omega) (by omega) _ h4Fin h4NZ
  have h3 : fpMul exA exFour = exNegFour := by
    rw [fpMul_of_isFinite hAFin h4Fin, hARat, h4Rat]
    have hEq : (-1 : ℚ) * 4 = exNegFour.toRat := by rw [hN4Rat]; norm_num
    rw [hEq]
    exact roundRNE_toRat_of_finite (by omega) (by omega) _ hN4Fin hN4NZ
  have h4 : fpAdd exNegFour exYs = exNegSix := by
    rw [fpAdd_of_isFinite hN4Fin hYsFin, hN4Rat, hYsRat]
    have hEq : (-4 : ℚ) + (-2) = exNegSix.toRat := by rw [hN6Rat]; norm_num
    rw [hEq]
    exact roundRNE_toRat_of_finite (by omega) (by omega) _ hN6Fin hN6NZ
  unfold exT exX23 exX22 exX21
  simp only [evalFP_binOp, evalFP_var, evalFP_const, evalArith_add, evalArith_mul]
  rw [h1, h2, h3, h4]

/-- Negative witness on Listing 1: at `x = +0.0`, `t(0.0) = -6.0 < -2.0`, so `ExP(1)` is
falsified and `G(0.0) > 0`. -/
theorem exFormula_not_satisfied_at_posZero :
    ¬Satisfies emptyInterp exFormula (fun _ ↦ posZero) ∧
    0 < objective emptyInterp exFormula (fun _ ↦ posZero) := by
  have hNotSat : ¬Satisfies emptyInterp exFormula (fun _ ↦ posZero) := by
    intro hSat
    rw [satisfies_iff] at hSat
    unfold exFormula at hSat
    rw [evalBool_comp, exT_at_posZero, evalFP_const, evalComp_ge, fpGe_eq_fpLe,
      fpLe_iff_toEReal (by omega)] at hSat
    obtain ⟨_, _, hLe⟩ := hSat
    have hEqMax : exMaxY = exYs := rfl
    rw [hEqMax, toEReal_of_isFinite exYs_toRat.2.1, toEReal_of_isFinite exNegSix_toRat.2.1,
      exYs_toRat.1, exNegSix_toRat.1, EReal.coe_le_coe_iff] at hLe
    norm_num at hLe
  have hNonneg := objective_nonneg emptyInterp exFormula (fun _ ↦ posZero)
  have hNeZero : objective emptyInterp exFormula (fun _ ↦ posZero) ≠ 0 :=
    fun h0 ↦ hNotSat (satisfies_of_objective_eq_zero (by omega) _ _ _ h0)
  exact ⟨hNotSat, lt_of_le_of_ne hNonneg hNeZero.symm⟩

/-! ### Full-language joint non-vacuity witness -/

/-- Unconditional non-degenerate witness exercising every construct of `L_{FP-SMT}`
(`const`, `var`, `binOp`, user-defined `app`, `ite`, `not`, `and`, `or`, `comp`) on `Float64`,
exhibiting both a zero root (`Satisfies` ∧ `G = 0`) and a falsifying point (`¬Satisfies` ∧
`G > 0`). -/
theorem fullLanguage_nonvacuity_witness :
    let interp : ∀ _ : Unit, (Fin 1 → Float64) → Float64 :=
      fun _ args ↦ fpAdd (args 0) one
    let cond : BoolExpr 11 53 (Fin 2) Unit (fun _ ↦ 1) :=
      .not (.comp .lt (.var 0) (.var 1))
    let expr : FPExpr 11 53 (Fin 2) Unit (fun _ ↦ 1) :=
      .ite cond (.app () (fun _ ↦ .var 0)) (.binOp .sub (.var 1) (.const one))
    let F : BoolExpr 11 53 (Fin 2) Unit (fun _ ↦ 1) :=
      .and cond (.or (.comp .eq expr (.const one)) (.comp .gt (.var 0) (.const one)))
    let envSat : Fin 2 → Float64 := fun i ↦ if i = 0 then posZero else qNaN
    let envUnsat : Fin 2 → Float64 := fun i ↦ if i = 0 then posZero else one
    Satisfies interp F envSat ∧ objective interp F envSat = 0 ∧
    ¬Satisfies interp F envUnsat ∧ 0 < objective interp F envUnsat := by
  let interp : ∀ _ : Unit, (Fin 1 → Float64) → Float64 :=
    fun _ args ↦ fpAdd (args 0) one
  let cond : BoolExpr 11 53 (Fin 2) Unit (fun _ ↦ 1) :=
    .not (.comp .lt (.var 0) (.var 1))
  let expr : FPExpr 11 53 (Fin 2) Unit (fun _ ↦ 1) :=
    .ite cond (.app () (fun _ ↦ .var 0)) (.binOp .sub (.var 1) (.const one))
  let F : BoolExpr 11 53 (Fin 2) Unit (fun _ ↦ 1) :=
    .and cond (.or (.comp .eq expr (.const one)) (.comp .gt (.var 0) (.const one)))
  let envSat : Fin 2 → Float64 := fun i ↦ if i = 0 then posZero else qNaN
  let envUnsat : Fin 2 → Float64 := fun i ↦ if i = 0 then posZero else one
  have hQNaN : (qNaN : Float64).isNaN = true := isNaN_qNaN (by omega)
  have hLtNaN : fpLt (posZero : Float64) qNaN = false := fpLt_eq_false_of_isNaN (Or.inr hQNaN)
  have hZFin64 : (posZero : Float64).isFinite = true := by
    rw [← zero_false_eq_posZero]; exact isFinite_zero (by omega) false
  have hAdd01 : fpAdd (posZero : Float64) one = one := by
    rw [fpAdd_of_isFinite hZFin64 (isFinite_one (by omega))]
    have hZ : (posZero : Float64).toRat = 0 := by
      rw [← zero_false_eq_posZero]; exact toRat_zero false
    have hOneNZ : (one : Float64).isZero = false :=
      not_isZero_of_isGeOne (by omega) (isGeOne_one (by omega))
    rw [hZ, zero_add]
    exact roundRNE_toRat_of_finite (by omega) (by omega) _ (isFinite_one (by omega)) hOneNZ
  have hSat : Satisfies interp F envSat := by
    rw [satisfies_iff]
    change evalBool interp envSat (.and cond (.or (.comp .eq expr (.const one))
      (.comp .gt (.var 0) (.const one)))) = true
    have hCondSat : evalBool interp envSat cond = true := by
      simp [cond, envSat, hLtNaN]
    have hExprSat : evalFP interp envSat expr = one := by
      simp [expr, hCondSat, interp, envSat, hAdd01]
    rw [evalBool_and, hCondSat, Bool.true_and, evalBool_or, evalBool_comp, hExprSat, evalFP_const,
      evalComp_eq, fpEq_refl_of_not_isNaN (isNaN_one (by omega)), Bool.true_or]
  have hObjSat : objective interp F envSat = 0 :=
    objective_eq_zero_of_satisfies (by omega) interp F envSat hSat
  have hLt01 : fpLt (posZero : Float64) one = true := by
    rw [fpLt_iff_toEReal (by omega)]
    refine ⟨isNaN_posZero, isNaN_one (by omega), ?_⟩
    rw [toEReal_posZero (by omega), toEReal_of_isFinite (isFinite_one (by omega)),
      toRat_one (by omega)]
    have h0 : ((0 : ℝ) : EReal) = 0 := EReal.coe_zero
    rw [← h0, EReal.coe_lt_coe_iff]
    norm_num
  have hUnsat : ¬Satisfies interp F envUnsat := by
    intro h
    rw [satisfies_iff] at h
    have hCondF : evalBool interp envUnsat cond = false := by
      simp [cond, envUnsat, hLt01]
    have hFDef : F = .and cond (.or (.comp .eq expr (.const one))
        (.comp .gt (.var 0) (.const one))) := rfl
    rw [hFDef, evalBool_and, hCondF] at h
    simp at h
  have hObjPos : 0 < objective interp F envUnsat := by
    have h0 := objective_nonneg interp F envUnsat
    have hNe : objective interp F envUnsat ≠ 0 :=
      fun heq ↦ hUnsat (satisfies_of_objective_eq_zero (by omega) interp F envUnsat heq)
    exact lt_of_le_of_ne h0 hNe.symm
  exact ⟨hSat, hObjSat, hUnsat, hObjPos⟩

end Papers.arxiv_2509_16237
