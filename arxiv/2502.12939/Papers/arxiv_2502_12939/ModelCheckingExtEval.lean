module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingExtCall
public import Papers.arxiv_2502_12939.ModelCheckingExtCmp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural-Recursion `K`-TM Evaluator for Fixed `FO(O, F)` Formulas (`ModelCheckingExtEval`)

This module defines the structural-recursion `KTMProg` evaluator `evalExtProg` for any fixed
`FO(O, F)` formula `φ` given polynomial-space built-in `K`-TMs `subM`, and proves its exact
correctness and space bound (`runs_evalExtProg`) in support of Repairs 1 and 2 to Section 3
Corollary 1 (`main.tex:1245-1248`) of `arXiv:2502.12939`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ExtFormulaEval

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {τ σ : RelVocab} {O : Set RelOp}

/-- Number of `rVal` registers needed by `evalExtProg` on `φ`. -/
@[expose] def FOExtFormula.regDepth : FOExtFormula τ σ O → ℕ
  | .eqVar _ _ => 1
  | .neqVar _ _ => 1
  | .relAtom _ _ => 1
  | .negRelAtom _ _ => 1
  | .builtInAtom _ _ => 1
  | .negBuiltInAtom _ _ => 1
  | .and φ ψ => max φ.regDepth (ψ.regDepth + 1)
  | .or φ ψ => max φ.regDepth (ψ.regDepth + 1)
  | .exists_ _ φ => φ.regDepth + 1
  | .forall_ _ φ => φ.regDepth + 1
  | .cmp _ _ φ ψ => max φ.regDepth (ψ.regDepth + 1)

theorem FOExtFormula.regDepth_pos (φ : FOExtFormula τ σ O) : 1 ≤ φ.regDepth := by
  induction φ <;> simp [FOExtFormula.regDepth]

/-- Maximum quantifier nesting depth of `φ`. -/
@[expose] def FOExtFormula.quantDepth : FOExtFormula τ σ O → ℕ
  | .eqVar _ _ => 0
  | .neqVar _ _ => 0
  | .relAtom _ _ => 0
  | .negRelAtom _ _ => 0
  | .builtInAtom _ _ => 0
  | .negBuiltInAtom _ _ => 0
  | .and φ ψ => max φ.quantDepth ψ.quantDepth
  | .or φ ψ => max φ.quantDepth ψ.quantDepth
  | .exists_ _ φ => φ.quantDepth + 1
  | .forall_ _ φ => φ.quantDepth + 1
  | .cmp _ _ φ ψ => max φ.quantDepth ψ.quantDepth

/-- Maximum built-in relation arity occurring inside `φ`. -/
@[expose] def FOExtFormula.maxBuiltInArity : FOExtFormula τ σ O → ℕ
  | .eqVar _ _ => 0
  | .neqVar _ _ => 0
  | .relAtom _ _ => 0
  | .negRelAtom _ _ => 0
  | .builtInAtom P _ => σ.arity P
  | .negBuiltInAtom P _ => σ.arity P
  | .and φ ψ => max φ.maxBuiltInArity ψ.maxBuiltInArity
  | .or φ ψ => max φ.maxBuiltInArity ψ.maxBuiltInArity
  | .exists_ _ φ => φ.maxBuiltInArity
  | .forall_ _ φ => φ.maxBuiltInArity
  | .cmp _ _ φ ψ => max φ.maxBuiltInArity ψ.maxBuiltInArity

/-- Rightmost-wins 1-based slot index lookup in a static binder stack `env : List ℕ`. -/
@[expose] def findSlot : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | y :: rest, x =>
    match findSlot rest x with
    | some k => some (k + 1)
    | none => if y = x then some 1 else none

theorem findSlot_le_length : ∀ (env : List ℕ) (x k : ℕ),
    findSlot env x = some k → 1 ≤ k ∧ k ≤ env.length
  | [], _, _, h => by cases h
  | y :: rest, x, k, h => by
    simp only [findSlot] at h
    cases hr : findSlot rest x with
    | some k' =>
      rw [hr] at h
      have h1 := Option.some.inj h
      have hle := findSlot_le_length rest x k' hr
      simp; omega
    | none =>
      rw [hr] at h
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, Option.some.injEq] at h
        simp; omega
      · simp [hyx] at h

theorem findSlot_snoc (env : List ℕ) (z x : ℕ) :
    findSlot (env ++ [z]) x = if x = z then some (env.length + 1) else findSlot env x := by
  induction env with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add, findSlot]
    by_cases hxz : x = z
    · subst hxz; simp
    · have hzx : z ≠ x := fun h => hxz h.symm
      simp [hxz, hzx]
  | cons y rest ih =>
    simp only [List.cons_append, List.length_cons, findSlot, ih]
    by_cases hxz : x = z
    · simp [hxz]
    · simp [hxz]

/-- Partial variable assignment `ℕ → Option (Fin m)` represented by static binder stack `env` and
active unary slot values `vals` (`env.length = vals.length`, every `v ∈ vals` satisfies `v < m`). -/
def envAssign (m : ℕ) (env vals : List ℕ) (x : ℕ) : Option (Fin m) :=
  match findSlot env x with
  | none => none
  | some k =>
    if h : slotVal m vals k < m then some ⟨slotVal m vals k, h⟩ else none

theorem envAssign_nil (m : ℕ) : envAssign m [] [] = fun _ => none := by
  funext x; simp [envAssign, findSlot]

theorem envAssign_snoc {m : ℕ} {env vals : List ℕ} (hlen : env.length = vals.length)
    (z : ℕ) (a : Fin m) :
    envAssign m (env ++ [z]) (vals ++ [a.val]) =
      Function.update (envAssign m env vals) z (some a) := by
  funext x
  dsimp only [envAssign]
  rw [findSlot_snoc]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, Function.update_self, slotVal_succ, List.getD_eq_getElem?_getD]
    have hget : (vals ++ [a.val])[env.length]?.getD 0 = a.val := by
      rw [hlen, List.getElem?_append_right (le_refl _)]
      simp
    simp [hget, a.isLt]
  · simp only [hxz, ↓reduceIte, Function.update_of_ne hxz]
    cases hf : findSlot env x with
    | none => simp [envAssign, hf]
    | some k =>
      have hk := findSlot_le_length env x k hf
      cases k with
      | zero => omega
      | succ k' =>
        have hget : (vals ++ [a.val])[k']?.getD 0 = vals[k']?.getD 0 := by
          rw [List.getElem?_append_left (by omega)]
        simp [envAssign, hf, List.getD_eq_getElem?_getD, hget]

/-- Prefix sum / product over `Fin m` for quantifier loops. -/
private def extQAcc (isForall : Bool) {m : ℕ} (f : Fin m → K) (k : ℕ) : K :=
  if isForall then
    ∏ j ∈ Finset.range k, if h : j < m then f ⟨j, h⟩ else 1
  else
    ∑ j ∈ Finset.range k, if h : j < m then f ⟨j, h⟩ else 0

private theorem extQAcc_zero (isForall : Bool) {m : ℕ} (f : Fin m → K) :
    extQAcc isForall f 0 = if isForall then 1 else 0 := by
  cases isForall <;> simp [extQAcc]

private theorem extQAcc_succ (isForall : Bool) {m : ℕ} (f : Fin m → K) (a : Fin m) :
    extQAcc isForall f (a.val + 1) =
      if isForall then extQAcc isForall f a.val * f a else extQAcc isForall f a.val + f a := by
  cases isForall <;> simp [extQAcc, Finset.sum_range_succ, Finset.prod_range_succ, a.isLt]

private theorem extQAcc_full (isForall : Bool) {m : ℕ} (f : Fin m → K) :
    extQAcc isForall f m = if isForall then ∏ a : Fin m, f a else ∑ a : Fin m, f a := by
  cases isForall with
  | false =>
    simp only [extQAcc, Bool.false_eq_true, ↓reduceIte]
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then f ⟨j, h⟩ else 0) m]
    exact Finset.sum_congr rfl fun a _ => by simp [a.isLt]
  | true =>
    simp only [extQAcc, ↓reduceIte]
    rw [← Fin.prod_univ_eq_prod_range (fun j => if h : j < m then f ⟨j, h⟩ else 1) m]
    exact Finset.prod_congr rfl fun a _ => by simp [a.isLt]

/-- Structural-recursion `KTMProg` evaluating fixed `φ : FOExtFormula τ σ O` into register
`rVal regIdx`, preserving `ExtTape` and all lower registers `rVal j` (`j < regIdx`). -/
def evalExtProg {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}
    (τ : RelVocab) (hO : bo.AllowsSet O) :
    (φ : FOExtFormula τ σ O) → (env : List ℕ) → (regIdx : ℕ) →
    (regIdx + φ.regDepth ≤ D) → ExtProg σ subM D
  | .eqVar x y, env, regIdx, hD =>
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    match findSlot env x, findSlot env y with
    | some k₁, some k₂ =>
      (cmpSlotsNeq env.length k₁ k₂).seq <|
      (KTMProg.move rDef .left).seq <|
      KTMProg.iteCell rDef (extIsSym .uMark2)
        ((KTMProg.writeSym rDef .blank .right).seq (extWriteRegConst (rVal regIdx hr0) 0))
        ((KTMProg.move rDef .right).seq (extWriteRegConst (rVal regIdx hr0) 1))
    | _, _ => extWriteRegConst (rVal regIdx hr0) 0
  | .neqVar x y, env, regIdx, hD =>
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    match findSlot env x, findSlot env y with
    | some k₁, some k₂ =>
      (cmpSlotsNeq env.length k₁ k₂).seq <|
      (KTMProg.move rDef .left).seq <|
      KTMProg.iteCell rDef (extIsSym .uMark2)
        ((KTMProg.writeSym rDef .blank .right).seq (extWriteRegConst (rVal regIdx hr0) 1))
        ((KTMProg.move rDef .right).seq (extWriteRegConst (rVal regIdx hr0) 0))
    | _, _ => extWriteRegConst (rVal regIdx hr0) 0
  | .relAtom R vs, env, regIdx, hD =>
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    if h : ∀ i, (findSlot env (vs i)).isSome then
      let argSlots : Fin (τ.arity R) → ℕ := fun i => (findSlot env (vs i)).get (h i)
      (computeLiteralIndexProg τ env.length R true argSlots).seq <|
      readInputAtScratch.seq <|
      extCopyReg rSave (rVal regIdx hr0)
    else extWriteRegConst (rVal regIdx hr0) 0
  | .negRelAtom R vs, env, regIdx, hD =>
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    if h : ∀ i, (findSlot env (vs i)).isSome then
      let argSlots : Fin (τ.arity R) → ℕ := fun i => (findSlot env (vs i)).get (h i)
      (computeLiteralIndexProg τ env.length R false argSlots).seq <|
      readInputAtScratch.seq <|
      extCopyReg rSave (rVal regIdx hr0)
    else extWriteRegConst (rVal regIdx hr0) 0
  | .builtInAtom P vs, env, regIdx, hD =>
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    if h : ∀ i, (findSlot env (vs i)).isSome then
      let argSlots : Fin (σ.arity P) → ℕ := fun i => (findSlot env (vs i)).get (h i)
      callBuiltIn (P, true) env.length (List.ofFn argSlots) (rVal regIdx hr0)
    else extWriteRegConst (rVal regIdx hr0) 0
  | .negBuiltInAtom P vs, env, regIdx, hD =>
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    if h : ∀ i, (findSlot env (vs i)).isSome then
      let argSlots : Fin (σ.arity P) → ℕ := fun i => (findSlot env (vs i)).get (h i)
      callBuiltIn (P, false) env.length (List.ofFn argSlots) (rVal regIdx hr0)
    else extWriteRegConst (rVal regIdx hr0) 0
  | .and φ₁ φ₂, env, regIdx, hD =>
    have h1 : regIdx + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have h2 : (regIdx + 1) + φ₂.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₂.regDepth_pos; omega
    (evalExtProg τ hO φ₁ env regIdx h1).seq <|
    (evalExtProg τ hO φ₂ env (regIdx + 1) h2).seq <|
    extBinArithReg .mul (rVal regIdx hr0) (rVal (regIdx + 1) hr1)
  | .or φ₁ φ₂, env, regIdx, hD =>
    have h1 : regIdx + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have h2 : (regIdx + 1) + φ₂.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₂.regDepth_pos; omega
    (evalExtProg τ hO φ₁ env regIdx h1).seq <|
    (evalExtProg τ hO φ₂ env (regIdx + 1) h2).seq <|
    extBinArithReg .add (rVal regIdx hr0) (rVal (regIdx + 1) hr1)
  | .cmp op hop φ₁ φ₂, env, regIdx, hD =>
    have h1 : regIdx + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have h2 : (regIdx + 1) + φ₂.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₂.regDepth_pos; omega
    (evalExtProg τ hO φ₁ env regIdx h1).seq <|
    (evalExtProg τ hO φ₂ env (regIdx + 1) h2).seq <|
    extBinCmpReg op (hO op hop) (rVal regIdx hr0) (rVal (regIdx + 1) hr1)
  | .exists_ x φ₁, env, regIdx, hD =>
    have h1 : (regIdx + 1) + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₁.regDepth_pos; omega
    (extWriteRegConst (rVal regIdx hr0) 0).seq <|
    pushZeroSlot.seq <|
    (cmpSlotsNeq (env.length + 1) (env.length + 1) 0).seq <|
    (KTMProg.move rDef .left).seq <|
    (KTMProg.whileCell rDef (extIsSym .uMark2) <|
      (KTMProg.writeSym rDef .blank .right).seq <|
      (evalExtProg τ hO φ₁ (env ++ [x]) (regIdx + 1) h1).seq <|
      (extBinArithReg .add (rVal regIdx hr0) (rVal (regIdx + 1) hr1)).seq <|
      incLastSlot.seq <|
      (cmpSlotsNeq (env.length + 1) (env.length + 1) 0).seq <|
      KTMProg.move rDef .left).seq <|
    (KTMProg.move rDef .right).seq <|
    popLastSlot
  | .forall_ x φ₁, env, regIdx, hD =>
    have h1 : (regIdx + 1) + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₁.regDepth_pos; omega
    (extWriteRegConst (rVal regIdx hr0) 1).seq <|
    pushZeroSlot.seq <|
    (cmpSlotsNeq (env.length + 1) (env.length + 1) 0).seq <|
    (KTMProg.move rDef .left).seq <|
    (KTMProg.whileCell rDef (extIsSym .uMark2) <|
      (KTMProg.writeSym rDef .blank .right).seq <|
      (evalExtProg τ hO φ₁ (env ++ [x]) (regIdx + 1) h1).seq <|
      (extBinArithReg .mul (rVal regIdx hr0) (rVal (regIdx + 1) hr1)).seq <|
      incLastSlot.seq <|
      (cmpSlotsNeq (env.length + 1) (env.length + 1) 0).seq <|
      KTMProg.move rDef .left).seq <|
    (KTMProg.move rDef .right).seq <|
    popLastSlot

/-- Uniform space upper bound right of `wEnd` needed by `evalExtProg` on `φ` at domain size `m`
with built-in space bound `Ssub`. -/
@[expose] def evalExtHiBound (τ : RelVocab) (φ : FOExtFormula τ σ O) (m Ssub : ℕ) : ℕ :=
  (φ.quantDepth + 1) * (m + 1) + 4 * encLength τ m + 2 * Ssub +
    2 * ((φ.maxBuiltInArity + 1) * (m + 1)) + 16

theorem evalExtHiBound_eq (τ : RelVocab) (φ : FOExtFormula τ σ O) (m Ssub : ℕ) :
    evalExtHiBound τ φ m Ssub =
      (φ.quantDepth + 1) * (m + 1) + 4 * encLength τ m + 2 * Ssub +
        2 * ((φ.maxBuiltInArity + 1) * (m + 1)) + 16 := rfl

theorem runs_evalExtProg {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}
    (hO : bo.AllowsSet O) (ρ : BuiltInInterp σ K) (subS : ℕ → ℕ)
    (hSub : ∀ (p : Fin σ.numRels × Bool) (m : ℕ) (a : Fin (σ.arity p.1) → Fin m),
      ∃ t : ℕ, (subM p).HaltsWith (encodeArbInput K m a) [ρ m ⟨p.1, p.2, a⟩] t ∧
        (subM p).spaceUsed (encodeArbInput K m a) t ≤ subS m)
    {m : ℕ} (hm : 0 < m) (π : KInterp τ (Fin m) K)
    (φ : FOExtFormula τ σ O) :
    ∀ (env vals : List ℕ) (hLen : env.length = vals.length) (hVals : ∀ v ∈ vals, v < m)
      (regIdx : ℕ) (hD : regIdx + φ.regDepth ≤ D)
      (regs : ExtReg σ subM D → K) (T : ℤ → ExtSym σ subM ⊕ K)
      (hT : ExtTape (encodeInterpFin τ π) m vals T),
      let wEnd := extWEnd (σ := σ) (subM := subM) (encodeInterpFin τ π) m vals
      let hi := wEnd + (evalExtHiBound τ φ m (subS m) : ℤ)
      ∃ (regsFin : ExtReg σ subM D → K) (t : ℕ),
        regsFin (rVal regIdx (by have := φ.regDepth_pos; omega)) =
          φ.evalOpt bo π ρ (envAssign m env vals) ∧
        (∀ k : ℕ, (hk : k < regIdx) →
          regsFin (rVal k (by have := φ.regDepth_pos; omega)) =
            regs (rVal k (by have := φ.regDepth_pos; omega))) ∧
        (evalExtProg (subM := subM) (D := D) τ hO φ env regIdx hD).Runs
          regs T wEnd regsFin T wEnd (-1) hi t := by
  induction φ with
  | eqVar x y =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.eqVar x y) m (subS m) : ℤ)
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    have hwGt := hT.wEnd_gt_inEnd
    cases hfx : findSlot env x with
    | none =>
      obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
      refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
        hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
      · rw [Function.update_self]; simp [envAssign, hfx]
      · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
    | some k₁ =>
      cases hfy : findSlot env y with
      | none =>
        obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
        refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
          hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
        · rw [Function.update_self]; simp [envAssign, hfx, hfy]
        · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
      | some k₂ =>
        have hk₁ := findSlot_le_length env x k₁ hfx
        have hk₂ := findSlot_le_length env y k₂ hfy
        have hv₁ : slotVal m vals k₁ < m := by
          cases k₁ with
          | zero => omega
          | succ k₁' =>
            simp only [slotVal_succ, List.getD_eq_getElem?_getD]
            have hlt : k₁' < vals.length := by omega
            simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hVals _ (List.getElem_mem hlt)
        have hv₂ : slotVal m vals k₂ < m := by
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            simp only [slotVal_succ, List.getD_eq_getElem?_getD]
            have hlt : k₂' < vals.length := by omega
            simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hVals _ (List.getElem_mem hlt)
        obtain ⟨tC, hC⟩ := runs_cmpSlotsNeq (D := D) hT regs k₁ k₂ (by omega) (by omega)
        rw [← hLen] at hC
        have hhiGe : wEnd + (slotVal m vals k₁ : ℤ) + (slotVal m vals k₂ : ℤ) + 3 ≤ hi := by
          dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
          omega
        have hC' := hC.mono_band (lo' := -1) (hi' := hi) (by omega) hhiGe
        set resSym : ExtSym σ subM :=
          if slotVal m vals k₁ ≠ slotVal m vals k₂ then .uMark2 else .blank
        have hMv := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .left regs
          (Function.update T (wEnd + 1) (.inl resSym)) wEnd).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
        simp only [KTMShift.delta_left] at hMv
        have hValEq : (FOExtFormula.eqVar (τ := τ) (σ := σ) (O := O) x y).evalOpt bo π ρ
            (envAssign m env vals) = if slotVal m vals k₁ = slotVal m vals k₂ then 1 else 0 := by
          simp only [FOExtFormula.evalOpt_eqVar, envAssign, hfx, hfy, hv₁, hv₂, ↓reduceDIte]
          by_cases he : slotVal m vals k₁ = slotVal m vals k₂
          · simp [he]
          · have hfin : (⟨slotVal m vals k₁, hv₁⟩ : Fin m) ≠ ⟨slotVal m vals k₂, hv₂⟩ :=
              fun h => he (congrArg Fin.val h)
            simp [he, hfin]
        by_cases hne : slotVal m vals k₁ ≠ slotVal m vals k₂
        · have hres : resSym = .uMark2 := by simp [resSym, hne]
          have hRest : Function.update (Function.update T (wEnd + 1) (.inl resSym)) (wEnd + 1)
              (.inl .blank) = T := by
            funext i; by_cases hi' : i = wEnd + 1
            · subst hi'; rw [Function.update_self, hT.hgt_wEnd _ (by omega)]
            · rw [Function.update_of_ne hi', Function.update_of_ne hi']
          have hWB := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regs
            (Function.update T (wEnd + 1) (.inl resSym)) (wEnd + 1)).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_right, hRest, show wEnd + 1 + -1 = wEnd by omega] at hWB
          obtain ⟨tW, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
          refine ⟨Function.update regs (rVal regIdx hr0) 0, _, ?_, fun k hk => ?_,
            hC'.seq (hMv.seq ((KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) _ _
              (by rw [Function.update_self, hres]; simp)
              (hWB.seq (hW.mono_band (le_refl _) (by omega)))).mono_band
              (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)))⟩
          · rw [Function.update_self, hValEq]; simp [hne]
          · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
        · have heq : slotVal m vals k₁ = slotVal m vals k₂ := not_not.mp hne
          have hres : resSym = .blank := by simp [resSym, hne]
          have hTEq : Function.update T (wEnd + 1) (.inl resSym) = T := by
            funext i; by_cases hi' : i = wEnd + 1
            · subst hi'; rw [Function.update_self, hres, hT.hgt_wEnd _ (by omega)]
            · rw [Function.update_of_ne hi']
          have hMB := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) .right regs
            (Function.update T (wEnd + 1) (.inl resSym)) (wEnd + 1)).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_right, hTEq, show wEnd + 1 + -1 = wEnd by omega] at hMB
          rw [hTEq] at hC' hMv
          obtain ⟨tW, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 1
          refine ⟨Function.update regs (rVal regIdx hr0) 1, _, ?_, fun k hk => ?_,
            hC'.seq (hMv.seq ((KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) _ _
              (by rw [hT.hgt_wEnd _ (by omega)]; simp)
              (hMB.seq (hW.mono_band (le_refl _) (by omega)))).mono_band
              (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)))⟩
          · rw [Function.update_self, hValEq]; simp [heq]
          · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
  | neqVar x y =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.neqVar x y) m (subS m) : ℤ)
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    have hwGt := hT.wEnd_gt_inEnd
    cases hfx : findSlot env x with
    | none =>
      obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
      refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
        hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
      · rw [Function.update_self]; simp [envAssign, hfx]
      · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
    | some k₁ =>
      cases hfy : findSlot env y with
      | none =>
        obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
        refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
          hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
        · rw [Function.update_self]; simp [envAssign, hfx, hfy]
        · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
      | some k₂ =>
        have hk₁ := findSlot_le_length env x k₁ hfx
        have hk₂ := findSlot_le_length env y k₂ hfy
        have hv₁ : slotVal m vals k₁ < m := by
          cases k₁ with
          | zero => omega
          | succ k₁' =>
            simp only [slotVal_succ, List.getD_eq_getElem?_getD]
            have hlt : k₁' < vals.length := by omega
            simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hVals _ (List.getElem_mem hlt)
        have hv₂ : slotVal m vals k₂ < m := by
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            simp only [slotVal_succ, List.getD_eq_getElem?_getD]
            have hlt : k₂' < vals.length := by omega
            simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hVals _ (List.getElem_mem hlt)
        obtain ⟨tC, hC⟩ := runs_cmpSlotsNeq (D := D) hT regs k₁ k₂ (by omega) (by omega)
        rw [← hLen] at hC
        have hhiGe : wEnd + (slotVal m vals k₁ : ℤ) + (slotVal m vals k₂ : ℤ) + 3 ≤ hi := by
          dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
          omega
        have hC' := hC.mono_band (lo' := -1) (hi' := hi) (by omega) hhiGe
        set resSym : ExtSym σ subM :=
          if slotVal m vals k₁ ≠ slotVal m vals k₂ then .uMark2 else .blank
        have hMv := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .left regs
          (Function.update T (wEnd + 1) (.inl resSym)) wEnd).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
        simp only [KTMShift.delta_left] at hMv
        have hValEq : (FOExtFormula.neqVar (τ := τ) (σ := σ) (O := O) x y).evalOpt bo π ρ
            (envAssign m env vals) = if slotVal m vals k₁ ≠ slotVal m vals k₂ then 1 else 0 := by
          simp only [FOExtFormula.evalOpt_neqVar, envAssign, hfx, hfy, hv₁, hv₂, ↓reduceDIte]
          by_cases he : slotVal m vals k₁ = slotVal m vals k₂
          · simp [he]
          · have hfin : (⟨slotVal m vals k₁, hv₁⟩ : Fin m) ≠ ⟨slotVal m vals k₂, hv₂⟩ :=
              fun h => he (congrArg Fin.val h)
            simp [he, hfin]
        by_cases hne : slotVal m vals k₁ ≠ slotVal m vals k₂
        · have hres : resSym = .uMark2 := by simp [resSym, hne]
          have hRest : Function.update (Function.update T (wEnd + 1) (.inl resSym)) (wEnd + 1)
              (.inl .blank) = T := by
            funext i; by_cases hi' : i = wEnd + 1
            · subst hi'; rw [Function.update_self, hT.hgt_wEnd _ (by omega)]
            · rw [Function.update_of_ne hi', Function.update_of_ne hi']
          have hWB := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regs
            (Function.update T (wEnd + 1) (.inl resSym)) (wEnd + 1)).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_right, hRest, show wEnd + 1 + -1 = wEnd by omega] at hWB
          obtain ⟨tW, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 1
          refine ⟨Function.update regs (rVal regIdx hr0) 1, _, ?_, fun k hk => ?_,
            hC'.seq (hMv.seq ((KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) _ _
              (by rw [Function.update_self, hres]; simp)
              (hWB.seq (hW.mono_band (le_refl _) (by omega)))).mono_band
              (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)))⟩
          · rw [Function.update_self, hValEq]; simp [hne]
          · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
        · have heq : slotVal m vals k₁ = slotVal m vals k₂ := not_not.mp hne
          have hres : resSym = .blank := by simp [resSym, hne]
          have hTEq : Function.update T (wEnd + 1) (.inl resSym) = T := by
            funext i; by_cases hi' : i = wEnd + 1
            · subst hi'; rw [Function.update_self, hres, hT.hgt_wEnd _ (by omega)]
            · rw [Function.update_of_ne hi']
          have hMB := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) .right regs
            (Function.update T (wEnd + 1) (.inl resSym)) (wEnd + 1)).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_right, hTEq, show wEnd + 1 + -1 = wEnd by omega] at hMB
          rw [hTEq] at hC' hMv
          obtain ⟨tW, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
          refine ⟨Function.update regs (rVal regIdx hr0) 0, _, ?_, fun k hk => ?_,
            hC'.seq (hMv.seq ((KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) _ _
              (by rw [hT.hgt_wEnd _ (by omega)]; simp)
              (hMB.seq (hW.mono_band (le_refl _) (by omega)))).mono_band
              (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)))⟩
          · rw [Function.update_self, hValEq]; simp [heq]
          · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
  | relAtom R vs =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.relAtom R vs) m (subS m) : ℤ)
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    split_ifs with hall
    · set argSlots : Fin (τ.arity R) → ℕ := fun i => (findSlot env (vs i)).get (hall i)
      have hLe : ∀ i, argSlots i ≤ vals.length := fun i =>
        (findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm).2.trans (by omega)
      have hLtM : ∀ i, slotVal m vals (argSlots i) < m := fun i => by
        have hk := findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm
        cases hkEq : (findSlot env (vs i)).get (hall i) with
        | zero => omega
        | succ k' =>
          simp only [argSlots, hkEq, slotVal_succ, List.getD_eq_getElem?_getD]
          have hlt : k' < vals.length := by omega
          simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hVals _ (List.getElem_mem hlt)
      set args : Fin (τ.arity R) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hLtM i⟩
      set idx := literalIndex τ m ⟨R, true, args⟩
      have hidxLt : idx < xs.length := by
        rw [encodeInterpFin_length]; exact literalIndex_lt_encLength τ hm _
      obtain ⟨tI, hI⟩ := runs_computeLiteralIndexProg (D := D) hT regs τ R true argSlots hLe hLtM
      rw [← hLen] at hI
      have hI' := hI.mono_band (lo' := -1) (hi' := hi) (by omega)
        (by dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
            omega)
      obtain ⟨tR, hR⟩ := runs_readInputAtScratch (D := D) hT regs hidxLt
      have hR' := hR.mono_band (lo' := -1) (hi' := hi) (le_refl _) (by
        have : idx < encLength τ m := literalIndex_lt_encLength τ hm _
        dsimp only [hi, evalExtHiBound]; omega)
      obtain ⟨tCp, hCp⟩ := runs_extCopyReg (D := D) hT (Function.update regs rSave (xs[idx]'hidxLt))
        rSave (rVal regIdx hr0)
      have hCp' := hCp.mono_band (lo' := -1) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
      have hAllOpt : ∀ i, (envAssign m env vals (vs i)).isSome = true := fun i => by
        dsimp only [envAssign]; rw [← Option.some_get (hall i)]
        have := hLtM i; dsimp only [argSlots] at this; simp [this]
      have hGetOpt : (fun i => (envAssign m env vals (vs i)).get (hAllOpt i)) = args := by
        funext i; apply Fin.ext
        have hk : findSlot env (vs i) = some (argSlots i) := (Option.some_get (hall i)).symm
        simp only [envAssign, args, hk, hLtM i, ↓reduceDIte, Option.get_some]
      refine ⟨Function.update (Function.update regs rSave (xs[idx]'hidxLt)) (rVal regIdx hr0)
          (Function.update regs rSave (xs[idx]'hidxLt) rSave), _, ?_, fun k hk => ?_,
        hI'.seq (hR'.seq hCp')⟩
      · rw [Function.update_self, Function.update_self,
          getElem_encodeInterpFin_literalIndex τ hm π ⟨R, true, args⟩]
        simp only [FOExtFormula.evalOpt_relAtom, hAllOpt, implies_true, ↓reduceDIte, hGetOpt]
      · rw [Function.update_of_ne (by intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
          Function.update_of_ne (by
            intro h; have h1 : k + 2 = 1 % (D + 2) := congrArg Fin.val (Sum.inl.inj h)
            rw [Nat.mod_eq_of_lt (by omega)] at h1; omega)]
    · have hNotOpt : ¬ ∀ i, (envAssign m env vals (vs i)).isSome = true := fun h => hall fun i => by
        have hi' := h i
        dsimp only [envAssign] at hi'
        cases hf : findSlot env (vs i) with
        | none => simp [hf] at hi'
        | some _ => rfl
      obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
      refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
        hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
      · rw [Function.update_self]
        simp only [FOExtFormula.evalOpt_relAtom, hNotOpt, ↓reduceDIte]
      · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
  | negRelAtom R vs =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.negRelAtom R vs) m (subS m) : ℤ)
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    split_ifs with hall
    · set argSlots : Fin (τ.arity R) → ℕ := fun i => (findSlot env (vs i)).get (hall i)
      have hLe : ∀ i, argSlots i ≤ vals.length := fun i =>
        (findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm).2.trans (by omega)
      have hLtM : ∀ i, slotVal m vals (argSlots i) < m := fun i => by
        have hk := findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm
        cases hkEq : (findSlot env (vs i)).get (hall i) with
        | zero => omega
        | succ k' =>
          simp only [argSlots, hkEq, slotVal_succ, List.getD_eq_getElem?_getD]
          have hlt : k' < vals.length := by omega
          simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hVals _ (List.getElem_mem hlt)
      set args : Fin (τ.arity R) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hLtM i⟩
      set idx := literalIndex τ m ⟨R, false, args⟩
      have hidxLt : idx < xs.length := by
        rw [encodeInterpFin_length]; exact literalIndex_lt_encLength τ hm _
      obtain ⟨tI, hI⟩ := runs_computeLiteralIndexProg (D := D) hT regs τ R false argSlots hLe hLtM
      rw [← hLen] at hI
      have hI' := hI.mono_band (lo' := -1) (hi' := hi) (by omega)
        (by dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
            omega)
      obtain ⟨tR, hR⟩ := runs_readInputAtScratch (D := D) hT regs hidxLt
      have hR' := hR.mono_band (lo' := -1) (hi' := hi) (le_refl _) (by
        have : idx < encLength τ m := literalIndex_lt_encLength τ hm _
        dsimp only [hi, evalExtHiBound]; omega)
      obtain ⟨tCp, hCp⟩ := runs_extCopyReg (D := D) hT (Function.update regs rSave (xs[idx]'hidxLt))
        rSave (rVal regIdx hr0)
      have hCp' := hCp.mono_band (lo' := -1) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
      have hAllOpt : ∀ i, (envAssign m env vals (vs i)).isSome = true := fun i => by
        dsimp only [envAssign]; rw [← Option.some_get (hall i)]
        have := hLtM i; dsimp only [argSlots] at this; simp [this]
      have hGetOpt : (fun i => (envAssign m env vals (vs i)).get (hAllOpt i)) = args := by
        funext i; apply Fin.ext
        have hk : findSlot env (vs i) = some (argSlots i) := (Option.some_get (hall i)).symm
        simp only [envAssign, args, hk, hLtM i, ↓reduceDIte, Option.get_some]
      refine ⟨Function.update (Function.update regs rSave (xs[idx]'hidxLt)) (rVal regIdx hr0)
          (Function.update regs rSave (xs[idx]'hidxLt) rSave), _, ?_, fun k hk => ?_,
        hI'.seq (hR'.seq hCp')⟩
      · rw [Function.update_self, Function.update_self,
          getElem_encodeInterpFin_literalIndex τ hm π ⟨R, false, args⟩]
        simp only [FOExtFormula.evalOpt_negRelAtom, hAllOpt, implies_true, ↓reduceDIte, hGetOpt]
      · rw [Function.update_of_ne (by intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
          Function.update_of_ne (by
            intro h; have h1 : k + 2 = 1 % (D + 2) := congrArg Fin.val (Sum.inl.inj h)
            rw [Nat.mod_eq_of_lt (by omega)] at h1; omega)]
    · have hNotOpt : ¬ ∀ i, (envAssign m env vals (vs i)).isSome = true := fun h => hall fun i => by
        have hi' := h i
        dsimp only [envAssign] at hi'
        cases hf : findSlot env (vs i) with
        | none => simp [hf] at hi'
        | some _ => rfl
      obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
      refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
        hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
      · rw [Function.update_self]
        simp only [FOExtFormula.evalOpt_negRelAtom, hNotOpt, ↓reduceDIte]
      · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
  | builtInAtom P vs =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.builtInAtom P vs) m (subS m) : ℤ)
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    split_ifs with hall
    · set argSlots : Fin (σ.arity P) → ℕ := fun i => (findSlot env (vs i)).get (hall i)
      have hLe : ∀ i, argSlots i ≤ vals.length := fun i =>
        (findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm).2.trans (by omega)
      have hLtM : ∀ i, slotVal m vals (argSlots i) < m := fun i => by
        have hk := findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm
        cases hkEq : (findSlot env (vs i)).get (hall i) with
        | zero => omega
        | succ k' =>
          simp only [argSlots, hkEq, slotVal_succ, List.getD_eq_getElem?_getD]
          have hlt : k' < vals.length := by omega
          simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hVals _ (List.getElem_mem hlt)
      set args : Fin (σ.arity P) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hLtM i⟩
      obtain ⟨tSub, hHalt, hSp⟩ := hSub (P, true) m args
      obtain ⟨regsFin, tCall, hRes, hOther, hRun⟩ :=
        runs_callBuiltIn (D := D) hT regs (P, true) argSlots hLe hLtM (rVal regIdx hr0)
          (ρ m ⟨P, true, args⟩) tSub hHalt
      rw [← hLen] at hRun
      have hAllOpt : ∀ i, (envAssign m env vals (vs i)).isSome = true := fun i => by
        dsimp only [envAssign]; rw [← Option.some_get (hall i)]
        have := hLtM i; dsimp only [argSlots] at this; simp [this]
      have hGetOpt : (fun i => (envAssign m env vals (vs i)).get (hAllOpt i)) = args := by
        funext i; apply Fin.ext
        have hk : findSlot env (vs i) = some (argSlots i) := (Option.some_get (hall i)).symm
        simp only [envAssign, args, hk, hLtM i, ↓reduceDIte, Option.get_some]
      refine ⟨regsFin, tCall, ?_, fun k hk => hOther ⟨k + 2, by omega⟩ (by
          intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
        hRun.mono_band (le_refl _) (by
          dsimp only [args] at hSp
          have hAr : ((σ.arity P : ℤ) + 1) * ((m : ℤ) + 1) =
              (((σ.arity P + 1) * (m + 1) : ℕ) : ℤ) := by push_cast; rfl
          dsimp only [hi, evalExtHiBound, FOExtFormula.maxBuiltInArity]; omega)⟩
      rw [hRes]
      simp only [FOExtFormula.evalOpt_builtInAtom, hAllOpt, implies_true, ↓reduceDIte, hGetOpt]
    · have hNotOpt : ¬ ∀ i, (envAssign m env vals (vs i)).isSome = true := fun h => hall fun i => by
        have hi' := h i
        dsimp only [envAssign] at hi'
        cases hf : findSlot env (vs i) with
        | none => simp [hf] at hi'
        | some _ => rfl
      obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
      refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
        hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
      · rw [Function.update_self]; simp only [FOExtFormula.evalOpt_builtInAtom, hNotOpt,
        ↓reduceDIte]
      · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
  | negBuiltInAtom P vs =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.negBuiltInAtom P vs) m (subS m) : ℤ)
    have hr0 : regIdx < D := by simp [FOExtFormula.regDepth] at hD; omega
    split_ifs with hall
    · set argSlots : Fin (σ.arity P) → ℕ := fun i => (findSlot env (vs i)).get (hall i)
      have hLe : ∀ i, argSlots i ≤ vals.length := fun i =>
        (findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm).2.trans (by omega)
      have hLtM : ∀ i, slotVal m vals (argSlots i) < m := fun i => by
        have hk := findSlot_le_length env (vs i) _ (Option.some_get (hall i)).symm
        cases hkEq : (findSlot env (vs i)).get (hall i) with
        | zero => omega
        | succ k' =>
          simp only [argSlots, hkEq, slotVal_succ, List.getD_eq_getElem?_getD]
          have hlt : k' < vals.length := by omega
          simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hVals _ (List.getElem_mem hlt)
      set args : Fin (σ.arity P) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hLtM i⟩
      obtain ⟨tSub, hHalt, hSp⟩ := hSub (P, false) m args
      obtain ⟨regsFin, tCall, hRes, hOther, hRun⟩ :=
        runs_callBuiltIn (D := D) hT regs (P, false) argSlots hLe hLtM (rVal regIdx hr0)
          (ρ m ⟨P, false, args⟩) tSub hHalt
      rw [← hLen] at hRun
      have hAllOpt : ∀ i, (envAssign m env vals (vs i)).isSome = true := fun i => by
        dsimp only [envAssign]; rw [← Option.some_get (hall i)]
        have := hLtM i; dsimp only [argSlots] at this; simp [this]
      have hGetOpt : (fun i => (envAssign m env vals (vs i)).get (hAllOpt i)) = args := by
        funext i; apply Fin.ext
        have hk : findSlot env (vs i) = some (argSlots i) := (Option.some_get (hall i)).symm
        simp only [envAssign, args, hk, hLtM i, ↓reduceDIte, Option.get_some]
      refine ⟨regsFin, tCall, ?_, fun k hk => hOther ⟨k + 2, by omega⟩ (by
          intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
        hRun.mono_band (le_refl _) (by
          dsimp only [args] at hSp
          have hAr : ((σ.arity P : ℤ) + 1) * ((m : ℤ) + 1) =
              (((σ.arity P + 1) * (m + 1) : ℕ) : ℤ) := by push_cast; rfl
          dsimp only [hi, evalExtHiBound, FOExtFormula.maxBuiltInArity]; omega)⟩
      rw [hRes]
      simp only [FOExtFormula.evalOpt_negBuiltInAtom, hAllOpt, implies_true, ↓reduceDIte, hGetOpt]
    · have hNotOpt : ¬ ∀ i, (envAssign m env vals (vs i)).isSome = true := fun h => hall fun i => by
        have hi' := h i
        dsimp only [envAssign] at hi'
        cases hf : findSlot env (vs i) with
        | none => simp [hf] at hi'
        | some _ => rfl
      obtain ⟨t, hW⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
      refine ⟨Function.update regs (rVal regIdx hr0) 0, t, ?_, fun k hk => ?_,
        hW.mono_band (le_refl _) (by dsimp only [hi]; omega)⟩
      · rw [Function.update_self]
        simp only [FOExtFormula.evalOpt_negBuiltInAtom, hNotOpt, ↓reduceDIte]
      · rw [Function.update_of_ne]; intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
  | and φ₁ φ₂ ih1 ih2 =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    have hD1 : regIdx + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hD2 : (regIdx + 1) + φ₂.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₂.regDepth_pos; omega
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.and φ₁ φ₂) m (subS m) : ℤ)
    obtain ⟨regs1, t1, hv1, hpres1, hR1⟩ := ih1 env vals hLen hVals regIdx hD1 regs T hT
    obtain ⟨regs2, t2, hv2, hpres2, hR2⟩ := ih2 env vals hLen hVals (regIdx + 1) hD2 regs1 T hT
    obtain ⟨t3, hR3⟩ := runs_extBinArithReg (D := D) hT regs2 .mul (rVal regIdx hr0)
      (rVal (regIdx + 1) hr1)
    have hhi1 : evalExtHiBound τ φ₁ m (subS m) ≤ evalExtHiBound τ (.and φ₁ φ₂) m (subS m) := by
      dsimp only [evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      have hq : (φ₁.quantDepth + 1) * (m + 1) ≤ (max φ₁.quantDepth φ₂.quantDepth + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have ha : (φ₁.maxBuiltInArity + 1) * (m + 1) ≤
          (max φ₁.maxBuiltInArity φ₂.maxBuiltInArity + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hhi2 : evalExtHiBound τ φ₂ m (subS m) ≤ evalExtHiBound τ (.and φ₁ φ₂) m (subS m) := by
      dsimp only [evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      have hq : (φ₂.quantDepth + 1) * (m + 1) ≤ (max φ₁.quantDepth φ₂.quantDepth + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have ha : (φ₂.maxBuiltInArity + 1) * (m + 1) ≤
          (max φ₁.maxBuiltInArity φ₂.maxBuiltInArity + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨Function.update regs2 (rVal regIdx hr0)
        (KTMArithOp.mul.apply (regs2 (rVal regIdx hr0)) (regs2 (rVal (regIdx + 1) hr1))), _, ?_,
      fun k hk => ?_,
      (hR1.mono_band (le_refl _) (by dsimp only [hi]; omega)).seq
        ((hR2.mono_band (le_refl _) (by dsimp only [hi]; omega)).seq
          (hR3.mono_band (le_refl _) (by dsimp only [hi]; omega)))⟩
    · rw [Function.update_self, hpres2 regIdx (by omega), hv1, hv2]
      simp [FOExtFormula.evalOpt_and]
    · rw [Function.update_of_ne (by intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
        hpres2 k (by omega), hpres1 k hk]
  | or φ₁ φ₂ ih1 ih2 =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    have hD1 : regIdx + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hD2 : (regIdx + 1) + φ₂.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₂.regDepth_pos; omega
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.or φ₁ φ₂) m (subS m) : ℤ)
    obtain ⟨regs1, t1, hv1, hpres1, hR1⟩ := ih1 env vals hLen hVals regIdx hD1 regs T hT
    obtain ⟨regs2, t2, hv2, hpres2, hR2⟩ := ih2 env vals hLen hVals (regIdx + 1) hD2 regs1 T hT
    obtain ⟨t3, hR3⟩ := runs_extBinArithReg (D := D) hT regs2 .add (rVal regIdx hr0)
      (rVal (regIdx + 1) hr1)
    have hhi1 : evalExtHiBound τ φ₁ m (subS m) ≤ evalExtHiBound τ (.or φ₁ φ₂) m (subS m) := by
      dsimp only [evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      have hq : (φ₁.quantDepth + 1) * (m + 1) ≤ (max φ₁.quantDepth φ₂.quantDepth + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have ha : (φ₁.maxBuiltInArity + 1) * (m + 1) ≤
          (max φ₁.maxBuiltInArity φ₂.maxBuiltInArity + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hhi2 : evalExtHiBound τ φ₂ m (subS m) ≤ evalExtHiBound τ (.or φ₁ φ₂) m (subS m) := by
      dsimp only [evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      have hq : (φ₂.quantDepth + 1) * (m + 1) ≤ (max φ₁.quantDepth φ₂.quantDepth + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have ha : (φ₂.maxBuiltInArity + 1) * (m + 1) ≤
          (max φ₁.maxBuiltInArity φ₂.maxBuiltInArity + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨Function.update regs2 (rVal regIdx hr0)
        (KTMArithOp.add.apply (regs2 (rVal regIdx hr0)) (regs2 (rVal (regIdx + 1) hr1))), _, ?_,
      fun k hk => ?_,
      (hR1.mono_band (le_refl _) (by dsimp only [hi]; omega)).seq
        ((hR2.mono_band (le_refl _) (by dsimp only [hi]; omega)).seq
          (hR3.mono_band (le_refl _) (by dsimp only [hi]; omega)))⟩
    · rw [Function.update_self, hpres2 regIdx (by omega), hv1, hv2]
      simp [FOExtFormula.evalOpt_or]
    · rw [Function.update_of_ne (by intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
        hpres2 k (by omega), hpres1 k hk]
  | cmp op hop φ₁ φ₂ ih1 ih2 =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    have hD1 : regIdx + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hD2 : (regIdx + 1) + φ₂.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₂.regDepth_pos; omega
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.cmp op hop φ₁ φ₂) m (subS m) : ℤ)
    obtain ⟨regs1, t1, hv1, hpres1, hR1⟩ := ih1 env vals hLen hVals regIdx hD1 regs T hT
    obtain ⟨regs2, t2, hv2, hpres2, hR2⟩ := ih2 env vals hLen hVals (regIdx + 1) hD2 regs1 T hT
    obtain ⟨t3, hR3⟩ := runs_extBinCmpReg (D := D) hT regs2 op (hO op hop) (rVal regIdx hr0)
      (rVal (regIdx + 1) hr1)
    have hhi1 : evalExtHiBound τ φ₁ m (subS m) ≤
        evalExtHiBound τ (.cmp op hop φ₁ φ₂) m (subS m) := by
      dsimp only [evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      have hq : (φ₁.quantDepth + 1) * (m + 1) ≤ (max φ₁.quantDepth φ₂.quantDepth + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have ha : (φ₁.maxBuiltInArity + 1) * (m + 1) ≤
          (max φ₁.maxBuiltInArity φ₂.maxBuiltInArity + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hhi2 : evalExtHiBound τ φ₂ m (subS m) ≤
        evalExtHiBound τ (.cmp op hop φ₁ φ₂) m (subS m) := by
      dsimp only [evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      have hq : (φ₂.quantDepth + 1) * (m + 1) ≤ (max φ₁.quantDepth φ₂.quantDepth + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have ha : (φ₂.maxBuiltInArity + 1) * (m + 1) ≤
          (max φ₁.maxBuiltInArity φ₂.maxBuiltInArity + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨Function.update regs2 (rVal regIdx hr0)
        (bo.relChar op (regs2 (rVal regIdx hr0)) (regs2 (rVal (regIdx + 1) hr1))), _, ?_,
      fun k hk => ?_,
      (hR1.mono_band (le_refl _) (by dsimp only [hi]; omega)).seq
        ((hR2.mono_band (le_refl _) (by dsimp only [hi]; omega)).seq
          (hR3.mono_band (le_refl _) (by dsimp only [hi]; omega)))⟩
    · rw [Function.update_self, hpres2 regIdx (by omega), hv1, hv2, FOExtFormula.evalOpt_cmp]
    · rw [Function.update_of_ne (by intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
        hpres2 k (by omega), hpres1 k hk]
  | exists_ x φ₁ ih =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    have hD1 : (regIdx + 1) + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₁.regDepth_pos; omega
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.exists_ x φ₁) m (subS m) : ℤ)
    have hwGt := hT.wEnd_gt_inEnd
    have hHiSub : ∀ a : ℕ, a ≤ m →
        extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a]) +
          (evalExtHiBound τ φ₁ m (subS m) : ℤ) ≤ hi := fun a ha => by
      have hwA : extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a]) = wEnd + 1 + (a : ℤ) := by
        dsimp only [wEnd, extWEnd_eq]; rw [slotsList_append_singleton]; simp; omega
      have hStep : ((φ₁.quantDepth + 1) + 1) * (m + 1) =
        (φ₁.quantDepth + 1) * (m + 1) + (m + 1) := by
        ring
      dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      omega
    -- Step 1: init `rVal regIdx := 0`.
    obtain ⟨t0, hW0⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 0
    have hW0' := hW0.mono_band (lo' := -1) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
    set regs0 := Function.update regs (rVal regIdx hr0) 0
    -- Step 2: `pushZeroSlot`.
    obtain ⟨T0, hT0, hPush⟩ := runs_pushZeroSlot (D := D) hT regs0
    have hPush' := hPush.mono_band (lo' := -1) (hi' := hi) (by omega)
      (by dsimp only [hi, evalExtHiBound]; omega)
    have hw0 : extWEnd (σ := σ) (subM := subM) xs m (vals ++ [0]) = wEnd + 1 := by
      dsimp only [wEnd, extWEnd_eq]; rw [slotsList_append_singleton]; simp; omega
    -- Step 3: initial `cmpSlotsNeq (d + 1) (d + 1) 0; move .left`.
    have hSlotEq : ∀ (a : ℕ), slotVal m (vals ++ [a]) (vals.length + 1) = a := fun a => by
      simp [List.getD_eq_getElem?_getD]
    obtain ⟨tC0, hC0⟩ := runs_cmpSlotsNeq (D := D) hT0 regs0 (vals.length + 1) 0
      (by simp) (Nat.zero_le _)
    rw [List.length_append, List.length_singleton, hw0] at hC0
    have hC0' := hC0.mono_band (lo' := -1) (hi' := hi) (by omega) (by
      have h0 := hSlotEq 0
      have hqGe : 2 * (m + 1) ≤ (φ₁.quantDepth + 1 + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth] at *
      rw [h0]; simp only [slotVal_zero]; omega)
    have hRes0 : (if slotVal m (vals ++ [0]) (vals.length + 1) ≠ slotVal m (vals ++ [0]) 0
        then (ExtSym.uMark2 (σ := σ) (subM := subM)) else .blank) = .uMark2 := by
      rw [hSlotEq 0]; simp [Nat.ne_of_lt hm]
    rw [hRes0, ← hLen] at hC0'
    have hMv0 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs0
      (Function.update T0 (wEnd + 1 + 1) (.inl .uMark2)) (wEnd + 1)).mono_band
      (lo' := -1) (hi' := hi) (by simp; omega)
      (by dsimp only [hi, evalExtHiBound, KTMShift.delta_left]; omega)
    simp only [KTMShift.delta_left] at hMv0
    -- Step 4: inductive loop over `a = 0 .. m`!
    set f : Fin m → K :=
      fun a => φ₁.evalOpt bo π ρ (Function.update (envAssign m env vals) x (some a))
    let qBody : ExtProg σ subM D :=
      (KTMProg.writeSym rDef .blank .right).seq <|
      (evalExtProg τ hO φ₁ (env ++ [x]) (regIdx + 1) hD1).seq <|
      (extBinArithReg .add (rVal regIdx hr0) (rVal (regIdx + 1) hr1)).seq <|
      incLastSlot.seq <|
      (cmpSlotsNeq (env.length + 1) (env.length + 1) 0).seq <|
      KTMProg.move rDef .left
    have hQuantLoop : ∀ rem a : ℕ, a + rem = m →
        ∀ (regsA : ExtReg σ subM D → K) (TA : ℤ → ExtSym σ subM ⊕ K),
          ExtTape xs m (vals ++ [a]) TA →
          regsA (rVal regIdx hr0) = extQAcc false f a →
          (∀ k : ℕ, (hk : k < regIdx) →
            regsA (rVal k (by omega)) = regs (rVal k (by omega))) →
          let wA := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a])
          let markA : ExtSym σ subM := if a ≠ m then .uMark2 else .blank
          ∃ (regsF : ExtReg σ subM D → K) (TM : ℤ → ExtSym σ subM ⊕ K) (t : ℕ),
            ExtTape xs m (vals ++ [m]) TM ∧
            regsF (rVal regIdx hr0) = extQAcc false f m ∧
            (∀ k : ℕ, (hk : k < regIdx) →
              regsF (rVal k (by omega)) = regs (rVal k (by omega))) ∧
            (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) qBody).Runs
              regsA (Function.update TA (wA + 1) (.inl markA)) (wA + 1)
              regsF TM (extWEnd (σ := σ) (subM := subM) xs m (vals ++ [m]) + 1) (-1) hi t := by
      intro rem
      induction rem with
      | zero =>
        intro a ha regsA TA hTA hAcc hPres
        have ham : m = a := by omega
        subst ham
        dsimp only
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        set wM := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [m])
        have hUpdBl : Function.update TA (wM + 1) (.inl .blank) = TA := by
          funext i; by_cases hi' : i = wM + 1
          · subst hi'; rw [Function.update_self, hTA.hgt_wEnd _ (by omega)]
          · rw [Function.update_of_ne hi']
        rw [hUpdBl]
        exact ⟨regsA, TA, 1, hTA, hAcc, hPres,
          (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) qBody regsA TA (wM + 1)
            (by rw [hTA.hgt_wEnd _ (by omega)]; simp)).mono_band
            (lo' := -1) (hi' := hi) (by have := hTA.wEnd_gt_inEnd; omega)
            (by have := hHiSub m (le_refl m); dsimp only [evalExtHiBound] at this; omega)⟩
      | succ rem ihRem =>
        intro a ha regsA TA hTA hAcc hPres
        dsimp only
        have halt : a < m := by omega
        have hne : a ≠ m := by omega
        simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
        set wA := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a])
        have hwAGt := hTA.wEnd_gt_inEnd
        have hwABound := hHiSub a (by omega)
        have hRestA : Function.update (Function.update TA (wA + 1) (.inl .uMark2)) (wA + 1)
            (.inl .blank) = TA := by
          funext i; by_cases hi' : i = wA + 1
          · subst hi'; rw [Function.update_self, hTA.hgt_wEnd _ (by omega)]
          · rw [Function.update_of_ne hi', Function.update_of_ne hi']
        have hb1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regsA
          (Function.update TA (wA + 1) (.inl .uMark2)) (wA + 1)).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega)
          (by dsimp only [evalExtHiBound] at hwABound; simp; omega)
        simp only [KTMShift.delta_right, hRestA, show wA + 1 + -1 = wA by omega] at hb1
        -- Evaluate body `φ₁` under `(env ++ [x], vals ++ [a])`.
        obtain ⟨regs1, t1, hv1, hpres1, hBody1⟩ := ih (env ++ [x]) (vals ++ [a])
          (by simp [hLen]) (fun v hv => by
            rcases List.mem_append.mp hv with h | h
            · exact hVals v h
            · simp at h; omega) (regIdx + 1) hD1 regsA TA hTA
        have hBody1' := hBody1.mono_band (lo' := -1) (hi' := hi) (le_refl _) hwABound
        -- Add `rVal (regIdx + 1)` into `rVal regIdx`.
        obtain ⟨tAdd, hAdd⟩ := runs_extBinArithReg (D := D) hTA regs1 .add (rVal regIdx hr0)
          (rVal (regIdx + 1) hr1)
        have hAdd' := hAdd.mono_band (lo' := -1) (hi' := hi) (le_refl _)
          (by dsimp only [evalExtHiBound] at hwABound; omega)
        set regs2 := Function.update regs1 (rVal regIdx hr0)
          (KTMArithOp.add.apply (regs1 (rVal regIdx hr0)) (regs1 (rVal (regIdx + 1) hr1)))
        -- Increment last slot `a ↦ a + 1`.
        obtain ⟨TA1, hTA1, hInc⟩ := runs_incLastSlot (D := D) hTA regs2
        have hwA1 : extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a + 1]) = wA + 1 := by
          dsimp only [wA, extWEnd_eq]
          simp [slotsList_append_singleton, List.replicate_succ']
          omega
        have hInc' := hInc.mono_band (lo' := -1) (hi' := hi) (by omega)
          (by dsimp only [evalExtHiBound] at hwABound; omega)
        -- Compare new slot `a + 1` with `m`.
        obtain ⟨tC1, hC1⟩ := runs_cmpSlotsNeq (D := D) hTA1 regs2 (vals.length + 1) 0
          (by simp) (Nat.zero_le _)
        rw [List.length_append, List.length_singleton, hwA1] at hC1
        have hRes1 : (if slotVal m (vals ++ [a + 1]) (vals.length + 1) ≠
            slotVal m (vals ++ [a + 1]) 0 then (ExtSym.uMark2 (σ := σ) (subM :=
              subM)) else .blank) =
            if a + 1 ≠ m then .uMark2 else .blank := by
          rw [hSlotEq (a + 1)]; simp only [slotVal_zero]; rfl
        rw [hRes1] at hC1
        have hC1' := hC1.mono_band (lo' := -1) (hi' := hi) (by omega) (by
          have hHi1 := hHiSub (a + 1) (by omega)
          rw [hwA1] at hHi1
          have hS1 := hSlotEq (a + 1)
          have hq1 : m + 1 ≤ (φ₁.quantDepth + 1) * (m + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have ha1 : m + 1 ≤ (φ₁.maxBuiltInArity + 1) * (m + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          dsimp only [evalExtHiBound] at hHi1 ⊢
          rw [hS1]; simp only [slotVal_zero]; omega)
        rw [← hLen] at hC1'
        have hMv1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .left regs2
          (Function.update TA1 (wA + 1 + 1) (.inl (if a + 1 ≠ m then .uMark2 else .blank)))
          (wA + 1)).mono_band (lo' := -1) (hi' := hi) (by simp; omega) (by
            have hHi1 := hHiSub (a + 1) (by omega)
            rw [hwA1] at hHi1; dsimp only [evalExtHiBound] at hHi1; simp; omega)
        simp only [KTMShift.delta_left] at hMv1
        have hAccNext : regs2 (rVal regIdx hr0) = extQAcc false f (a + 1) := by
          dsimp only [regs2]
          rw [Function.update_self, hpres1 regIdx (by omega), hAcc, hv1]
          have hEqEnv : envAssign m (env ++ [x]) (vals ++ [a]) =
              Function.update (envAssign m env vals) x (some ⟨a, halt⟩) :=
            envAssign_snoc hLen x ⟨a, halt⟩
          rw [hEqEnv]
          simpa [f] using (extQAcc_succ false f ⟨a, halt⟩).symm
        have hPresNext : ∀ k : ℕ, (hk : k < regIdx) →
            regs2 (rVal k (by omega)) = regs (rVal k (by omega)) := fun k hk => by
          dsimp only [regs2]
          rw [Function.update_of_ne (by intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
            hpres1 k (by omega), hPres k hk]
        obtain ⟨regsF, TM, tRest, hTM, hAccF, hPresF, hRunRest⟩ :=
          ihRem (a + 1) (by omega) regs2 TA1 hTA1 hAccNext hPresNext
        rw [hwA1] at hRunRest
        have hBody := hb1.seq (hBody1'.seq (hAdd'.seq (hInc'.seq (hC1'.seq hMv1))))
        refine ⟨regsF, TM, _, hTM, hAccF, hPresF,
          (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) qBody
            (by rw [Function.update_self]; simp) hBody hRunRest).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega)
            (by dsimp only [evalExtHiBound] at hwABound; simp; omega)⟩
    obtain ⟨regsF, TM, tLoop, hTM, hAccF, hPresF, hRunLoop⟩ :=
      hQuantLoop m 0 (zero_add m) regs0 T0 hT0
        (by dsimp only [regs0]; rw [Function.update_self, extQAcc_zero]; rfl)
        (fun k hk => by
          dsimp only [regs0]; rw [Function.update_of_ne]; intro h
          have := Fin.mk.inj (Sum.inl.inj h); omega)
    simp only [Nat.ne_of_lt hm, ne_eq, not_false_eq_true, ↓reduceIte, hw0] at hRunLoop
    -- Step 5: move `.right` back to `wM`, then `popLastSlot` restoring exact `T`!
    set wM := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [m])
    have hMvBack := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .right regsF TM (wM + 1)).mono_band
      (lo' := -1) (hi' := hi) (by have := hTM.wEnd_gt_inEnd; simp; omega)
      (by have hHiM := hHiSub m (le_refl m); dsimp only [evalExtHiBound] at hHiM; simp; omega)
    simp only [KTMShift.delta_right, show wM + 1 + -1 = wM by omega] at hMvBack
    obtain ⟨TFin, hTFin, tPop, hPop⟩ := runs_popLastSlot (D := D) hTM regsF
    have hTFinEq : TFin = T := by
      funext i
      by_cases h1 : i < -1
      · rw [hTFin.hlt_neg1 i h1, hT.hlt_neg1 i h1]
      · by_cases h2 : i = -1
        · subst h2; rw [hTFin.hat_neg1, hT.hat_neg1]
        · by_cases h3 : i = 0
          · subst h3; rw [hTFin.hat_zero, hT.hat_zero]
          · by_cases h4 : i ≤ (xs.length : ℤ)
            · set k := (i - 1).toNat
              rw [show i = 1 + (k : ℤ) by omega, hTFin.hxs k (by omega), hT.hxs k (by omega)]
            · by_cases h5 : i = (xs.length : ℤ) + 1
              · subst h5; rw [hTFin.hat_inEnd, hT.hat_inEnd]
              · by_cases h6 : i < wEnd
                · set k := (i - ((xs.length : ℤ) + 2)).toNat
                  have hk : k < (slotsList (σ := σ) (subM := subM) m vals).length := by
                    dsimp only [wEnd, extWEnd_eq] at h6; omega
                  rw [show i = (xs.length : ℤ) + 2 + (k : ℤ) by omega,
                    hTFin.hslots k hk, hT.hslots k hk]
                · by_cases h7 : i = wEnd
                  · subst h7; rw [hTFin.hat_wEnd, hT.hat_wEnd]
                  · rw [hTFin.hgt_wEnd i (by omega), hT.hgt_wEnd i (by omega)]
    rw [hTFinEq] at hPop
    have hPop' := hPop.mono_band (lo' := -1) (hi' := hi) (by omega)
      (by have hHiM := hHiSub m (le_refl m); dsimp only [evalExtHiBound] at hHiM; omega)
    refine ⟨regsF, _, ?_, hPresF,
      hW0'.seq (hPush'.seq (hC0'.seq (hMv0.seq (hRunLoop.seq (hMvBack.seq hPop')))))⟩
    rw [hAccF, extQAcc_full]
    simp [f, FOExtFormula.evalOpt_exists_]
  | forall_ x φ₁ ih =>
    intro env vals hLen hVals regIdx hD regs T hT
    dsimp only [evalExtProg]
    have hD1 : (regIdx + 1) + φ₁.regDepth ≤ D := by simp [FOExtFormula.regDepth] at hD; omega
    have hr0 : regIdx < D := by have := φ₁.regDepth_pos; omega
    have hr1 : regIdx + 1 < D := by have := φ₁.regDepth_pos; omega
    set xs := encodeInterpFin τ π
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set hi : ℤ := wEnd + (evalExtHiBound τ (.forall_ x φ₁) m (subS m) : ℤ)
    have hwGt := hT.wEnd_gt_inEnd
    have hHiSub : ∀ a : ℕ, a ≤ m →
        extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a]) +
          (evalExtHiBound τ φ₁ m (subS m) : ℤ) ≤ hi := fun a ha => by
      have hwA : extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a]) = wEnd + 1 + (a : ℤ) := by
        dsimp only [wEnd, extWEnd_eq]; rw [slotsList_append_singleton]; simp; omega
      have hStep : ((φ₁.quantDepth + 1) + 1) * (m + 1) =
        (φ₁.quantDepth + 1) * (m + 1) + (m + 1) := by
        ring
      dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth, FOExtFormula.maxBuiltInArity]
      omega
    obtain ⟨t0, hW0⟩ := runs_extWriteRegConst (D := D) hT regs (rVal regIdx hr0) 1
    have hW0' := hW0.mono_band (lo' := -1) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
    set regs0 := Function.update regs (rVal regIdx hr0) 1
    obtain ⟨T0, hT0, hPush⟩ := runs_pushZeroSlot (D := D) hT regs0
    have hPush' := hPush.mono_band (lo' := -1) (hi' := hi) (by omega)
      (by dsimp only [hi, evalExtHiBound]; omega)
    have hw0 : extWEnd (σ := σ) (subM := subM) xs m (vals ++ [0]) = wEnd + 1 := by
      dsimp only [wEnd, extWEnd_eq]; rw [slotsList_append_singleton]; simp; omega
    have hSlotEq : ∀ (a : ℕ), slotVal m (vals ++ [a]) (vals.length + 1) = a := fun a => by
      simp [List.getD_eq_getElem?_getD]
    obtain ⟨tC0, hC0⟩ := runs_cmpSlotsNeq (D := D) hT0 regs0 (vals.length + 1) 0
      (by simp) (Nat.zero_le _)
    rw [List.length_append, List.length_singleton, hw0] at hC0
    have hC0' := hC0.mono_band (lo' := -1) (hi' := hi) (by omega) (by
      have h0 := hSlotEq 0
      have hqGe : 2 * (m + 1) ≤ (φ₁.quantDepth + 1 + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [hi, evalExtHiBound, FOExtFormula.quantDepth] at *
      rw [h0]; simp only [slotVal_zero]; omega)
    have hRes0 : (if slotVal m (vals ++ [0]) (vals.length + 1) ≠ slotVal m (vals ++ [0]) 0
        then (ExtSym.uMark2 (σ := σ) (subM := subM)) else .blank) = .uMark2 := by
      rw [hSlotEq 0]; simp [Nat.ne_of_lt hm]
    rw [hRes0, ← hLen] at hC0'
    have hMv0 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs0
      (Function.update T0 (wEnd + 1 + 1) (.inl .uMark2)) (wEnd + 1)).mono_band
      (lo' := -1) (hi' := hi) (by simp; omega)
      (by dsimp only [hi, evalExtHiBound, KTMShift.delta_left]; omega)
    simp only [KTMShift.delta_left] at hMv0
    set f : Fin m → K :=
      fun a => φ₁.evalOpt bo π ρ (Function.update (envAssign m env vals) x (some a))
    let qBody : ExtProg σ subM D :=
      (KTMProg.writeSym rDef .blank .right).seq <|
      (evalExtProg τ hO φ₁ (env ++ [x]) (regIdx + 1) hD1).seq <|
      (extBinArithReg .mul (rVal regIdx hr0) (rVal (regIdx + 1) hr1)).seq <|
      incLastSlot.seq <|
      (cmpSlotsNeq (env.length + 1) (env.length + 1) 0).seq <|
      KTMProg.move rDef .left
    have hQuantLoop : ∀ rem a : ℕ, a + rem = m →
        ∀ (regsA : ExtReg σ subM D → K) (TA : ℤ → ExtSym σ subM ⊕ K),
          ExtTape xs m (vals ++ [a]) TA →
          regsA (rVal regIdx hr0) = extQAcc true f a →
          (∀ k : ℕ, (hk : k < regIdx) →
            regsA (rVal k (by omega)) = regs (rVal k (by omega))) →
          let wA := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a])
          let markA : ExtSym σ subM := if a ≠ m then .uMark2 else .blank
          ∃ (regsF : ExtReg σ subM D → K) (TM : ℤ → ExtSym σ subM ⊕ K) (t : ℕ),
            ExtTape xs m (vals ++ [m]) TM ∧
            regsF (rVal regIdx hr0) = extQAcc true f m ∧
            (∀ k : ℕ, (hk : k < regIdx) →
              regsF (rVal k (by omega)) = regs (rVal k (by omega))) ∧
            (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) qBody).Runs
              regsA (Function.update TA (wA + 1) (.inl markA)) (wA + 1)
              regsF TM (extWEnd (σ := σ) (subM := subM) xs m (vals ++ [m]) + 1) (-1) hi t := by
      intro rem
      induction rem with
      | zero =>
        intro a ha regsA TA hTA hAcc hPres
        have ham : m = a := by omega
        subst ham
        dsimp only
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        set wM := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [m])
        have hUpdBl : Function.update TA (wM + 1) (.inl .blank) = TA := by
          funext i; by_cases hi' : i = wM + 1
          · subst hi'; rw [Function.update_self, hTA.hgt_wEnd _ (by omega)]
          · rw [Function.update_of_ne hi']
        rw [hUpdBl]
        exact ⟨regsA, TA, 1, hTA, hAcc, hPres,
          (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) qBody regsA TA (wM + 1)
            (by rw [hTA.hgt_wEnd _ (by omega)]; simp)).mono_band
            (lo' := -1) (hi' := hi) (by have := hTA.wEnd_gt_inEnd; omega)
            (by have hHiM := hHiSub m (le_refl m); dsimp only [evalExtHiBound] at hHiM; omega)⟩
      | succ rem ihRem =>
        intro a ha regsA TA hTA hAcc hPres
        dsimp only
        have halt : a < m := by omega
        have hne : a ≠ m := by omega
        simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
        set wA := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a])
        have hwAGt := hTA.wEnd_gt_inEnd
        have hwABound := hHiSub a (by omega)
        have hRestA : Function.update (Function.update TA (wA + 1) (.inl .uMark2)) (wA + 1)
            (.inl .blank) = TA := by
          funext i; by_cases hi' : i = wA + 1
          · subst hi'; rw [Function.update_self, hTA.hgt_wEnd _ (by omega)]
          · rw [Function.update_of_ne hi', Function.update_of_ne hi']
        have hb1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regsA
          (Function.update TA (wA + 1) (.inl .uMark2)) (wA + 1)).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega)
          (by dsimp only [evalExtHiBound] at hwABound; simp; omega)
        simp only [KTMShift.delta_right, hRestA, show wA + 1 + -1 = wA by omega] at hb1
        obtain ⟨regs1, t1, hv1, hpres1, hBody1⟩ := ih (env ++ [x]) (vals ++ [a])
          (by simp [hLen]) (fun v hv => by
            rcases List.mem_append.mp hv with h | h
            · exact hVals v h
            · simp at h; omega) (regIdx + 1) hD1 regsA TA hTA
        have hBody1' := hBody1.mono_band (lo' := -1) (hi' := hi) (le_refl _) hwABound
        obtain ⟨tMul, hMul⟩ := runs_extBinArithReg (D := D) hTA regs1 .mul (rVal regIdx hr0)
          (rVal (regIdx + 1) hr1)
        have hMul' := hMul.mono_band (lo' := -1) (hi' := hi) (le_refl _)
          (by dsimp only [evalExtHiBound] at hwABound; omega)
        set regs2 := Function.update regs1 (rVal regIdx hr0)
          (KTMArithOp.mul.apply (regs1 (rVal regIdx hr0)) (regs1 (rVal (regIdx + 1) hr1)))
        obtain ⟨TA1, hTA1, hInc⟩ := runs_incLastSlot (D := D) hTA regs2
        have hwA1 : extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a + 1]) = wA + 1 := by
          dsimp only [wA, extWEnd_eq]
          simp [slotsList_append_singleton, List.replicate_succ']
          omega
        have hInc' := hInc.mono_band (lo' := -1) (hi' := hi) (by omega)
          (by dsimp only [evalExtHiBound] at hwABound; omega)
        obtain ⟨tC1, hC1⟩ := runs_cmpSlotsNeq (D := D) hTA1 regs2 (vals.length + 1) 0
          (by simp) (Nat.zero_le _)
        rw [List.length_append, List.length_singleton, hwA1] at hC1
        have hRes1 : (if slotVal m (vals ++ [a + 1]) (vals.length + 1) ≠
            slotVal m (vals ++ [a + 1]) 0 then (ExtSym.uMark2 (σ := σ) (subM :=
              subM)) else .blank) =
            if a + 1 ≠ m then .uMark2 else .blank := by
          rw [hSlotEq (a + 1)]; simp only [slotVal_zero]; rfl
        rw [hRes1] at hC1
        have hC1' := hC1.mono_band (lo' := -1) (hi' := hi) (by omega) (by
          have hHi1 := hHiSub (a + 1) (by omega)
          rw [hwA1] at hHi1
          have hS1 := hSlotEq (a + 1)
          have hq1 : m + 1 ≤ (φ₁.quantDepth + 1) * (m + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have ha1 : m + 1 ≤ (φ₁.maxBuiltInArity + 1) * (m + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          dsimp only [evalExtHiBound] at hHi1 ⊢
          rw [hS1]; simp only [slotVal_zero]; omega)
        rw [← hLen] at hC1'
        have hMv1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .left regs2
          (Function.update TA1 (wA + 1 + 1) (.inl (if a + 1 ≠ m then .uMark2 else .blank)))
          (wA + 1)).mono_band (lo' := -1) (hi' := hi) (by simp; omega) (by
            have hHi1 := hHiSub (a + 1) (by omega)
            rw [hwA1] at hHi1; dsimp only [evalExtHiBound] at hHi1; simp; omega)
        simp only [KTMShift.delta_left] at hMv1
        have hAccNext : regs2 (rVal regIdx hr0) = extQAcc true f (a + 1) := by
          dsimp only [regs2]
          rw [Function.update_self, hpres1 regIdx (by omega), hAcc, hv1]
          have hEqEnv : envAssign m (env ++ [x]) (vals ++ [a]) =
              Function.update (envAssign m env vals) x (some ⟨a, halt⟩) :=
            envAssign_snoc hLen x ⟨a, halt⟩
          rw [hEqEnv]
          simpa [f] using (extQAcc_succ true f ⟨a, halt⟩).symm
        have hPresNext : ∀ k : ℕ, (hk : k < regIdx) →
            regs2 (rVal k (by omega)) = regs (rVal k (by omega)) := fun k hk => by
          dsimp only [regs2]
          rw [Function.update_of_ne (by intro h; have := Fin.mk.inj (Sum.inl.inj h); omega),
            hpres1 k (by omega), hPres k hk]
        obtain ⟨regsF, TM, tRest, hTM, hAccF, hPresF, hRunRest⟩ :=
          ihRem (a + 1) (by omega) regs2 TA1 hTA1 hAccNext hPresNext
        rw [hwA1] at hRunRest
        have hBody := hb1.seq (hBody1'.seq (hMul'.seq (hInc'.seq (hC1'.seq hMv1))))
        refine ⟨regsF, TM, _, hTM, hAccF, hPresF,
          (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) qBody
            (by rw [Function.update_self]; simp) hBody hRunRest).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega)
            (by dsimp only [evalExtHiBound] at hwABound; simp; omega)⟩
    obtain ⟨regsF, TM, tLoop, hTM, hAccF, hPresF, hRunLoop⟩ :=
      hQuantLoop m 0 (zero_add m) regs0 T0 hT0
        (by dsimp only [regs0]; rw [Function.update_self, extQAcc_zero]; rfl)
        (fun k hk => by
          dsimp only [regs0]; rw [Function.update_of_ne]; intro h
          have := Fin.mk.inj (Sum.inl.inj h); omega)
    simp only [Nat.ne_of_lt hm, ne_eq, not_false_eq_true, ↓reduceIte, hw0] at hRunLoop
    set wM := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [m])
    have hMvBack := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .right regsF TM (wM + 1)).mono_band
      (lo' := -1) (hi' := hi) (by have := hTM.wEnd_gt_inEnd; simp; omega)
      (by have hHiM := hHiSub m (le_refl m); dsimp only [evalExtHiBound] at hHiM; simp; omega)
    simp only [KTMShift.delta_right, show wM + 1 + -1 = wM by omega] at hMvBack
    obtain ⟨TFin, hTFin, tPop, hPop⟩ := runs_popLastSlot (D := D) hTM regsF
    have hTFinEq : TFin = T := by
      funext i
      by_cases h1 : i < -1
      · rw [hTFin.hlt_neg1 i h1, hT.hlt_neg1 i h1]
      · by_cases h2 : i = -1
        · subst h2; rw [hTFin.hat_neg1, hT.hat_neg1]
        · by_cases h3 : i = 0
          · subst h3; rw [hTFin.hat_zero, hT.hat_zero]
          · by_cases h4 : i ≤ (xs.length : ℤ)
            · set k := (i - 1).toNat
              rw [show i = 1 + (k : ℤ) by omega, hTFin.hxs k (by omega), hT.hxs k (by omega)]
            · by_cases h5 : i = (xs.length : ℤ) + 1
              · subst h5; rw [hTFin.hat_inEnd, hT.hat_inEnd]
              · by_cases h6 : i < wEnd
                · set k := (i - ((xs.length : ℤ) + 2)).toNat
                  have hk : k < (slotsList (σ := σ) (subM := subM) m vals).length := by
                    dsimp only [wEnd, extWEnd_eq] at h6; omega
                  rw [show i = (xs.length : ℤ) + 2 + (k : ℤ) by omega,
                    hTFin.hslots k hk, hT.hslots k hk]
                · by_cases h7 : i = wEnd
                  · subst h7; rw [hTFin.hat_wEnd, hT.hat_wEnd]
                  · rw [hTFin.hgt_wEnd i (by omega), hT.hgt_wEnd i (by omega)]
    rw [hTFinEq] at hPop
    have hPop' := hPop.mono_band (lo' := -1) (hi' := hi) (by omega)
      (by have hHiM := hHiSub m (le_refl m); dsimp only [evalExtHiBound] at hHiM; omega)
    refine ⟨regsF, _, ?_, hPresF,
      hW0'.seq (hPush'.seq (hC0'.seq (hMv0.seq (hRunLoop.seq (hMvBack.seq hPop')))))⟩
    rw [hAccF, extQAcc_full]
    simp [f, FOExtFormula.evalOpt_forall_]

end ExtFormulaEval

end Papers.arxiv_2502_12939
