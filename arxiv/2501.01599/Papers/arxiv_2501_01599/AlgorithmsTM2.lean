module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.AlgorithmsTM2Core

/-!
# Streaming-Plus-Microcode `Turing.FinTM2` Construction

This module defines the micro-program statements (`execMicroSubStmt`, `execInitStmt`,
`cleanupStmt`), compiles `StreamSpec.toFinTM2`, and exports equation lemmas for `toFinTM2.m` and
`execMicroSubStmt`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section MachineStatements

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

/-- Microcode phase statement implementing each `MicroInstr` at program counter `pc` and phase
`ph`. -/
def execMicroSubStmt (pc : Fin spec.prog.length) (ph : Fin 8) : SStmt spec :=
  match spec.prog.get pc with
  | .loadConst r bits _ =>
    match ph.val with
    | 0 =>
      .pop (.reg r) (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)
          (pushListStmt (.reg r) bits.reverse (.goto fun _ ↦ nextPC spec pc)))
    | _ => .goto fun _ ↦ nextPC spec pc
  | .subAbs r₁ r₂ _ upd =>
    match ph.val with
    | 0 =>
      .pop (.reg r₁) (fun v b? ↦ { v with optA := b? })
        (.pop (.reg r₂) (fun v b? ↦ { v with optB := b? })
          (.branch (fun v ↦ v.optA.isSome || v.optB.isSome)
            (.load (fun v ↦
              let cmp' := match v.optA, v.optB with
                | some a, some b => if a == b then v.cmp else if a then .gt else .lt
                | some _, none => .gt
                | none, some _ => .lt
                | none, none => v.cmp
              { v with cmp := cmp' })
              (.branch (fun v ↦ v.optA.isSome)
                (.push .tmpA (fun v ↦ v.optA.getD false)
                  (.branch (fun v ↦ v.optB.isSome)
                    (.push .tmpB (fun v ↦ v.optB.getD false)
                      (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
                    (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)))
                (.branch (fun v ↦ v.optB.isSome)
                  (.push .tmpB (fun v ↦ v.optB.getD false)
                    (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
                  (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))))
            (.load (fun v ↦ { v with borrow := false })
              (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))))
    | 1 =>
      .pop .tmpA (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.push (.reg r₁) (fun v ↦ v.optA.getD false)
            (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
          (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩))
    | 2 =>
      .pop .tmpB (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.push (.reg r₂) (fun v ↦ v.optA.getD false)
            (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩))
          (.goto fun _ ↦ .execSub pc ⟨3, by decide⟩))
    | 3 =>
      .pop (.reg r₁) (fun v b? ↦ { v with optA := b? })
        (.pop (.reg r₂) (fun v b? ↦ { v with optB := b? })
          (.branch (fun v ↦ v.optA.isSome || v.optB.isSome)
            (.load (fun v ↦
              let a := v.optA.getD false
              let b := v.optB.getD false
              let hi := if v.cmp == .lt then b else a
              let lo := if v.cmp == .lt then a else b
              let bit := xor hi (xor lo v.borrow)
              let borrow' := (!hi && (lo || v.borrow)) || (hi && lo && v.borrow)
              { v with optA := some bit, borrow := borrow' })
              (.push .carry (fun v ↦ v.optA.getD false)
                (.branch (fun v ↦ v.optB.isSome)
                  (.push .tmpB (fun v ↦ v.optB.getD false)
                    (.goto fun _ ↦ .execSub pc ⟨3, by decide⟩))
                  (.goto fun _ ↦ .execSub pc ⟨3, by decide⟩))))
            (.load (fun v ↦ { v with seenOne := false, lenCap := ⟨0, by decide⟩ })
              (.goto fun _ ↦ .execSub pc ⟨4, by decide⟩))))
    | 4 =>
      .pop .carry (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.load (fun v ↦
            let b := v.optA.getD false
            let seen' := v.seenOne || b
            let cap' : Fin 3 :=
              if b then if v.lenCap.val == 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
              else if v.seenOne then ⟨2, by decide⟩ else v.lenCap
            { v with seenOne := seen', lenCap := cap' })
            (.branch (fun v ↦ v.seenOne)
              (.push (.reg r₁) (fun v ↦ v.optA.getD false)
                (.goto fun _ ↦ .execSub pc ⟨4, by decide⟩))
              (.goto fun _ ↦ .execSub pc ⟨4, by decide⟩)))
          (.load (fun v ↦
            let diffCmp : Ordering :=
              if v.lenCap.val == 0 then .lt else if v.lenCap.val == 1 then .eq else .gt
            { v with st := upd v.st v.cmp diffCmp })
            (.goto fun _ ↦ .execSub pc ⟨5, by decide⟩)))
    | 5 =>
      .pop .tmpB (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.push (.reg r₂) (fun v ↦ v.optA.getD false)
            (.goto fun _ ↦ .execSub pc ⟨5, by decide⟩))
          (.goto fun _ ↦ nextPC spec pc))
    | _ => .goto fun _ ↦ nextPC spec pc
  | .divConst r d hd _ upd =>
    match ph.val with
    | 0 =>
      .pop (.reg r) (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.push .carry (fun v ↦ v.optA.getD false)
            (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
          (.load (fun v ↦ { v with rem := ⟨0, Nat.zero_lt_succ _⟩, seenOne := false })
            (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
    | 1 =>
      .pop .carry (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.load (fun v ↦
            let val := 2 * v.rem.val + (if v.optA.getD false then 1 else 0)
            let qBit := decide (d ≤ val)
            have hr' : val % d < 2 * spec.maxRem + 1 := (Nat.mod_lt val hd).trans_le (by omega)
            { v with rem := ⟨val % d, hr'⟩, optB := some qBit, seenOne := v.seenOne || qBit })
            (.branch (fun v ↦ v.seenOne)
              (.push (.reg r) (fun v ↦ v.optB.getD false)
                (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
              (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
          (.load (fun v ↦ { v with st := upd v.st v.rem.val }) (.goto fun _ ↦ nextPC spec pc)))
    | _ => .goto fun _ ↦ nextPC spec pc
  | .mulConst r c hcLe =>
    match ph.val with
    | 0 =>
      .pop (.reg r) (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.load (fun v ↦
            let prod := c * (if v.optA.getD false then 1 else 0) + v.rem.val
            let q := prod / 2
            have hq : q < 2 * spec.maxRem + 1 := by
              have hrem : v.rem.val ≤ 2 * spec.maxRem := Nat.le_of_lt_succ v.rem.isLt
              have hbit : c * (if v.optA.getD false then 1 else 0) ≤ spec.maxRem := by
                cases v.optA.getD false <;> simp [hcLe]
              omega
            { v with rem := ⟨q, hq⟩, optB := some (decide (prod % 2 = 1)) })
            (.push .carry (fun v ↦ v.optB.getD false)
              (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)))
          (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
    | 1 =>
      .branch (fun v ↦ decide (0 < v.rem.val))
        (.load (fun v ↦
          let q := v.rem.val / 2
          have hq : q < 2 * spec.maxRem + 1 := by omega
          { v with rem := ⟨q, hq⟩, optB := some (decide (v.rem.val % 2 = 1)) })
          (.push .carry (fun v ↦ v.optB.getD false)
            (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
        (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩)
    | 2 =>
      .pop .carry (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.push (.reg r) (fun v ↦ v.optA.getD false)
            (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩))
          (.goto fun _ ↦ nextPC spec pc))
    | _ => .goto fun _ ↦ nextPC spec pc
  | .copyToOut r =>
    match ph.val with
    | 0 =>
      .pop (.reg r) (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.push .tmpA (fun v ↦ v.optA.getD false)
            (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
          (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
    | 1 =>
      .pop .tmpA (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (.push .output (fun v ↦ v.optA.getD false)
            (.push (.reg r) (fun v ↦ v.optA.getD false)
              (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
          (.goto fun _ ↦ nextPC spec pc))
    | _ => .goto fun _ ↦ nextPC spec pc
  | .emitOut bits _ =>
    match ph.val with
    | 0 =>
      .branch (fun v ↦ decide (v.outIdx.val < (bits v.st).length))
        (.push .output (fun v ↦
          let L := bits v.st
          L.getD (L.length - 1 - v.outIdx.val) false)
          (.load (fun v ↦
            { v with outIdx := ⟨min (v.outIdx.val + 1) spec.maxOut,
              Nat.lt_succ_of_le (min_le_right _ _)⟩ })
            (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)))
        (.goto fun _ ↦ nextPC spec pc)
    | _ => .goto fun _ ↦ nextPC spec pc

theorem execMicroSubStmt_loadConst {pc : Fin spec.prog.length} {ph : Fin 8} {r : Fin numRegs}
    {bits : List Bool} {hCanon : stripTrailingFalse bits = bits}
    (h : spec.prog.get pc = .loadConst r bits hCanon) :
    execMicroSubStmt spec pc ph =
      match ph.val with
      | 0 =>
        .pop (.reg r) (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)
            (pushListStmt (.reg r) bits.reverse (.goto fun _ ↦ nextPC spec pc)))
      | _ => .goto fun _ ↦ nextPC spec pc := by
  dsimp only [execMicroSubStmt]; rw [h]

theorem execMicroSubStmt_subAbs {pc : Fin spec.prog.length} {ph : Fin 8} {r₁ r₂ : Fin numRegs}
    {hne : r₁ ≠ r₂} {upd : spec.S → Ordering → Ordering → spec.S}
    (h : spec.prog.get pc = .subAbs r₁ r₂ hne upd) :
    execMicroSubStmt spec pc ph =
      match ph.val with
      | 0 =>
        .pop (.reg r₁) (fun v b? ↦ { v with optA := b? })
          (.pop (.reg r₂) (fun v b? ↦ { v with optB := b? })
            (.branch (fun v ↦ v.optA.isSome || v.optB.isSome)
              (.load (fun v ↦
                let cmp' := match v.optA, v.optB with
                  | some a, some b => if a == b then v.cmp else if a then .gt else .lt
                  | some _, none => .gt
                  | none, some _ => .lt
                  | none, none => v.cmp
                { v with cmp := cmp' })
                (.branch (fun v ↦ v.optA.isSome)
                  (.push .tmpA (fun v ↦ v.optA.getD false)
                    (.branch (fun v ↦ v.optB.isSome)
                      (.push .tmpB (fun v ↦ v.optB.getD false)
                        (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
                      (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)))
                  (.branch (fun v ↦ v.optB.isSome)
                    (.push .tmpB (fun v ↦ v.optB.getD false)
                      (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
                    (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))))
              (.load (fun v ↦ { v with borrow := false })
                (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))))
      | 1 =>
        .pop .tmpA (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.push (.reg r₁) (fun v ↦ v.optA.getD false)
              (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
            (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩))
      | 2 =>
        .pop .tmpB (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.push (.reg r₂) (fun v ↦ v.optA.getD false)
              (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩))
            (.goto fun _ ↦ .execSub pc ⟨3, by decide⟩))
      | 3 =>
        .pop (.reg r₁) (fun v b? ↦ { v with optA := b? })
          (.pop (.reg r₂) (fun v b? ↦ { v with optB := b? })
            (.branch (fun v ↦ v.optA.isSome || v.optB.isSome)
              (.load (fun v ↦
                let a := v.optA.getD false
                let b := v.optB.getD false
                let hi := if v.cmp == .lt then b else a
                let lo := if v.cmp == .lt then a else b
                let bit := xor hi (xor lo v.borrow)
                let borrow' := (!hi && (lo || v.borrow)) || (hi && lo && v.borrow)
                { v with optA := some bit, borrow := borrow' })
                (.push .carry (fun v ↦ v.optA.getD false)
                  (.branch (fun v ↦ v.optB.isSome)
                    (.push .tmpB (fun v ↦ v.optB.getD false)
                      (.goto fun _ ↦ .execSub pc ⟨3, by decide⟩))
                    (.goto fun _ ↦ .execSub pc ⟨3, by decide⟩))))
              (.load (fun v ↦ { v with seenOne := false, lenCap := ⟨0, by decide⟩ })
                (.goto fun _ ↦ .execSub pc ⟨4, by decide⟩))))
      | 4 =>
        .pop .carry (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.load (fun v ↦
              let b := v.optA.getD false
              let seen' := v.seenOne || b
              let cap' : Fin 3 :=
                if b then if v.lenCap.val == 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
                else if v.seenOne then ⟨2, by decide⟩ else v.lenCap
              { v with seenOne := seen', lenCap := cap' })
              (.branch (fun v ↦ v.seenOne)
                (.push (.reg r₁) (fun v ↦ v.optA.getD false)
                  (.goto fun _ ↦ .execSub pc ⟨4, by decide⟩))
                (.goto fun _ ↦ .execSub pc ⟨4, by decide⟩)))
            (.load (fun v ↦
              let diffCmp : Ordering :=
                if v.lenCap.val == 0 then .lt else if v.lenCap.val == 1 then .eq else .gt
              { v with st := upd v.st v.cmp diffCmp })
              (.goto fun _ ↦ .execSub pc ⟨5, by decide⟩)))
      | 5 =>
        .pop .tmpB (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.push (.reg r₂) (fun v ↦ v.optA.getD false)
              (.goto fun _ ↦ .execSub pc ⟨5, by decide⟩))
            (.goto fun _ ↦ nextPC spec pc))
      | _ => .goto fun _ ↦ nextPC spec pc := by
  dsimp only [execMicroSubStmt]; rw [h]

theorem execMicroSubStmt_divConst {pc : Fin spec.prog.length} {ph : Fin 8} {r : Fin numRegs}
    {d : ℕ} {hd : 0 < d} {hdLe : d ≤ spec.maxRem} {upd : spec.S → ℕ → spec.S}
    (h : spec.prog.get pc = .divConst r d hd hdLe upd) :
    execMicroSubStmt spec pc ph =
      match ph.val with
      | 0 =>
        .pop (.reg r) (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.push .carry (fun v ↦ v.optA.getD false)
              (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
            (.load (fun v ↦ { v with rem := ⟨0, Nat.zero_lt_succ _⟩, seenOne := false })
              (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
      | 1 =>
        .pop .carry (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.load (fun v ↦
              let val := 2 * v.rem.val + (if v.optA.getD false then 1 else 0)
              let qBit := decide (d ≤ val)
              have hr' : val % d < 2 * spec.maxRem + 1 := (Nat.mod_lt val hd).trans_le (by omega)
              { v with rem := ⟨val % d, hr'⟩, optB := some qBit, seenOne := v.seenOne || qBit })
              (.branch (fun v ↦ v.seenOne)
                (.push (.reg r) (fun v ↦ v.optB.getD false)
                  (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
                (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
            (.load (fun v ↦ { v with st := upd v.st v.rem.val }) (.goto fun _ ↦ nextPC spec pc)))
      | _ => .goto fun _ ↦ nextPC spec pc := by
  dsimp only [execMicroSubStmt]; rw [h]

theorem execMicroSubStmt_mulConst {pc : Fin spec.prog.length} {ph : Fin 8} {r : Fin numRegs}
    {c : ℕ} {hcLe : c ≤ spec.maxRem} (h : spec.prog.get pc = .mulConst r c hcLe) :
    execMicroSubStmt spec pc ph =
      match ph.val with
      | 0 =>
        .pop (.reg r) (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.load (fun v ↦
              let prod := c * (if v.optA.getD false then 1 else 0) + v.rem.val
              let q := prod / 2
              have hq : q < 2 * spec.maxRem + 1 := by
                have hrem : v.rem.val ≤ 2 * spec.maxRem := Nat.le_of_lt_succ v.rem.isLt
                have hbit : c * (if v.optA.getD false then 1 else 0) ≤ spec.maxRem := by
                  cases v.optA.getD false <;> simp [hcLe]
                omega
              { v with rem := ⟨q, hq⟩, optB := some (decide (prod % 2 = 1)) })
              (.push .carry (fun v ↦ v.optB.getD false)
                (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)))
            (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
      | 1 =>
        .branch (fun v ↦ decide (0 < v.rem.val))
          (.load (fun v ↦
            let q := v.rem.val / 2
            have hq : q < 2 * spec.maxRem + 1 := by omega
            { v with rem := ⟨q, hq⟩, optB := some (decide (v.rem.val % 2 = 1)) })
            (.push .carry (fun v ↦ v.optB.getD false)
              (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
          (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩)
      | 2 =>
        .pop .carry (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.push (.reg r) (fun v ↦ v.optA.getD false)
              (.goto fun _ ↦ .execSub pc ⟨2, by decide⟩))
            (.goto fun _ ↦ nextPC spec pc))
      | _ => .goto fun _ ↦ nextPC spec pc := by
  dsimp only [execMicroSubStmt]; rw [h]

theorem execMicroSubStmt_copyToOut {pc : Fin spec.prog.length} {ph : Fin 8} {r : Fin numRegs}
    (h : spec.prog.get pc = .copyToOut r) :
    execMicroSubStmt spec pc ph =
      match ph.val with
      | 0 =>
        .pop (.reg r) (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.push .tmpA (fun v ↦ v.optA.getD false)
              (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩))
            (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩))
      | 1 =>
        .pop .tmpA (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.push .output (fun v ↦ v.optA.getD false)
              (.push (.reg r) (fun v ↦ v.optA.getD false)
                (.goto fun _ ↦ .execSub pc ⟨1, by decide⟩)))
            (.goto fun _ ↦ nextPC spec pc))
      | _ => .goto fun _ ↦ nextPC spec pc := by
  dsimp only [execMicroSubStmt]; rw [h]

theorem execMicroSubStmt_emitOut {pc : Fin spec.prog.length} {ph : Fin 8}
    {bits : spec.S → List Bool} {hLen : ∀ s, (bits s).length ≤ spec.maxOut}
    (h : spec.prog.get pc = .emitOut bits hLen) :
    execMicroSubStmt spec pc ph =
      match ph.val with
      | 0 =>
        .branch (fun v ↦ decide (v.outIdx.val < (bits v.st).length))
          (.push .output (fun v ↦
            let L := bits v.st
            L.getD (L.length - 1 - v.outIdx.val) false)
            (.load (fun v ↦
              { v with outIdx := ⟨min (v.outIdx.val + 1) spec.maxOut,
                Nat.lt_succ_of_le (min_le_right _ _)⟩ })
              (.goto fun _ ↦ .execSub pc ⟨0, by decide⟩)))
          (.goto fun _ ↦ nextPC spec pc)
      | _ => .goto fun _ ↦ nextPC spec pc := by
  dsimp only [execMicroSubStmt]; rw [h]

/-- Initialize execution state before microcode instruction `pc` or branch to cleanup. -/
def execInitStmt (pc : Fin (spec.prog.length + 1)) : SStmt spec :=
  if h : pc.val < spec.prog.length then
    let pc' : Fin spec.prog.length := ⟨pc.val, h⟩
    .load (fun v ↦
      { v with
        cmp := .eq
        borrow := false
        seenOne := false
        lenCap := ⟨0, by decide⟩
        rem := ⟨0, Nat.zero_lt_succ _⟩
        outIdx := ⟨0, Nat.zero_lt_succ spec.maxOut⟩
        optA := none
        optB := none })
      (.goto fun _ ↦ .execSub pc' ⟨0, by decide⟩)
  else
    .load (fun v ↦ { v with regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩ })
      (.goto fun _ ↦ .cleanup)

theorem execInitStmt_of_lt {pc : Fin (spec.prog.length + 1)} (h : pc.val < spec.prog.length) :
    execInitStmt spec pc =
      .load (fun v ↦
        { v with
          cmp := .eq
          borrow := false
          seenOne := false
          lenCap := ⟨0, by decide⟩
          rem := ⟨0, Nat.zero_lt_succ _⟩
          outIdx := ⟨0, Nat.zero_lt_succ spec.maxOut⟩
          optA := none
          optB := none })
        (.goto fun _ ↦ .execSub ⟨pc.val, h⟩ ⟨0, by decide⟩) := by
  simp [execInitStmt, h]

theorem execInitStmt_of_end :
    execInitStmt spec ⟨spec.prog.length, Nat.lt_succ_self _⟩ =
      .load (fun v ↦ { v with regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩ })
        (.goto fun _ ↦ .cleanup) := by
  simp [execInitStmt]

/-- Drain register stacks, reset internal control variables to `spec.initVar`, and halt. -/
def cleanupStmt : SStmt spec :=
  if hnr : 0 < numRegs then
    .branch (fun v ↦ decide (v.regIdx.val < numRegs))
      (branchFin numRegs (fun v ↦ ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩) fun r ↦
        .pop (.reg r) (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ v.optA.isSome)
            (.goto fun _ ↦ .cleanup)
            (.load (incRegIdx spec) (.goto fun _ ↦ .cleanup))))
      (.load (fun _ ↦ spec.initVar) .halt)
  else .load (fun _ ↦ spec.initVar) .halt

theorem cleanupStmt_of_pos (hnr : 0 < numRegs) :
    cleanupStmt spec =
      .branch (fun v ↦ decide (v.regIdx.val < numRegs))
        (branchFin numRegs (fun v ↦ ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩) fun r ↦
          .pop (.reg r) (fun v b? ↦ { v with optA := b? })
            (.branch (fun v ↦ v.optA.isSome)
              (.goto fun _ ↦ .cleanup)
              (.load (incRegIdx spec) (.goto fun _ ↦ .cleanup))))
        (.load (fun _ ↦ spec.initVar) .halt) := by
  simp [cleanupStmt, hnr]

theorem cleanupStmt_of_zero (hnr : ¬ 0 < numRegs) :
    cleanupStmt spec = .load (fun _ ↦ spec.initVar) .halt := by
  simp [cleanupStmt, hnr]

/-- The compiled `Turing.FinTM2` machine associated to `spec : StreamSpec α numRegs`. -/
def StreamSpec.toFinTM2 : FinTM2 :=
  let _ := spec.sFintype
  { K := StreamStack numRegs
    k₀ := .input
    k₁ := .output
    Γ := streamΓ α numRegs
    Λ := StreamLabel spec.prog.length
    main := .scan
    σ := StreamVar spec.S numRegs spec.maxRem spec.maxOut
    initialState := spec.initVar
    m
      | .scan => scanStmt spec
      | .scanInc => incDispatchStmt spec true
      | .eofInc => incDispatchStmt spec false
      | .incPop b => incPopStmt spec b
      | .incRestore b => incRestoreStmt spec b
      | .exec pc => execInitStmt spec pc
      | .execSub pc ph => execMicroSubStmt spec pc ph
      | .cleanup => cleanupStmt spec }

@[simp] theorem toFinTM2_K : spec.toFinTM2.K = StreamStack numRegs := rfl
@[simp] theorem toFinTM2_k₀ : spec.toFinTM2.k₀ = .input := rfl
@[simp] theorem toFinTM2_k₁ : spec.toFinTM2.k₁ = .output := rfl
@[simp] theorem toFinTM2_Γ : spec.toFinTM2.Γ = streamΓ α numRegs := rfl
@[simp] theorem toFinTM2_Λ : spec.toFinTM2.Λ = SLabel spec := rfl
@[simp] theorem toFinTM2_σ : spec.toFinTM2.σ = SVar spec := rfl
@[simp] theorem toFinTM2_main : spec.toFinTM2.main = .scan := rfl
@[simp] theorem toFinTM2_initialState : spec.toFinTM2.initialState = spec.initVar := rfl
@[simp] theorem toFinTM2_m_scan : spec.toFinTM2.m .scan = scanStmt spec := rfl
@[simp] theorem toFinTM2_m_scanInc : spec.toFinTM2.m .scanInc = incDispatchStmt spec true := rfl
@[simp] theorem toFinTM2_m_eofInc : spec.toFinTM2.m .eofInc = incDispatchStmt spec false := rfl
@[simp] theorem toFinTM2_m_incPop (b : Bool) : spec.toFinTM2.m (.incPop b) = incPopStmt spec b :=
  rfl
@[simp] theorem toFinTM2_m_incRestore (b : Bool) :
    spec.toFinTM2.m (.incRestore b) = incRestoreStmt spec b := rfl
@[simp] theorem toFinTM2_m_exec (pc : Fin (spec.prog.length + 1)) :
    spec.toFinTM2.m (.exec pc) = execInitStmt spec pc := rfl
@[simp] theorem toFinTM2_m_execSub (pc : Fin spec.prog.length) (ph : Fin 8) :
    spec.toFinTM2.m (.execSub pc ph) = execMicroSubStmt spec pc ph := rfl
@[simp] theorem toFinTM2_m_cleanup : spec.toFinTM2.m .cleanup = cleanupStmt spec := rfl

end MachineStatements

end Papers.arxiv_2501_01599
