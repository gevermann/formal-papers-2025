module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.FNFRelations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Trace-Language Automata Primitives, Trace Concatenation, and Levi Assignments

This module provides the bitmask/slot encoding primitives, effective trace concatenation NFA
(`FinNFA.traceConcatNFA`), connected-star NFA definition (`FinNFA.connectedStarNFA`), multi-factor
Levi assignments, and the connectedness active-factor bound used in `Ochmanski.lean` for
Section 4 (`Lemma lem:write1`) of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`).
-/

public section

namespace Papers.arxiv_2507_15733

universe u

namespace FinNFA

/-! ### Bitmask-Letter Independence and Trace Concatenation NFA -/

/-- Test whether every letter in `S`-bit mask `m` is independent of letter `a`. -/
def indepMaskLetter (S : ℕ) (dep : ℕ → ℕ → Bool) (m a : ℕ) : Bool :=
  (List.range S).all (fun b => !bitAt m b || !dep b a)

theorem indepMaskLetter_eq_true (S : ℕ) (dep : ℕ → ℕ → Bool) (m a : ℕ) :
    indepMaskLetter S dep m a = true ↔ ∀ b < S, bitAt m b = true → dep b a = false := by
  simp only [indepMaskLetter, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h b hb hbm
    rcases h b hb with hfalse | hdep
    · exact absurd (hbm.symm.trans hfalse) (by decide)
    · exact hdep
  · intro h b hb
    cases hbm : bitAt m b
    · exact Or.inl rfl
    · exact Or.inr (h b hb hbm)

/-- Encode a triple `(q₁, q₂, B)` with `q₁ < Q₁`, `q₂ < Q₂`, `B < M`. -/
def enc3 (Q₂ M q₁ q₂ B : ℕ) : ℕ :=
  (q₁ * Q₂ + q₂) * M + B

theorem enc3_lt {Q₁ Q₂ M q₁ q₂ B : ℕ} (hq₁ : q₁ < Q₁) (hq₂ : q₂ < Q₂) (hB : B < M) :
    enc3 Q₂ M q₁ q₂ B < Q₁ * Q₂ * M := by
  have h1 : q₁ * Q₂ + q₂ < Q₁ * Q₂ := by
    calc q₁ * Q₂ + q₂ < q₁ * Q₂ + Q₂ := Nat.add_lt_add_left hq₂ _
      _ = (q₁ + 1) * Q₂ := by rw [Nat.succ_mul]
      _ ≤ Q₁ * Q₂ := Nat.mul_le_mul_right Q₂ hq₁
  calc (q₁ * Q₂ + q₂) * M + B < (q₁ * Q₂ + q₂) * M + M := Nat.add_lt_add_left hB _
    _ = (q₁ * Q₂ + q₂ + 1) * M := by rw [Nat.succ_mul]
    _ ≤ Q₁ * Q₂ * M := Nat.mul_le_mul_right M h1

theorem enc3_inj {Q₂ M q₁ q₁' q₂ q₂' B B' : ℕ}
    (hq₂ : q₂ < Q₂) (hq₂' : q₂' < Q₂) (hB : B < M) (hB' : B' < M)
    (heq : enc3 Q₂ M q₁ q₂ B = enc3 Q₂ M q₁' q₂' B') :
    q₁ = q₁' ∧ q₂ = q₂' ∧ B = B' := by
  have hM : 0 < M := by omega
  have hQ₂ : 0 < Q₂ := by omega
  have hdiv := congrArg (· / M) heq
  have hmod := congrArg (· % M) heq
  simp only [enc3] at hdiv hmod
  rw [Nat.mul_comm _ M, Nat.mul_comm _ M] at hdiv hmod
  rw [Nat.mul_add_div hM, Nat.mul_add_div hM, Nat.div_eq_of_lt hB, Nat.div_eq_of_lt hB',
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt hB'] at hmod
  have hdiv2 := congrArg (· / Q₂) hdiv
  have hmod2 := congrArg (· % Q₂) hdiv
  rw [Nat.mul_comm _ Q₂, Nat.mul_comm _ Q₂] at hdiv2 hmod2
  rw [Nat.mul_add_div hQ₂, Nat.mul_add_div hQ₂, Nat.div_eq_of_lt hq₂, Nat.div_eq_of_lt hq₂',
    Nat.add_zero, Nat.add_zero] at hdiv2
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₂, Nat.mod_eq_of_lt hq₂'] at hmod2
  exact ⟨hdiv2, hmod2, hmod⟩

/-- Effective `FinNFA` accepting the trace concatenation `𝒦₁ · 𝒦₂` of recognizable trace languages
accepted by `A₁` and `A₂`. -/
def traceConcatNFA (S : ℕ) (dep : ℕ → ℕ → Bool) (A₁ A₂ : FinNFA) : FinNFA :=
  let Q₁ := A₁.numStates
  let Q₂ := A₂.numStates
  let M := 2 ^ S
  let init' :=
    A₁.validInit.flatMap fun p₁ =>
      A₂.validInit.map fun p₂ => enc3 Q₂ M p₁ p₂ 0
  let leftTrans :=
    A₁.validTrans.flatMap fun t₁ =>
      if t₁.2.1 < S then
        (List.range Q₂).flatMap fun q₂ =>
          (List.range M).filterMap fun B =>
            if indepMaskLetter S dep B t₁.2.1 then
              some (enc3 Q₂ M t₁.1 q₂ B, t₁.2.1, enc3 Q₂ M t₁.2.2 q₂ B)
            else none
      else []
  let rightTrans :=
    (List.range Q₁).flatMap fun q₁ =>
      A₂.validTrans.flatMap fun t₂ =>
        if t₂.2.1 < S then
          (List.range M).map fun B =>
            (enc3 Q₂ M q₁ t₂.1 B, t₂.2.1, enc3 Q₂ M q₁ t₂.2.2 (setBit S B t₂.2.1))
        else []
  let accept' :=
    A₁.validAccept.flatMap fun q₁ =>
      A₂.validAccept.flatMap fun q₂ =>
        (List.range M).map fun B => enc3 Q₂ M q₁ q₂ B
  ⟨Q₁ * Q₂ * M, init', leftTrans ++ rightTrans, accept'⟩

/-! ### Slot Encoding and Connected Kleene Star NFA (Ochmański's Theorem) -/

/-- Encode a single active slot `(q, B, R)` with `B, R < M`. -/
def encSlot (M q B R : ℕ) : ℕ :=
  (q * M + B) * M + R

/-- Decode the state `q` of an encoded slot. -/
def slotQ (M x : ℕ) : ℕ := (x / M) / M

/-- Decode the own-alphabet mask `B` of an encoded slot. -/
def slotB (M x : ℕ) : ℕ := (x / M) % M

/-- Decode the right-alphabet mask `R` of an encoded slot. -/
def slotR (M x : ℕ) : ℕ := x % M

theorem encSlot_lt {Q M q B R : ℕ} (hq : q < Q) (hB : B < M) (hR : R < M) :
    encSlot M q B R < Q * M * M :=
  enc3_lt hq hB hR

theorem dec_encSlot {M q B R : ℕ} (hB : B < M) (hR : R < M) :
    slotQ M (encSlot M q B R) = q ∧
    slotB M (encSlot M q B R) = B ∧
    slotR M (encSlot M q B R) = R := by
  have hM : 0 < M := by omega
  have hdiv : encSlot M q B R / M = q * M + B := by
    simp only [encSlot]
    rw [Nat.mul_comm _ M, Nat.mul_add_div hM, Nat.div_eq_of_lt hR, Nat.add_zero]
  have hmod : encSlot M q B R % M = R := by
    simp only [encSlot]
    rw [Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hR]
  refine ⟨?_, ?_, hmod⟩
  · rw [slotQ, hdiv, Nat.mul_comm q M, Nat.mul_add_div hM, Nat.div_eq_of_lt hB, Nat.add_zero]
  · rw [slotB, hdiv, Nat.mul_comm q M, Nat.mul_add_mod, Nat.mod_eq_of_lt hB]

/-- Encode a list of slot codes `< Base - 1` into a single `ℕ < Base ^ L.length`. -/
def encSlots (Base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + Base * encSlots Base xs

/-- Decode up to `k` slot codes from a base-`Base` integer encoding. -/
def decSlots (Base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, code =>
    let d := code % Base
    if d = 0 then []
    else (d - 1) :: decSlots Base k (code / Base)

theorem encSlots_lt {Base : ℕ} (hBase : 1 ≤ Base) :
    ∀ {L : List ℕ}, (∀ x ∈ L, x + 1 < Base) → encSlots Base L < Base ^ L.length
  | [], _ => by simp [encSlots]
  | x :: xs, hall => by
    have hx : x + 1 < Base := hall x List.mem_cons_self
    have hxs : encSlots Base xs < Base ^ xs.length :=
      encSlots_lt hBase (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [encSlots, List.length_cons, pow_succ']
    calc (x + 1) + Base * encSlots Base xs
        < Base + Base * encSlots Base xs := Nat.add_lt_add_right hx _
      _ = Base * (encSlots Base xs + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ Base * Base ^ xs.length := Nat.mul_le_mul_left Base hxs

theorem decSlots_encSlots {Base : ℕ} :
    ∀ (k : ℕ) {L : List ℕ}, L.length ≤ k → (∀ x ∈ L, x + 1 < Base) →
      decSlots Base k (encSlots Base L) = L
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], _, _ => by simp [encSlots, decSlots]
  | k + 1, x :: xs, hlen, hall => by
    have hx : x + 1 < Base := hall x List.mem_cons_self
    have hBase : 0 < Base := by omega
    have hmod : ((x + 1) + Base * encSlots Base xs) % Base = x + 1 := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have hdiv : ((x + 1) + Base * encSlots Base xs) / Base = encSlots Base xs := by
      rw [Nat.add_comm, Nat.mul_add_div hBase, Nat.div_eq_of_lt hx, Nat.add_zero]
    simp only [encSlots, decSlots, hmod, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hdiv]
    rw [decSlots_encSlots k (by simpa using hlen) (fun y hy => hall y (List.mem_cons_of_mem x hy))]

/-- Add letter `a` to the right-alphabet mask `R` of the first `j` slots in `L`. -/
def addRightBefore (S a : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, L => L
  | _ + 1, [] => []
  | j + 1, (q, B, R) :: rest => (q, B, setBit S R a) :: addRightBefore S a j rest

@[simp] theorem addRightBefore_zero (S a : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    addRightBefore S a 0 L = L := by rfl

@[simp] theorem addRightBefore_succ_nil (S a j : ℕ) :
    addRightBefore S a (j + 1) [] = [] := by rfl

@[simp] theorem addRightBefore_succ_cons (S a j q B R : ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    addRightBefore S a (j + 1) ((q, B, R) :: rest) =
      (q, B, setBit S R a) :: addRightBefore S a j rest := by rfl

/-- Insert an element at index `j` of a list (appending at the end if `j ≥ L.length`). -/
def insertAt {α : Type*} : ℕ → α → List α → List α
  | 0, x, L => x :: L
  | _ + 1, x, [] => [x]
  | j + 1, x, y :: rest => y :: insertAt j x rest

@[simp] theorem insertAt_zero {α : Type*} (x : α) (L : List α) :
    insertAt 0 x L = x :: L := by rfl

@[simp] theorem insertAt_succ_nil {α : Type*} (j : ℕ) (x : α) :
    insertAt (j + 1) x [] = [x] := by rfl

@[simp] theorem insertAt_succ_cons {α : Type*} (j : ℕ) (x y : α) (rest : List α) :
    insertAt (j + 1) x (y :: rest) = y :: insertAt j x rest := by rfl

@[simp]
theorem length_addRightBefore (S a : ℕ) :
    ∀ (j : ℕ) (L : List (ℕ × ℕ × ℕ)), (addRightBefore S a j L).length = L.length
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | j + 1, _ :: rest => by simp [addRightBefore, length_addRightBefore S a j rest]

@[simp]
theorem length_insertAt {α : Type*} :
    ∀ (j : ℕ) (x : α) (L : List α), (insertAt j x L).length = L.length + 1
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | j + 1, x, _ :: rest => by simp [insertAt, length_insertAt j x rest]

/-- Encode a list of `(q, B, R)` triples as a single state code `< (Q * M * M + 1) ^ S`. -/
def encSlotState (Q M : ℕ) (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  encSlots (Q * M * M + 1) (L.map fun s => encSlot M s.1 s.2.1 s.2.2)

@[simp] theorem encSlotState_nil (Q M : ℕ) : encSlotState Q M [] = 0 := by rfl

/-- Decode a state code into a list of `(q, B, R)` triples. -/
def decSlotState (S Q M code : ℕ) : List (ℕ × ℕ × ℕ) :=
  (decSlots (Q * M * M + 1) S code).map fun x => (slotQ M x, slotB M x, slotR M x)

/-! ### Primitive Recursiveness of Trace Concatenation and Slot Helpers -/

theorem primrec_indepMaskLetter {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {m a : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hm : Primrec m) (ha : Primrec a) :
    Primrec fun x => indepMaskLetter (S x) (dep x) (m x) (a x) :=
  Primrec.list_all (Primrec.list_range.comp hS)
    (Primrec.or.comp
      (Primrec.not.comp (primrec₂_bitAt.comp (hm.comp Primrec.fst) Primrec.snd))
      (Primrec.not.comp
        (hdep.comp (Primrec.fst.pair (Primrec.snd.pair (ha.comp Primrec.fst)))))).to₂

theorem primrec_enc3 {α : Type*} [Primcodable α] {Q₂ M q₁ q₂ B : α → ℕ}
    (hQ₂ : Primrec Q₂) (hM : Primrec M) (hq₁ : Primrec q₁) (hq₂ : Primrec q₂) (hB : Primrec B) :
    Primrec fun a => enc3 (Q₂ a) (M a) (q₁ a) (q₂ a) (B a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hq₁ hQ₂) hq₂) hM) hB

theorem primrec_traceConcatNFA {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {A₁ A₂ : α → FinNFA}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hA₁ : Primrec A₁) (hA₂ : Primrec A₂) :
    Primrec fun a => traceConcatNFA (S a) (dep a) (A₁ a) (A₂ a) := by
  have hQ₁ : Primrec fun a => (A₁ a).numStates := primrec_numStates.comp hA₁
  have hQ₂ : Primrec fun a => (A₂ a).numStates := primrec_numStates.comp hA₂
  have hM : Primrec fun a => 2 ^ S a := primrec₂_nat_pow.comp (Primrec.const 2) hS
  have hinit : Primrec fun a =>
      (A₁ a).validInit.flatMap fun p₁ =>
        (A₂ a).validInit.map fun p₂ => enc3 (A₂ a).numStates (2 ^ S a) p₁ p₂ 0 :=
    Primrec.list_flatMap (primrec_validInit.comp hA₁)
      (Primrec.list_map (primrec_validInit.comp (hA₂.comp Primrec.fst))
        (primrec_enc3 (hQ₂.comp (Primrec.fst.comp Primrec.fst))
          (hM.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst) Primrec.snd (Primrec.const 0)).to₂).to₂
  have hleft : Primrec fun a =>
      (A₁ a).validTrans.flatMap fun t₁ =>
        if t₁.2.1 < S a then
          (List.range (A₂ a).numStates).flatMap fun q₂ =>
            (List.range (2 ^ S a)).filterMap fun B =>
              if indepMaskLetter (S a) (dep a) B t₁.2.1 = true then
                some (enc3 (A₂ a).numStates (2 ^ S a) t₁.1 q₂ B, t₁.2.1,
                  enc3 (A₂ a).numStates (2 ^ S a) t₁.2.2 q₂ B)
              else none
        else [] := by
    refine Primrec.list_flatMap (primrec_validTrans.comp hA₁) ?_
    have hcond : PrimrecPred fun p : α × ℕ × ℕ × ℕ => p.2.2.1 < S p.1 :=
      Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (hS.comp Primrec.fst)
    have hinner : Primrec fun p : α × ℕ × ℕ × ℕ =>
        (List.range (A₂ p.1).numStates).flatMap fun q₂ =>
          (List.range (2 ^ S p.1)).filterMap fun B =>
            if indepMaskLetter (S p.1) (dep p.1) B p.2.2.1 = true then
              some (enc3 (A₂ p.1).numStates (2 ^ S p.1) p.2.1 q₂ B, p.2.2.1,
                enc3 (A₂ p.1).numStates (2 ^ S p.1) p.2.2.2 q₂ B)
            else none := by
      refine Primrec.list_flatMap (Primrec.list_range.comp (hQ₂.comp Primrec.fst)) ?_
      unfold Primrec₂
      refine Primrec.listFilterMap
        (Primrec.list_range.comp (hM.comp (Primrec.fst.comp Primrec.fst))) ?_
      have ha : Primrec fun z : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => z.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have ht₁ : Primrec fun z : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => z.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hq₂ : Primrec fun z : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => z.1.2 :=
        Primrec.snd.comp Primrec.fst
      have hB : Primrec fun z : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => z.2 := Primrec.snd
      have hdepZ : Primrec fun p : (((α × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ =>
          dep p.1.1.1.1 p.2.1 p.2.2 :=
        hdep.comp ((ha.comp Primrec.fst).pair Primrec.snd)
      exact (primrec_ite_bool
        (primrec_indepMaskLetter (dep := fun z : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => dep z.1.1.1)
          (hS.comp ha) hdepZ
          hB (Primrec.fst.comp (Primrec.snd.comp ht₁)))
        (Primrec.option_some.comp
          ((primrec_enc3 (hQ₂.comp ha) (hM.comp ha) (Primrec.fst.comp ht₁) hq₂ hB).pair
            ((Primrec.fst.comp (Primrec.snd.comp ht₁)).pair
              (primrec_enc3 (hQ₂.comp ha) (hM.comp ha)
                (Primrec.snd.comp (Primrec.snd.comp ht₁)) hq₂ hB))))
        (Primrec.const none)).to₂
    exact (Primrec.ite hcond hinner (Primrec.const [])).to₂
  have hright : Primrec fun a =>
      (List.range (A₁ a).numStates).flatMap fun q₁ =>
        (A₂ a).validTrans.flatMap fun t₂ =>
          if t₂.2.1 < S a then
            (List.range (2 ^ S a)).map fun B =>
              (enc3 (A₂ a).numStates (2 ^ S a) q₁ t₂.1 B, t₂.2.1,
                enc3 (A₂ a).numStates (2 ^ S a) q₁ t₂.2.2 (setBit (S a) B t₂.2.1))
          else [] := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hQ₁) ?_
    unfold Primrec₂
    refine Primrec.list_flatMap (primrec_validTrans.comp (hA₂.comp Primrec.fst)) ?_
    have ha : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
    have hq₁ : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
    have ht₂ : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.2 := Primrec.snd
    have hcond : PrimrecPred fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.2.2.1 < S p.1.1 :=
      Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp ht₂)) (hS.comp ha)
    have hmap : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ =>
        (List.range (2 ^ S p.1.1)).map fun B =>
          (enc3 (A₂ p.1.1).numStates (2 ^ S p.1.1) p.1.2 p.2.1 B, p.2.2.1,
            enc3 (A₂ p.1.1).numStates (2 ^ S p.1.1) p.1.2 p.2.2.2
              (setBit (S p.1.1) B p.2.2.1)) :=
      Primrec.list_map (Primrec.list_range.comp (hM.comp ha))
        ((primrec_enc3 (hQ₂.comp (ha.comp Primrec.fst)) (hM.comp (ha.comp Primrec.fst))
            (hq₁.comp Primrec.fst) (Primrec.fst.comp (ht₂.comp Primrec.fst)) Primrec.snd).pair
          ((Primrec.fst.comp (Primrec.snd.comp (ht₂.comp Primrec.fst))).pair
            (primrec_enc3 (hQ₂.comp (ha.comp Primrec.fst)) (hM.comp (ha.comp Primrec.fst))
              (hq₁.comp Primrec.fst)
              (Primrec.snd.comp (Primrec.snd.comp (ht₂.comp Primrec.fst)))
              (primrec_setBit (hS.comp (ha.comp Primrec.fst)) Primrec.snd
                (Primrec.fst.comp (Primrec.snd.comp (ht₂.comp Primrec.fst))))))).to₂
    exact (Primrec.ite hcond hmap (Primrec.const [])).to₂
  have hacc : Primrec fun a =>
      (A₁ a).validAccept.flatMap fun q₁ =>
        (A₂ a).validAccept.flatMap fun q₂ =>
          (List.range (2 ^ S a)).map fun B => enc3 (A₂ a).numStates (2 ^ S a) q₁ q₂ B :=
    Primrec.list_flatMap (primrec_validAccept.comp hA₁)
      (Primrec.list_flatMap (primrec_validAccept.comp (hA₂.comp Primrec.fst))
        (Primrec.list_map (Primrec.list_range.comp (hM.comp (Primrec.fst.comp Primrec.fst)))
          (primrec_enc3 (hQ₂.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (hM.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  exact primrec_mk (Primrec.nat_mul.comp (Primrec.nat_mul.comp hQ₁ hQ₂) hM)
    hinit (Primrec.list_append.comp hleft hright) hacc

theorem primrec_addRightBefore {α : Type*} [Primcodable α]
    {S a j : α → ℕ} {L : α → List (ℕ × ℕ × ℕ)}
    (hS : Primrec S) (ha : Primrec a) (hj : Primrec j) (hL : Primrec L) :
    Primrec fun x => addRightBefore (S x) (a x) (j x) (L x) := by
  have heq : ∀ S a j (L : List (ℕ × ℕ × ℕ)),
      addRightBefore S a j L =
        (L.take j).map (fun s => (s.1, s.2.1, setBit S s.2.2 a)) ++ L.drop j := by
    intro S a j
    induction j with
    | zero => intro L; simp
    | succ j ih =>
      intro L
      cases L with
      | nil => simp
      | cons s rest => rcases s with ⟨q, B, R⟩; simp [addRightBefore, ih]
  refine (Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_take.comp hj hL)
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          (primrec_setBit (hS.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (ha.comp Primrec.fst)))).to₂)
    (Primrec.list_drop.comp hj hL)).of_eq fun x => by
      simpa using (heq (S x) (a x) (j x) (L x)).symm

theorem primrec_insertAt {α β : Type*} [Primcodable α] [Primcodable β]
    {j : α → ℕ} {x : α → β} {L : α → List β}
    (hj : Primrec j) (hx : Primrec x) (hL : Primrec L) :
    Primrec fun a => insertAt (j a) (x a) (L a) := by
  have heq : ∀ j (x : β) (L : List β), insertAt j x L = L.take j ++ x :: L.drop j := by
    intro j x
    induction j with
    | zero => intro L; simp
    | succ j ih =>
      intro L
      cases L with
      | nil => simp
      | cons y rest => simp [insertAt, ih]
  refine (Primrec.list_append.comp (Primrec.list_take.comp hj hL)
    (Primrec.list_cons.comp hx (Primrec.list_drop.comp hj hL))).of_eq fun a => (heq _ _ _).symm

theorem primrec_encSlotState {α : Type*} [Primcodable α]
    {Q M : α → ℕ} {L : α → List (ℕ × ℕ × ℕ)}
    (hQ : Primrec Q) (hM : Primrec M) (hL : Primrec L) :
    Primrec fun a => encSlotState (Q a) (M a) (L a) := by
  have hencSlots : ∀ (Base : ℕ) (xs : List ℕ),
      encSlots Base xs = xs.foldr (fun x acc => (x + 1) + Base * acc) 0 := by
    intro Base xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [encSlots, ih]
  have hBase : Primrec fun a => Q a * M a * M a + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hQ hM) hM)
  have hmapped : Primrec fun a => (L a).map fun s => encSlot (M a) s.1 s.2.1 s.2.2 :=
    Primrec.list_map hL
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (hM.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (hM.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_foldr hmapped (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (hBase.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂).of_eq
    fun a => by simpa [encSlotState] using (hencSlots _ _).symm

theorem primrec_decSlotState {α : Type*} [Primcodable α]
    {S Q M code : α → ℕ} (hS : Primrec S) (hQ : Primrec Q) (hM : Primrec M) (hc : Primrec code) :
    Primrec fun a => decSlotState (S a) (Q a) (M a) (code a) := by
  have hdecSlots : ∀ Base k code,
      decSlots Base k code =
        (((List.range k).map fun i => (code / Base ^ i) % Base).takeWhile
          (fun d => decide (d ≠ 0))).map (· - 1) := by
    intro Base k
    induction k with
    | zero => intro code; rfl
    | succ k ih =>
      intro code
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one]
      simp only [decSlots, List.takeWhile_cons, decide_eq_true_eq]
      by_cases hd : code % Base = 0
      · simp [hd]
      · simp only [hd, ↓reduceIte, ne_eq, not_false_eq_true, List.map_cons]
        congr 1
        rw [ih (code / Base)]
        congr 2
        apply List.map_congr_left
        intro i _
        simp [pow_succ', Nat.div_div_eq_div_mul]
  have hBase : Primrec fun a => Q a * M a * M a + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hQ hM) hM)
  have hdigits : Primrec fun a =>
      (List.range (S a)).map fun i =>
        (code a / (Q a * M a * M a + 1) ^ i) % (Q a * M a * M a + 1) :=
    Primrec.list_map (Primrec.list_range.comp hS)
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (hc.comp Primrec.fst)
          (primrec₂_nat_pow.comp (hBase.comp Primrec.fst) Primrec.snd))
        (hBase.comp Primrec.fst)).to₂
  have htw : Primrec fun a =>
      ((List.range (S a)).map fun i =>
        (code a / (Q a * M a * M a + 1) ^ i) % (Q a * M a * M a + 1)).takeWhile
          (fun d => decide (d ≠ 0)) :=
    (Primrec.list_takeWhile (Primrec.eq.not.decide.comp Primrec.id (Primrec.const 0))).comp hdigits
  have hdec : Primrec fun a => decSlots (Q a * M a * M a + 1) (S a) (code a) :=
    (Primrec.list_map htw (Primrec.pred.comp Primrec.snd).to₂).of_eq fun a => (hdecSlots _ _ _).symm
  exact Primrec.list_map hdec
    ((Primrec.nat_div.comp (Primrec.nat_div.comp Primrec.snd (hM.comp Primrec.fst))
        (hM.comp Primrec.fst)).pair
      ((Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.snd (hM.comp Primrec.fst))
          (hM.comp Primrec.fst)).pair
        (Primrec.nat_mod.comp Primrec.snd (hM.comp Primrec.fst)))).to₂

theorem maskOfFinset_insert {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S)
    (X : Finset α) (a : α) :
    maskOfFinset eα (insert a X) = setBit S (maskOfFinset eα X) (eα a).val := by
  apply eq_of_bitAt_eq (maskOfFinset_lt eα _) (setBit_lt S _ _)
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [bitAt_maskOfFinset, bitAt_setBit]
  simp only [decide_eq_true hi, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
    Finset.mem_insert]
  constructor
  · rintro ⟨_, heq | hmem⟩
    · right
      have := congrArg (fun x => (eα x).val) heq
      simpa using this
    · left
      exact (bitAt_maskOfFinset eα X i).mpr ⟨hi, hmem⟩
  · rintro (hbit | rfl)
    · exact ⟨hi, Or.inr ((bitAt_maskOfFinset eα X i).mp hbit).2⟩
    · exact ⟨hi, Or.inl (by simp)⟩

theorem validSlots_enc_dec {S Q M : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hlen : L.length ≤ S) (hall : ∀ s ∈ L, s.1 < Q ∧ s.2.1 < M ∧ s.2.2 < M) :
    encSlotState Q M L < (Q * M * M + 1) ^ S ∧
    decSlotState S Q M (encSlotState Q M L) = L := by
  have hBase : 1 ≤ Q * M * M + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hlt_items : ∀ x ∈ L.map (fun s => encSlot M s.1 s.2.1 s.2.2),
      x + 1 < Q * M * M + 1 := by
    intro x hx
    obtain ⟨⟨q, B, R⟩, hsL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hq, hB, hR⟩ := hall (q, B, R) hsL
    exact Nat.succ_lt_succ (encSlot_lt hq hB hR)
  have hlt1 : encSlotState Q M L < (Q * M * M + 1) ^ L.length := by
    simpa [encSlotState] using encSlots_lt hBase hlt_items
  have hpow : (Q * M * M + 1) ^ L.length ≤ (Q * M * M + 1) ^ S :=
    Nat.pow_le_pow_right hBase hlen
  refine ⟨lt_of_lt_of_le hlt1 hpow, ?_⟩
  simp only [decSlotState, encSlotState]
  rw [decSlots_encSlots S (by simpa using hlen) hlt_items]
  clear hlt_items hlt1 hpow hlen
  induction L with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨q, B, R⟩
    obtain ⟨_, hB, hR⟩ := hall (q, B, R) List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := dec_encSlot (q := q) hB hR
    simp only [List.map_cons, h1, h2, h3]
    congr 1
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem getElem_addRightBefore {S a : ℕ} :
    ∀ (j : ℕ) (slots : List (ℕ × ℕ × ℕ)) (k : ℕ) (hk : k < slots.length),
      (addRightBefore S a j slots)[k]'(by simp [hk]) =
        if k < j then (slots[k].1, slots[k].2.1, setBit S slots[k].2.2 a)
        else slots[k]
  | 0, _, _, _ => by simp [addRightBefore]
  | _ + 1, [], _, hk => by simp at hk
  | _ + 1, (_, _, _) :: _, 0, _ => by simp [addRightBefore]
  | j + 1, (_, _, _) :: tl, k + 1, hk => by
    simp only [addRightBefore, List.getElem_cons_succ, Nat.add_lt_add_iff_right]
    exact getElem_addRightBefore j tl k (by simpa using hk)

theorem getElem_insertAt {β : Type*} :
    ∀ (m k : ℕ) (x : β) (l : List β) (hm : m ≤ l.length)
      (hk : k < (insertAt m x l).length),
      (insertAt m x l)[k]'hk =
        if h1 : k < m then l[k]'(by omega)
        else if h2 : k = m then x
        else l[k - 1]'(by simp at hk; omega)
  | 0, 0, _, _, _, _ => by simp [insertAt]
  | 0, _ + 1, _, _, _, _ => by simp [insertAt]
  | _ + 1, _, _, [], hm, _ => by simp at hm
  | _ + 1, 0, _, _ :: _, _, _ => by simp [insertAt]
  | m + 1, k + 1, x, _ :: ys, hm, hk => by
    simp only [insertAt, List.getElem_cons_succ]
    rw [getElem_insertAt m k x ys (by simpa using hm) (by simpa [insertAt] using hk)]
    by_cases h1 : k < m
    · simp [h1]
    · by_cases h2 : k = m
      · simp [h2]
      · have h3 : ¬ k + 1 < m + 1 := by omega
        have h4 : k + 1 ≠ m + 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        cases k with
        | zero => omega
        | succ k' => rfl

theorem mem_insertAt {β : Type*} (x : β) :
    ∀ (k : ℕ) (l : List β) (y : β), y ∈ insertAt k x l ↔ y = x ∨ y ∈ l
  | 0, _, _ => by simp [insertAt]
  | _ + 1, [], _ => by simp [insertAt]
  | k + 1, _ :: ys, y => by simp [insertAt, mem_insertAt x k ys y]; tauto

theorem pairwise_insertAt {β : Type*} [LinearOrder β] (x : β) :
    ∀ (k : ℕ) (l : List β), l.Pairwise (· < ·) → k ≤ l.length →
      (∀ u (hu : u < l.length), u < k → l[u]'hu < x) →
      (∀ u (hu : u < l.length), k ≤ u → x < l[u]'hu) →
      (insertAt k x l).Pairwise (· < ·)
  | 0, _, hpw, _, _, hgt => by
    simp only [insertAt, List.pairwise_cons]
    refine ⟨fun y hy => ?_, hpw⟩
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hy
    exact hgt u hu (Nat.zero_le u)
  | _ + 1, [], _, hk, _, _ => by simp at hk
  | k + 1, y :: ys, hpw, hle, hlt, hgt => by
    simp only [insertAt, List.pairwise_cons]
    refine ⟨fun z hz => ?_, pairwise_insertAt x k ys (List.pairwise_cons.mp hpw).2
      (by simpa using hle)
      (fun u hu huk => hlt (u + 1) (by simpa using hu) (by omega))
      (fun u hu huk => hgt (u + 1) (by simpa using hu) (by omega))⟩
    rcases (mem_insertAt x k ys z).mp hz with rfl | hys
    · exact hlt 0 (by simp) (Nat.zero_lt_succ k)
    · exact (List.pairwise_cons.mp hpw).1 z hys

theorem filter_lt_length_iff {β : Type*} [LinearOrder β] (x : β) :
    ∀ (l : List β), l.Pairwise (· < ·) → x ∉ l →
      ∀ k (hk : k < l.length),
        k < (l.filter (fun i => decide (i < x))).length ↔ l[k]'hk < x
  | [], _, _, _, hk => by simp at hk
  | y :: ys, hpw, hni, k, hk => by
    have hys_pw := (List.pairwise_cons.mp hpw).2
    have hy_lt := (List.pairwise_cons.mp hpw).1
    have hni_ys : x ∉ ys := fun h => hni (List.mem_cons_of_mem y h)
    have hyne : y ≠ x := fun h => hni (h ▸ List.mem_cons_self)
    by_cases hyx : y < x
    · simp only [List.filter_cons, hyx, decide_true, ↓reduceIte, List.length_cons]
      cases k with
      | zero => simp [hyx]
      | succ k' =>
        simp only [List.getElem_cons_succ, Nat.add_lt_add_iff_right]
        exact filter_lt_length_iff x ys hys_pw hni_ys k' (by simpa using hk)
    · have hxy : x < y := lt_of_le_of_ne (not_lt.mp hyx) hyne.symm
      have hnil : ys.filter (fun i => decide (i < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        simp [not_lt.mpr (le_of_lt (lt_trans hxy (hy_lt z hz)))]
      simp only [List.filter_cons, hyx, decide_false, Bool.false_eq_true, ↓reduceIte,
        hnil, List.length_nil]
      cases k with
      | zero => simp [hyx]
      | succ k' =>
        have hz := hy_lt _ (List.getElem_mem (by simpa using hk : k' < ys.length))
        simp [not_lt.mpr (le_of_lt (lt_trans hxy hz))]

end FinNFA

/-! ### Trace Concatenation, Trace Star, and Levi Interleavings -/

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-- Trace language concatenation `𝒦₁ · 𝒦₂ = {x * y | x ∈ 𝒦₁, y ∈ 𝒦₂}`. -/
def traceConcat (K₁ K₂ : Set D.TraceMonoid) : Set D.TraceMonoid :=
  {t | ∃ x ∈ K₁, ∃ y ∈ K₂, t = x * y}

/-- Membership in `traceConcat`. -/
theorem mem_traceConcat {K₁ K₂ : Set D.TraceMonoid} {t : D.TraceMonoid} :
    t ∈ D.traceConcat K₁ K₂ ↔ ∃ x ∈ K₁, ∃ y ∈ K₂, t = x * y := Iff.rfl

/-- Trace Kleene star `𝒦* = {t₁ * ⋯ * tₘ | ∀ i, tᵢ ∈ 𝒦}`. -/
def traceStar (K : Set D.TraceMonoid) : Set D.TraceMonoid :=
  {t | ∃ ts : List D.TraceMonoid, (∀ x ∈ ts, x ∈ K) ∧ t = ts.prod}

/-- Membership in `traceStar`. -/
theorem mem_traceStar {K : Set D.TraceMonoid} {t : D.TraceMonoid} :
    t ∈ D.traceStar K ↔ ∃ ts : List D.TraceMonoid, (∀ x ∈ ts, x ∈ K) ∧ t = ts.prod := Iff.rfl

/-- A word of length `≤ 1` has a unique representative under trace equivalence. -/
theorem eq_of_toTrace_eq_of_length_le_one {u v : List α} (h : D.toTrace u = D.toTrace v)
    (hu : u.length ≤ 1) : u = v := by
  have hlen : u.length = v.length := by
    simpa [D.traceLength_toTrace] using congrArg D.traceLength h
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a u' =>
    cases u' with
    | nil =>
      cases v with
      | nil => simp at hlen
      | cons b v' =>
        cases v' with
        | nil =>
          have ha : a ∈ D.traceAlph (D.toTrace [b]) := by
            rw [← h, D.mem_traceAlph_toTrace]; exact List.mem_cons_self
          rw [D.mem_traceAlph_toTrace, List.mem_singleton] at ha
          rw [ha]
        | cons _ _ => simp at hlen
    | cons _ _ => simp at hu

theorem indepMaskLetter_maskOfFinset [DecidableEq α] [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) (X : Finset α) (a : α) :
    FinNFA.indepMaskLetter S (D.depFn eα) (FinNFA.maskOfFinset eα X) (eα a).val = true ↔
      ∀ b ∈ X, D.indep b a := by
  rw [FinNFA.indepMaskLetter_eq_true]
  constructor
  · intro h b hb
    rw [D.indep_iff_not_rel]
    have hbit := (FinNFA.bitAt_maskOfFinset_apply eα X b).mpr hb
    have hf := h (eα b).val (eα b).isLt hbit
    rw [D.depFn_apply] at hf
    simpa using hf
  · intro h bi hbi hbit
    obtain ⟨_, hbX⟩ := (FinNFA.bitAt_maskOfFinset eα X bi).mp hbit
    have hind := h (eα.symm ⟨bi, hbi⟩) hbX
    have heq : (eα (eα.symm ⟨bi, hbi⟩)).val = bi := by simp
    rw [← heq, D.depFn_apply]
    simp [hind.not_rel]

/-- Two-factor Levi interleaving: if `[w] = t₁ * t₂`, then `w` can be tagged by `false` (left)
and `true` (right) so left-tagged letters form `t₁`, right-tagged letters form `t₂`, and every
right-tagged letter preceding a left-tagged letter is independent of it. -/
theorem exists_interleaving_of_toTrace_eq_mul (w : List α) :
    ∀ (t₁ t₂ : D.TraceMonoid), D.toTrace w = t₁ * t₂ →
      ∃ s : List (α × Bool),
        s.map Prod.fst = w ∧
        D.toTrace ((s.filter (fun p => !p.2)).map Prod.fst) = t₁ ∧
        D.toTrace ((s.filter (fun p => p.2)).map Prod.fst) = t₂ ∧
        ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
          s[i].2 = true → s[j].2 = false → D.indep s[i].1 s[j].1 := by
  induction w with
  | nil =>
    intro t₁ t₂ h
    have hlen : D.traceLength t₁ + D.traceLength t₂ = 0 := by
      have := congrArg D.traceLength h.symm
      simpa [D.traceLength_mul] using this
    have ht₁ : t₁ = 1 := D.traceLength_eq_zero_iff.mp (by omega)
    have ht₂ : t₂ = 1 := D.traceLength_eq_zero_iff.mp (by omega)
    exact ⟨[], rfl, by simp [ht₁], by simp [ht₂], fun _ _ hi => by simp at hi⟩
  | cons a w' ih =>
    intro t₁ t₂ h
    have haw : D.toTrace (a :: w') = D.toTrace [a] * D.toTrace w' := by
      rw [← D.toTrace_append]; rfl
    rw [haw] at h
    obtain ⟨u, v, x, z, ha_eq, hw'_eq, ht₁_eq, ht₂_eq, hvx⟩ := D.levi_lemma h
    have hlen_a : D.traceLength u + D.traceLength v = 1 := by
      have := congrArg D.traceLength ha_eq.symm
      simpa [D.traceLength_mul] using this
    rcases Nat.eq_zero_or_pos (D.traceLength v) with hv0 | hvpos
    · have hv1 : v = 1 := D.traceLength_eq_zero_iff.mp hv0
      subst hv1
      have hu : u = D.toTrace [a] := by simpa using ha_eq.symm
      subst hu
      have hz : z = t₂ := by simpa using ht₂_eq.symm
      rw [hz] at hw'_eq
      obtain ⟨s, hs_map, hs_l, hs_r, hs_ind⟩ := ih x t₂ hw'_eq
      refine ⟨(a, false) :: s, by simp [hs_map], ?_, ?_, ?_⟩
      · simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.map_cons]
        rw [show D.toTrace (a :: (s.filter (fun p => !p.2)).map Prod.fst) =
            D.toTrace [a] * D.toTrace ((s.filter (fun p => !p.2)).map Prod.fst) from by
            rw [← D.toTrace_append]; rfl, hs_l, ht₁_eq]
      · simpa using hs_r
      · intro i j hi hj hij hsi hsj
        cases i with
        | zero => simp at hsi
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact hs_ind i' j' (by simpa using hi) (by simpa using hj) (by omega) hsi hsj
    · have hu0 : D.traceLength u = 0 := by omega
      have hu1 : u = 1 := D.traceLength_eq_zero_iff.mp hu0
      subst hu1
      have hv : v = D.toTrace [a] := by simpa using ha_eq.symm
      subst hv
      have hx : x = t₁ := by simpa using ht₁_eq.symm
      rw [hx] at hw'_eq hvx
      obtain ⟨s, hs_map, hs_l, hs_r, hs_ind⟩ := ih t₁ z hw'_eq
      refine ⟨(a, true) :: s, by simp [hs_map], ?_, ?_, ?_⟩
      · simpa using hs_l
      · simp only [List.filter_cons, ↓reduceIte, List.map_cons]
        rw [show D.toTrace (a :: (s.filter (fun p => p.2)).map Prod.fst) =
            D.toTrace [a] * D.toTrace ((s.filter (fun p => p.2)).map Prod.fst) from by
            rw [← D.toTrace_append]; rfl, hs_r, ht₂_eq]
      · intro i j hi hj hij hsi hsj
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < s.length := by simpa using hj
            have hsj' : s[j'].2 = false := by simpa using hsj
            have hmem : s[j'].1 ∈ (s.filter (fun p => !p.2)).map Prod.fst := by
              rw [List.mem_map]
              exact ⟨s[j'], List.mem_filter.mpr ⟨List.getElem_mem hj', by simp [hsj']⟩, rfl⟩
            have halph : s[j'].1 ∈ D.traceAlph t₁ := by
              rw [← hs_l, D.mem_traceAlph_toTrace]
              exact hmem
            exact D.traceIndep_iff.mp hvx a
              (by rw [D.mem_traceAlph_toTrace]; exact List.mem_cons_self) s[j'].1 halph
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact hs_ind i' j' (by simpa using hi) (by simpa using hj) (by omega) hsi hsj

/-- Effective correctness of `FinNFA.traceConcatNFA` for `𝒦₁ · 𝒦₂`. -/
theorem acceptsTrace_traceConcatNFA [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A₁ A₂ : FinNFA} {K₁ K₂ : Set D.TraceMonoid}
    (h₁ : D.AcceptsTrace eα A₁ K₁) (h₂ : D.AcceptsTrace eα A₂ K₂) :
    D.AcceptsTrace eα (FinNFA.traceConcatNFA S (D.depFn eα) A₁ A₂) (D.traceConcat K₁ K₂) := by
  classical
  have hstep_iff : ∀ p₁ p₂ B a q, p₁ < A₁.numStates → p₂ < A₂.numStates → B < 2 ^ S →
      ((FinNFA.traceConcatNFA S (D.depFn eα) A₁ A₂).Step
          (FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂ B) (eα a).val q ↔
        (∃ p₁', A₁.Step p₁ (eα a).val p₁' ∧
          FinNFA.indepMaskLetter S (D.depFn eα) B (eα a).val = true ∧
          q = FinNFA.enc3 A₂.numStates (2 ^ S) p₁' p₂ B) ∨
        (∃ p₂', A₂.Step p₂ (eα a).val p₂' ∧
          q = FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂' (FinNFA.setBit S B (eα a).val))) := by
    intro p₁ p₂ B a q hp₁ hp₂ hB
    rw [FinNFA.step_iff]
    simp only [FinNFA.traceConcatNFA, List.mem_append, List.mem_flatMap, List.mem_range,
      FinNFA.mem_validTrans]
    constructor
    · rintro ⟨_, _, htr | htr⟩
      · obtain ⟨⟨t1, ta, t3⟩, ⟨htr1, ht1lt, ht3lt⟩, hrest⟩ := htr
        by_cases hta : ta < S
        · simp only [hta, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hrest
          obtain ⟨q₂, hq₂lt, B', hB'lt, hcond⟩ := hrest
          by_cases hind : FinNFA.indepMaskLetter S (D.depFn eα) B' ta = true
          · simp only [hind, ↓reduceIte, Option.some.injEq] at hcond
            have hsrc := (Prod.mk.inj hcond).1
            have hsym := (Prod.mk.inj (Prod.mk.inj hcond).2).1
            have hdst := (Prod.mk.inj (Prod.mk.inj hcond).2).2
            obtain ⟨rfl, rfl, rfl⟩ := FinNFA.enc3_inj hq₂lt hp₂ hB'lt hB hsrc
            subst hsym; subst hdst
            exact Or.inl ⟨t3, FinNFA.step_iff.mpr ⟨ht1lt, ht3lt, htr1⟩, hind, rfl⟩
          · simp [hind] at hcond
        · simp [hta] at hrest
      · obtain ⟨q₁, hq₁lt, ⟨t1, ta, t3⟩, ⟨htr2, ht1lt, ht3lt⟩, hrest⟩ := htr
        by_cases hta : ta < S
        · simp only [hta, ↓reduceIte, List.mem_map, List.mem_range] at hrest
          obtain ⟨B', hB'lt, heq⟩ := hrest
          have hsrc := (Prod.mk.inj heq).1
          have hsym := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hdst := (Prod.mk.inj (Prod.mk.inj heq).2).2
          obtain ⟨rfl, rfl, rfl⟩ := FinNFA.enc3_inj ht1lt hp₂ hB'lt hB hsrc
          subst hsym; subst hdst
          exact Or.inr ⟨t3, FinNFA.step_iff.mpr ⟨ht1lt, ht3lt, htr2⟩, rfl⟩
        · simp [hta] at hrest
    · rintro (⟨p₁', hst1, hind, rfl⟩ | ⟨p₂', hst2, rfl⟩)
      · obtain ⟨_, hp₁'lt, htr1⟩ := FinNFA.step_iff.mp hst1
        refine ⟨FinNFA.enc3_lt hp₁ hp₂ hB, FinNFA.enc3_lt hp₁'lt hp₂ hB, Or.inl ?_⟩
        refine ⟨(p₁, (eα a).val, p₁'), ⟨htr1, hp₁, hp₁'lt⟩, ?_⟩
        simp only [(eα a).isLt, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_filterMap]
        exact ⟨p₂, hp₂, B, hB, by simp [hind]⟩
      · obtain ⟨_, hp₂'lt, htr2⟩ := FinNFA.step_iff.mp hst2
        refine ⟨FinNFA.enc3_lt hp₁ hp₂ hB, FinNFA.enc3_lt hp₁ hp₂'lt (FinNFA.setBit_lt S B _),
          Or.inr ?_⟩
        refine ⟨p₁, hp₁, (p₂, (eα a).val, p₂'), ⟨htr2, hp₂, hp₂'lt⟩, ?_⟩
        simp only [(eα a).isLt, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨B, hB, rfl⟩
  have hsound : ∀ w p₁ p₂ X q, p₁ < A₁.numStates → p₂ < A₂.numStates →
      (FinNFA.traceConcatNFA S (D.depFn eα) A₁ A₂).Reach
        (FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂ (FinNFA.maskOfFinset eα X))
        (w.map fun a => (eα a).val) q →
      ∃ u v q₁ q₂,
        q₁ < A₁.numStates ∧ q₂ < A₂.numStates ∧
        q = FinNFA.enc3 A₂.numStates (2 ^ S) q₁ q₂ (FinNFA.maskOfFinset eα (X ∪ v.toFinset)) ∧
        A₁.Reach p₁ (u.map fun a => (eα a).val) q₁ ∧
        A₂.Reach p₂ (v.map fun a => (eα a).val) q₂ ∧
        (∀ b ∈ X, ∀ a ∈ u, D.indep b a) ∧
        D.toTrace w = D.toTrace u * D.toTrace v := by
    intro w
    induction w with
    | nil =>
      intro p₁ p₂ X q hp₁ hp₂ hr
      rw [List.map_nil, FinNFA.reach_nil] at hr
      refine ⟨[], [], p₁, p₂, hp₁, hp₂, by simpa using hr.2.symm,
        FinNFA.reach_nil.mpr ⟨hp₁, rfl⟩, FinNFA.reach_nil.mpr ⟨hp₂, rfl⟩,
        by simp, by simp⟩
    | cons a ws ih =>
      intro p₁ p₂ X q hp₁ hp₂ hr
      rw [List.map_cons, FinNFA.reach_cons] at hr
      obtain ⟨mid, hst, hr'⟩ := hr
      rcases (hstep_iff p₁ p₂ _ a mid hp₁ hp₂ (FinNFA.maskOfFinset_lt eα X)).mp hst with
        ⟨p₁', hst1, hind, rfl⟩ | ⟨p₂', hst2, rfl⟩
      · have hindX : ∀ b ∈ X, D.indep b a :=
          (D.indepMaskLetter_maskOfFinset eα X a).mp hind
        obtain ⟨u, v, q₁, q₂, hq₁, hq₂, hqeq, hr1, hr2, hXu, htr⟩ :=
          ih p₁' p₂ X q (FinNFA.step_iff.mp hst1).2.1 hp₂ hr'
        refine ⟨a :: u, v, q₁, q₂, hq₁, hq₂, hqeq,
          FinNFA.reach_cons.mpr ⟨p₁', hst1, hr1⟩, hr2, ?_, ?_⟩
        · intro b hb x hx
          rcases List.mem_cons.mp hx with rfl | hxu
          · exact hindX b hb
          · exact hXu b hb x hxu
        · rw [show D.toTrace (a :: ws) = D.toTrace [a] * D.toTrace ws from by
              rw [← D.toTrace_append]; rfl,
            show D.toTrace (a :: u) = D.toTrace [a] * D.toTrace u from by
              rw [← D.toTrace_append]; rfl, htr, mul_assoc]
      · rw [← FinNFA.maskOfFinset_insert eα X a] at hr'
        obtain ⟨u, v, q₁, q₂, hq₁, hq₂, hqeq, hr1, hr2, hXu, htr⟩ :=
          ih p₁ p₂' (insert a X) q hp₁ (FinNFA.step_iff.mp hst2).2.1 hr'
        have hcomm : D.toTrace [a] * D.toTrace u = D.toTrace u * D.toTrace [a] := by
          apply D.mul_comm_of_traceIndep
          rw [D.traceIndep_iff]
          intro x hx y hy
          rw [D.mem_traceAlph_toTrace, List.mem_singleton] at hx
          rw [D.mem_traceAlph_toTrace] at hy
          subst hx
          exact hXu x (Finset.mem_insert_self x X) y hy
        have hset : insert a X ∪ v.toFinset = X ∪ (a :: v).toFinset := by
          ext c; simp
        refine ⟨u, a :: v, q₁, q₂, hq₁, hq₂, by simpa [hset] using hqeq,
          hr1, FinNFA.reach_cons.mpr ⟨p₂', hst2, hr2⟩,
          fun b hb x hx => hXu b (Finset.mem_insert_of_mem hb) x hx, ?_⟩
        rw [show D.toTrace (a :: ws) = D.toTrace [a] * D.toTrace ws from by
            rw [← D.toTrace_append]; rfl,
          show D.toTrace (a :: v) = D.toTrace [a] * D.toTrace v from by
            rw [← D.toTrace_append]; rfl, htr, ← mul_assoc, hcomm, mul_assoc]
  have hcomplete : ∀ (s : List (α × Bool)) p₁ p₂ q₁ q₂ X,
      (∀ b ∈ X, ∀ i (hi : i < s.length), s[i].2 = false → D.indep b s[i].1) →
      (∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
        s[i].2 = true → s[j].2 = false → D.indep s[i].1 s[j].1) →
      A₁.Reach p₁ (((s.filter (fun p => !p.2)).map Prod.fst).map fun a => (eα a).val) q₁ →
      A₂.Reach p₂ (((s.filter (fun p => p.2)).map Prod.fst).map fun a => (eα a).val) q₂ →
      (FinNFA.traceConcatNFA S (D.depFn eα) A₁ A₂).Reach
        (FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂ (FinNFA.maskOfFinset eα X))
        ((s.map Prod.fst).map fun a => (eα a).val)
        (FinNFA.enc3 A₂.numStates (2 ^ S) q₁ q₂
          (FinNFA.maskOfFinset eα (X ∪ ((s.filter (fun p => p.2)).map Prod.fst).toFinset))) := by
    intro s
    induction s with
    | nil =>
      intro p₁ p₂ q₁ q₂ X _ _ hr1 hr2
      simp only [List.filter_nil, List.map_nil, FinNFA.reach_nil] at hr1 hr2 ⊢
      rcases hr1 with ⟨hp1, rfl⟩
      rcases hr2 with ⟨hp2, rfl⟩
      exact ⟨FinNFA.enc3_lt hp1 hp2 (FinNFA.maskOfFinset_lt eα _), by simp⟩
    | cons hd tl ih =>
      intro p₁ p₂ q₁ q₂ X hX hind hr1 hr2
      rcases hd with ⟨a, flag⟩
      cases flag with
      | false =>
        simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.map_cons,
          FinNFA.reach_cons] at hr1 ⊢
        simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte] at hr2 ⊢
        obtain ⟨p₁', hst1, hr1'⟩ := hr1
        have hXa : ∀ b ∈ X, D.indep b a := fun b hb => hX b hb 0 (by simp) rfl
        have hstepC : (FinNFA.traceConcatNFA S (D.depFn eα) A₁ A₂).Step
            (FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂ (FinNFA.maskOfFinset eα X)) (eα a).val
            (FinNFA.enc3 A₂.numStates (2 ^ S) p₁' p₂ (FinNFA.maskOfFinset eα X)) :=
          (hstep_iff p₁ p₂ _ a _ (FinNFA.step_iff.mp hst1).1 hr2.lt_left
            (FinNFA.maskOfFinset_lt eα X)).mpr
            (Or.inl ⟨p₁', hst1, (D.indepMaskLetter_maskOfFinset eα X a).mpr hXa, rfl⟩)
        refine ⟨_, hstepC, ih p₁' p₂ q₁ q₂ X ?_ ?_ hr1' hr2⟩
        · intro b hb i hi hfl; exact hX b hb (i + 1) (by simpa using hi) hfl
        · intro i j hi hj hij hsi hsj
          exact hind (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hsi hsj
      | true =>
        simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr1
        simp only [List.filter_cons, ↓reduceIte, List.map_cons, FinNFA.reach_cons] at hr2 ⊢
        obtain ⟨p₂', hst2, hr2'⟩ := hr2
        have hstepC : (FinNFA.traceConcatNFA S (D.depFn eα) A₁ A₂).Step
            (FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂ (FinNFA.maskOfFinset eα X)) (eα a).val
            (FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂' (FinNFA.maskOfFinset eα (insert a X))) := by
          rw [FinNFA.maskOfFinset_insert eα X a]
          exact (hstep_iff p₁ p₂ _ a _ hr1.lt_left (FinNFA.step_iff.mp hst2).1
            (FinNFA.maskOfFinset_lt eα X)).mpr (Or.inr ⟨p₂', hst2, rfl⟩)
        have hset : insert a X ∪ ((tl.filter (fun p => p.2)).map Prod.fst).toFinset =
            X ∪ (a :: (tl.filter (fun p => p.2)).map Prod.fst).toFinset := by
          ext c; simp
        rw [← hset]
        refine ⟨_, hstepC, ih p₁ p₂' q₁ q₂ (insert a X) ?_ ?_ hr1 hr2'⟩
        · intro b hb i hi hfl
          rcases Finset.mem_insert.mp hb with rfl | hbX
          · exact hind 0 (i + 1) (by simp) (by simpa using hi) (by omega) rfl hfl
          · exact hX b hbX (i + 1) (by simpa using hi) hfl
        · intro i j hi hj hij hsi hsj
          exact hind (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hsi hsj
  rw [D.acceptsTrace_iff]
  intro w
  rw [FinNFA.mem_accepts, D.mem_traceConcat]
  constructor
  · rintro ⟨t₁, ht₁, t₂, ht₂, htr⟩
    obtain ⟨s, hs_map, hs_l, hs_r, hs_ind⟩ := D.exists_interleaving_of_toTrace_eq_mul w t₁ t₂ htr
    have hacc1 : ((s.filter (fun p => !p.2)).map Prod.fst).map (fun a => (eα a).val) ∈
        A₁.accepts := (D.acceptsTrace_iff.mp h₁ _).mp (hs_l.symm ▸ ht₁)
    have hacc2 : ((s.filter (fun p => p.2)).map Prod.fst).map (fun a => (eα a).val) ∈
        A₂.accepts := (D.acceptsTrace_iff.mp h₂ _).mp (hs_r.symm ▸ ht₂)
    obtain ⟨p₁, hp₁, q₁, hq₁, hr1⟩ := FinNFA.mem_accepts.mp hacc1
    obtain ⟨p₂, hp₂, q₂, hq₂, hr2⟩ := FinNFA.mem_accepts.mp hacc2
    have hrC := hcomplete s p₁ p₂ q₁ q₂ ∅ (by simp) hs_ind hr1 hr2
    rw [hs_map, FinNFA.maskOfFinset_empty] at hrC
    refine ⟨FinNFA.enc3 A₂.numStates (2 ^ S) p₁ p₂ 0, ?_,
      FinNFA.enc3 A₂.numStates (2 ^ S) q₁ q₂
        (FinNFA.maskOfFinset eα (∅ ∪ ((s.filter (fun p => p.2)).map Prod.fst).toFinset)),
      ?_, hrC⟩
    · simp only [FinNFA.traceConcatNFA, List.mem_flatMap, List.mem_map, FinNFA.mem_validInit]
      exact ⟨p₁, ⟨hp₁, hr1.lt_left⟩, p₂, ⟨hp₂, hr2.lt_left⟩, rfl⟩
    · simp only [FinNFA.traceConcatNFA, List.mem_flatMap, List.mem_map, List.mem_range,
        FinNFA.mem_validAccept]
      exact ⟨q₁, ⟨hq₁, hr1.lt_right⟩, q₂, ⟨hq₂, hr2.lt_right⟩, _, FinNFA.maskOfFinset_lt eα _, rfl⟩
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [FinNFA.traceConcatNFA, List.mem_flatMap, List.mem_map, List.mem_range,
      FinNFA.mem_validInit, FinNFA.mem_validAccept] at hp hq
    obtain ⟨p₁, ⟨hp₁, hp₁lt⟩, p₂, ⟨hp₂, hp₂lt⟩, rfl⟩ := hp
    obtain ⟨q₁', ⟨hq₁', _⟩, q₂', ⟨hq₂', hq₂'lt⟩, B', hB'lt, rfl⟩ := hq
    rw [← FinNFA.maskOfFinset_empty eα] at hr
    obtain ⟨u, v, q₁, q₂, _, hq₂lt, heq, hr1, hr2, _, htr⟩ := hsound w p₁ p₂ ∅ _ hp₁lt hp₂lt hr
    obtain ⟨rfl, rfl, _⟩ :=
      FinNFA.enc3_inj hq₂'lt hq₂lt hB'lt (FinNFA.maskOfFinset_lt eα _) heq
    have huK : D.toTrace u ∈ K₁ :=
      (D.acceptsTrace_iff.mp h₁ u).mpr (FinNFA.mem_accepts.mpr ⟨p₁, hp₁, q₁', hq₁', hr1⟩)
    have hvK : D.toTrace v ∈ K₂ :=
      (D.acceptsTrace_iff.mp h₂ v).mpr (FinNFA.mem_accepts.mpr ⟨p₂, hp₂, q₂', hq₂', hr2⟩)
    exact ⟨D.toTrace u, huK, D.toTrace v, hvK, htr⟩

/-- Recognizable trace languages are closed under trace concatenation. -/
theorem isRecognizable_traceConcat [Finite α] {K₁ K₂ : Set D.TraceMonoid}
    (h₁ : D.IsRecognizable K₁) (h₂ : D.IsRecognizable K₂) :
    D.IsRecognizable (D.traceConcat K₁ K₂) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let eα := Fintype.equivFin α
  obtain ⟨A₁, hA₁⟩ := D.exists_finNFA_of_isRecognizable eα h₁
  obtain ⟨A₂, hA₂⟩ := D.exists_finNFA_of_isRecognizable eα h₂
  exact (D.acceptsTrace_traceConcatNFA eα hA₁ hA₂).isRecognizable

/-! ### Multi-Factor Levi Assignment and Connectedness Active-Slot Bound -/

/-- Merge a 2-way interleaving `s : List (α × Bool)` with a tagging `tag'` of its right-tagged
letters into a `Fin (m + 1)` tagging. -/
private def mergeTag {m : ℕ} :
    List (α × Bool) → List (α × Fin m) → List (α × Fin (m + 1))
  | [], _ => []
  | (a, false) :: s, tag' => (a, 0) :: mergeTag s tag'
  | (a, true) :: s, [] => (a, 0) :: mergeTag s []
  | (a, true) :: s, (_, i) :: tag' => (a, i.succ) :: mergeTag s tag'

private theorem mergeTag_zero_false {m : ℕ} :
    ∀ (s : List (α × Bool)) (tag' : List (α × Fin m)) (j : ℕ),
      tag'.map Prod.fst = (s.filter (fun p => p.2)).map Prod.fst →
      (hj : j < (mergeTag s tag').length) → (hj' : j < s.length) →
      (mergeTag s tag')[j].2 = 0 → s[j].2 = false
  | [], _, _, _, hj, _, _ => by simp [mergeTag] at hj
  | (_, false) :: _, _, 0, _, _, _, _ => rfl
  | (_, false) :: ps, tag', j + 1, hmap, hj, hj', hzero =>
    mergeTag_zero_false ps tag' j (by simpa using hmap) (by simpa [mergeTag] using hj)
      (by simpa using hj') (by simpa [mergeTag] using hzero)
  | (_, true) :: _, [], _, hmap, _, _, _ => by simp at hmap
  | (_, true) :: _, (_, _) :: _, 0, _, _, _, hzero => by simp [mergeTag] at hzero
  | (_, true) :: ps, (_, _) :: qs, j + 1, hmap, hj, hj', hzero =>
    mergeTag_zero_false ps qs j (by simpa using (List.cons.inj (by simpa using hmap)).2)
      (by simpa [mergeTag] using hj) (by simpa using hj') (by simpa [mergeTag] using hzero)

private theorem mergeTag_ne_zero {m : ℕ} :
    ∀ (s : List (α × Bool)) (tag' : List (α × Fin m)) (j : ℕ),
      tag'.map Prod.fst = (s.filter (fun p => p.2)).map Prod.fst →
      (hj : j < (mergeTag s tag').length) → (mergeTag s tag')[j].2 ≠ 0 →
      ∃ k, ∃ hk : k < tag'.length,
        tag'[k].1 = (mergeTag s tag')[j].1 ∧ (tag'[k].2).succ = (mergeTag s tag')[j].2
  | [], _, _, _, hj, _ => by simp [mergeTag] at hj
  | (_, false) :: _, _, 0, _, _, hne => by simp [mergeTag] at hne
  | (_, false) :: ps, tag', j + 1, hmap, hj, hne =>
    mergeTag_ne_zero ps tag' j (by simpa using hmap) (by simpa [mergeTag] using hj)
      (by simpa [mergeTag] using hne)
  | (_, true) :: _, [], _, hmap, _, _ => by simp at hmap
  | (c, true) :: _, (d, idq) :: _, 0, hmap, _, _ =>
    ⟨0, by simp, by simp [mergeTag, (List.cons.inj (by simpa using hmap)).1], by simp [mergeTag]⟩
  | (_, true) :: ps, (_, _) :: qs, j + 1, hmap, hj, hne => by
    obtain ⟨k, hk, h1, h2⟩ :=
      mergeTag_ne_zero ps qs j (by simpa using (List.cons.inj (by simpa using hmap)).2)
        (by simpa [mergeTag] using hj) (by simpa [mergeTag] using hne)
    exact ⟨k + 1, by simpa using hk, h1, h2⟩

private theorem mergeTag_props {m : ℕ} :
    ∀ (s : List (α × Bool)) (tag' : List (α × Fin m)),
      tag'.map Prod.fst = (s.filter (fun p => p.2)).map Prod.fst →
      (mergeTag s tag').map Prod.fst = s.map Prod.fst ∧
      ((mergeTag s tag').filter (fun p => p.2 == 0)).map Prod.fst =
        (s.filter (fun p => !p.2)).map Prod.fst ∧
      (∀ i : Fin m, ((mergeTag s tag').filter (fun p => p.2 == i.succ)).map Prod.fst =
        (tag'.filter (fun p => p.2 == i)).map Prod.fst) ∧
      ((∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
          s[i].2 = true → s[j].2 = false → D.indep s[i].1 s[j].1) →
        (∀ i j (hi : i < tag'.length) (hj : j < tag'.length), i < j →
          tag'[i].2 > tag'[j].2 → D.indep tag'[i].1 tag'[j].1) →
        ∀ i j (hi : i < (mergeTag s tag').length) (hj : j < (mergeTag s tag').length), i < j →
          (mergeTag s tag')[i].2 > (mergeTag s tag')[j].2 →
          D.indep (mergeTag s tag')[i].1 (mergeTag s tag')[j].1) := by
  intro s
  induction s with
  | nil =>
    intro tag' hmap
    cases tag' with
    | nil => exact ⟨rfl, rfl, fun _ => rfl, fun _ _ _ _ hi => by simp [mergeTag] at hi⟩
    | cons _ _ => simp at hmap
  | cons hd tl ih =>
    rcases hd with ⟨a, flag⟩
    cases flag with
    | false =>
      intro tag' hmap
      simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte] at hmap
      obtain ⟨hm, h0, hsucc, hind⟩ := ih tag' hmap
      refine ⟨by simp [mergeTag, hm], by simp [mergeTag, h0], fun i => ?_, ?_⟩
      · have hne : ((0 : Fin (m + 1)) == i.succ) = false :=
          beq_false_of_ne (Fin.succ_ne_zero i).symm
        simp only [mergeTag, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
        exact hsucc i
      · intro hs_ind htag_ind i j hi hj hij hgt
        cases i with
        | zero =>
          simp only [mergeTag, List.getElem_cons_zero] at hgt
          exact absurd hgt (Nat.not_lt_zero _)
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact hind
              (fun u v hu hv huv hsu hsv =>
                hs_ind (u + 1) (v + 1) (by simpa using hu) (by simpa using hv) (by omega) hsu hsv)
              htag_ind i' j' (by simpa [mergeTag] using hi) (by simpa [mergeTag] using hj)
              (by omega) (by simpa [mergeTag] using hgt)
    | true =>
      intro tag' hmap
      cases tag' with
      | nil => simp at hmap
      | cons hd' tl' =>
        rcases hd' with ⟨b, idx⟩
        simp only [List.filter_cons, ↓reduceIte, List.map_cons, List.cons.injEq] at hmap
        obtain ⟨rfl, hmap'⟩ := hmap
        obtain ⟨hm, h0, hsucc, hind⟩ := ih tl' hmap'
        have hlen_m : (mergeTag tl tl').length = tl.length := by
          have := congrArg List.length hm; simpa using this
        have hfst_eq : ∀ k (hk : k < (mergeTag tl tl').length),
            (mergeTag tl tl')[k].1 = (tl[k]'(hlen_m ▸ hk)).1 := by
          intro k hk
          have h1 := congrArg (fun l => l[k]?) hm
          rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem (hlen_m ▸ hk)] at h1
          simpa using h1
        refine ⟨by simp [mergeTag, hm], ?_, fun i => ?_, ?_⟩
        · have hne : (idx.succ == (0 : Fin (m + 1))) = false :=
            beq_false_of_ne (Fin.succ_ne_zero idx)
          simp only [mergeTag, List.filter_cons, hne, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
          exact h0
        · simp only [mergeTag, List.filter_cons, beq_iff_eq, Fin.succ_inj]
          by_cases heq : idx = i <;> simp [heq, hsucc i]
        · intro hs_ind htag_ind i j hi hj hij hgt
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              have hj' : j' < (mergeTag tl tl').length := by simpa [mergeTag] using hj
              simp only [mergeTag, List.getElem_cons_zero, List.getElem_cons_succ] at hgt ⊢
              by_cases hzero : (mergeTag tl tl')[j'].2 = 0
              · have hfalse := mergeTag_zero_false tl tl' j' hmap' hj' (hlen_m ▸ hj') hzero
                rw [hfst_eq j' hj']
                exact hs_ind 0 (j' + 1) (by simp) (by simpa using hlen_m ▸ hj') (by omega)
                  rfl hfalse
              · obtain ⟨k, hk, hk1, hk2⟩ := mergeTag_ne_zero tl tl' j' hmap' hj' hzero
                rw [← hk1]
                have hgt' : idx > tl'[k].2 := Fin.succ_lt_succ_iff.mp (hk2.symm ▸ hgt)
                exact htag_ind 0 (k + 1) (by simp) (by simpa using hk) (by omega) hgt'
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              exact hind
                (fun u v hu hv huv hsu hsv =>
                  hs_ind (u + 1) (v + 1) (by simpa using hu) (by simpa using hv) (by omega) hsu hsv)
                (fun u v hu hv huv hgt' =>
                  htag_ind (u + 1) (v + 1) (by simpa using hu) (by simpa using hv)
                    (by omega) hgt')
                i' j' (by simpa [mergeTag] using hi) (by simpa [mergeTag] using hj)
                (by omega) (by simpa [mergeTag] using hgt)

/-- Multi-factor Levi assignment: if `[w] = ts.prod`, there is a tagging `tag : List (α × Fin m)`
splitting `w` into the `m` factors with reverse-order independence. -/
theorem exists_levi_assignment (ts : List D.TraceMonoid) :
    ∀ (w : List α), D.toTrace w = ts.prod →
      ∃ tag : List (α × Fin ts.length),
        tag.map Prod.fst = w ∧
        (∀ i : Fin ts.length,
          D.toTrace ((tag.filter (fun p => p.2 == i)).map Prod.fst) = ts[i]) ∧
        (∀ i j (hi : i < tag.length) (hj : j < tag.length), i < j →
          tag[i].2 > tag[j].2 → D.indep tag[i].1 tag[j].1) := by
  induction ts with
  | nil =>
    intro w hw
    have hw0 : w = [] :=
      (D.eq_of_toTrace_eq_of_length_le_one (by simpa using hw.symm) (by simp)).symm
    subst hw0
    exact ⟨[], rfl, fun i => Fin.elim0 i, fun _ _ hi => by simp at hi⟩
  | cons t ts' ih =>
    intro w hw
    simp only [List.prod_cons] at hw
    obtain ⟨s, hs_map, hs_l, hs_r, hs_ind⟩ :=
      D.exists_interleaving_of_toTrace_eq_mul w t ts'.prod hw
    obtain ⟨tag', htag_map, htag_fac, htag_ind⟩ := ih _ hs_r
    obtain ⟨hm, h0, hsucc, hind⟩ := D.mergeTag_props s tag' htag_map
    refine ⟨mergeTag s tag', hm.trans hs_map, fun i => ?_, hind hs_ind htag_ind⟩
    refine Fin.cases ?_ ?_ i
    · simpa [h0] using hs_l
    · intro j
      simpa [hsucc j] using htag_fac j

/-- **Connectedness active-factor bound** for Ochmański's theorem: at any prefix `p` of a Levi
assignment of connected factors, at most `|Σ|` factors are simultaneously active. -/
theorem card_active_le_of_isConnected [Fintype α] {m : ℕ} (tag : List (α × Fin m))
    (hconn : ∀ i : Fin m,
      D.IsConnected (wordAlph ((tag.filter (fun x => x.2 == i)).map Prod.fst)))
    (hlevi : ∀ u v (hu : u < tag.length) (hv : v < tag.length), u < v →
      tag[u].2 > tag[v].2 → D.indep tag[u].1 tag[v].1)
    (p : ℕ) (Act : Finset (Fin m))
    (hAct : ∀ i ∈ Act,
      (∃ u < p, ∃ hu : u < tag.length, tag[u].2 = i) ∧
      (∃ v ≥ p, ∃ hv : v < tag.length, tag[v].2 = i)) :
    Act.card ≤ Fintype.card α := by
  classical
  have hex_edge : ∀ i ∈ Act,
      ∃ a b : α,
        (∃ u < p, ∃ hu : u < tag.length, tag[u] = (a, i)) ∧
        (∃ v ≥ p, ∃ hv : v < tag.length, tag[v] = (b, i)) ∧
        D.rel a b := by
    intro i hi
    obtain ⟨⟨u₀, hu₀p, hu₀, hiu₀⟩, ⟨v₀, hv₀p, hv₀, hiv₀⟩⟩ := hAct i hi
    let A : Set α := {a | ∃ u < p, ∃ hu : u < tag.length, tag[u] = (a, i)}
    let B : Set α := {b | ∃ v ≥ p, ∃ hv : v < tag.length, tag[v] = (b, i)}
    have hunion : A ∪ B = wordAlph ((tag.filter (fun x => x.2 == i)).map Prod.fst) := by
      ext c
      simp only [Set.mem_union, A, B, Set.mem_ofPred_eq, mem_wordAlph, List.mem_map,
        List.mem_filter, beq_iff_eq]
      constructor
      · rintro (⟨u, _, hu, htu⟩ | ⟨v, _, hv, htv⟩)
        · exact ⟨(c, i), ⟨htu ▸ List.getElem_mem hu, rfl⟩, rfl⟩
        · exact ⟨(c, i), ⟨htv ▸ List.getElem_mem hv, rfl⟩, rfl⟩
      · rintro ⟨⟨d, j⟩, ⟨hmem, rfl⟩, rfl⟩
        obtain ⟨k, hk, htk⟩ := List.getElem_of_mem hmem
        by_cases hkp : k < p
        · exact Or.inl ⟨k, hkp, hk, htk⟩
        · exact Or.inr ⟨k, Nat.le_of_not_lt hkp, hk, htk⟩
    have hA : A.Nonempty := ⟨tag[u₀].1, u₀, hu₀p, hu₀, Prod.ext rfl hiu₀⟩
    have hB : B.Nonempty := ⟨tag[v₀].1, v₀, hv₀p, hv₀, Prod.ext rfl hiv₀⟩
    obtain ⟨a, ha, b, hb, hrel⟩ := D.exists_rel_of_isConnected_union (hunion.symm ▸ hconn i) hA hB
    exact ⟨a, b, ha, hb, hrel⟩
  choose fA fB hfA hfB hrelAB using hex_edge
  have hinj : Function.Injective (fun i : {x // x ∈ Act} => fA i.1 i.2) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · obtain ⟨u, hup, hu, htu⟩ := hfA j hj
      obtain ⟨v, hvp, hv, htv⟩ := hfB i hi
      have hind := hlevi u v hu hv (by omega) (by rw [htu, htv]; exact hij)
      rw [htu, htv] at hind
      have hre := hrelAB i hi
      rw [heq] at hre
      exact hind.not_rel hre
    · obtain ⟨u, hup, hu, htu⟩ := hfA i hi
      obtain ⟨v, hvp, hv, htv⟩ := hfB j hj
      have hind := hlevi u v hu hv (by omega) (by rw [htu, htv]; exact hji)
      rw [htu, htv] at hind
      have hre := hrelAB j hj
      rw [← heq] at hre
      exact hind.not_rel hre
  simpa using Fintype.card_le_of_injective _ hinj

end DependenceAlphabet

end Papers.arxiv_2507_15733
