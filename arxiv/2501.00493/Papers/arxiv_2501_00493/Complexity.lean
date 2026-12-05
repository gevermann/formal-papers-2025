module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493,
   https://arxiv.org/abs/2501.00493, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00493.ComplexityEncoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# EXPTIME Upper Bound for Finitary Consequence in BFNL

Under standard Lean axioms, this module completes Section 4 of Płaczek (`arXiv:2501.00493`,
`example.tex`), proving Part (2) of Theorem `EXPTIME` (`example.tex:579-617`): the finitary
semantic consequence relation of the Boolean Full Nonassociative Lambek Calculus (BFNL) belongs to
deterministic exponential time (`Cslib.Complexity.EXP`) for both formula sequents and general
bunched sequents.

## Main definitions

- `Papers.arxiv_2501_00493.candBits`, `Papers.arxiv_2501_00493.decodeCandidate`,
  `Papers.arxiv_2501_00493.decideBFNLWithFuel`: candidate countermodel bit-packing/decoding and
  executable polynomial-time padded decision procedure for BFNL consequence (`example.tex:606-617`).

## Main results

- `Papers.arxiv_2501_00493.decideBFNLWithFuel_eq_true_iff`,
  `Papers.arxiv_2501_00493.computableInPolyTime_decideBFNLWithFuel`: soundness, completeness, and
  polynomial-time computability of the padded BFNL decision procedure.
- `Papers.arxiv_2501_00493.bfnlConsequence_exists_computableInO`,
  `Papers.arxiv_2501_00493.bfnlConsequence_mem_EXP`,
  `Papers.arxiv_2501_00493.bfnlSequentConsequence_mem_EXP`: Theorem `EXPTIME`
  (`example.tex:579-582`, `606-617`).
- `Papers.arxiv_2501_00493.bfnlConsequence_nonvacuous`: unconditional intended-domain non-vacuity
  witness for `BFNLConsequence`.
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Candidate countermodel encoding, decoding, and EXPTIME decision procedure -/

/-- Extract variable occurrences directly from `a.toTokens`. -/
@[expose]
def formulaVarTokens (a : Formula ℕ) : List ℕ :=
  (a.toTokens.filter fun t => t.1 == 0).map Prod.snd

private lemma formulaVarTokens_eq_vars (a : Formula ℕ) : formulaVarTokens a = a.vars := by
  induction a with
  | var _ | one | top | bot => rfl
  | neg d ih =>
    rw [formulaVarTokens, Formula.toTokens_neg, Formula.vars_neg]
    exact ih
  | prod d e ihd ihe =>
    rw [formulaVarTokens, Formula.toTokens_prod, Formula.vars_prod]
    change List.map Prod.snd (List.filter (fun t => t.1 == 0) (d.toTokens ++ e.toTokens)) =
      d.vars ++ e.vars
    rw [List.filter_append, List.map_append, ← ihd, ← ihe]; rfl
  | ldiv d e ihd ihe =>
    rw [formulaVarTokens, Formula.toTokens_ldiv, Formula.vars_ldiv]
    change List.map Prod.snd (List.filter (fun t => t.1 == 0) (d.toTokens ++ e.toTokens)) =
      d.vars ++ e.vars
    rw [List.filter_append, List.map_append, ← ihd, ← ihe]; rfl
  | rdiv d e ihd ihe =>
    rw [formulaVarTokens, Formula.toTokens_rdiv, Formula.vars_rdiv]
    change List.map Prod.snd (List.filter (fun t => t.1 == 0) (d.toTokens ++ e.toTokens)) =
      d.vars ++ e.vars
    rw [List.filter_append, List.map_append, ← ihd, ← ihe]; rfl
  | inf d e ihd ihe =>
    rw [formulaVarTokens, Formula.toTokens_inf, Formula.vars_inf]
    change List.map Prod.snd (List.filter (fun t => t.1 == 0) (d.toTokens ++ e.toTokens)) =
      d.vars ++ e.vars
    rw [List.filter_append, List.map_append, ← ihd, ← ihe]; rfl
  | sup d e ihd ihe =>
    rw [formulaVarTokens, Formula.toTokens_sup, Formula.vars_sup]
    change List.map Prod.snd (List.filter (fun t => t.1 == 0) (d.toTokens ++ e.toTokens)) =
      d.vars ++ e.vars
    rw [List.filter_append, List.map_append, ← ihd, ← ihe]; rfl

/-- List of all variable occurrences in `inst : BFNLInstance`. -/
@[expose]
def instanceVars (inst : BFNLInstance) : List ℕ :=
  (inst.1.flatMap fun p => formulaVarTokens p.1 ++ formulaVarTokens p.2) ++
    formulaVarTokens inst.2.1 ++ formulaVarTokens inst.2.2

/-- Small-model cardinality bound `n = smallModelBound inst.1 inst.2.1 inst.2.2` on an instance. -/
@[expose]
def instanceBound (inst : BFNLInstance) : ℕ :=
  smallModelBound inst.1 inst.2.1 inst.2.2

/-- Number of `(n + 1)`-bit slots needed to specify a candidate `(B, varMap)` up to bound `n`. -/
@[expose]
def totalSlots (n : ℕ) : ℕ :=
  4 + 6 * n * n + 2 * n

/-- Number of bits needed to specify one candidate countermodel up to bound `n`. -/
@[expose]
def candBitsOfBound (n : ℕ) : ℕ :=
  totalSlots n * (n + 1)

/-- Candidate bit-width `candBits inst = candBitsOfBound (instanceBound inst)`. -/
@[expose]
def candBits (inst : BFNLInstance) : ℕ :=
  candBitsOfBound (instanceBound inst)

/-- Decode a natural code in `{0, ..., m}` into `Option ℕ` (`0 ↦ none`, `d + 1 ↦ some d`). -/
@[expose]
def decodeOptNat (m code : ℕ) : Option ℕ :=
  if code == 0 then none else if decide (code - 1 < m) then some (code - 1) else none

/-- Encode an `Option ℕ` into `{0, ..., m}` (`none ↦ 0`, `some d ↦ d + 1`). -/
@[expose]
def encodeOptNat (o : Option ℕ) : ℕ :=
  o.elim 0 (· + 1)

private lemma decodeOptNat_encodeOptNat {m : ℕ} {o : Option ℕ}
    (ho : ∀ c, o = some c → c < m) : decodeOptNat m (encodeOptNat o) = o := by
  cases o with
  | none => rfl
  | some c => simp [encodeOptNat, decodeOptNat, ho c rfl]

/-- Read slot `idx` of width `b` from bitstring `w` via saturating binary decoding. -/
@[expose]
def readSlot (b idx : ℕ) (w : List Bool) : ℕ :=
  Cslib.BitString.boundedBinaryValue b (Cslib.BitString.listRow b idx w)

/-- Decode a candidate `(EncodedPartialRBA, varMap)` from a bitstring `w` at small-model bound
`n` and variable list `vars`. -/
@[expose]
def decodeCandidate (n : ℕ) (vars : List ℕ) (w : List Bool) :
    EncodedPartialRBA × List (ℕ × Option ℕ) :=
  let b := n + 1
  let k := min (n - 1) (readSlot b 0 w)
  let m := k + 1
  let B : EncodedPartialRBA :=
    { card := m
      mulTable := (List.range (m * m)).map fun i => decodeOptNat m (readSlot b (4 + i) w)
      ldivTable := (List.range (m * m)).map fun i =>
        decodeOptNat m (readSlot b (4 + n * n + i) w)
      rdivTable := (List.range (m * m)).map fun i =>
        decodeOptNat m (readSlot b (4 + 2 * n * n + i) w)
      supTable := (List.range (m * m)).map fun i =>
        decodeOptNat m (readSlot b (4 + 3 * n * n + i) w)
      infTable := (List.range (m * m)).map fun i =>
        decodeOptNat m (readSlot b (4 + 4 * n * n + i) w)
      negTable := (List.range m).map fun i =>
        decodeOptNat m (readSlot b (4 + 6 * n * n + i) w)
      oneIdx := readSlot b 1 w
      topIdx := readSlot b 2 w
      botIdx := readSlot b 3 w
      leTable := (List.range (m * m)).map fun i => !(readSlot b (4 + 5 * n * n + i) w == 0) }
  let varMap := vars.zipIdx.map fun p =>
    (p.1, decodeOptNat m (readSlot b (4 + 6 * n * n + n + p.2) w))
  (B, varMap)

/-- Executable test for `SatisfiesPartialSequent` under `evalTokensRPN`. -/
@[expose]
def satisfiesSequentBool (B : EncodedPartialRBA) (varMap : List (ℕ × Option ℕ))
    (g c : Formula ℕ) : Bool :=
  (evalTokensRPN B varMap g.toTokens).elim false fun gv =>
    (evalTokensRPN B varMap c.toTokens).elim false fun cv =>
      leLookup B.card B.leTable gv cv

/-- Executable test checking that `g` and `c` are both defined under `evalTokensRPN` and
`¬ B.le gv cv`. -/
@[expose]
def falsifiesSequentBool (B : EncodedPartialRBA) (varMap : List (ℕ × Option ℕ))
    (g c : Formula ℕ) : Bool :=
  (evalTokensRPN B varMap g.toTokens).elim false fun gv =>
    (evalTokensRPN B varMap c.toTokens).elim false fun cv =>
      !(leLookup B.card B.leTable gv cv)

/-- Test whether a decoded candidate `(B, varMap)` is a valid unital finite partial countermodel
of `inst` at filter-enumeration fuel `fuel`. -/
def isCountermodelFromCand (cand : EncodedPartialRBA × List (ℕ × Option ℕ))
    (inst : BFNLInstance) (fuel : ℕ) : Bool :=
  decideUnitalPartialRBAWithFuel (cand.1, fuel) &&
  (inst.1.all fun p => satisfiesSequentBool cand.1 cand.2 p.1 p.2) &&
  falsifiesSequentBool cand.1 cand.2 inst.2.1 inst.2.2

/-- Test whether candidate bitmask `r` decodes to a valid unital finite partial countermodel of
`inst` at filter-enumeration fuel `fuel`. -/
def isCountermodelAt (inst : BFNLInstance) (fuel r : ℕ) : Bool :=
  isCountermodelFromCand
    (decodeCandidate (instanceBound inst) (instanceVars inst)
      (Cslib.BitString.lowBits (candBitsOfBound (instanceBound inst)) r))
    inst fuel

/-- Executable padded decision procedure for BFNL consequence (`example.tex:606-617`). -/
def decideBFNLWithFuel (p : BFNLInstance × ℕ) : Bool :=
  !((List.range p.2).any fun r => isCountermodelAt p.1 p.2 r)

/-! ### Correctness of `decideBFNLWithFuel` -/

private lemma vars_length_le_size (a : Formula ℕ) : a.vars.length ≤ a.size := by
  rw [← formulaVarTokens_eq_vars, ← Formula.length_toTokens]
  unfold formulaVarTokens; rw [List.length_map]; exact List.length_filter_le _ _

private lemma instanceVars_length_le_bound (inst : BFNLInstance) :
    (instanceVars inst).length ≤ instanceBound inst := by
  have hvt : ∀ a : Formula ℕ, (formulaVarTokens a).length ≤ a.size := fun a => by
    rw [formulaVarTokens_eq_vars]; exact vars_length_le_size a
  have hlist : ∀ Ψ : List (Formula ℕ × Formula ℕ),
      (Ψ.flatMap fun p => formulaVarTokens p.1 ++ formulaVarTokens p.2).length ≤
        (Ψ.map fun p => sequentSize p.1 p.2).sum := by
    intro Ψ
    induction Ψ with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, List.length_append, List.map_cons,
        List.sum_cons, sequentSize_eq]
      have h1 := hvt p.1; have h2 := hvt p.2; omega
  unfold instanceVars instanceBound
  rw [List.length_append, List.length_append, smallModelBound_eq, sequentListSize_eq,
    sequentSize_eq]
  have hf := hlist inst.1
  have hg := hvt inst.2.1
  have hc := hvt inst.2.2
  omega

private lemma mem_instanceVars_of_mem_prem {inst : BFNLInstance} {p : Formula ℕ × Formula ℕ}
    (hp : p ∈ inst.1) :
    (∀ x ∈ p.1.vars, x ∈ instanceVars inst) ∧ (∀ x ∈ p.2.vars, x ∈ instanceVars inst) := by
  refine ⟨fun x hx => List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ (by rwa [formulaVarTokens_eq_vars])⟩)),
    fun x hx => List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ (by rwa [formulaVarTokens_eq_vars])⟩))⟩

private lemma satisfiesSequentBool_iff {B : EncodedPartialRBA} (hwf : checkWellFormedBool B = true)
    (varMap : List (ℕ × Option ℕ)) (g c : Formula ℕ) :
    satisfiesSequentBool B varMap g c = true ↔
      SatisfiesPartialSequent (B.toPartialRBA hwf)
        (Formula.partialEval (B.toPartialRBA hwf)
          (fun v => toOptFin B.card (lookupVar B.card varMap v))) g c := by
  unfold satisfiesSequentBool
  rw [satisfiesPartialSequent_iff, evalTokensRPN_eq hwf varMap g, evalTokensRPN_eq hwf varMap c]
  cases hg : Formula.partialEval (B.toPartialRBA hwf)
      (fun v => toOptFin B.card (lookupVar B.card varMap v)) g with
  | none => simp
  | some gv =>
    cases hc : Formula.partialEval (B.toPartialRBA hwf)
        (fun v => toOptFin B.card (lookupVar B.card varMap v)) c with
    | none => simp
    | some cv => simp; rfl

private lemma falsifiesSequentBool_iff {B : EncodedPartialRBA} (hwf : checkWellFormedBool B = true)
    (varMap : List (ℕ × Option ℕ)) (g c : Formula ℕ) :
    falsifiesSequentBool B varMap g c = true ↔
      ∃ gv cv,
        Formula.partialEval (B.toPartialRBA hwf)
          (fun v => toOptFin B.card (lookupVar B.card varMap v)) g = some gv ∧
        Formula.partialEval (B.toPartialRBA hwf)
          (fun v => toOptFin B.card (lookupVar B.card varMap v)) c = some cv ∧
        ¬ (B.toPartialRBA hwf).le gv cv := by
  unfold falsifiesSequentBool
  rw [evalTokensRPN_eq hwf varMap g, evalTokensRPN_eq hwf varMap c]
  cases hg : Formula.partialEval (B.toPartialRBA hwf)
      (fun v => toOptFin B.card (lookupVar B.card varMap v)) g with
  | none => simp
  | some gv =>
    cases hc : Formula.partialEval (B.toPartialRBA hwf)
        (fun v => toOptFin B.card (lookupVar B.card varMap v)) c with
    | none => simp
    | some cv =>
      simp only [Option.map_some, Option.elim_some, Bool.not_eq_true', Option.some.injEq]
      exact ⟨fun h => ⟨gv, cv, rfl, rfl, Bool.eq_false_iff.mp h⟩,
        fun ⟨_, _, h1, h2, h⟩ => h1 ▸ h2 ▸ Bool.eq_false_iff.mpr h⟩

private lemma ite_true {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split <;> [rfl; contradiction]

private lemma ite_false {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split <;> [contradiction; rfl]

private lemma exists_candidate_bitstring (n : ℕ) (vars : List ℕ) (hvlen : vars.length ≤ n)
    (B_enc : EncodedPartialRBA) (hwfB : checkWellFormedBool B_enc = true)
    (hm_le_n : B_enc.card ≤ n) (vFin : ℕ → Option (Fin B_enc.card)) :
    ∃ r < 2 ^ candBitsOfBound n,
      (decodeCandidate n vars (Cslib.BitString.lowBits (candBitsOfBound n) r)).1 = B_enc ∧
      ∀ x ∈ vars,
        toOptFin B_enc.card (lookupVar B_enc.card
          (decodeCandidate n vars (Cslib.BitString.lowBits (candBitsOfBound n) r)).2 x) =
          vFin x := by
  obtain ⟨hm_pos, hone_lt, htop_lt, hbot_lt, hmul_len, hmul_val, hldiv_len, hldiv_val,
    hrdiv_len, hrdiv_val, hsup_len, hsup_val, hinf_len, hinf_val, hneg_len, hneg_val,
    hle_len⟩ := wf_facts hwfB
  have hmm_le : B_enc.card * B_enc.card ≤ n * n := Nat.mul_le_mul hm_le_n hm_le_n
  have h2nn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
  have h3nn : 3 * n * n = 3 * (n * n) := Nat.mul_assoc 3 n n
  have h4nn : 4 * n * n = 4 * (n * n) := Nat.mul_assoc 4 n n
  have h5nn : 5 * n * n = 5 * (n * n) := Nat.mul_assoc 5 n n
  have h6nn : 6 * n * n = 6 * (n * n) := Nat.mul_assoc 6 n n
  let k := B_enc.card - 1
  have hk1 : k + 1 = B_enc.card := Nat.sub_add_cancel hm_pos
  have hk_lt_n : k < n := by omega
  let b := n + 1
  let slotCode : ℕ → ℕ := fun idx =>
    if idx = 0 then k
    else if idx = 1 then B_enc.oneIdx
    else if idx = 2 then B_enc.topIdx
    else if idx = 3 then B_enc.botIdx
    else if idx < 4 + n * n then encodeOptNat (B_enc.mulTable.getD (idx - 4) none)
    else if idx < 4 + 2 * n * n then encodeOptNat (B_enc.ldivTable.getD (idx - (4 + n * n)) none)
    else if idx < 4 + 3 * n * n then
      encodeOptNat (B_enc.rdivTable.getD (idx - (4 + 2 * n * n)) none)
    else if idx < 4 + 4 * n * n then
      encodeOptNat (B_enc.supTable.getD (idx - (4 + 3 * n * n)) none)
    else if idx < 4 + 5 * n * n then
      encodeOptNat (B_enc.infTable.getD (idx - (4 + 4 * n * n)) none)
    else if idx < 4 + 6 * n * n then
      if B_enc.leTable.getD (idx - (4 + 5 * n * n)) false then 1 else 0
    else if idx < 4 + 6 * n * n + n then
      encodeOptNat (B_enc.negTable.getD (idx - (4 + 6 * n * n)) none)
    else encodeOptNat ((vFin (vars.getD (idx - (4 + 6 * n * n + n)) 0)).map Fin.val)
  have henc_le : ∀ (tbl : List (Option ℕ)),
      tableEntriesValid B_enc.card tbl = true → ∀ j, encodeOptNat (tbl.getD j none) ≤ n := by
    intro tbl hval j
    cases hget : tbl.getD j none with
    | none => exact Nat.zero_le n
    | some c =>
      have hc := tableEntriesValid_lt hval hget
      change c + 1 ≤ n; omega
  have hite : ∀ {P : Prop} [Decidable P] {x y : ℕ}, x ≤ n → y ≤ n → (if P then x else y) ≤ n :=
    fun {P} _ {_ _} hx hy => by split <;> assumption
  have hslot_le : ∀ idx < totalSlots n, slotCode idx ≤ n := by
    intro idx _
    refine hite (by omega) (hite (by omega) (hite (by omega) (hite (by omega)
      (hite (henc_le _ hmul_val _) (hite (henc_le _ hldiv_val _)
      (hite (henc_le _ hrdiv_val _) (hite (henc_le _ hsup_val _)
      (hite (henc_le _ hinf_val _) (hite (hite (by omega) (by omega))
      (hite (henc_le _ hneg_val _) ?_))))))))))
    cases vFin (vars.getD (idx - (4 + 6 * n * n + n)) 0) with
    | none => exact Nat.zero_le n
    | some z => change z.1 + 1 ≤ n; have := z.2; omega
  have hb_pow : ∀ a ≤ n, a < 2 ^ b := fun a ha =>
    lt_of_le_of_lt (by dsimp [b]; omega : a ≤ b) Nat.lt_two_pow_self
  let w : List Bool :=
    (List.range (totalSlots n)).flatMap fun idx => Cslib.BitString.binaryWord b (slotCode idx)
  have hw_len : w.length = candBitsOfBound n := by
    have hrow_len : ∀ idx < totalSlots n,
        (Cslib.BitString.binaryWord b (slotCode idx)).length = b := fun idx hidx =>
      Cslib.BitString.length_binaryWord (hb_pow _ (hslot_le idx hidx))
    rw [List.length_flatMap]
    have hmap : List.map (fun idx => (Cslib.BitString.binaryWord b (slotCode idx)).length)
        (List.range (totalSlots n)) = List.replicate (totalSlots n) b :=
      List.ext_getElem (by simp) fun i hi₁ _ => by
        have hi_lt : i < totalSlots n := by simpa using hi₁
        rw [List.getElem_map, List.getElem_range, List.getElem_replicate, hrow_len i hi_lt]
    rw [hmap, List.sum_replicate, smul_eq_mul]
    rfl
  have hread : ∀ idx < totalSlots n, readSlot b idx w = slotCode idx := by
    intro idx hidx
    unfold readSlot
    have hrow := Cslib.BitString.listRow_flatMap_append
      (width := b) (fun j => Cslib.BitString.binaryWord b (slotCode j))
      (List.range (totalSlots n))
      (fun j hj => Cslib.BitString.length_binaryWord
        (hb_pow _ (hslot_le j (List.mem_range.mp hj))))
      [] idx (by simpa using hidx)
    simp only [List.append_nil, List.getElem_range] at hrow
    rw [hrow, Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_binaryWord]
    exact Nat.min_eq_right (by have := hslot_le idx hidx; dsimp [b]; omega)
  have hk_read : min (n - 1) (readSlot b 0 w) + 1 = B_enc.card := by
    rw [hread 0 (by dsimp [totalSlots]; omega)]
    change min (n - 1) k + 1 = B_enc.card
    rw [Nat.min_eq_right (by omega), hk1]
  have hsc_ge4 : ∀ idx, 4 ≤ idx → slotCode idx =
      if idx < 4 + n * n then encodeOptNat (B_enc.mulTable.getD (idx - 4) none)
      else if idx < 4 + 2 * n * n then
        encodeOptNat (B_enc.ldivTable.getD (idx - (4 + n * n)) none)
      else if idx < 4 + 3 * n * n then
        encodeOptNat (B_enc.rdivTable.getD (idx - (4 + 2 * n * n)) none)
      else if idx < 4 + 4 * n * n then
        encodeOptNat (B_enc.supTable.getD (idx - (4 + 3 * n * n)) none)
      else if idx < 4 + 5 * n * n then
        encodeOptNat (B_enc.infTable.getD (idx - (4 + 4 * n * n)) none)
      else if idx < 4 + 6 * n * n then
        if B_enc.leTable.getD (idx - (4 + 5 * n * n)) false then 1 else 0
      else if idx < 4 + 6 * n * n + n then
        encodeOptNat (B_enc.negTable.getD (idx - (4 + 6 * n * n)) none)
      else encodeOptNat ((vFin (vars.getD (idx - (4 + 6 * n * n + n)) 0)).map Fin.val) := by
    intro idx _
    dsimp only [slotCode]
    rw [ite_false (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega)]
  have hcand_B : (decodeCandidate n vars w).1 = B_enc := by
    have htbl_eq : ∀ (tbl : List (Option ℕ)) (hlen : tbl.length = B_enc.card * B_enc.card)
        (hval : tableEntriesValid B_enc.card tbl = true) (off : ℕ)
        (hoff : ∀ i < B_enc.card * B_enc.card, off + i < totalSlots n ∧
          slotCode (off + i) = encodeOptNat (tbl.getD i none)),
        ((List.range (B_enc.card * B_enc.card)).map fun i =>
          decodeOptNat B_enc.card (readSlot b (off + i) w)) = tbl := by
      intro tbl hlen hval off hoff
      apply List.ext_getElem (by simp [hlen])
      intro i hi₁ hi₂
      simp only [List.length_map, List.length_range] at hi₁
      obtain ⟨hlt_tot, hsc⟩ := hoff i hi₁
      rw [List.getElem_map, List.getElem_range, hread (off + i) hlt_tot, hsc,
        decodeOptNat_encodeOptNat (fun _ hc => tableEntriesValid_lt hval hc)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
    unfold decodeCandidate; dsimp only; rw [hk_read]
    apply EncodedPartialRBA.ext
    · rfl
    · refine htbl_eq B_enc.mulTable hmul_len hmul_val 4 fun i hi =>
        ⟨by dsimp [totalSlots]; omega, ?_⟩
      rw [hsc_ge4 _ (by omega), ite_true (by omega)]; congr 2; omega
    · refine htbl_eq B_enc.ldivTable hldiv_len hldiv_val (4 + n * n)
        fun i hi => ⟨by dsimp [totalSlots]; omega, ?_⟩
      rw [hsc_ge4 _ (by omega), ite_false (by omega), ite_true (by omega)]; congr 2; omega
    · refine htbl_eq B_enc.rdivTable hrdiv_len hrdiv_val
        (4 + 2 * n * n) fun i hi => ⟨by dsimp [totalSlots]; omega, ?_⟩
      rw [hsc_ge4 _ (by omega), ite_false (by omega), ite_false (by omega), ite_true (by omega)]
      congr 2; omega
    · refine htbl_eq B_enc.supTable hsup_len hsup_val
        (4 + 3 * n * n) fun i hi => ⟨by dsimp [totalSlots]; omega, ?_⟩
      rw [hsc_ge4 _ (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega),
        ite_true (by omega)]
      congr 2; omega
    · refine htbl_eq B_enc.infTable hinf_len hinf_val (4 + 4 * n * n) fun i hi =>
        ⟨by dsimp [totalSlots]; omega, ?_⟩
      rw [hsc_ge4 _ (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega),
        ite_false (by omega), ite_true (by omega)]
      congr 2; omega
    · apply List.ext_getElem (by simp [hneg_len])
      intro i hi₁ hi₂
      simp only [List.length_map, List.length_range] at hi₁
      rw [List.getElem_map, List.getElem_range,
        hread (4 + 6 * n * n + i) (by dsimp [totalSlots]; omega)]
      have hsc : slotCode (4 + 6 * n * n + i) = encodeOptNat (B_enc.negTable.getD i none) := by
        rw [hsc_ge4 _ (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega),
          ite_false (by omega), ite_false (by omega), ite_false (by omega), ite_true (by omega)]
        congr 2; omega
      rw [hsc, decodeOptNat_encodeOptNat (fun _ hc => tableEntriesValid_lt hneg_val hc)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
    · rw [hread 1 (by dsimp [totalSlots]; omega)]; dsimp only [slotCode]
      rw [ite_false (by decide), ite_true rfl]
    · rw [hread 2 (by dsimp [totalSlots]; omega)]; dsimp only [slotCode]
      rw [ite_false (by decide), ite_false (by decide), ite_true rfl]
    · rw [hread 3 (by dsimp [totalSlots]; omega)]; dsimp only [slotCode]
      rw [ite_false (by decide), ite_false (by decide), ite_false (by decide), ite_true rfl]
    · apply List.ext_getElem (by simp [hle_len])
      intro i hi₁ hi₂
      simp only [List.length_map, List.length_range] at hi₁
      rw [List.getElem_map, List.getElem_range,
        hread (4 + 5 * n * n + i) (by dsimp [totalSlots]; omega)]
      have hsc : slotCode (4 + 5 * n * n + i) =
          if B_enc.leTable.getD i false then 1 else 0 := by
        rw [hsc_ge4 _ (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega),
          ite_false (by omega), ite_false (by omega), ite_true (by omega),
          show 4 + 5 * n * n + i - (4 + 5 * n * n) = i by omega]
      rw [hsc]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
      cases B_enc.leTable[i] <;> rfl
  have hcand_vars : (decodeCandidate n vars w).2 =
      vars.map fun y => (y, (vFin y).map Fin.val) := by
    unfold decodeCandidate; dsimp only; rw [hk_read]
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [List.length_map, List.length_zipIdx] at hi₁ hi₂
    rw [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_map]
    simp only [Prod.mk.injEq, true_and]
    rw [hread (4 + 6 * n * n + n + i) (by dsimp [totalSlots]; omega)]
    have hsc : slotCode (4 + 6 * n * n + n + i) =
        encodeOptNat ((vFin (vars.getD i 0)).map Fin.val) := by
      rw [hsc_ge4 _ (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega),
        ite_false (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega),
        show 4 + 6 * n * n + n + i - (4 + 6 * n * n + n) = i by omega]
    rw [hsc, List.getD_eq_getElem _ _ hi₂, decodeOptNat_encodeOptNat]
    intro c hc; rcases Option.map_eq_some_iff.mp hc with ⟨z, _, rfl⟩; exact z.2
  have hlookup_vars : ∀ x ∈ vars,
      toOptFin B_enc.card (lookupVar B_enc.card (decodeCandidate n vars w).2 x) = vFin x := by
    intro x hx
    rw [hcand_vars]
    have hfind : ∀ L : List ℕ, x ∈ L →
        (List.map (fun y => (y, (vFin y).map Fin.val)) L).find?
          (fun p => p.1 == x) = some (x, (vFin x).map Fin.val) := by
      intro L hL
      induction L with
      | nil => cases hL
      | cons y ys ih =>
        simp only [List.map_cons, List.find?_cons]
        by_cases hyx : y == x
        · cases beq_iff_eq.mp hyx; simp
        · simp only [hyx]
          rcases List.mem_cons.mp hL with rfl | hys
          · simp at hyx
          · exact ih hys
    rw [lookupVar_of_find?_eq_some (hfind vars hx), capOptNat_eq_map_toOptFin]
    dsimp only
    rw [toOptFin_map_val, toOptFin_map_val]
  obtain ⟨r, hr, hlow⟩ := exists_lt_two_pow_lowBits_eq w
  rw [hw_len] at hr hlow
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hlow]; exact hcand_B
  · rw [hlow]; exact hlookup_vars

/-- Exact soundness and completeness of `decideBFNLWithFuel` at `fuel = 2 ^ candBits inst`. -/
theorem decideBFNLWithFuel_eq_true_iff (inst : BFNLInstance) :
    decideBFNLWithFuel (inst, 2 ^ candBits inst) = true ↔ inst ∈ BFNLConsequence := by
  rw [mem_BFNLConsequence_iff_entails.{0}]
  let n := instanceBound inst
  let vars := instanceVars inst
  have hn_pos : 1 ≤ n := by
    change 1 ≤ smallModelBound inst.1 inst.2.1 inst.2.2
    rw [smallModelBound_eq]; omega
  have hn_le_cand : n ≤ candBits inst := by
    change n ≤ (4 + 6 * n * n + 2 * n) * (n + 1)
    have h1 : 1 ≤ 4 + 6 * n * n + 2 * n := by omega
    calc n ≤ 1 * (n + 1) := by omega
      _ ≤ (4 + 6 * n * n + 2 * n) * (n + 1) := Nat.mul_le_mul_right (n + 1) h1
  constructor
  · intro hdec
    simp only [decideBFNLWithFuel, Bool.not_eq_true', List.any_eq_false, List.mem_range] at hdec
    rw [entails_iff_finPartialRBA_bounded.{0} inst.1 inst.2.1 inst.2.2]
    intro k B hcar hk hB hunit μ hμ hΦ ⟨gv, hgv⟩ ⟨cv, hcv⟩
    refine ⟨gv, cv, hgv, hcv, ?_⟩
    by_contra hnotle
    obtain ⟨B_enc, hwfB, hBeq⟩ : ∃ B_enc : EncodedPartialRBA,
        ∃ hwfB : checkWellFormedBool B_enc = true, B_enc.toPartialRBA hwfB = B :=
      let ⟨hwfB, hBeq⟩ := EncodedPartialRBA.ofFinPartialRBA_spec k B hcar
      ⟨EncodedPartialRBA.ofFinPartialRBA k B hcar, hwfB, hBeq⟩
    subst hBeq
    have hcard_enc : B_enc.card = k + 1 := by
      have h1 : Fin B_enc.card = Fin (k + 1) := hcar
      simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.cast h1)
    have hm_le_n : B_enc.card ≤ n := by
      have hkn : k < n := hk
      omega
    obtain ⟨r, hr, hcand_B, hlookup_vars⟩ :=
      exists_candidate_bitstring n vars (instanceVars_length_le_bound inst) B_enc hwfB hm_le_n
        (fun x => μ (.var x))
    have hfalse := hdec r hr
    have htrue : isCountermodelAt inst (2 ^ candBits inst) r = true := by
      unfold isCountermodelAt isCountermodelFromCand
      change decideUnitalPartialRBAWithFuel ((decodeCandidate n vars
          (Cslib.BitString.lowBits (candBitsOfBound n) r)).1, 2 ^ candBits inst) &&
        (inst.1.all fun p => satisfiesSequentBool
          (decodeCandidate n vars (Cslib.BitString.lowBits (candBitsOfBound n) r)).1
          (decodeCandidate n vars (Cslib.BitString.lowBits (candBitsOfBound n) r)).2 p.1 p.2) &&
        falsifiesSequentBool
          (decodeCandidate n vars (Cslib.BitString.lowBits (candBitsOfBound n) r)).1
          (decodeCandidate n vars (Cslib.BitString.lowBits (candBitsOfBound n) r)).2
          inst.2.1 inst.2.2 = true
      rw [hcand_B]
      have hfuel_B : 2 ^ B_enc.card ≤ 2 ^ candBits inst :=
        Nat.pow_le_pow_right (by decide) (hm_le_n.trans hn_le_cand)
      have hdecB : decideUnitalPartialRBAWithFuel (B_enc, 2 ^ candBits inst) = true :=
        (decideUnitalPartialRBAWithFuel_eq_true_iff B_enc (2 ^ candBits inst) hfuel_B).mpr
          ⟨hwfB, hB, hunit⟩
      let candVars := (decodeCandidate n vars (Cslib.BitString.lowBits (candBitsOfBound n) r)).2
      have heval_eq : ∀ (D : Formula ℕ) (hDvars : ∀ x ∈ D.vars, x ∈ vars) (val : Fin B_enc.card),
          μ D = some val →
          Formula.partialEval (B_enc.toPartialRBA hwfB)
            (fun v => toOptFin B_enc.card (lookupVar B_enc.card candVars v)) D = some val :=
        fun D hDvars val hμD =>
          (Formula.partialEval_congr_vars D fun x hx => hlookup_vars x (hDvars x hx)).trans
            (Formula.partialEval_eq_of_isPartialValuation hμ D val hμD)
      have hprem_ok : (inst.1.all fun p =>
          satisfiesSequentBool B_enc candVars p.1 p.2) = true := by
        apply List.all_eq_true.mpr
        intro p hp
        apply (satisfiesSequentBool_iff hwfB candVars p.1 p.2).mpr
        obtain ⟨v₁, v₂, hv₁, hv₂, hle⟩ := hΦ p hp
        obtain ⟨hvars1, hvars2⟩ := mem_instanceVars_of_mem_prem hp
        exact ⟨v₁, v₂, heval_eq p.1 hvars1 v₁ hv₁, heval_eq p.2 hvars2 v₂ hv₂, hle⟩
      have hfals_ok : falsifiesSequentBool B_enc candVars inst.2.1 inst.2.2 = true := by
        apply (falsifiesSequentBool_iff hwfB candVars inst.2.1 inst.2.2).mpr
        have hvars_g : ∀ x ∈ inst.2.1.vars, x ∈ vars := fun x hx =>
          List.mem_append_left _ (List.mem_append_right _ (by rwa [formulaVarTokens_eq_vars]))
        have hvars_c : ∀ x ∈ inst.2.2.vars, x ∈ vars := fun x hx =>
          List.mem_append_right _ (by rwa [formulaVarTokens_eq_vars])
        exact ⟨gv, cv, heval_eq inst.2.1 hvars_g gv hgv, heval_eq inst.2.2 hvars_c cv hcv, hnotle⟩
      change decideUnitalPartialRBAWithFuel (B_enc, 2 ^ candBits inst) &&
        (inst.1.all fun p => satisfiesSequentBool B_enc candVars p.1 p.2) &&
        falsifiesSequentBool B_enc candVars inst.2.1 inst.2.2 = true
      rw [hdecB, hprem_ok, hfals_ok]; rfl
    exact hfalse htrue
  · intro hent
    simp only [decideBFNLWithFuel, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro r _
    by_contra htrue
    have htrue' : isCountermodelAt inst (2 ^ candBits inst) r = true := by
      cases h : isCountermodelAt inst (2 ^ candBits inst) r <;> simp_all
    unfold isCountermodelAt isCountermodelFromCand at htrue'
    simp only [Bool.and_eq_true, List.all_eq_true] at htrue'
    rcases htrue' with ⟨⟨hdecB, hpremB⟩, hfalsB⟩
    let w := Cslib.BitString.lowBits (candBitsOfBound n) r
    let cand := decodeCandidate n vars w
    have hcard_le : cand.1.card ≤ candBits inst := by
      have hm_le : cand.1.card ≤ n := by
        change min (n - 1) (readSlot (n + 1) 0 w) + 1 ≤ n
        have : min (n - 1) (readSlot (n + 1) 0 w) ≤ n - 1 := Nat.min_le_left _ _
        omega
      exact hm_le.trans hn_le_cand
    have hfuel_B : 2 ^ cand.1.card ≤ 2 ^ candBits inst :=
      Nat.pow_le_pow_right (by decide) hcard_le
    obtain ⟨hwf, hB, _⟩ :=
      (decideUnitalPartialRBAWithFuel_eq_true_iff cand.1 (2 ^ candBits inst) hfuel_B).mp hdecB
    let B₀ := cand.1.toPartialRBA hwf
    let μ₀ := Formula.partialEval B₀
      (fun v => toOptFin cand.1.card (lookupVar cand.1.card cand.2 v))
    have hμ₀ : IsPartialValuation B₀ μ₀ := Formula.partialEval_isPartialValuation B₀ _
    have hΦ₀ : ∀ p ∈ inst.1, SatisfiesPartialSequent B₀ μ₀ p.1 p.2 := fun p hp =>
      (satisfiesSequentBool_iff hwf cand.2 p.1 p.2).mp (hpremB p hp)
    obtain ⟨gv, cv, hgv, hcv, hnotle⟩ :=
      (falsifiesSequentBool_iff hwf cand.2 inst.2.1 inst.2.2).mp hfalsB
    rcases hB.1 with ⟨A₀, _, ⟨e₀⟩⟩
    exact not_entails_of_partial_countermodel e₀ hμ₀ hΦ₀ hgv hcv hnotle hent

/-! ### Polynomial-time certificates and Theorem `EXPTIME` (`example.tex:579-617`) -/

/-- `instanceBound` is computable in unary in polynomial time on `encBFNLInstance`. -/
theorem computableInPolyTime_instanceBound :
    ComputableInPolyTime instanceBound encBFNLInstance encUnary := by
  have hsum : ComputableInPolyTime
      (fun inst : BFNLInstance =>
        inst.1.foldl (fun acc p => acc + (p.1.toTokens.length + p.2.toTokens.length)) 0)
      encBFNLInstance encUnary := by
    have hlist : ComputableInPolyTime (fun inst : BFNLInstance => inst.1) encBFNLInstance
        (encList (encPair encFormula encFormula)) := by fun_prop
    have hstep : ComputableInPolyTime
        (fun q : (BFNLInstance × ℕ) × (Formula ℕ × Formula ℕ) =>
          q.1.2 + (q.2.1.toTokens.length + q.2.2.toTokens.length))
        (encPair (encPair encBFNLInstance encUnary) (encPair encFormula encFormula))
        encUnary := by
      have ht1 : ComputableInPolyTime
          (fun q : (BFNLInstance × ℕ) × (Formula ℕ × Formula ℕ) => q.2.1.toTokens)
          (encPair (encPair encBFNLInstance encUnary) (encPair encFormula encFormula))
          (encList encToken) :=
        computableInPolyTime_formulaToTokens.comp (by fun_prop)
      have ht2 : ComputableInPolyTime
          (fun q : (BFNLInstance × ℕ) × (Formula ℕ × Formula ℕ) => q.2.2.toTokens)
          (encPair (encPair encBFNLInstance encUnary) (encPair encFormula encFormula))
          (encList encToken) :=
        computableInPolyTime_formulaToTokens.comp (by fun_prop)
      fun_prop
    refine foldlWith_of_bounded_growth
      (encIn := encBFNLInstance) (encA := encPair encFormula encFormula)
      (encL := encList (encPair encFormula encFormula)) (encB := encUnary)
      (encP := encBFNLInstance)
      (par := id) (list := Prod.fst) (init := fun _ => 0)
      (step := fun _ acc p => acc + (p.1.toTokens.length + p.2.toTokens.length))
      id' hlist (const 0) hstep
      (growth := fun inst => (encBFNLInstance inst).length)
      PolyBounded.self ?_
    intro inst acc p hp
    simp only [encUnary_apply, List.length_replicate]
    have hp_mem : (encPair encFormula encFormula p).length ≤
        (encList (encPair encFormula encFormula) inst.1).length :=
      SizedListEncoding.length_elem_le (encA := encPair encFormula encFormula)
        (encL := encList (encPair encFormula encFormula)) inst.1 p hp
    have hlist_le : (encList (encPair encFormula encFormula) inst.1).length ≤
        (encBFNLInstance inst).length :=
      length_le_encPair_left _ _ inst
    have hp1 : p.1.toTokens.length ≤ (encFormula p.1).length :=
      SizedListEncoding.length_le (encA := encToken) (encL := encList encToken) p.1.toTokens
    have hp2 : p.2.toTokens.length ≤ (encFormula p.2).length :=
      SizedListEncoding.length_le (encA := encToken) (encL := encList encToken) p.2.toTokens
    have hpair_len : (encFormula p.1).length + (encFormula p.2).length ≤
        (encPair encFormula encFormula p).length := by rw [length_encPair]; omega
    omega
  have hg_tok : ComputableInPolyTime (fun inst : BFNLInstance => inst.2.1.toTokens)
      encBFNLInstance (encList encToken) :=
    computableInPolyTime_formulaToTokens.comp (by fun_prop)
  have hc_tok : ComputableInPolyTime (fun inst : BFNLInstance => inst.2.2.toTokens)
      encBFNLInstance (encList encToken) :=
    computableInPolyTime_formulaToTokens.comp (by fun_prop)
  have hcomp : ComputableInPolyTime
      (fun inst : BFNLInstance =>
        2 * (inst.1.foldl (fun acc p => acc + (p.1.toTokens.length + p.2.toTokens.length)) 0 +
          (inst.2.1.toTokens.length + inst.2.2.toTokens.length)) + 4)
      encBFNLInstance encUnary := by fun_prop
  refine hcomp.of_enc_eq fun inst => ?_
  have hfold_eq : ∀ Ψ : List (Formula ℕ × Formula ℕ),
      Ψ.foldl (fun acc p => acc + (p.1.toTokens.length + p.2.toTokens.length)) 0 =
        (Ψ.map fun p => sequentSize p.1 p.2).sum := by
    intro Ψ
    have haux : ∀ (L : List (Formula ℕ × Formula ℕ)) (init : ℕ),
        L.foldl (fun acc p => acc + (p.1.toTokens.length + p.2.toTokens.length)) init =
          init + (L.map fun p => sequentSize p.1 p.2).sum := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons p ps ih =>
        intro init
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Formula.length_toTokens,
          Formula.length_toTokens, sequentSize_eq, Nat.add_assoc]
    simpa using haux Ψ 0
  rw [encUnary_apply, encUnary_apply]
  congr 1
  rw [hfold_eq, instanceBound, smallModelBound_eq, sequentListSize_eq, sequentSize_eq,
    Formula.length_toTokens, Formula.length_toTokens]

private theorem computableInPolyTime_totalSlots :
    ComputableInPolyTime totalSlots encUnary encUnary :=
  unary_add' (unary_add' (const 4) (unary_mul' (unary_mul' (const 6) id') id'))
    (unary_mul' (const 2) id')

private theorem computableInPolyTime_candBitsOfBound :
    ComputableInPolyTime candBitsOfBound encUnary encUnary :=
  unary_mul' computableInPolyTime_totalSlots (unary_add' id' (const 1))

/-- `candBits` is computable in unary in polynomial time on `encBFNLInstance`. -/
theorem computableInPolyTime_candBits :
    ComputableInPolyTime candBits encBFNLInstance encUnary :=
  computableInPolyTime_candBitsOfBound.comp computableInPolyTime_instanceBound

/-- `instanceVars` is computable in polynomial time on `encBFNLInstance`. -/
theorem computableInPolyTime_instanceVars :
    ComputableInPolyTime instanceVars encBFNLInstance (encList encNat) := by
  have hf : ComputableInPolyTime formulaVarTokens encFormula (encList encNat) := by
    have hfilt : ComputableInPolyTime (fun a : Formula ℕ => a.toTokens.filter fun t => t.1 == 0)
        encFormula (encList encToken) :=
      filterWithInput computableInPolyTime_formulaToTokens (by fun_prop)
    unfold formulaVarTokens
    exact mapWithInput (f := fun _ t => t.2) hfilt (by fun_prop)
  let encP := encPair encFormula encFormula
  have hp1 : ComputableInPolyTime
      (fun q : BFNLInstance × (Formula ℕ × Formula ℕ) => formulaVarTokens q.2.1)
      (encPair encBFNLInstance encP) (encList encNat) :=
    hf.comp ((fst encFormula encFormula).comp (snd encBFNLInstance encP))
  have hp2 : ComputableInPolyTime
      (fun q : BFNLInstance × (Formula ℕ × Formula ℕ) => formulaVarTokens q.2.2)
      (encPair encBFNLInstance encP) (encList encNat) :=
    hf.comp ((snd encFormula encFormula).comp (snd encBFNLInstance encP))
  have hflat : ComputableInPolyTime
      (fun inst : BFNLInstance =>
        inst.1.flatMap fun p => formulaVarTokens p.1 ++ formulaVarTokens p.2)
      encBFNLInstance (encList encNat) :=
    flatMapWithInput
      (f := fun (_ : BFNLInstance) (p : Formula ℕ × Formula ℕ) =>
        formulaVarTokens p.1 ++ formulaVarTokens p.2)
      (fst (encList encP) encP)
      ((listAppend encNat).comp (hp1.prod hp2))
  have hg : ComputableInPolyTime (fun inst : BFNLInstance => formulaVarTokens inst.2.1)
      encBFNLInstance (encList encNat) :=
    hf.comp ((fst encFormula encFormula).comp (snd (encList encP) encP))
  have hc : ComputableInPolyTime (fun inst : BFNLInstance => formulaVarTokens inst.2.2)
      encBFNLInstance (encList encNat) :=
    hf.comp ((snd encFormula encFormula).comp (snd (encList encP) encP))
  exact (listAppend encNat).comp (((listAppend encNat).comp (hflat.prod hg)).prod hc)

@[fun_prop]
private theorem computableInPolyTime_readSlot {γ : Type} {encIn : γ ↪ List Bool}
    {b idx : γ → ℕ} {w : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => readSlot (b x) (idx x) (w x)) encIn encUnary := by
  unfold readSlot; fun_prop

@[fun_prop]
private theorem computableInPolyTime_decodeOptNat {γ : Type} {encIn : γ ↪ List Bool}
    {m code : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcode : ComputableInPolyTime code encIn encUnary) :
    ComputableInPolyTime (fun x => decodeOptNat (m x) (code x)) encIn (encOption encUnary) := by
  unfold decodeOptNat; fun_prop

/-- `decodeCandidate` is computable in polynomial time. -/
theorem computableInPolyTime_decodeCandidate :
    ComputableInPolyTime
      (fun t : (ℕ × List ℕ) × List Bool => decodeCandidate t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary (encList encNat)) encBits)
      (encPair encPartialRBA (encList (encPair encNat (encOption encUnary)))) := by
  let encT := encPair (encPair encUnary (encList encNat)) encBits
  have hn : ComputableInPolyTime (fun t : (ℕ × List ℕ) × List Bool => t.1.1) encT encUnary :=
    (fst encUnary (encList encNat)).comp (fst _ encBits)
  have hvarsT : ComputableInPolyTime (fun t : (ℕ × List ℕ) × List Bool => t.1.2)
      encT (encList encNat) :=
    (snd encUnary (encList encNat)).comp (fst _ encBits)
  have hwT : ComputableInPolyTime (fun t : (ℕ × List ℕ) × List Bool => t.2) encT encBits :=
    snd _ encBits
  have hb : ComputableInPolyTime (fun t : (ℕ × List ℕ) × List Bool => t.1.1 + 1) encT encUnary :=
    unary_add' hn (const 1)
  have hnn : ComputableInPolyTime (fun t : (ℕ × List ℕ) × List Bool => t.1.1 * t.1.1)
      encT encUnary :=
    unary_mul' hn hn
  have hm : ComputableInPolyTime
      (fun t : (ℕ × List ℕ) × List Bool =>
        min (t.1.1 - 1) (readSlot (t.1.1 + 1) 0 t.2) + 1) encT encUnary :=
    unary_add' (unary_min.comp ((unary_sub' hn (const 1)).prod
      (computableInPolyTime_readSlot hb (const 0) hwT))) (const 1)
  have hmm : ComputableInPolyTime
      (fun t : (ℕ × List ℕ) × List Bool =>
        (min (t.1.1 - 1) (readSlot (t.1.1 + 1) 0 t.2) + 1) *
          (min (t.1.1 - 1) (readSlot (t.1.1 + 1) 0 t.2) + 1)) encT encUnary :=
    unary_mul' hm hm
  have hOptTbl : ∀ {len off : (ℕ × List ℕ) × List Bool → ℕ},
      ComputableInPolyTime len encT encUnary →
      ComputableInPolyTime off encT encUnary →
      ComputableInPolyTime
        (fun t : (ℕ × List ℕ) × List Bool =>
          (List.range (len t)).map fun i => decodeOptNat
            (min (t.1.1 - 1) (readSlot (t.1.1 + 1) 0 t.2) + 1)
            (readSlot (t.1.1 + 1) (off t + i) t.2))
        encT (encList (encOption encUnary)) := fun hlen hoff =>
    mapWithInput (range.comp hlen)
      (computableInPolyTime_decodeOptNat (hm.comp (fst encT encUnary))
        (computableInPolyTime_readSlot (hb.comp (fst encT encUnary))
          (unary_add' (hoff.comp (fst encT encUnary)) (snd encT encUnary))
          (hwT.comp (fst encT encUnary))))
  have hmul := hOptTbl hmm (const 4)
  have hldiv := hOptTbl hmm (unary_add' (const 4) hnn)
  have hrdiv := hOptTbl hmm (unary_add' (const 4) (unary_mul' (unary_mul' (const 2) hn) hn))
  have hsup := hOptTbl hmm (unary_add' (const 4) (unary_mul' (unary_mul' (const 3) hn) hn))
  have hinf := hOptTbl hmm (unary_add' (const 4) (unary_mul' (unary_mul' (const 4) hn) hn))
  have hneg := hOptTbl hm (unary_add' (const 4) (unary_mul' (unary_mul' (const 6) hn) hn))
  have hone := computableInPolyTime_readSlot hb (const 1) hwT
  have htop := computableInPolyTime_readSlot hb (const 2) hwT
  have hbot := computableInPolyTime_readSlot hb (const 3) hwT
  have hoff5 := unary_add' (const 4) (unary_mul' (unary_mul' (const 5) hn) hn)
  have hleTbl : ComputableInPolyTime
      (fun t : (ℕ × List ℕ) × List Bool =>
        (List.range ((min (t.1.1 - 1) (readSlot (t.1.1 + 1) 0 t.2) + 1) *
          (min (t.1.1 - 1) (readSlot (t.1.1 + 1) 0 t.2) + 1))).map fun i =>
          !(readSlot (t.1.1 + 1) (4 + 5 * t.1.1 * t.1.1 + i) t.2 == 0))
      encT encBits :=
    mapToBitsWithInput (range.comp hmm)
      (bool_not.comp (unary_beq
        (computableInPolyTime_readSlot (hb.comp (fst encT encUnary))
          (unary_add' (hoff5.comp (fst encT encUnary)) (snd encT encUnary))
          (hwT.comp (fst encT encUnary)))
        (const 0)))
  have hoffV := unary_add' (unary_add' (const 4) (unary_mul' (unary_mul' (const 6) hn) hn)) hn
  have hzip : ComputableInPolyTime (fun t : (ℕ × List ℕ) × List Bool => t.1.2.zipIdx)
      encT (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp hvarsT
  have hvarMap : ComputableInPolyTime
      (fun t : (ℕ × List ℕ) × List Bool =>
        t.1.2.zipIdx.map fun p =>
          (p.1, decodeOptNat (min (t.1.1 - 1) (readSlot (t.1.1 + 1) 0 t.2) + 1)
            (readSlot (t.1.1 + 1) (4 + 6 * t.1.1 * t.1.1 + t.1.1 + p.2) t.2)))
      encT (encList (encPair encNat (encOption encUnary))) :=
    mapWithInput hzip
      (((fst encNat encUnary).comp (snd encT (encPair encNat encUnary))).prod
        (computableInPolyTime_decodeOptNat
          (hm.comp (fst encT (encPair encNat encUnary)))
          (computableInPolyTime_readSlot
            (hb.comp (fst encT (encPair encNat encUnary)))
            (unary_add' (hoffV.comp (fst encT (encPair encNat encUnary)))
              ((snd encNat encUnary).comp (snd encT (encPair encNat encUnary))))
            (hwT.comp (fst encT (encPair encNat encUnary))))))
  have hB : ComputableInPolyTime
      (fun t : (ℕ × List ℕ) × List Bool => (decodeCandidate t.1.1 t.1.2 t.2).1)
      encT encPartialRBA :=
    encPartialRBA_mk_polyTime hm hmul hldiv hrdiv hsup hinf hneg hone htop hbot hleTbl
  exact hB.prod hvarMap

private theorem computableInPolyTime_satisfiesSequentBool :
    ComputableInPolyTime
      (fun s : (EncodedPartialRBA × List (ℕ × Option ℕ)) × (Formula ℕ × Formula ℕ) =>
        satisfiesSequentBool s.1.1 s.1.2 s.2.1 s.2.2)
      (encPair (encPair encPartialRBA (encList (encPair encNat (encOption encUnary))))
        (encPair encFormula encFormula))
      encBool := by
  let encCand := encPair encPartialRBA (encList (encPair encNat (encOption encUnary)))
  let encP := encPair encFormula encFormula
  let encS := encPair encCand encP
  have htok1 : ComputableInPolyTime (fun s : (EncodedPartialRBA × List (ℕ × Option ℕ)) ×
      (Formula ℕ × Formula ℕ) => s.2.1.toTokens) encS (encList encToken) :=
    computableInPolyTime_formulaToTokens.comp ((fst encFormula encFormula).comp (snd encCand encP))
  have htok2 : ComputableInPolyTime (fun s : (EncodedPartialRBA × List (ℕ × Option ℕ)) ×
      (Formula ℕ × Formula ℕ) => s.2.2.toTokens) encS (encList encToken) :=
    computableInPolyTime_formulaToTokens.comp ((snd encFormula encFormula).comp (snd encCand encP))
  have he1 := computableInPolyTime_evalTokensRPN.comp ((fst encCand encP).prod htok1)
  have he2 := computableInPolyTime_evalTokensRPN.comp ((fst encCand encP).prod htok2)
  unfold satisfiesSequentBool
  refine optionElimWithInput he1 (const false) ?_
  refine optionElimWithInput (he2.comp (fst encS encUnary)) (const false) ?_
  fun_prop

private theorem computableInPolyTime_falsifiesSequentBool :
    ComputableInPolyTime
      (fun s : (EncodedPartialRBA × List (ℕ × Option ℕ)) × (Formula ℕ × Formula ℕ) =>
        falsifiesSequentBool s.1.1 s.1.2 s.2.1 s.2.2)
      (encPair (encPair encPartialRBA (encList (encPair encNat (encOption encUnary))))
        (encPair encFormula encFormula))
      encBool := by
  let encCand := encPair encPartialRBA (encList (encPair encNat (encOption encUnary)))
  let encP := encPair encFormula encFormula
  let encS := encPair encCand encP
  have htok1 : ComputableInPolyTime (fun s : (EncodedPartialRBA × List (ℕ × Option ℕ)) ×
      (Formula ℕ × Formula ℕ) => s.2.1.toTokens) encS (encList encToken) :=
    computableInPolyTime_formulaToTokens.comp ((fst encFormula encFormula).comp (snd encCand encP))
  have htok2 : ComputableInPolyTime (fun s : (EncodedPartialRBA × List (ℕ × Option ℕ)) ×
      (Formula ℕ × Formula ℕ) => s.2.2.toTokens) encS (encList encToken) :=
    computableInPolyTime_formulaToTokens.comp ((snd encFormula encFormula).comp (snd encCand encP))
  have he1 := computableInPolyTime_evalTokensRPN.comp ((fst encCand encP).prod htok1)
  have he2 := computableInPolyTime_evalTokensRPN.comp ((fst encCand encP).prod htok2)
  unfold falsifiesSequentBool
  refine optionElimWithInput he1 (const false) ?_
  refine optionElimWithInput (he2.comp (fst encS encUnary)) (const false) ?_
  fun_prop

private theorem computableInPolyTime_isCountermodelFromCand :
    ComputableInPolyTime
      (fun z : ((EncodedPartialRBA × List (ℕ × Option ℕ)) × BFNLInstance) × ℕ =>
        isCountermodelFromCand z.1.1 z.1.2 z.2)
      (encPair
        (encPair (encPair encPartialRBA (encList (encPair encNat (encOption encUnary))))
          encBFNLInstance)
        encUnary)
      encBool := by
  let encP := encPair encFormula encFormula
  let encCand := encPair encPartialRBA (encList (encPair encNat (encOption encUnary)))
  let encCI := encPair encCand encBFNLInstance
  let encZ := encPair encCI encUnary
  have hcand : ComputableInPolyTime
      (fun z : ((EncodedPartialRBA × List (ℕ × Option ℕ)) × BFNLInstance) × ℕ => z.1.1)
      encZ encCand :=
    (fst encCand encBFNLInstance).comp' (fst encCI encUnary)
  have hinst : ComputableInPolyTime
      (fun z : ((EncodedPartialRBA × List (ℕ × Option ℕ)) × BFNLInstance) × ℕ => z.1.2)
      encZ encBFNLInstance :=
    (snd encCand encBFNLInstance).comp' (fst encCI encUnary)
  have hfuel : ComputableInPolyTime
      (fun z : ((EncodedPartialRBA × List (ℕ × Option ℕ)) × BFNLInstance) × ℕ => z.2)
      encZ encUnary :=
    snd encCI encUnary
  have hdecRBA := computableInPolyTime_decideUnitalPartialRBAWithFuel.comp'
    (((fst encPartialRBA _).comp' hcand).prod hfuel)
  have hpremAll := allWith
    (test := fun s : (EncodedPartialRBA × List (ℕ × Option ℕ)) × (Formula ℕ × Formula ℕ) =>
      satisfiesSequentBool s.1.1 s.1.2 s.2.1 s.2.2)
    computableInPolyTime_satisfiesSequentBool hcand ((fst (encList encP) encP).comp' hinst)
  have hfalsGoal := computableInPolyTime_falsifiesSequentBool.comp'
    (hcand.prod ((snd (encList encP) encP).comp' hinst))
  exact bool_and' (bool_and' hdecRBA hpremAll) hfalsGoal

private theorem computableInPolyTime_candLowBits :
    ComputableInPolyTime
      (fun q : (BFNLInstance × ℕ) × ℕ =>
        Cslib.BitString.lowBits (candBitsOfBound (instanceBound q.1.1)) q.2)
      (encPair (encPair encBFNLInstance encUnary) encUnary)
      encBits := by
  let encOuter := encPair encBFNLInstance encUnary
  have hinst := (fst encBFNLInstance encUnary).comp' (fst encOuter encUnary)
  have hcb := computableInPolyTime_candBits.comp' hinst
  exact bitsLow hcb (unary_to_binary.comp' (snd encOuter encUnary))

private lemma app3_pair_eq {α β γ δ : Type*} (F : α → β → γ → δ) (a : α) (b : β) (c : γ) :
    F ((a, b), c).1.1 ((a, b), c).1.2 ((a, b), c).2 = F a b c :=
  rfl

private theorem computableInPolyTime_candAt :
    ComputableInPolyTime
      (fun q : (BFNLInstance × ℕ) × ℕ =>
        decodeCandidate (instanceBound q.1.1) (instanceVars q.1.1)
          (Cslib.BitString.lowBits (candBitsOfBound (instanceBound q.1.1)) q.2))
      (encPair (encPair encBFNLInstance encUnary) encUnary)
      (encPair encPartialRBA (encList (encPair encNat (encOption encUnary)))) := by
  let encOuter := encPair encBFNLInstance encUnary
  let encLoop := encPair encOuter encUnary
  have hinst : ComputableInPolyTime (fun q : (BFNLInstance × ℕ) × ℕ => q.1.1)
      encLoop encBFNLInstance :=
    (fst encBFNLInstance encUnary).comp' (fst encOuter encUnary)
  have hbound : ComputableInPolyTime (fun q : (BFNLInstance × ℕ) × ℕ => instanceBound q.1.1)
      encLoop encUnary :=
    computableInPolyTime_instanceBound.comp' hinst
  have hvars : ComputableInPolyTime (fun q : (BFNLInstance × ℕ) × ℕ => instanceVars q.1.1)
      encLoop (encList encNat) :=
    computableInPolyTime_instanceVars.comp' hinst
  exact (computableInPolyTime_decodeCandidate.comp'
    ((hbound.prod hvars).prod computableInPolyTime_candLowBits)).of_enc_eq fun q =>
      congrArg _ (app3_pair_eq decodeCandidate (instanceBound q.1.1) (instanceVars q.1.1)
        (Cslib.BitString.lowBits (candBitsOfBound (instanceBound q.1.1)) q.2)).symm

private theorem computableInPolyTime_isCountermodelAt :
    ComputableInPolyTime
      (fun q : (BFNLInstance × ℕ) × ℕ => isCountermodelAt q.1.1 q.1.2 q.2)
      (encPair (encPair encBFNLInstance encUnary) encUnary)
      encBool := by
  let encOuter := encPair encBFNLInstance encUnary
  let encLoop := encPair encOuter encUnary
  have hinst : ComputableInPolyTime (fun q : (BFNLInstance × ℕ) × ℕ => q.1.1)
      encLoop encBFNLInstance :=
    (fst encBFNLInstance encUnary).comp' (fst encOuter encUnary)
  have hfuel : ComputableInPolyTime (fun q : (BFNLInstance × ℕ) × ℕ => q.1.2)
      encLoop encUnary :=
    (snd encBFNLInstance encUnary).comp' (fst encOuter encUnary)
  exact (computableInPolyTime_isCountermodelFromCand.comp'
    ((computableInPolyTime_candAt.prod hinst).prod hfuel)).of_enc_eq fun q =>
      congrArg encBool (app3_pair_eq isCountermodelFromCand
        (decodeCandidate (instanceBound q.1.1) (instanceVars q.1.1)
          (Cslib.BitString.lowBits (candBitsOfBound (instanceBound q.1.1)) q.2))
        q.1.1 q.1.2).symm

/-- `decideBFNLWithFuel` is computable in polynomial time on `encPair encBFNLInstance encUnary`. -/
theorem computableInPolyTime_decideBFNLWithFuel :
    ComputableInPolyTime decideBFNLWithFuel (encPair encBFNLInstance encUnary) encBool :=
  bool_not.comp' (anyWithInput
    (test := fun (p : BFNLInstance × ℕ) (r : ℕ) => isCountermodelAt p.1 p.2 r)
    (range.comp' (snd encBFNLInstance encUnary))
    computableInPolyTime_isCountermodelAt)

/-- Explicit multi-tape Turing-machine exponential-time and space certificate for
`BFNLConsequence` in the cubic bit-width parameter `candBits`. -/
theorem bfnlConsequence_exists_computableInO :
    ∃ (C D : ℕ),
      (∀ inst, inst ∈ BFNLConsequence ↔ decideBFNLWithFuel (inst, 2 ^ candBits inst) = true) ∧
      ComputableInO (fun inst => decideBFNLWithFuel (inst, 2 ^ candBits inst))
        encBFNLInstance encBool
        (fun inst => C * 2 ^ (D * candBits inst) * ((encBFNLInstance inst).length + 1) ^ D)
        (fun inst => C * 2 ^ (D * candBits inst) * ((encBFNLInstance inst).length + 1) ^ D) := by
  obtain ⟨C, D, hO⟩ :=
    computableInPolyTime_decideBFNLWithFuel.exists_computableInO_pad computableInPolyTime_candBits
  exact ⟨C, D, fun inst => (decideBFNLWithFuel_eq_true_iff inst).symm, hO⟩

/-- Theorem 4.3 (`EXPTIME`, `example.tex:579-582`, `606-617`, formula-sequent consequence):
the finitary semantic consequence relation `BFNLConsequence` of BFNL belongs to deterministic
exponential time `Cslib.Complexity.EXP`. -/
theorem bfnlConsequence_mem_EXP :
    BFNLConsequence ∈ Cslib.Complexity.EXP encBFNLInstance := by
  have hmem := Cslib.Complexity.setOf_mem_EXP_of_computableInPolyTime_pad
    computableInPolyTime_decideBFNLWithFuel computableInPolyTime_candBits
  have heq : {inst | decideBFNLWithFuel (inst, 2 ^ candBits inst) = true} = BFNLConsequence :=
    Set.ext decideBFNLWithFuel_eq_true_iff
  exact heq ▸ hmem

/-- Theorem 4.3 (`EXPTIME`, `example.tex:548`, `579-582`, general bunched-sequent consequence):
the finitary semantic consequence relation `BFNLSequentConsequence` for general bunched sequents
of BFNL belongs to deterministic exponential time `Cslib.Complexity.EXP`. -/
theorem bfnlSequentConsequence_mem_EXP :
    BFNLSequentConsequence ∈ Cslib.Complexity.EXP encBFNLSequentInstance :=
  polyTimeReducible_sequent_to_formula.mem_EXP bfnlConsequence_mem_EXP

/-! ### Unconditional intended-domain non-vacuity witness -/

/-- Intended-domain non-vacuity of `BFNLConsequence`: the nonassociative residuation law
`p ⊗ (p \ q) ⇒ q` belongs to `BFNLConsequence`, whereas the associative law
`(p ⊗ q) ⊗ r ⇒ p ⊗ (q ⊗ r)` does not belong to `BFNLConsequence` (falsified in the complex
residuated Boolean algebra of `nonAssocFrame`). -/
theorem bfnlConsequence_nonvacuous :
    (([], (Formula.prod (.var 0) (.ldiv (.var 0) (.var 1)), .var 1)) ∈ BFNLConsequence) ∧
    (([], (Formula.prod (.prod (.var 0) (.var 1)) (.var 2),
      Formula.prod (.var 0) (.prod (.var 1) (.var 2)))) ∉ BFNLConsequence) := by
  rw [mem_BFNLConsequence_iff_entails.{0}, mem_BFNLConsequence_iff_entails.{0}]
  constructor
  · intro G _ v _
    exact PaperLib.ResiduatedGroupoid.mul_ldiv_le (v 0) (v 1)
  · intro hent
    let a : ComplexAlgebra nonAssocFrame := ⟨{(1 : Fin 3)}⟩
    have hle : ((a * a) * a) ≤ (a * (a * a)) :=
      hent (ComplexAlgebra nonAssocFrame) (fun _ => a) (by simp)
    have h1_lhs : (1 : Fin 3) ∈ ((a * a) * a).val :=
      ⟨2, ⟨1, rfl, 1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩,
        1, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
    have h1_rhs : (1 : Fin 3) ∈ (a * (a * a)).val := hle h1_lhs
    rcases h1_rhs with ⟨x, hx, y, ⟨u, hu, v, hv, huv⟩, hxy⟩
    have hx1 : x = 1 := hx
    have hu1 : u = 1 := hu
    have hv1 : v = 1 := hv
    subst hx1 hu1 hv1
    have hy2 : y = 2 := by
      simp only [Set.mem_ofPred_eq] at huv
      rcases huv with ⟨h10, _⟩ | ⟨h10, _⟩ | ⟨_, _, hy⟩ | ⟨h12, _, _⟩
      · exact absurd h10 (by decide)
      · exact absurd h10 (by decide)
      · exact hy
      · exact absurd h12 (by decide)
    subst hy2
    simp only [Set.mem_ofPred_eq] at hxy
    rcases hxy with ⟨h10, _⟩ | ⟨h20, _⟩ | ⟨_, h21, _⟩ | ⟨h12, _, _⟩
    · exact absurd h10 (by decide)
    · exact absurd h20 (by decide)
    · exact absurd h21 (by decide)
    · exact absurd h12 (by decide)

end Papers.arxiv_2501_00493

end
