module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCHAlgorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificates for ALCH Mosaic Predicates and Separator Builders

This module certifies polynomial-time computability of the mosaic-elimination predicates
(`isMosElim`, `isBadAtomicWitness`, `isBadAtomic`, `isCompOfDmc`, `isBadExWitness`, `isBadEx`,
`isCDComp`) and separator DAG builders (`buildAtomicStep`, `buildExStep`) defined in `ALCHMosStep`,
together with reusable encoding-length bounds and shared combinators (`ptId`, `ptPair`, `ptConst`,
`ptRange`) for `ALCHComplexity`.

## Main results

* `Papers.arxiv_2507_15689.computableInPolyTime_isMosElim`,
  `Papers.arxiv_2507_15689.computableInPolyTime_isBadAtomic`,
  `Papers.arxiv_2507_15689.computableInPolyTime_isBadEx`,
  `Papers.arxiv_2507_15689.computableInPolyTime_isCDComp`: polynomial-time certificates for
  bad-mosaic detection and completion predicates.
* `Papers.arxiv_2507_15689.computableInPolyTime_buildAtomicStep`,
  `Papers.arxiv_2507_15689.computableInPolyTime_buildExStep`,
  `Papers.arxiv_2507_15689.computableInPolyTime_foldl_dagBigAnd`: polynomial-time certificates
  for incremental DAG separator construction.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

/-! ### Shared Encoding Shorthands and Fast PolyTime Combinators -/

/-- Shorthand for token-list representation of `sub(O, C₀, ¬D₀)`. -/
abbrev ALCHSubL := List (List ConceptToken)

/-- Shorthand for one separator table entry `(mosaicMask, typeSeparatorNodeIndices)`. -/
abbrev ALCHSepEntry := ℕ × List ℕ

/-- Shorthand for the mosaic-elimination loop state `(sepTable, dagNodes)`. -/
abbrev ALCHMosState := List ALCHSepEntry × List (DAGNode ℕ ℕ)

/-- Shorthand for the static context `(raw, sub, roles, rTypes, nMos)` of mosaic elimination. -/
abbrev ALCHMosCtx := RawALCH × ALCHSubL × List ℕ × List ℕ × ℕ

/-- Canonical encoding of `ALCHSubL`. -/
abbrev encALCHSubL : ALCHSubL ↪ List Bool := encList (encList encToken)

/-- Canonical encoding of `ALCHSepEntry` (unary mosaic mask, binary node indices). -/
abbrev encALCHSepEntry : ALCHSepEntry ↪ List Bool := encPair encUnary (encList encNat)

/-- Bit-length of an encoded `ALCHSepEntry`. -/
theorem length_encALCHSepEntry (e : ALCHSepEntry) :
    (encALCHSepEntry e).length = 2 * e.1 + 1 + (encList encNat e.2).length := by
  simp only [encALCHSepEntry, length_encPair, encUnary_apply, List.length_replicate]

/-- Canonical encoding of `ALCHMosState`. -/
abbrev encALCHMosState : ALCHMosState ↪ List Bool :=
  encPair (encList encALCHSepEntry) (encList encDAGNode)

/-- Bit-length of an encoded `ALCHMosState`. -/
theorem length_encALCHMosState (st : ALCHMosState) :
    (encALCHMosState st).length =
      2 * (encList encALCHSepEntry st.1).length + 1 + (encList encDAGNode st.2).length := by
  simp only [encALCHMosState, length_encPair]

/-- Canonical encoding of `ALCHMosCtx`. -/
abbrev encALCHMosCtx : ALCHMosCtx ↪ List Bool :=
  encPair encRawALCH
    (encPair encALCHSubL (encPair (encList encNat) (encPair (encList encUnary) encUnary)))

private abbrev DAGAcc := List (DAGNode ℕ ℕ) × List ℕ
private abbrev encDAGAcc : DAGAcc ↪ List Bool := encPair (encList encDAGNode) (encList encNat)

theorem ptId {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => x) enc enc :=
  ComputableInPolyTime.id'

theorem ptFst {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁ × β₂}
    (hf : ComputableInPolyTime f enc (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).1) enc enc₁ :=
  (ComputableInPolyTime.fst enc₁ enc₂).comp hf

theorem ptSnd {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁ × β₂}
    (hf : ComputableInPolyTime f enc (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).2) enc enc₂ :=
  (ComputableInPolyTime.snd enc₁ enc₂).comp hf

theorem ptPair {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁} {g : α → β₂}
    (hf : ComputableInPolyTime f enc enc₁) (hg : ComputableInPolyTime g enc enc₂) :
    ComputableInPolyTime (fun x => (f x, g x)) enc (encPair enc₁ enc₂) :=
  ComputableInPolyTime.pair (enc₁ := enc₁) (enc₂ := enc₂) hf hg

theorem ptConst {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (b : β) :
    ComputableInPolyTime (fun _ : α => b) encIn encOut :=
  ComputableInPolyTime.const b

theorem ptComp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInPolyTime f encB encC) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => f (g x)) encA encC :=
  hf.comp hg

theorem ptEq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

theorem ptCons {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {h : α → β} {t : α → List β}
    (hh : ComputableInPolyTime h encIn encA)
    (ht : ComputableInPolyTime t encIn (encList encA)) :
    ComputableInPolyTime (fun x => h x :: t x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (ptPair hh ht)

theorem ptAppend {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l₁ l₂ : α → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (ptPair h₁ h₂)

theorem ptGetD {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    (d : β) {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encA :=
  (ComputableInPolyTime.listGetD (encA := encA) d).comp (ptPair hl hi)

theorem ptHeadD {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    (d : β) {l : α → List β}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).headD d) encIn encA :=
  (ComputableInPolyTime.headD (encA := encA) d).comp hl

theorem ptTail {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).tail) encIn (encList encA) :=
  (ComputableInPolyTime.listTail encA).comp hl

theorem ptLength {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableInPolyTime.length (enc := encA)).comp hl

private theorem ptLengthBin {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ptLength hl)

theorem ptRange {α : Type} {encIn : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encUnary) :=
  ComputableInPolyTime.range.comp hn

private theorem ptAdd1 {α : Type} {encIn : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => n x + 1) encIn encNat :=
  ComputableInPolyTime.binary_add.comp (ptPair hn (ptConst encIn encNat 1))

theorem ptAtomTok {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => ([(1, f x, 0)] : List ConceptToken))
      enc (encList encToken) :=
  ptCons (encA := encToken)
    (ptPair (ptConst enc encNat 1) (ptPair hf (ptConst enc encNat 0)))
    (ptConst enc (encList encToken) [])

/-! ### Reusable Encoding-Length Bounds -/

theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons _ _ ih => simp; omega

theorem enc_mem_le_encList {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem enc_getD_le_encList {α : Type} (enc : α ↪ List Bool) (d : α) (l : List α) (i : ℕ) :
    (enc (l.getD i d)).length ≤ (encList enc l).length + (enc d).length := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact (enc_mem_le_encList enc (List.getElem_mem hi)).trans (Nat.le_add_right _ _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact Nat.le_add_left _ _

theorem encList_le_of_forall {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have has := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem length_encList_append_singleton {α : Type} (enc : α ↪ List Bool) (l : List α) (a : α) :
    (encList enc (l ++ [a])).length = (encList enc l).length + (2 * (enc a).length + 1) := by
  rw [encList_append, List.length_append]
  congr 1
  rw [length_encList]
  simp

theorem encList_filter_le {α : Type} (enc : α ↪ List Bool) (p : α → Bool) (l : List α) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  rw [length_encList, length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

theorem length_encNat_le_self' (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq_size]
  induction n with
  | zero => decide
  | succ k _ => exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem encDAGNode_le_of_bounds {nd : DAGNode ℕ ℕ} {A_bd R_bd I_bd : ℕ}
    (hAtom : ∀ A, nd = .atom A → (encNat A).length ≤ A_bd)
    (hNeg : ∀ c, nd = .neg c → (encNat c).length ≤ I_bd)
    (hAnd : ∀ l r, nd = .and l r → (encNat l).length ≤ I_bd ∧ (encNat r).length ≤ I_bd)
    (hEx : ∀ r c, nd = .existsRole r c → (encNat r).length ≤ R_bd ∧ (encNat c).length ≤ I_bd) :
    (encDAGNode nd).length ≤ 4 * (A_bd + R_bd + I_bd) + 12 := by
  have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
  have h1 : (encNat 1).length = 1 := by rw [length_encNat_eq_size]; decide
  have h2 : (encNat 2).length = 2 := by rw [length_encNat_eq_size]; decide
  have h3 : (encNat 3).length = 2 := by rw [length_encNat_eq_size]; decide
  have h4 : (encNat 4).length = 3 := by rw [length_encNat_eq_size]; decide
  cases nd with
  | top => rw [encDAGNode_top]; simp only [length_encToken, h0]; omega
  | atom A =>
    have hA := hAtom A rfl
    rw [encDAGNode_atom]; simp only [length_encToken, h0, h1]; omega
  | neg c =>
    have hc := hNeg c rfl
    rw [encDAGNode_neg]; simp only [length_encToken, h0, h2]; omega
  | and l r =>
    obtain ⟨hl, hr⟩ := hAnd l r rfl
    rw [encDAGNode_and]; simp only [length_encToken, h3]; omega
  | existsRole r c =>
    obtain ⟨hr, hc⟩ := hEx r c rfl
    rw [encDAGNode_existsRole]; simp only [length_encToken, h4]; omega

private theorem succ_pow_chain (L : ℕ) :
    1 ≤ L + 1 ∧ L + 1 ≤ (L + 1) ^ 2 ∧ (L + 1) ^ 2 ≤ (L + 1) ^ 3 ∧
      (L + 1) ^ 3 ≤ (L + 1) ^ 4 ∧ (L + 1) ^ 4 ≤ (L + 1) ^ 5 ∧
      (L + 1) ^ 5 ≤ (L + 1) ^ 6 ∧ (L + 1) ^ 6 ≤ (L + 1) ^ 7 := by
  have hP1 : 1 ≤ L + 1 := Nat.succ_pos L
  exact ⟨hP1,
    by simpa [Nat.pow_one] using Nat.pow_le_pow_right hP1 (show 1 ≤ 2 by omega),
    Nat.pow_le_pow_right hP1 (by omega), Nat.pow_le_pow_right hP1 (by omega),
    Nat.pow_le_pow_right hP1 (by omega), Nat.pow_le_pow_right hP1 (by omega),
    Nat.pow_le_pow_right hP1 (by omega)⟩

private theorem poly_pow {α : Type} {enc : α ↪ List Bool} (c d : ℕ) :
    PolyBounded (fun x : α => (enc x).length) (fun x => c * ((enc x).length + 1) ^ d) :=
  PolyBounded.of_forall_le c d fun _ => le_rfl

/-! ### Polynomial-Time Certificates for Mosaic Predicates -/

theorem computableInPolyTime_isMosElim :
    ComputableInPolyTime (fun p : List ALCHSepEntry × ℕ => isMosElim p.1 p.2)
      (encPair (encList encALCHSepEntry) encUnary) encBool := by
  refine ptEq ?_ (fun p => isMosElim_eq p.1 p.2)
  let encP := encPair (encList encALCHSepEntry) encUnary
  let encQ := encPair encP encALCHSepEntry
  exact ComputableInPolyTime.anyWithInput (encA := encALCHSepEntry)
    (test := fun p e => e.1 == p.2)
    (ptFst (ptId encP))
    (ComputableInPolyTime.beq (encB := encUnary)
      (ptFst (ptSnd (ptId encQ))) (ptSnd (ptFst (ptId encQ))))

theorem computableInPolyTime_isBadAtomicWitness :
    ComputableInPolyTime
      (fun p : (ALCHSubL × List ℕ) × ℕ × ℕ => isBadAtomicWitness p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encALCHSubL (encList encUnary)) (encPair encUnary encNat)) encBool := by
  refine ptEq ?_ (fun p => isBadAtomicWitness_eq p.1.1 p.1.2 p.2.1 p.2.2)
  let P := (ALCHSubL × List ℕ) × ℕ × ℕ
  let encP : P ↪ List Bool :=
    encPair (encPair encALCHSubL (encList encUnary)) (encPair encUnary encNat)
  let encQ := encPair encP encUnary
  have hsub := ptFst (ptFst (ptId encP))
  have hrT := ptSnd (ptFst (ptId encP))
  have hA := ptSnd (ptSnd (ptId encP))
  have hcont := ComputableInPolyTime.contains (encA := encList encToken) hsub (ptAtomTok hA)
  have hrange := ptRange (ptLength hrT)
  have hget := ptGetD (encA := encUnary) 0 (ptSnd (ptFst (ptFst (ptId encQ)))) (ptSnd (ptId encQ))
  have hbitM := computableInPolyTime_testBit_unary_apply
    (ptFst (ptSnd (ptFst (ptId encQ)))) (ptSnd (ptId encQ))
  have hbitA := computableInPolyTime_testBit_idxOf hget
    (ptFst (ptFst (ptFst (ptId encQ)))) (ptAtomTok (ptSnd (ptSnd (ptFst (ptId encQ)))))
  have hany1 := ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (p : P) (j : ℕ) =>
      p.2.1.testBit j && (p.1.2.getD j 0).testBit (p.1.1.idxOf [(1, p.2.2, 0)]))
    hrange (ComputableInPolyTime.bool_and' hbitM hbitA)
  have hany2 := ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (p : P) (j : ℕ) =>
      p.2.1.testBit j && !((p.1.2.getD j 0).testBit (p.1.1.idxOf [(1, p.2.2, 0)])))
    hrange (ComputableInPolyTime.bool_and' hbitM (ptComp ComputableInPolyTime.bool_not hbitA))
  exact ComputableInPolyTime.bool_and' hcont (ComputableInPolyTime.bool_and' hany1 hany2)

theorem computableInPolyTime_isBadAtomic :
    ComputableInPolyTime
      (fun p : (RawALCH × ALCHSubL × List ℕ) × ℕ => isBadAtomic p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encRawALCH (encPair encALCHSubL (encList encUnary))) encUnary) encBool := by
  refine ptEq ?_ (fun p => isBadAtomic_eq p.1.1 p.1.2.1 p.1.2.2 p.2)
  let P := (RawALCH × ALCHSubL × List ℕ) × ℕ
  let encP : P ↪ List Bool :=
    encPair (encPair encRawALCH (encPair encALCHSubL (encList encUnary))) encUnary
  let encQ := encPair encP encNat
  have hlist := ptFst (ptSnd (ptSnd (ptFst (ptFst (ptId encP)))))
  refine ComputableInPolyTime.anyWithInput (encA := encNat)
    (test := fun (p : P) (A : ℕ) => isBadAtomicWitness p.1.2.1 p.1.2.2 p.2 A) hlist ?_
  exact ptComp computableInPolyTime_isBadAtomicWitness
    (ptPair (ptSnd (ptFst (ptFst (ptId encQ))))
      (ptPair (ptSnd (ptFst (ptId encQ))) (ptSnd (ptId encQ))))

theorem computableInPolyTime_isCompOfDmc :
    ComputableInPolyTime
      (fun p : ((RawALCH × ALCHSubL × List ℕ × List ℕ) × (ℕ × ℕ × ℕ)) × ℕ =>
        isCompOfDmc p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair
        (encPair
          (encPair encRawALCH (encPair encALCHSubL (encPair (encList encNat) (encList encUnary))))
          (encPair encUnary (encPair encUnary encUnary)))
        encUnary)
      encBool := by
  refine ptEq ?_ (fun p =>
    isCompOfDmc_eq p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
  let P := ((RawALCH × ALCHSubL × List ℕ × List ℕ) × (ℕ × ℕ × ℕ)) × ℕ
  let encP : P ↪ List Bool :=
    encPair
      (encPair
        (encPair encRawALCH (encPair encALCHSubL (encPair (encList encNat) (encList encUnary))))
        (encPair encUnary (encPair encUnary encUnary)))
      encUnary
  have hp11 := ptFst (ptFst (ptId encP))
  have hp12 := ptSnd (ptFst (ptId encP))
  have hraw := ptFst hp11
  have hsub := ptFst (ptSnd hp11)
  have hroles := ptFst (ptSnd (ptSnd hp11))
  have hrT := ptSnd (ptSnd (ptSnd hp11))
  have hcIdx := ptSnd (ptSnd hp12)
  have hgetSub := ptGetD (encA := encList encToken) [] hsub hcIdx
  have hrole := ptSnd (ptSnd (ptHeadD (encA := encToken) (0, 0, 0) hgetSub))
  have htail := ptTail hgetSub
  have hrangeK := ptRange (ptLength hrT)
  have hhasMain : ComputableInPolyTime
      (fun p : P => (List.range p.1.1.2.2.2.length).any fun j' =>
        p.2.testBit j' &&
          (p.1.1.2.2.2.getD j' 0).testBit
            (p.1.1.2.1.idxOf (p.1.1.2.1.getD p.1.2.2.2 []).tail) &&
          viableSuccExec p.1.1.2.1 p.1.1.1.1.2 p.1.1.2.2.1
            (p.1.1.2.2.2.getD p.1.2.2.1 0)
            ((p.1.1.2.1.getD p.1.2.2.2 []).headD (0, 0, 0)).2.2
            (p.1.1.2.2.2.getD j' 0))
      encP encBool := by
    let encQ := encPair encP encUnary
    have hq1 := ptFst (ptId encQ)
    have hq2 := ptSnd (ptId encQ)
    have hrTQ := ptComp hrT hq1
    have hgetJ' := ptGetD (encA := encUnary) 0 hrTQ hq2
    have hgetJ := ptGetD (encA := encUnary) 0 hrTQ (ptFst (ptSnd (ptComp hp12 hq1)))
    have hbitM' := computableInPolyTime_testBit_unary_apply (ptSnd hq1) hq2
    have hbitC := computableInPolyTime_testBit_idxOf hgetJ' (ptComp hsub hq1) (ptComp htail hq1)
    have hviabQ := ptComp computableInPolyTime_viableSuccExec
      (ptPair
        (ptPair (ptComp hsub hq1) (ptPair (ptSnd (ptFst (ptComp hraw hq1))) (ptComp hroles hq1)))
        (ptPair hgetJ (ptPair (ptComp hrole hq1) hgetJ')))
    exact ComputableInPolyTime.anyWithInput (encA := encUnary)
      (test := fun (p : P) (j' : ℕ) =>
        p.2.testBit j' &&
          (p.1.1.2.2.2.getD j' 0).testBit
            (p.1.1.2.1.idxOf (p.1.1.2.1.getD p.1.2.2.2 []).tail) &&
          viableSuccExec p.1.1.2.1 p.1.1.1.1.2 p.1.1.2.2.1
            (p.1.1.2.2.2.getD p.1.2.2.1 0)
            ((p.1.1.2.1.getD p.1.2.2.2 []).headD (0, 0, 0)).2.2
            (p.1.1.2.2.2.getD j' 0))
      hrangeK (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hbitM' hbitC) hviabQ)
  have hsigSup : ComputableInPolyTime
      (fun p : P => p.1.1.1.2.2.2.filter fun s =>
        (superRolesExec p.1.1.1.1.2 p.1.1.2.2.1
          ((p.1.1.2.1.getD p.1.2.2.2 []).headD (0, 0, 0)).2.2).contains s)
      encP (encList encNat) := by
    have hsupP := ptComp computableInPolyTime_superRolesExec
      (ptPair (ptPair (ptSnd (ptFst hraw)) hroles) hrole)
    exact ComputableInPolyTime.filterWith (encP := encList encNat) (encA := encNat)
      (test := fun q : List ℕ × ℕ => q.1.contains q.2)
      (ComputableInPolyTime.contains (encA := encNat)
        (ptFst (ptId (encPair (encList encNat) encNat)))
        (ptSnd (ptId (encPair (encList encNat) encNat))))
      hsupP (ptSnd (ptSnd (ptSnd hraw)))
  have hhasSlash : ComputableInPolyTime
      (fun p : P =>
        (p.1.1.1.2.2.2.filter fun s =>
          (superRolesExec p.1.1.1.1.2 p.1.1.2.2.1
            ((p.1.1.2.1.getD p.1.2.2.2 []).headD (0, 0, 0)).2.2).contains s).all fun s =>
          (List.range p.1.1.2.2.2.length).all fun u =>
            if p.1.2.1.testBit u then
              (List.range p.1.1.2.2.2.length).any fun u' =>
                p.2.testBit u' &&
                  viableSuccExec p.1.1.2.1 p.1.1.1.1.2 p.1.1.2.2.1
                    (p.1.1.2.2.2.getD u 0) s (p.1.1.2.2.2.getD u' 0)
            else true)
      encP encBool := by
    let encS := encPair encP encNat
    let encQ := encPair encS encUnary
    let encR := encPair encQ encUnary
    have hr1 := ptComp hrangeK (ptFst (ptId encS))
    have hqP := ptFst (ptFst (ptId encQ))
    have hqS := ptSnd (ptFst (ptId encQ))
    have hqU := ptSnd (ptId encQ)
    have hcond := computableInPolyTime_testBit_unary_apply (ptFst (ptComp hp12 hqP)) hqU
    have hr2 := ptComp hrangeK hqP
    have hrQ := ptFst (ptId encR)
    have hrU' := ptSnd (ptId encR)
    have hrP := ptComp hqP hrQ
    have hrRT := ptComp hrT hrP
    have hbitM' := computableInPolyTime_testBit_unary_apply (ptSnd hrP) hrU'
    have hgetU := ptGetD (encA := encUnary) 0 hrRT (ptComp hqU hrQ)
    have hgetU' := ptGetD (encA := encUnary) 0 hrRT hrU'
    have hviabR := ptComp computableInPolyTime_viableSuccExec
      (ptPair
        (ptPair (ptComp hsub hrP) (ptPair (ptSnd (ptFst (ptComp hraw hrP))) (ptComp hroles hrP)))
        (ptPair hgetU (ptPair (ptComp hqS hrQ) hgetU')))
    have hthen := ComputableInPolyTime.anyWithInput (encA := encUnary)
      (test := fun (q : (P × ℕ) × ℕ) (u' : ℕ) =>
        q.1.1.2.testBit u' &&
          viableSuccExec q.1.1.1.1.2.1 q.1.1.1.1.1.1.2 q.1.1.1.1.2.2.1
            (q.1.1.1.1.2.2.2.getD q.2 0) q.1.2 (q.1.1.1.1.2.2.2.getD u' 0))
      hr2 (ComputableInPolyTime.bool_and' hbitM' hviabR)
    have hallU := ComputableInPolyTime.allWithInput (encA := encUnary)
      (test := fun (q : P × ℕ) (u : ℕ) =>
        if q.1.1.2.1.testBit u then
          (List.range q.1.1.1.2.2.2.length).any fun u' =>
            q.1.2.testBit u' &&
              viableSuccExec q.1.1.1.2.1 q.1.1.1.1.1.2 q.1.1.1.2.2.1
                (q.1.1.1.2.2.2.getD u 0) q.2 (q.1.1.1.2.2.2.getD u' 0)
        else true)
      hr1 (ComputableInPolyTime.ite' hcond hthen (ptConst encQ encBool true))
    exact ComputableInPolyTime.allWithInput (encA := encNat)
      (test := fun (p : P) (s : ℕ) =>
        (List.range p.1.1.2.2.2.length).all fun u =>
          if p.1.2.1.testBit u then
            (List.range p.1.1.2.2.2.length).any fun u' =>
              p.2.testBit u' &&
                viableSuccExec p.1.1.2.1 p.1.1.1.1.2 p.1.1.2.2.1
                  (p.1.1.2.2.2.getD u 0) s (p.1.1.2.2.2.getD u' 0)
          else true)
      hsigSup hallU
  exact ComputableInPolyTime.bool_and' hhasMain hhasSlash

theorem computableInPolyTime_isBadExWitness :
    ComputableInPolyTime
      (fun p : (ALCHMosCtx × List ALCHSepEntry) × (ℕ × ℕ × ℕ) =>
        isBadExWitness p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2
          p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encALCHMosCtx (encList encALCHSepEntry))
        (encPair encUnary (encPair encUnary encUnary)))
      encBool := by
  refine ptEq ?_ (fun p =>
    isBadExWitness_eq p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2
      p.1.2 p.2.1 p.2.2.1 p.2.2.2)
  let P := (ALCHMosCtx × List ALCHSepEntry) × (ℕ × ℕ × ℕ)
  let encP : P ↪ List Bool :=
    encPair (encPair encALCHMosCtx (encList encALCHSepEntry))
      (encPair encUnary (encPair encUnary encUnary))
  let encQ := encPair encP encUnary
  have hctx := ptFst (ptFst (ptId encP))
  have htab := ptSnd (ptFst (ptId encP))
  have hm := ptFst (ptSnd (ptId encP))
  have hj := ptFst (ptSnd (ptSnd (ptId encP)))
  have hcIdx := ptSnd (ptSnd (ptSnd (ptId encP)))
  have hraw := ptFst hctx
  have hsub := ptFst (ptSnd hctx)
  have hroles := ptFst (ptSnd (ptSnd hctx))
  have hrT := ptFst (ptSnd (ptSnd (ptSnd hctx)))
  have hnMos := ptSnd (ptSnd (ptSnd (ptSnd hctx)))
  have hhd := ptHeadD (encA := encToken) (0, 0, 0) (ptGetD (encA := encList encToken) [] hsub hcIdx)
  have hgetJ := ptGetD (encA := encUnary) 0 hrT hj
  have hmj := computableInPolyTime_testBit_unary_apply hm hj
  have htag4 := ComputableInPolyTime.beq (encB := encNat) (ptFst hhd) (ptConst encP encNat 4)
  have hn1 := ComputableInPolyTime.beq (encB := encNat) (ptFst (ptSnd hhd)) (ptConst encP encNat 1)
  have hbitC := computableInPolyTime_testBit_unary_apply hgetJ hcIdx
  have hq1 := ptFst (ptId encQ)
  have hq2 := ptSnd (ptId encQ)
  have hE := ptComp computableInPolyTime_isMosElim (ptPair (ptComp htab hq1) hq2)
  have hC := ptComp computableInPolyTime_isCompOfDmc
    (ptPair
      (ptPair
        (ptPair (ptComp hraw hq1)
          (ptPair (ptComp hsub hq1) (ptPair (ptComp hroles hq1) (ptComp hrT hq1))))
        (ptSnd hq1))
      hq2)
  have hany := ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (p : P) (m' : ℕ) =>
      !(isMosElim p.1.2 m') &&
        isCompOfDmc p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2 m')
    (ptRange hnMos) (ComputableInPolyTime.bool_and' (ptComp ComputableInPolyTime.bool_not hE) hC)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hmj htag4) hn1) hbitC)
    (ptComp ComputableInPolyTime.bool_not hany)

theorem computableInPolyTime_isBadEx :
    ComputableInPolyTime
      (fun p : (ALCHMosCtx × List ALCHSepEntry) × ℕ =>
        isBadEx p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.1.2 p.2)
      (encPair (encPair encALCHMosCtx (encList encALCHSepEntry)) encUnary) encBool := by
  refine ptEq ?_ (fun p =>
    isBadEx_eq p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.1.2 p.2)
  let P := (ALCHMosCtx × List ALCHSepEntry) × ℕ
  let encP : P ↪ List Bool := encPair (encPair encALCHMosCtx (encList encALCHSepEntry)) encUnary
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  have hr1 := ptRange (ptLength (ptFst (ptSnd (ptSnd (ptSnd (ptFst (ptFst (ptId encP))))))))
  have hr2 := ptRange (ptLength (ptFst (ptSnd (ptFst (ptFst (ptFst (ptId encQ)))))))
  have hinner := ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (q : P × ℕ) (cIdx : ℕ) =>
      isBadExWitness q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.1.1.1.2.2.2.2
        q.1.1.2 q.1.2 q.2 cIdx)
    hr2
    (ptComp computableInPolyTime_isBadExWitness
      (ptPair (ptFst (ptFst (ptFst (ptId encR))))
        (ptPair (ptSnd (ptFst (ptFst (ptId encR))))
          (ptPair (ptSnd (ptFst (ptId encR))) (ptSnd (ptId encR))))))
  exact ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (p : P) (j : ℕ) =>
      (List.range p.1.1.2.1.length).any fun cIdx =>
        isBadExWitness p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.1.2 p.2 j cIdx)
    hr1 hinner

theorem computableInPolyTime_isCDComp :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ × ℕ) × ℕ => isCDComp p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary) encBool := by
  refine ptEq ?_ (fun p => isCDComp_eq p.1.1 p.1.2.1 p.1.2.2 p.2)
  let P := (List ℕ × ℕ × ℕ) × ℕ
  let encP : P ↪ List Bool :=
    encPair (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary
  let encQ := encPair encP encUnary
  have hrange := ptRange (ptLength (ptFst (ptFst (ptId encP))))
  have hget := ptGetD (encA := encUnary) 0 (ptFst (ptFst (ptFst (ptId encQ)))) (ptSnd (ptId encQ))
  have hbm := computableInPolyTime_testBit_unary_apply
    (ptSnd (ptFst (ptId encQ))) (ptSnd (ptId encQ))
  have hbc0 := computableInPolyTime_testBit_unary_apply hget
    (ptFst (ptSnd (ptFst (ptFst (ptId encQ)))))
  have hbnd0 := computableInPolyTime_testBit_unary_apply hget
    (ptSnd (ptSnd (ptFst (ptFst (ptId encQ)))))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.anyWithInput (encA := encUnary)
      (test := fun (p : P) (j : ℕ) => p.2.testBit j && (p.1.1.getD j 0).testBit p.1.2.1)
      hrange (ComputableInPolyTime.bool_and' hbm hbc0))
    (ComputableInPolyTime.anyWithInput (encA := encUnary)
      (test := fun (p : P) (j : ℕ) => p.2.testBit j && (p.1.1.getD j 0).testBit p.1.2.2)
      hrange (ComputableInPolyTime.bool_and' hbm hbnd0))

/-! ### Reusable Polynomial-Time DAG Fold Certificates -/

/-- Shared polynomial-time certificate for the `foldl`-over-`dagBigAnd` pattern used in both
`buildExStep` (`st1`) and `alchBuildFinalDAG`. -/
theorem computableInPolyTime_foldl_dagBigAnd :
    ComputableInPolyTime
      (fun x : List ALCHSepEntry × List (DAGNode ℕ ℕ) × List ℕ =>
        x.2.2.foldl
          (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
            let cands := (x.1.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0
            let res := dagBigAnd st.1 cands
            (res.1, st.2 ++ [res.2]))
          (x.2.1, []))
      (encPair (encList encALCHSepEntry) (encPair (encList encDAGNode) (encList encUnary)))
      (encPair (encList encDAGNode) (encList encNat)) := by
  let InTy := List ALCHSepEntry × List (DAGNode ℕ ℕ) × List ℕ
  let encIn : InTy ↪ List Bool :=
    encPair (encList encALCHSepEntry) (encPair (encList encDAGNode) (encList encUnary))
  let stepFn := fun (cM : List ALCHSepEntry) (st : DAGAcc) (u : ℕ) =>
    let cands := (cM.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0
    let res := dagBigAnd st.1 cands
    (res.1, st.2 ++ [res.2])
  have hstep : ComputableInPolyTime
      (fun q : (List ALCHSepEntry × DAGAcc) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encALCHSepEntry) encDAGAcc) encUnary) encDAGAcc := by
    let Q := (List ALCHSepEntry × DAGAcc) × ℕ
    let encQ : Q ↪ List Bool := encPair (encPair (encList encALCHSepEntry) encDAGAcc) encUnary
    have hfl := ComputableInPolyTime.filterWith (encP := encUnary) (encA := encALCHSepEntry)
      (test := fun q : ℕ × ALCHSepEntry => q.2.1.testBit q.1)
      (computableInPolyTime_testBit_unary_apply
        (ptFst (ptSnd (ptId (encPair encUnary encALCHSepEntry))))
        (ptFst (ptId (encPair encUnary encALCHSepEntry))))
      (ptSnd (ptId encQ)) (ptFst (ptFst (ptId encQ)))
    have hcands := ComputableInPolyTime.mapWithInput (encA := encALCHSepEntry) (encB := encNat)
      (f := fun (q : Q) (e : ALCHSepEntry) => e.2.getD q.2 0) hfl
      (ptGetD (encA := encNat) 0 (ptSnd (ptSnd (ptId (encPair encQ encALCHSepEntry))))
        (ptSnd (ptFst (ptId (encPair encQ encALCHSepEntry)))))
    have hres := ptComp computableInPolyTime_dagBigAnd
      (ptPair (ptFst (ptSnd (ptFst (ptId encQ)))) hcands)
    exact ptPair (ptFst hres)
      (ptAppend (ptSnd (ptSnd (ptFst (ptId encQ))))
        (ptCons (ptSnd hres) (ptConst encQ (encList encNat) [])))
  let inv := fun (x : InTy) (consumed : List ℕ) (st : DAGAcc) =>
    let K := x.2.2.length
    let T := x.1.length
    let N := x.2.1.length + K * (T + 1)
    let Etab := T * (2 * (encList encALCHSepEntry x.1).length + 1)
    st.1.length ≤ x.2.1.length + consumed.length * (T + 1) ∧
    (encList encDAGNode st.1).length ≤ (encList encDAGNode x.2.1).length +
      consumed.length * ((T + 1) * (16 * (N + T + Etab) + 40)) ∧
    (encList encNat st.2).length ≤ consumed.length * (2 * (Etab + N + T + 1) + 1)
  refine (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encA := encUnary)
    (encB := encDAGAcc) (encL := encList encUnary) (encP := encList encALCHSepEntry)
    (ptFst (ptId encIn)) (ptSnd (ptSnd (ptId encIn)))
    (ptPair (ptFst (ptSnd (ptId encIn))) (ptConst encIn (encList encNat) []))
    hstep inv
    (fun x => by simp [inv, encList_nil])
    (fun x consumed st u hpref hinv => ?_)
    (size := fun x => 20000 * ((encIn x).length + 1) ^ 5)
    (poly_pow 20000 5)
    (fun x consumed st hpref hinv => ?_)).1
  · dsimp only [inv] at hinv ⊢
    rcases hinv with ⟨hL, hEnc, hAcc⟩
    have hConsLe : consumed.length + 1 ≤ x.2.2.length := by
      have := hpref.length_le; simp at this; omega
    let cands := (x.1.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0
    have hCandsLen : cands.length ≤ x.1.length := by
      simp only [cands, List.length_map]; exact List.length_filter_le _ _
    have hCandsEnc : (encList encNat cands).length ≤
        x.1.length * (2 * (encList encALCHSepEntry x.1).length + 1) := by
      have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
      have hfor : ∀ v ∈ cands, (encNat v).length ≤ (encList encALCHSepEntry x.1).length := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
        have h1 := enc_getD_le_encList encNat 0 e.2 u
        rw [h0, Nat.add_zero] at h1
        have h2 : (encPair encUnary (encList encNat) e).length ≤
            (encList encALCHSepEntry x.1).length :=
          enc_mem_le_encList encALCHSepEntry (List.mem_filter.mp he).1
        rw [length_encPair] at h2; omega
      exact (encList_le_of_forall encNat cands _ hfor).trans (Nat.mul_le_mul_right _ hCandsLen)
    have hStN : st.1.length ≤ x.2.1.length + x.2.2.length * (x.1.length + 1) :=
      hL.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    obtain ⟨hAL, hAIdx, hAEnc⟩ := dagBigAnd_bounds st.1 cands
    have hMul : (cands.length + 1) *
          (16 * (st.1.length + cands.length + (encList encNat cands).length) + 40) ≤
        (x.1.length + 1) *
          (16 * (x.2.1.length + x.2.2.length * (x.1.length + 1) + x.1.length +
            x.1.length * (2 * (encList encALCHSepEntry x.1).length + 1)) + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · change (dagBigAnd st.1 cands).1.length ≤ _
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
    · change (encList encDAGNode (dagBigAnd st.1 cands).1).length ≤ _
      rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      calc (encList encDAGNode (dagBigAnd st.1 cands).1).length
          ≤ (encList encDAGNode st.1).length + (cands.length + 1) *
              (16 * (st.1.length + cands.length + (encList encNat cands).length) + 40) := hAEnc
        _ ≤ (encList encDAGNode x.2.1).length +
              consumed.length * ((x.1.length + 1) *
                (16 * (x.2.1.length + x.2.2.length * (x.1.length + 1) + x.1.length +
                  x.1.length * (2 * (encList encALCHSepEntry x.1).length + 1)) + 40)) +
              (x.1.length + 1) *
                (16 * (x.2.1.length + x.2.2.length * (x.1.length + 1) + x.1.length +
                  x.1.length * (2 * (encList encALCHSepEntry x.1).length + 1)) + 40) :=
            Nat.add_le_add hEnc hMul
        _ = _ := Nat.add_assoc _ _ _
    · change (encList encNat (st.2 ++ [(dagBigAnd st.1 cands).2])).length ≤ _
      rw [length_encList_append_singleton, List.length_append, List.length_singleton,
        Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hAcc (by omega)
  · dsimp only [inv] at hinv
    rcases hinv with ⟨_, hEnc, hAcc⟩
    set L := (encIn x).length
    have hLdef : L = 2 * (encList encALCHSepEntry x.1).length + 1 +
        (2 * (encList encDAGNode x.2.1).length + 1 + (encList encUnary x.2.2).length) := by
      have h0 : L = (encPair (encList encALCHSepEntry)
          (encPair (encList encDAGNode) (encList encUnary)) x).length := rfl
      rw [h0, length_encPair, length_encPair]
    have hConsLe : consumed.length ≤ x.2.2.length := hpref.length_le
    have hTabEnc : (encList encALCHSepEntry x.1).length ≤ L := by omega
    have hT : x.1.length ≤ L := (length_le_encList encALCHSepEntry x.1).trans hTabEnc
    have hNdEnc : (encList encDAGNode x.2.1).length ≤ L := by omega
    have hNdL : x.2.1.length ≤ L := (length_le_encList encDAGNode x.2.1).trans hNdEnc
    have hK : x.2.2.length ≤ L := (length_le_encList encUnary x.2.2).trans (by omega)
    set N := x.2.1.length + x.2.2.length * (x.1.length + 1)
    set Etab := x.1.length * (2 * (encList encALCHSepEntry x.1).length + 1)
    obtain ⟨hP1, h1Le2, h2Le3, h3Le4, h4Le5, _, _⟩ := succ_pow_chain L
    have hN : N ≤ 3 * (L + 1) ^ 2 := by
      have h1 : x.2.2.length * (x.1.length + 1) ≤ (L + 1) * (L + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hsq : (L + 1) * (L + 1) = (L + 1) ^ 2 := by ring
      dsimp only [N]; omega
    have hEtab : Etab ≤ 3 * (L + 1) ^ 2 := by
      have h1 : x.1.length * (2 * (encList encALCHSepEntry x.1).length + 1) ≤
          (L + 1) * (2 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
      have hsq : (L + 1) * (2 * (L + 1)) = 2 * (L + 1) ^ 2 := by ring
      dsimp only [Etab]; omega
    have hEncBd : (encList encDAGNode st.1).length ≤ 3000 * (L + 1) ^ 4 := by
      have hA : 16 * (N + x.1.length + Etab) + 40 ≤ 200 * (L + 1) ^ 2 := by omega
      have h1 : (x.1.length + 1) * (16 * (N + x.1.length + Etab) + 40) ≤ 200 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul (show x.1.length + 1 ≤ L + 1 by omega) hA).trans_eq (by ring)
      have h2 : consumed.length * ((x.1.length + 1) * (16 * (N + x.1.length + Etab) + 40)) ≤
          200 * (L + 1) ^ 4 :=
        (Nat.mul_le_mul (show consumed.length ≤ L + 1 by omega) h1).trans_eq (by ring)
      omega
    have hAccBd : (encList encNat st.2).length ≤ 100 * (L + 1) ^ 3 := by
      have hA : 2 * (Etab + N + x.1.length + 1) + 1 ≤ 20 * (L + 1) ^ 2 := by omega
      have h1 : consumed.length * (2 * (Etab + N + x.1.length + 1) + 1) ≤ 20 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul (show consumed.length ≤ L + 1 by omega) hA).trans_eq (by ring)
      omega
    simp only [encDAGAcc, length_encPair]
    omega

theorem computableInPolyTime_buildAtomicStep :
    ComputableInPolyTime
      (fun p : (ALCHSubL × List ℕ) × List (DAGNode ℕ ℕ) × ℕ =>
        buildAtomicStep p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encALCHSubL (encList encUnary)) (encPair (encList encDAGNode) encNat))
      (encPair (encList encNat) (encList encDAGNode)) := by
  refine ptEq ?_ (fun p => buildAtomicStep_eq p.1.1 p.1.2 p.2.1 p.2.2)
  let P := (ALCHSubL × List ℕ) × List (DAGNode ℕ ℕ) × ℕ
  let encP : P ↪ List Bool :=
    encPair (encPair encALCHSubL (encList encUnary)) (encPair (encList encDAGNode) encNat)
  let encQ := encPair encP encUnary
  have hnodes := ptFst (ptSnd (ptId encP))
  have hLenBin := ptLengthBin hnodes
  have hrange := ptRange (ptLength (ptSnd (ptFst (ptId encP))))
  have hq1 := ptFst (ptId encQ)
  have hq2 := ptSnd (ptId encQ)
  have hget := ptGetD (encA := encUnary) 0 (ptSnd (ptFst hq1)) hq2
  have hcond := computableInPolyTime_testBit_idxOf hget (ptFst (ptFst hq1))
    (ptAtomTok (ptSnd (ptSnd hq1)))
  have hLenBinQ := ptLengthBin (ptFst (ptSnd hq1))
  have hIdxs := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun (p : P) (j : ℕ) =>
      if (p.1.2.getD j 0).testBit (p.1.1.idxOf [(1, p.2.2, 0)]) then p.2.1.length
      else p.2.1.length + 1)
    hrange
    (ComputableInPolyTime.ite' hcond hLenBinQ (ptAdd1 hLenBinQ))
  have hAt := ptComp computableInPolyTime_dagNode_atom (ptSnd (ptSnd (ptId encP)))
  have hNg := ptComp computableInPolyTime_dagNode_neg hLenBin
  have hNodes := ptAppend hnodes
    (ptCons hAt (ptCons hNg (ptConst encP (encList encDAGNode) [])))
  exact ptPair hIdxs hNodes

private abbrev RolePar := (ALCHSubL × List (ℕ × ℕ) × List ℕ × List ℕ × List ℕ) × ℕ
private abbrev encRolePar : RolePar ↪ List Bool :=
  encPair
    (encPair encALCHSubL
      (encPair (encList (encPair encNat encNat))
        (encPair (encList encNat) (encPair (encList encUnary) (encList encNat)))))
    encUnary

private abbrev RoleIn := RolePar × List ℕ × List (DAGNode ℕ ℕ)
private abbrev encRoleIn : RoleIn ↪ List Bool :=
  encPair encRolePar (encPair (encList encNat) (encList encDAGNode))

private theorem computableInPolyTime_buildExStep_stRole :
    let stepFn := fun (par : RolePar) (stR : DAGAcc) (s : ℕ) =>
      let slashU := (List.range par.1.2.2.2.1.length).filter fun u' =>
        viableSuccExec par.1.1 par.1.2.1 par.1.2.2.1
          (par.1.2.2.2.1.getD par.2 0) s (par.1.2.2.2.1.getD u' 0)
      let resOr := dagBigOr stR.1 (slashU.map fun u' => par.1.2.2.2.2.getD u' 0)
      let resAll := dagForallRole resOr.1 s resOr.2
      (resAll.1, stR.2 ++ [resAll.2])
    ComputableInPolyTime (fun x : RoleIn => x.2.1.foldl (stepFn x.1) (x.2.2, []))
      encRoleIn encDAGAcc ∧
    ∀ x : RoleIn,
      let st := x.2.1.foldl (stepFn x.1) (x.2.2, [])
      let K := x.1.1.2.2.2.1.length
      let S := x.2.1.length
      let N := x.2.2.length + S * (4 * K + 5)
      let Eidx := K * (2 * (encList encNat x.1.1.2.2.2.2).length + 1)
      let Esig := (encList encNat x.2.1).length
      st.1.length ≤ x.2.2.length + S * (4 * K + 5) ∧
      (encList encDAGNode st.1).length ≤ (encList encDAGNode x.2.2).length +
        S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
          24 * (N + Esig + (Eidx + N + 4 * K + 2)) + 120) ∧
      (encList encNat st.2).length ≤ S * (2 * (N + 2) + 1) ∧
      st.2.length = S := by
  intro stepFn
  have hstep : ComputableInPolyTime (fun q : (RolePar × DAGAcc) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encRolePar encDAGAcc) encNat) encDAGAcc := by
    let Q := (RolePar × DAGAcc) × ℕ
    let encQ : Q ↪ List Bool := encPair (encPair encRolePar encDAGAcc) encNat
    let encR := encPair encQ encUnary
    have hqPar := ptFst (ptFst (ptId encQ))
    have hqSt := ptSnd (ptFst (ptId encQ))
    have hqS := ptSnd (ptId encQ)
    have hqSub := ptFst (ptFst hqPar)
    have hqRis := ptFst (ptSnd (ptFst hqPar))
    have hqRoles := ptFst (ptSnd (ptSnd (ptFst hqPar)))
    have hqRT := ptFst (ptSnd (ptSnd (ptSnd (ptFst hqPar))))
    have hqConj := ptSnd (ptSnd (ptSnd (ptSnd (ptFst hqPar))))
    have hqU := ptSnd hqPar
    have hrQ := ptFst (ptId encR)
    have hrU' := ptSnd (ptId encR)
    have hrRT := ptComp hqRT hrQ
    have hslash := ComputableInPolyTime.filterWith (encP := encQ) (encA := encUnary)
      (test := fun r : Q × ℕ =>
        viableSuccExec r.1.1.1.1.1 r.1.1.1.1.2.1 r.1.1.1.1.2.2.1
          (r.1.1.1.1.2.2.2.1.getD r.1.1.1.2 0) r.1.2 (r.1.1.1.1.2.2.2.1.getD r.2 0))
      (ptComp computableInPolyTime_viableSuccExec
        (ptPair (ptPair (ptComp hqSub hrQ) (ptPair (ptComp hqRis hrQ) (ptComp hqRoles hrQ)))
          (ptPair (ptGetD (encA := encUnary) 0 hrRT (ptComp hqU hrQ))
            (ptPair (ptComp hqS hrQ) (ptGetD (encA := encUnary) 0 hrRT hrU')))))
      (ptId encQ) (ptRange (ptLength hqRT))
    have hmap := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
      (f := fun (q : Q) (u' : ℕ) => q.1.1.1.2.2.2.2.getD u' 0) hslash
      (ptGetD (encA := encNat) 0
        (ptSnd (ptSnd (ptSnd (ptSnd (ptFst (ptFst (ptFst hrQ))))))) hrU')
    have hresOr := ptComp computableInPolyTime_dagBigOr (ptPair (ptFst hqSt) hmap)
    have hresAll := ptComp computableInPolyTime_dagForallRole
      (ptPair (ptFst hresOr) (ptPair hqS (ptSnd hresOr)))
    exact ptPair (ptFst hresAll)
      (ptAppend (ptSnd hqSt) (ptCons (ptSnd hresAll) (ptConst encQ (encList encNat) [])))
  let inv := fun (x : RoleIn) (consumed : List ℕ) (st : DAGAcc) =>
    let K := x.1.1.2.2.2.1.length
    let S := x.2.1.length
    let N := x.2.2.length + S * (4 * K + 5)
    let Eidx := K * (2 * (encList encNat x.1.1.2.2.2.2).length + 1)
    let Esig := (encList encNat x.2.1).length
    st.1.length ≤ x.2.2.length + consumed.length * (4 * K + 5) ∧
    (encList encDAGNode st.1).length ≤ (encList encDAGNode x.2.2).length +
      consumed.length *
        ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
          24 * (N + Esig + (Eidx + N + 4 * K + 2)) + 120) ∧
    (encList encNat st.2).length ≤ consumed.length * (2 * (N + 2) + 1) ∧
    st.2.length = consumed.length
  refine ComputableInPolyTime.foldlWith_spec (encIn := encRoleIn) (encA := encNat)
    (encB := encDAGAcc) (encL := encList encNat) (encP := encRolePar)
    (ptFst (ptId encRoleIn)) (ptFst (ptSnd (ptId encRoleIn)))
    (ptPair (ptSnd (ptSnd (ptId encRoleIn))) (ptConst encRoleIn (encList encNat) []))
    hstep inv
    (fun x => by simp [inv, encList_nil])
    (fun x consumed st s hpref hinv => ?_)
    (size := fun x => 40000 * ((encRoleIn x).length + 1) ^ 5)
    (poly_pow 40000 5)
    (fun x consumed st hpref hinv => ?_)
  · dsimp only [inv] at hinv ⊢
    rcases hinv with ⟨hL, hEnc, hAcc, hAccL⟩
    have hConsLe : consumed.length + 1 ≤ x.2.1.length := by
      have := hpref.length_le; simp at this; omega
    have hsEnc : (encNat s).length ≤ (encList encNat x.2.1).length :=
      enc_mem_le_encList encNat (hpref.subset (by simp))
    set K := x.1.1.2.2.2.1.length
    set S := x.2.1.length
    set N := x.2.2.length + S * (4 * K + 5)
    set Eidx := K * (2 * (encList encNat x.1.1.2.2.2.2).length + 1)
    let slashU := (List.range K).filter fun u' =>
      viableSuccExec x.1.1.1 x.1.1.2.1 x.1.1.2.2.1
        (x.1.1.2.2.2.1.getD x.1.2 0) s (x.1.1.2.2.2.1.getD u' 0)
    let idxs := slashU.map fun u' => x.1.1.2.2.2.2.getD u' 0
    have hIdxsLen : idxs.length ≤ K := by
      simp only [idxs, slashU, List.length_map]
      exact (List.length_filter_le _ _).trans_eq List.length_range
    have hIdxsEnc : (encList encNat idxs).length ≤ Eidx := by
      have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
      have hfor : ∀ v ∈ idxs, (encNat v).length ≤ (encList encNat x.1.1.2.2.2.2).length := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨u', _, rfl⟩
        have h1 := enc_getD_le_encList encNat 0 x.1.1.2.2.2.2 u'
        rw [h0, Nat.add_zero] at h1; exact h1
      exact (encList_le_of_forall encNat idxs _ hfor).trans (Nat.mul_le_mul_right _ hIdxsLen)
    have hStLenLe : st.1.length ≤ N :=
      hL.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    obtain ⟨hOrL, hOrIdx, hOrEnc⟩ := dagBigOr_bounds st.1 idxs
    obtain ⟨hAllL, hAllIdx, hAllEnc⟩ :=
      dagForallRole_bounds (dagBigOr st.1 idxs).1 s (dagBigOr st.1 idxs).2
    have hOrStN : (dagBigOr st.1 idxs).1.length ≤ N := by
      have h1 : st.1.length + 4 * idxs.length + 2 ≤
          x.2.2.length + (consumed.length + 1) * (4 * K + 5) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact hOrL.trans (h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hConsLe) _))
    have hOrMul : (idxs.length + 1) *
          (64 * (st.1.length + 4 * idxs.length + (encList encNat idxs).length) + 160) ≤
        (K + 1) * (64 * (N + 4 * K + Eidx) + 160) := Nat.mul_le_mul (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (dagForallRole (dagBigOr st.1 idxs).1 s (dagBigOr st.1 idxs).2).1.length ≤ _
      rw [hAllL, List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
    · change (encList encDAGNode (dagForallRole (dagBigOr st.1 idxs).1 s
        (dagBigOr st.1 idxs).2).1).length ≤ _
      rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      have hAllBd : 24 * ((dagBigOr st.1 idxs).1.length + (encNat s).length +
            (encNat (dagBigOr st.1 idxs).2).length) + 120 ≤
          24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120 := by omega
      calc (encList encDAGNode (dagForallRole (dagBigOr st.1 idxs).1 s
              (dagBigOr st.1 idxs).2).1).length
          ≤ (encList encDAGNode (dagBigOr st.1 idxs).1).length +
              (24 * ((dagBigOr st.1 idxs).1.length + (encNat s).length +
                (encNat (dagBigOr st.1 idxs).2).length) + 120) := hAllEnc
        _ ≤ (encList encDAGNode st.1).length +
              (idxs.length + 1) *
                (64 * (st.1.length + 4 * idxs.length + (encList encNat idxs).length) + 160) +
              (24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120) :=
            Nat.add_le_add hOrEnc hAllBd
        _ ≤ (encList encDAGNode x.2.2).length +
              (consumed.length *
                  ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
                    24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120) +
                ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
                  24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120)) := by
            have := Nat.add_le_add hEnc hOrMul; omega
    · change (encList encNat (st.2 ++ [(dagForallRole (dagBigOr st.1 idxs).1 s
        (dagBigOr st.1 idxs).2).2])).length ≤ _
      rw [length_encList_append_singleton, List.length_append, List.length_singleton,
        Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hAcc (by omega)
    · simp [stepFn, hAccL]
  · dsimp only [inv] at hinv
    rcases hinv with ⟨_, hEnc, hAcc, _⟩
    set L := (encRoleIn x).length
    have hLdef : L = 2 * (2 * (2 * (encALCHSubL x.1.1.1).length + 1 +
          (2 * (encList (encPair encNat encNat) x.1.1.2.1).length + 1 +
            (2 * (encList encNat x.1.1.2.2.1).length + 1 +
              (2 * (encList encUnary x.1.1.2.2.2.1).length + 1 +
                (encList encNat x.1.1.2.2.2.2).length)))) + 1 +
          (encUnary x.1.2).length) + 1 +
        (2 * (encList encNat x.2.1).length + 1 + (encList encDAGNode x.2.2).length) := by
      have h0 : L = (encPair (encPair (encPair encALCHSubL
          (encPair (encList (encPair encNat encNat))
            (encPair (encList encNat) (encPair (encList encUnary) (encList encNat))))) encUnary)
          (encPair (encList encNat) (encList encDAGNode)) x).length := rfl
      rw [h0, length_encPair, length_encPair, length_encPair, length_encPair,
        length_encPair, length_encPair, length_encPair]
    have hConsLe : consumed.length ≤ x.2.1.length := hpref.length_le
    have hK : x.1.1.2.2.2.1.length ≤ L := (length_le_encList encUnary _).trans (by omega)
    have hS : x.2.1.length ≤ L := (length_le_encList encNat _).trans (by omega)
    have hNdEnc : (encList encDAGNode x.2.2).length ≤ L := by omega
    have hNdL : x.2.2.length ≤ L := (length_le_encList encDAGNode _).trans hNdEnc
    have hConjEnc : (encList encNat x.1.1.2.2.2.2).length ≤ L := by omega
    have hEsig : (encList encNat x.2.1).length ≤ L := by omega
    set K := x.1.1.2.2.2.1.length
    set S := x.2.1.length
    set N := x.2.2.length + S * (4 * K + 5)
    set Eidx := K * (2 * (encList encNat x.1.1.2.2.2.2).length + 1)
    obtain ⟨hP1, h1Le2, h2Le3, h3Le4, h4Le5, _, _⟩ := succ_pow_chain L
    have hN : N ≤ 10 * (L + 1) ^ 2 := by
      have h1 : S * (4 * K + 5) ≤ (L + 1) * (5 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
      have hsq : (L + 1) * (5 * (L + 1)) = 5 * (L + 1) ^ 2 := by ring
      dsimp only [N]; omega
    have hEidx : Eidx ≤ 3 * (L + 1) ^ 2 := by
      have h1 : K * (2 * (encList encNat x.1.1.2.2.2.2).length + 1) ≤ (L + 1) * (2 * (L + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hsq : (L + 1) * (2 * (L + 1)) = 2 * (L + 1) ^ 2 := by ring
      dsimp only [Eidx]; omega
    have hStepBd : (K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
        24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120 ≤
        4000 * (L + 1) ^ 3 := by
      have hA : 64 * (N + 4 * K + Eidx) + 160 ≤ 2000 * (L + 1) ^ 2 := by omega
      have hB : (K + 1) * (64 * (N + 4 * K + Eidx) + 160) ≤ 2000 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul (show K + 1 ≤ L + 1 by omega) hA).trans_eq (by ring)
      have hC1 : 24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120 ≤
          2000 * (L + 1) ^ 2 := by omega
      have hC : 24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120 ≤
          2000 * (L + 1) ^ 3 := hC1.trans (Nat.mul_le_mul_left 2000 h2Le3)
      omega
    have hEncBd : (encList encDAGNode st.1).length ≤ 5000 * (L + 1) ^ 4 := by
      have hM : consumed.length * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
          24 * (N + (encList encNat x.2.1).length + (Eidx + N + 4 * K + 2)) + 120) ≤
          4000 * (L + 1) ^ 4 :=
        (Nat.mul_le_mul (show consumed.length ≤ L + 1 by omega) hStepBd).trans_eq (by ring)
      omega
    have hAccBd : (encList encNat st.2).length ≤ 40 * (L + 1) ^ 3 := by
      have hA : 2 * (N + 2) + 1 ≤ 25 * (L + 1) ^ 2 := by omega
      have hM : consumed.length * (2 * (N + 2) + 1) ≤ 25 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul (show consumed.length ≤ L + 1 by omega) hA).trans_eq (by ring)
      omega
    simp only [encDAGAcc, length_encPair]
    omega

private abbrev St2Par := (ALCHSubL × List (ℕ × ℕ) × List ℕ × List ℕ × List ℕ) × List ℕ
private abbrev encSt2Par : St2Par ↪ List Bool :=
  encPair
    (encPair encALCHSubL
      (encPair (encList (encPair encNat encNat))
        (encPair (encList encNat) (encPair (encList encUnary) (encList encNat)))))
    (encList encNat)

private theorem buildExStep_st2_size_arith (L K S ndL ndEnc conjEnc esig consL st1Enc st2Enc : ℕ)
    (hConsLe : consL ≤ K) (hK : K ≤ L) (hEsig : esig ≤ L) (hS : S ≤ L)
    (hNdEnc : ndEnc ≤ L) (hNdL : ndL ≤ L) (hConjEnc : conjEnc ≤ L)
    (hEnc : st1Enc ≤ ndEnc + consL *
      (S * ((K + 1) * (64 * (ndL + K * (S * (4 * K + 6) + 1) + 4 * K +
              K * (2 * conjEnc + 1)) + 160) +
          24 * (ndL + K * (S * (4 * K + 6) + 1) + esig +
              (K * (2 * conjEnc + 1) + (ndL + K * (S * (4 * K + 6) + 1)) + 4 * K + 2)) + 120) +
        (S + 1) * (16 * (ndL + K * (S * (4 * K + 6) + 1) + S +
            S * (2 * (ndL + K * (S * (4 * K + 6) + 1) + 2) + 1)) + 40)))
    (hAcc : st2Enc ≤ consL *
      (2 * (S * (2 * (ndL + K * (S * (4 * K + 6) + 1) + 2) + 1) +
        (ndL + K * (S * (4 * K + 6) + 1)) + S + 1) + 1)) :
    2 * st1Enc + 1 + st2Enc ≤ 100000 * (L + 1) ^ 7 := by
  generalize hstepN : S * (4 * K + 6) + 1 = stepN at hEnc hAcc
  generalize hNdef : ndL + K * stepN = N at hEnc hAcc
  generalize hEidxDef : K * (2 * conjEnc + 1) = Eidx at hEnc hAcc
  generalize hEaccDef : S * (2 * (N + 2) + 1) = Eacc at hEnc hAcc
  obtain ⟨hP1, h1Le2, h2Le3, h3Le4, h4Le5, h5Le6, h6Le7⟩ := succ_pow_chain L
  have hStepN : stepN ≤ 12 * (L + 1) ^ 2 := by
    have h1 : S * (4 * K + 6) ≤ (L + 1) * (6 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
    have hsq : (L + 1) * (6 * (L + 1)) = 6 * (L + 1) ^ 2 := by ring
    omega
  have hN : N ≤ 14 * (L + 1) ^ 3 := by
    have h1 : K * stepN ≤ 12 * (L + 1) ^ 3 :=
      (Nat.mul_le_mul (show K ≤ L + 1 by omega) hStepN).trans_eq (by ring)
    omega
  have hEidx : Eidx ≤ 3 * (L + 1) ^ 2 := by
    have h1 : K * (2 * conjEnc + 1) ≤ (L + 1) * (2 * (L + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (L + 1) * (2 * (L + 1)) = 2 * (L + 1) ^ 2 := by ring
    omega
  have hEacc : Eacc ≤ 40 * (L + 1) ^ 4 := by
    have h1 : 2 * (N + 2) + 1 ≤ 40 * (L + 1) ^ 3 := by omega
    have h2 : S * (2 * (N + 2) + 1) ≤ 40 * (L + 1) ^ 4 :=
      (Nat.mul_le_mul (show S ≤ L + 1 by omega) h1).trans_eq (by ring)
    omega
  have hT1 : (K + 1) * (64 * (N + 4 * K + Eidx) + 160) ≤ 2000 * (L + 1) ^ 4 := by
    have hA : 64 * (N + 4 * K + Eidx) + 160 ≤ 2000 * (L + 1) ^ 3 := by omega
    exact (Nat.mul_le_mul (show K + 1 ≤ L + 1 by omega) hA).trans_eq (by ring)
  have hT2 : 24 * (N + esig + (Eidx + N + 4 * K + 2)) + 120 ≤ 1000 * (L + 1) ^ 4 := by omega
  have hT3 : (S + 1) * (16 * (N + S + Eacc) + 40) ≤ 1000 * (L + 1) ^ 5 := by
    have hA : 16 * (N + S + Eacc) + 40 ≤ 1000 * (L + 1) ^ 4 := by omega
    exact (Nat.mul_le_mul (show S + 1 ≤ L + 1 by omega) hA).trans_eq (by ring)
  have h12 : (K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
      24 * (N + esig + (Eidx + N + 4 * K + 2)) + 120 ≤ 3000 * (L + 1) ^ 4 := by
    rw [Nat.add_assoc]; exact (Nat.add_le_add hT1 hT2).trans_eq (by ring)
  have hStepEnc : S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
        24 * (N + esig + (Eidx + N + 4 * K + 2)) + 120) +
      (S + 1) * (16 * (N + S + Eacc) + 40) ≤ 4000 * (L + 1) ^ 5 := by
    have h1 : S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
        24 * (N + esig + (Eidx + N + 4 * K + 2)) + 120) ≤ 3000 * (L + 1) ^ 5 :=
      (Nat.mul_le_mul (show S ≤ L + 1 by omega) h12).trans_eq (by ring)
    exact (Nat.add_le_add h1 hT3).trans_eq (by ring)
  have hEncFin : st1Enc ≤ 5000 * (L + 1) ^ 6 := by
    have h1 : consL * (S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
          24 * (N + esig + (Eidx + N + 4 * K + 2)) + 120) +
        (S + 1) * (16 * (N + S + Eacc) + 40)) ≤ 4000 * (L + 1) ^ 6 :=
      (Nat.mul_le_mul (show consL ≤ L + 1 by omega) hStepEnc).trans_eq (by ring)
    have hNd6 : ndEnc ≤ 1000 * (L + 1) ^ 6 := by omega
    exact hEnc.trans ((Nat.add_le_add hNd6 h1).trans_eq (by ring))
  have hAccFin : st2Enc ≤ 200 * (L + 1) ^ 6 := by
    have h1 : 2 * (Eacc + N + S + 1) + 1 ≤ 200 * (L + 1) ^ 4 := by omega
    have h2 : consL * (2 * (Eacc + N + S + 1) + 1) ≤ 200 * (L + 1) ^ 5 :=
      (Nat.mul_le_mul (show consL ≤ L + 1 by omega) h1).trans_eq (by ring)
    exact hAcc.trans (h2.trans (Nat.mul_le_mul_left 200 h5Le6))
  omega

private theorem computableInPolyTime_buildExStep_st2 :
    ComputableInPolyTime
      (fun x : St2Par × List (DAGNode ℕ ℕ) =>
        (List.range x.1.1.2.2.2.1.length).foldl
          (fun (st : DAGAcc) (u : ℕ) =>
            let stRole := x.1.2.foldl
              (fun (stR : DAGAcc) (s : ℕ) =>
                let slashU := (List.range x.1.1.2.2.2.1.length).filter fun u' =>
                  viableSuccExec x.1.1.1 x.1.1.2.1 x.1.1.2.2.1
                    (x.1.1.2.2.2.1.getD u 0) s (x.1.1.2.2.2.1.getD u' 0)
                let resOr := dagBigOr stR.1 (slashU.map fun u' => x.1.1.2.2.2.2.getD u' 0)
                let resAll := dagForallRole resOr.1 s resOr.2
                (resAll.1, stR.2 ++ [resAll.2]))
              (st.1, [])
            let resAnd := dagBigAnd stRole.1 stRole.2
            (resAnd.1, st.2 ++ [resAnd.2]))
          (x.2, []))
      (encPair encSt2Par (encList encDAGNode)) encDAGAcc := by
  have hRoleSpec := computableInPolyTime_buildExStep_stRole
  let InTy := St2Par × List (DAGNode ℕ ℕ)
  let encIn : InTy ↪ List Bool := encPair encSt2Par (encList encDAGNode)
  let stepFn := fun (par : St2Par) (st : DAGAcc) (u : ℕ) =>
    let stRole := par.2.foldl
      (fun (stR : DAGAcc) (s : ℕ) =>
        let slashU := (List.range par.1.2.2.2.1.length).filter fun u' =>
          viableSuccExec par.1.1 par.1.2.1 par.1.2.2.1
            (par.1.2.2.2.1.getD u 0) s (par.1.2.2.2.1.getD u' 0)
        let resOr := dagBigOr stR.1 (slashU.map fun u' => par.1.2.2.2.2.getD u' 0)
        let resAll := dagForallRole resOr.1 s resOr.2
        (resAll.1, stR.2 ++ [resAll.2]))
      (st.1, [])
    let resAnd := dagBigAnd stRole.1 stRole.2
    (resAnd.1, st.2 ++ [resAnd.2])
  have hstep : ComputableInPolyTime (fun q : (St2Par × DAGAcc) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encSt2Par encDAGAcc) encUnary) encDAGAcc := by
    let encQ := encPair (encPair encSt2Par encDAGAcc) encUnary
    have hqPar := ptFst (ptFst (ptId encQ))
    have hqSt := ptSnd (ptFst (ptId encQ))
    have hqU := ptSnd (ptId encQ)
    have hRoleArg := ptPair (ptPair (ptFst hqPar) hqU) (ptPair (ptSnd hqPar) (ptFst hqSt))
    have hresAnd := ptComp computableInPolyTime_dagBigAnd (ptComp hRoleSpec.1 hRoleArg)
    exact ptPair (ptFst hresAnd)
      (ptAppend (ptSnd hqSt) (ptCons (ptSnd hresAnd) (ptConst encQ (encList encNat) [])))
  let inv := fun (x : InTy) (consumed : List ℕ) (st : DAGAcc) =>
    let K := x.1.1.2.2.2.1.length
    let S := x.1.2.length
    let stepN := S * (4 * K + 6) + 1
    let N := x.2.length + K * stepN
    let Eidx := K * (2 * (encList encNat x.1.1.2.2.2.2).length + 1)
    let Esig := (encList encNat x.1.2).length
    let Eacc := S * (2 * (N + 2) + 1)
    st.1.length ≤ x.2.length + consumed.length * stepN ∧
    (encList encDAGNode st.1).length ≤ (encList encDAGNode x.2).length +
      consumed.length *
        (S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
            24 * (N + Esig + (Eidx + N + 4 * K + 2)) + 120) +
          (S + 1) * (16 * (N + S + Eacc) + 40)) ∧
    (encList encNat st.2).length ≤ consumed.length * (2 * (Eacc + N + S + 1) + 1)
  refine (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encA := encUnary)
    (encB := encDAGAcc) (encL := encList encUnary) (encP := encSt2Par)
    (ptFst (ptId encIn))
    (ptRange (ptLength (ptFst (ptSnd (ptSnd (ptSnd (ptFst (ptFst (ptId encIn)))))))))
    (ptPair (ptSnd (ptId encIn)) (ptConst encIn (encList encNat) []))
    hstep inv
    (fun x => by simp [inv, encList_nil])
    (fun x consumed st u hpref hinv => ?_)
    (size := fun x => 100000 * ((encIn x).length + 1) ^ 7)
    (poly_pow 100000 7)
    (fun x consumed st hpref hinv => ?_)).1
  · dsimp only [inv] at hinv ⊢
    rcases hinv with ⟨hL, hEnc, hAcc⟩
    have hConsLe : consumed.length + 1 ≤ x.1.1.2.2.2.1.length := by
      have := hpref.length_le; simp at this; omega
    have hR := hRoleSpec.2 ((x.1.1, u), (x.1.2, st.1))
    dsimp only at hR
    rcases hR with ⟨hRL, hREnc, hRAcc, hRAccL⟩
    set stRole := x.1.2.foldl _ (st.1, [])
    obtain ⟨hAL, hAIdx, hAEnc⟩ := dagBigAnd_bounds stRole.1 stRole.2
    set K := x.1.1.2.2.2.1.length
    set S := x.1.2.length
    set stepN := S * (4 * K + 6) + 1
    set N := x.2.length + K * stepN
    have hNRole : st.1.length + S * (4 * K + 5) ≤ N := by
      have h1 : S * (4 * K + 5) ≤ S * (4 * K + 6) := Nat.mul_le_mul_left S (by omega)
      have hstep : S * (4 * K + 6) ≤ stepN := by dsimp only [stepN]; omega
      have h2 : st.1.length + S * (4 * K + 6) ≤ x.2.length + (consumed.length + 1) * stepN := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact (Nat.add_le_add_left h1 _).trans
        (h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hConsLe) _))
    have hStRoleN : stRole.1.length ≤ N := hRL.trans hNRole
    have hStepL : (dagBigAnd stRole.1 stRole.2).1.length ≤
        x.2.length + (consumed.length + 1) * stepN := by
      have h1 : S * (4 * K + 5) + S + 1 = stepN := by dsimp only [stepN]; ring
      have h2 : stRole.1.length + stRole.2.length + 1 ≤ st.1.length + stepN := by
        rw [hRAccL]; omega
      calc (dagBigAnd stRole.1 stRole.2).1.length
          ≤ stRole.1.length + stRole.2.length + 1 := hAL
        _ ≤ st.1.length + stepN := h2
        _ ≤ x.2.length + consumed.length * stepN + stepN := Nat.add_le_add_right hL _
        _ = x.2.length + (consumed.length + 1) * stepN := by rw [Nat.add_mul, Nat.one_mul]; omega
    set Eidx := K * (2 * (encList encNat x.1.1.2.2.2.2).length + 1)
    set Esig := (encList encNat x.1.2).length
    set Eacc := S * (2 * (N + 2) + 1)
    have hRAccBd : (encList encNat stRole.2).length ≤ Eacc :=
      hRAcc.trans (Nat.mul_le_mul_left S (by omega))
    have hREncBd : (encList encDAGNode stRole.1).length ≤ (encList encDAGNode st.1).length +
        S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
          24 * (N + Esig + (Eidx + N + 4 * K + 2)) + 120) := by
      have hM1 : (K + 1) * (64 * (st.1.length + S * (4 * K + 5) + 4 * K + Eidx) + 160) ≤
          (K + 1) * (64 * (N + 4 * K + Eidx) + 160) := Nat.mul_le_mul_left _ (by omega)
      have hM2 : S * ((K + 1) * (64 * (st.1.length + S * (4 * K + 5) + 4 * K + Eidx) + 160) +
            24 * (st.1.length + S * (4 * K + 5) + Esig +
              (Eidx + (st.1.length + S * (4 * K + 5)) + 4 * K + 2)) + 120) ≤
          S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
            24 * (N + Esig + (Eidx + N + 4 * K + 2)) + 120) := Nat.mul_le_mul_left S (by omega)
      exact hREnc.trans (Nat.add_le_add_left hM2 _)
    have hAEncBd : (stRole.2.length + 1) *
          (16 * (stRole.1.length + stRole.2.length + (encList encNat stRole.2).length) + 40) ≤
        (S + 1) * (16 * (N + S + Eacc) + 40) :=
      Nat.mul_le_mul (by rw [hRAccL]) (by rw [hRAccL]; omega)
    refine ⟨?_, ?_, ?_⟩
    · change (dagBigAnd stRole.1 stRole.2).1.length ≤ _
      simpa only [List.length_append, List.length_singleton, stepN] using hStepL
    · change (encList encDAGNode (dagBigAnd stRole.1 stRole.2).1).length ≤ _
      set Bstep := S * ((K + 1) * (64 * (N + 4 * K + Eidx) + 160) +
          24 * (N + Esig + (Eidx + N + 4 * K + 2)) + 120) +
        (S + 1) * (16 * (N + S + Eacc) + 40)
      rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      calc (encList encDAGNode (dagBigAnd stRole.1 stRole.2).1).length
          ≤ (encList encDAGNode stRole.1).length +
            (S + 1) * (16 * (N + S + Eacc) + 40) := hAEnc.trans (Nat.add_le_add_left hAEncBd _)
        _ ≤ (encList encDAGNode st.1).length + Bstep := by
            have := Nat.add_le_add_right hREncBd ((S + 1) * (16 * (N + S + Eacc) + 40))
            dsimp only [Bstep]; omega
        _ ≤ (encList encDAGNode x.2).length + consumed.length * Bstep + Bstep :=
            Nat.add_le_add_right hEnc Bstep
        _ = _ := Nat.add_assoc _ _ _
    · change (encList encNat (st.2 ++ [(dagBigAnd stRole.1 stRole.2).2])).length ≤ _
      rw [length_encList_append_singleton, List.length_append, List.length_singleton,
        Nat.add_mul, Nat.one_mul]
      have hIdxBd : (encNat (dagBigAnd stRole.1 stRole.2).2).length ≤ Eacc + N + S + 1 := by
        rw [hRAccL] at hAIdx; omega
      have hAccStep : 2 * (encNat (dagBigAnd stRole.1 stRole.2).2).length + 1 ≤
          2 * (Eacc + N + S + 1) + 1 := by omega
      exact Nat.add_le_add hAcc hAccStep
  · dsimp only [inv] at hinv
    rcases hinv with ⟨_, hEnc, hAcc⟩
    set L := (encIn x).length
    have hLdef : L = 2 * (2 * (2 * (encALCHSubL x.1.1.1).length + 1 +
          (2 * (encList (encPair encNat encNat) x.1.1.2.1).length + 1 +
            (2 * (encList encNat x.1.1.2.2.1).length + 1 +
              (2 * (encList encUnary x.1.1.2.2.2.1).length + 1 +
                (encList encNat x.1.1.2.2.2.2).length)))) + 1 +
          (encList encNat x.1.2).length) + 1 +
        (encList encDAGNode x.2).length := by
      have h0 : L = (encPair (encPair (encPair encALCHSubL
          (encPair (encList (encPair encNat encNat))
            (encPair (encList encNat) (encPair (encList encUnary) (encList encNat)))))
          (encList encNat)) (encList encDAGNode) x).length := rfl
      rw [h0, length_encPair, length_encPair, length_encPair, length_encPair,
        length_encPair, length_encPair]
    have hConsLe : consumed.length ≤ x.1.1.2.2.2.1.length := by simpa using hpref.length_le
    have hK : x.1.1.2.2.2.1.length ≤ L := (length_le_encList encUnary _).trans (by omega)
    have hEsig : (encList encNat x.1.2).length ≤ L := by omega
    have hS : x.1.2.length ≤ L := (length_le_encList encNat _).trans hEsig
    have hNdEnc : (encList encDAGNode x.2).length ≤ L := by omega
    have hNdL : x.2.length ≤ L := (length_le_encList encDAGNode _).trans hNdEnc
    have hConjEnc : (encList encNat x.1.1.2.2.2.2).length ≤ L := by omega
    simp only [encDAGAcc, length_encPair]
    exact buildExStep_st2_size_arith L x.1.1.2.2.2.1.length x.1.2.length x.2.length
      (encList encDAGNode x.2).length (encList encNat x.1.1.2.2.2.2).length
      (encList encNat x.1.2).length consumed.length
      (encList encDAGNode st.1).length (encList encNat st.2).length
      hConsLe hK hEsig hS hNdEnc hNdL hConjEnc hEnc hAcc

private theorem computableInPolyTime_buildExStep_tail :
    ComputableInPolyTime
      (fun x : DAGAcc × (ℕ × ℕ × ℕ) =>
        let otherIdxs :=
          ((List.range x.2.1).filter fun u => x.2.2.1.testBit u && !(u == x.2.2.2)).map
            fun u => x.1.2.getD u 0
        let resOther := dagBigAnd x.1.1 otherIdxs
        let sepJIdx := resOther.1.length
        let nodes4 := resOther.1 ++ [DAGNode.neg resOther.2]
        let idxs := (List.range x.2.1).map fun u =>
          if u == x.2.2.2 then sepJIdx else x.1.2.getD u 0
        (idxs, nodes4))
      (encPair encDAGAcc (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encList encNat) (encList encDAGNode)) := by
  let X := DAGAcc × (ℕ × ℕ × ℕ)
  let encX : X ↪ List Bool := encPair encDAGAcc (encPair encUnary (encPair encUnary encUnary))
  let encQ := encPair encX encUnary
  have hrange := ptRange (ptFst (ptSnd (ptId encX)))
  have hOtherFl := ComputableInPolyTime.filterWith (encP := encX) (encA := encUnary)
    (test := fun q : X × ℕ => q.1.2.2.1.testBit q.2 && !(q.2 == q.1.2.2.2))
    (ComputableInPolyTime.bool_and'
      (computableInPolyTime_testBit_unary_apply
        (ptFst (ptSnd (ptSnd (ptFst (ptId encQ))))) (ptSnd (ptId encQ)))
      (ptComp ComputableInPolyTime.bool_not
        (ComputableInPolyTime.beq (encB := encUnary)
          (ptSnd (ptId encQ)) (ptSnd (ptSnd (ptSnd (ptFst (ptId encQ))))))))
    (ptId encX) hrange
  have hOtherIdxs := ComputableInPolyTime.mapWith (encP := encList encNat) (encA := encUnary)
    (encB := encNat) (f := fun p : List ℕ × ℕ => p.1.getD p.2 0)
    (ComputableInPolyTime.listGetD (encA := encNat) 0)
    (ptSnd (ptFst (ptId encX))) hOtherFl
  have hResOther := ptComp computableInPolyTime_dagBigAnd
    (ptPair (ptFst (ptFst (ptId encX))) hOtherIdxs)
  have hSepJ := ptLengthBin (ptFst hResOther)
  have hNodes4 := ptAppend (ptFst hResOther)
    (ptCons (ptComp computableInPolyTime_dagNode_neg (ptSnd hResOther))
      (ptConst encX (encList encDAGNode) []))
  let P3 := (ℕ × ℕ) × List ℕ
  let encP3 : P3 ↪ List Bool := encPair (encPair encUnary encNat) (encList encNat)
  let encQ3 := encPair encP3 encUnary
  have hP3 := ptPair (ptPair (ptSnd (ptSnd (ptSnd (ptId encX)))) hSepJ) (ptSnd (ptFst (ptId encX)))
  have hIdxs := ComputableInPolyTime.mapWith (encP := encP3) (encA := encUnary) (encB := encNat)
    (f := fun q : P3 × ℕ => if q.2 == q.1.1.1 then q.1.1.2 else q.1.2.getD q.2 0)
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.beq (encB := encUnary)
        (ptSnd (ptId encQ3)) (ptFst (ptFst (ptFst (ptId encQ3)))))
      (ptSnd (ptFst (ptFst (ptId encQ3))))
      (ptGetD (encA := encNat) 0 (ptSnd (ptFst (ptId encQ3))) (ptSnd (ptId encQ3))))
    hP3 hrange
  exact ptPair hIdxs hNodes4

/-- Shorthand for the packed input tuple of `buildExStep`. -/
abbrev ALCHExStepIn := (RawALCH × ALCHSubL × List ℕ × List ℕ) × ALCHMosState × (ℕ × ℕ × ℕ)

/-- Canonical encoding of `ALCHExStepIn`. -/
abbrev encALCHExStepIn : ALCHExStepIn ↪ List Bool :=
  encPair
    (encPair encRawALCH (encPair encALCHSubL (encPair (encList encNat) (encList encUnary))))
    (encPair encALCHMosState (encPair encUnary (encPair encUnary encUnary)))

theorem computableInPolyTime_buildExStep :
    ComputableInPolyTime
      (fun p : ALCHExStepIn =>
        buildExStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1.1 p.2.1.2
          p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encALCHExStepIn (encPair (encList encNat) (encList encDAGNode)) := by
  refine ptEq ?_ (fun p =>
    buildExStep_eq p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1.1 p.2.1.2
      p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hp1 := ptFst (ptId encALCHExStepIn)
  have hp2 := ptSnd (ptId encALCHExStepIn)
  have hraw := ptFst hp1
  have hsub := ptFst (ptSnd hp1)
  have hroles := ptFst (ptSnd (ptSnd hp1))
  have hrT := ptSnd (ptSnd (ptSnd hp1))
  have htab := ptFst (ptFst hp2)
  have hnodes := ptSnd (ptFst hp2)
  have hm := ptFst (ptSnd hp2)
  have hj := ptFst (ptSnd (ptSnd hp2))
  have hcIdx := ptSnd (ptSnd (ptSnd hp2))
  have hrole := ptSnd (ptSnd (ptHeadD (encA := encToken) (0, 0, 0)
    (ptGetD (encA := encList encToken) [] hsub hcIdx)))
  have hsupP := ptComp computableInPolyTime_superRolesExec
    (ptPair (ptPair (ptSnd (ptFst hraw)) hroles) hrole)
  have hsigSup := ComputableInPolyTime.filterWith (encP := encList encNat) (encA := encNat)
    (test := fun q : List ℕ × ℕ => q.1.contains q.2)
    (ComputableInPolyTime.contains (encA := encNat)
      (ptFst (ptId (encPair (encList encNat) encNat)))
      (ptSnd (ptId (encPair (encList encNat) encNat))))
    hsupP (ptSnd (ptSnd (ptSnd hraw)))
  let encQ := encPair encALCHExStepIn encALCHSepEntry
  have hcompMos := ComputableInPolyTime.filterWith (encP := encALCHExStepIn)
    (encA := encALCHSepEntry)
    (test := fun q : ALCHExStepIn × ALCHSepEntry =>
      isCompOfDmc q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2
        q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2.1)
    (ptComp computableInPolyTime_isCompOfDmc
      (ptPair (ptPair (ptFst (ptFst (ptId encQ))) (ptSnd (ptSnd (ptFst (ptId encQ)))))
        (ptFst (ptSnd (ptId encQ)))))
    (ptId encALCHExStepIn) htab
  have hSt1 := ptComp computableInPolyTime_foldl_dagBigAnd
    (ptPair hcompMos (ptPair hnodes (ptRange (ptLength hrT))))
  have hPar2 := ptPair
    (ptPair (ptPair hsub (ptPair (ptSnd (ptFst hraw)) (ptPair hroles (ptPair hrT (ptSnd hSt1)))))
      hsigSup)
    (ptFst hSt1)
  have hSt2 := ptComp computableInPolyTime_buildExStep_st2 hPar2
  exact ptComp computableInPolyTime_buildExStep_tail
    (ptPair hSt2 (ptPair (ptLength hrT) (ptPair hm hj)))

end Papers.arxiv_2507_15689
