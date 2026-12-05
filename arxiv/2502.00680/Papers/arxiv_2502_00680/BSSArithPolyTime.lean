module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.BSSArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-!
# Polynomial-Time BSS Arithmetization and `BP(NP_R^0) ⊆ ∃ℝ`

This module proves that the BSS-to-`QPS⁰` arithmetization `arithmetizeBSS` of
`Papers.arxiv_2502_00680.BSSArith` is computable in polynomial time (both for an arbitrary
polynomially bounded oracle schedule `StepQuerySpec` and in the oracle-free specialization),
establishing the forward inclusion `BP(NP_R^0) ⊆ ∃ℝ` of Theorem 1 (`satz:npr0=existsR`) of
Meer and Wurm (`arXiv:2502.00680`).

## Main definitions

* `Papers.arxiv_2502_00680.encStepQuerySpec`: canonical binary encoding of `StepQuerySpec`.

## Main results

* `Papers.arxiv_2502_00680.computableInPolyTime_arithmetizeBSS_sched`: polynomial-time
  computability of `arithmetizeBSS` for any fixed rational BSS machine and polynomial step bound.
* `Papers.arxiv_2502_00680.computableInPolyTime_arithmetizeBSS`: polynomial-time computability
  of oracle-free BSS arithmetization into `QPS0` bitstrings.
* `Papers.arxiv_2502_00680.BP_NPR0_subset_ExistsR`: forward direction `BP(NP_R^0) ⊆ ∃ℝ`.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoding of `StepQuerySpec` and polynomial-time helpers -/

/-- Tuple representation of `StepQuerySpec` for polynomial-time encoding. -/
abbrev StepQuerySpecTuple := Bool × (List Bool × (Bool × ℕ))

/-- Embedding of `StepQuerySpec` into `StepQuerySpecTuple`. -/
@[expose] def stepQuerySpecToTuple : StepQuerySpec ↪ StepQuerySpecTuple where
  toFun
    | .bitQuery b ans => (false, (b, (ans, 0)))
    | .nonBit k => (true, ([], (false, k)))
  inj' a b h := by
    cases a <;> cases b <;> simp_all

/-- Canonical binary encoding of `StepQuerySpec` with unary non-bit indices. -/
@[expose] def encStepQuerySpec : StepQuerySpec ↪ List Bool :=
  stepQuerySpecToTuple.trans (encPair encBool (encPair encBits (encPair encBool encUnary)))

/-- Explicit pair-encoding of `.bitQuery b ans`. -/
theorem encStepQuerySpec_bitQuery (b : List Bool) (ans : Bool) :
    encStepQuerySpec (.bitQuery b ans) =
      encPair encBool (encPair encBits (encPair encBool encUnary)) (false, (b, (ans, 0))) := rfl

/-- Explicit pair-encoding of `.nonBit k`. -/
theorem encStepQuerySpec_nonBit (k : ℕ) :
    encStepQuerySpec (.nonBit k) =
      encPair encBool (encPair encBits (encPair encBool encUnary)) (true, ([], (false, k))) := rfl

private def specIsNonBit : StepQuerySpec → Bool
  | .bitQuery _ _ => false
  | .nonBit _ => true

private def specBits : StepQuerySpec → List Bool
  | .bitQuery b _ => b
  | .nonBit _ => []

private def specNonBitIdx : StepQuerySpec → ℕ
  | .bitQuery _ _ => 0
  | .nonBit k => k

private theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem pt_propIte {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hp : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hf : ComputableInPolyTime f encIn encOut) (hg : ComputableInPolyTime g encIn encOut) :
    ComputableInPolyTime (fun x => if P x then f x else g x) encIn encOut :=
  pt_of_eq (ComputableInPolyTime.ite' hp hf hg) fun x => by by_cases h : P x <;> simp [h]

private theorem pt_stepQuerySpecToTuple :
    ComputableInPolyTime stepQuerySpecToTuple encStepQuerySpec
      (encPair encBool (encPair encBits (encPair encBool encUnary))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem pt_specIsNonBit : ComputableInPolyTime specIsNonBit encStepQuerySpec encBool := by
  have h := (ComputableInPolyTime.fst encBool
    (encPair encBits (encPair encBool encUnary))).comp pt_stepQuerySpecToTuple
  exact pt_of_eq h fun s => by cases s <;> rfl

private theorem pt_specBits : ComputableInPolyTime specBits encStepQuerySpec encBits := by
  have h1 := (ComputableInPolyTime.snd encBool
    (encPair encBits (encPair encBool encUnary))).comp pt_stepQuerySpecToTuple
  have h2 := (ComputableInPolyTime.fst encBits (encPair encBool encUnary)).comp h1
  exact pt_of_eq h2 fun s => by cases s <;> rfl

private theorem pt_specAnswer :
    ComputableInPolyTime StepQuerySpec.answer encStepQuerySpec encBool := by
  have h1 := (ComputableInPolyTime.snd encBool
    (encPair encBits (encPair encBool encUnary))).comp pt_stepQuerySpecToTuple
  have h2 := (ComputableInPolyTime.snd encBits (encPair encBool encUnary)).comp h1
  have h3 := (ComputableInPolyTime.fst encBool encUnary).comp h2
  exact pt_of_eq h3 fun s => by cases s <;> rfl

private theorem pt_specNonBitIdx :
    ComputableInPolyTime specNonBitIdx encStepQuerySpec encUnary := by
  have h1 := (ComputableInPolyTime.snd encBool
    (encPair encBits (encPair encBool encUnary))).comp pt_stepQuerySpecToTuple
  have h2 := (ComputableInPolyTime.snd encBits (encPair encBool encUnary)).comp h1
  have h3 := (ComputableInPolyTime.snd encBool encUnary).comp h2
  exact pt_of_eq h3 fun s => by cases s <;> rfl

private theorem pt_unary_lt {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x < b x)) enc encBool := by
  have h : ComputableInPolyTime
      (fun x => if (b x - a x == 0) then false else true) enc encBool :=
    ComputableInPolyTime.ite' (unary_beq (unary_sub' hb ha) (.const 0))
      (.const false) (.const true)
  refine pt_of_eq h fun x => ?_
  by_cases hlt : a x < b x
  · have hne : b x - a x ≠ 0 := by omega
    simp [hlt, hne]
  · have h0 : b x - a x = 0 := by omega
    simp [hlt, h0]

private theorem pt_unary_eq {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x = b x)) enc encBool :=
  pt_of_eq (unary_beq ha hb) fun x => by by_cases h : a x = b x <;> simp [h]

private theorem pt_nat_to_rat {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => (n x : ℚ)) enc encRat := by
  have h := rat_divInt' (intBin_natCast_unary.comp hn) (.const (1 : ℤ))
  exact pt_of_eq h fun x => by simp

private theorem pt_mkQuadPoly {α : Type} {enc : α ↪ List Bool}
    {c : α → ℚ} {lin : α → List (ℕ × ℚ)} {quad : α → List ((ℕ × ℕ) × ℚ)}
    (hc : ComputableInPolyTime c enc encRat)
    (hlin : ComputableInPolyTime lin enc (encList (encPair encUnary encRat)))
    (hquad : ComputableInPolyTime quad enc (encList (encPair (encPair encUnary encUnary) encRat))) :
    ComputableInPolyTime (fun x => QuadPoly.mk (c x) (lin x) (quad x)) enc encQuadPoly := by
  have h := hc.prod (hlin.prod hquad)
  exact h.of_enc_eq fun x => encQuadPoly_apply ⟨c x, lin x, quad x⟩

private theorem pt_mkQPS {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {ps : α → List QuadPoly}
    (hm : ComputableInPolyTime m enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encQuadPoly)) :
    ComputableInPolyTime (fun x => QPSInstance.mk (m x) (ps x)) enc encQPS := by
  have h := hm.prod hps
  exact h.of_enc_eq fun x => encQPS_apply ⟨m x, ps x⟩

private theorem pt_listAppend {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {l₁ l₂ : α → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encB))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encB)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encB) :=
  (listAppend encB).comp (h₁.prod h₂)

private theorem pt_listCons {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a : α → β} {l : α → List β}
    (ha : ComputableInPolyTime a encIn encB)
    (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => a x :: l x) encIn (encList encB) :=
  (cons encB).comp (ha.prod hl)

private theorem pt_listSingleton {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a : α → β} (ha : ComputableInPolyTime a encIn encB) :
    ComputableInPolyTime (fun x => [a x]) encIn (encList encB) :=
  pt_listCons ha (.const [])

private theorem pt_qpAssign {α : Type} {enc : α ↪ List Bool}
    {v : α → ℕ} {c : α → ℚ} {lin : α → List (ℕ × ℚ)} {quad : α → List ((ℕ × ℕ) × ℚ)}
    (hv : ComputableInPolyTime v enc encUnary) (hc : ComputableInPolyTime c enc encRat)
    (hlin : ComputableInPolyTime lin enc (encList (encPair encUnary encRat)))
    (hquad : ComputableInPolyTime quad enc (encList (encPair (encPair encUnary encUnary) encRat))) :
    ComputableInPolyTime (fun x => qpAssign (v x) (c x) (lin x) (quad x)) enc encQuadPoly :=
  pt_mkQuadPoly hc (pt_listCons (hv.prod (.const (-1 : ℚ))) hlin) hquad

private theorem pt_qpConst {α : Type} {enc : α ↪ List Bool} {v : α → ℕ} {c : α → ℚ}
    (hv : ComputableInPolyTime v enc encUnary) (hc : ComputableInPolyTime c enc encRat) :
    ComputableInPolyTime (fun x => qpConst (v x) (c x)) enc encQuadPoly := by
  have hneg : ComputableInPolyTime (fun x => -(c x)) enc encRat := by
    have hnum : ComputableInPolyTime (fun x => -(c x).num) enc encIntBin :=
      (intBin_neg.comp (rat_num.comp hc))
    have hden : ComputableInPolyTime (fun x => ((c x).den : ℤ)) enc encIntBin :=
      intBin_natCast.comp (rat_den.comp hc)
    refine pt_of_eq (rat_divInt' hnum hden) fun x => ?_
    rw [Rat.divInt_eq_div, Int.cast_neg, neg_div, ← Rat.divInt_eq_div, Rat.num_divInt_den]
  exact pt_mkQuadPoly hneg (pt_listSingleton (hv.prod (.const (1 : ℚ)))) (.const [])

private theorem pt_qpBool {α : Type} {enc : α ↪ List Bool} {v : α → ℕ}
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => qpBool (v x)) enc encQuadPoly :=
  pt_mkQuadPoly (.const 0) (pt_listSingleton (hv.prod (.const (-1 : ℚ))))
    (pt_listSingleton ((hv.prod hv).prod (.const (1 : ℚ))))

private theorem pt_qpMulEq {α : Type} {enc : α ↪ List Bool} {a b c : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => qpMulEq (a x) (b x) (c x)) enc encQuadPoly :=
  pt_mkQuadPoly (.const 0) (pt_listSingleton (hc.prod (.const (-1 : ℚ))))
    (pt_listSingleton ((ha.prod hb).prod (.const (1 : ℚ))))

private theorem pt_qpComplMulZero {α : Type} {enc : α ↪ List Bool} {f v : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => qpComplMulZero (f x) (v x)) enc encQuadPoly :=
  pt_mkQuadPoly (.const 0) (pt_listSingleton (hv.prod (.const (1 : ℚ))))
    (pt_listSingleton ((hf.prod hv).prod (.const (-1 : ℚ))))

private theorem list_filterMap_eq_flatMap {α β : Type*} (l : List α) (f : α → Option β) :
    l.filterMap f = l.flatMap fun a => match f a with | some b => [b] | none => [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, List.flatMap_cons, ih]
    cases f a <;> simp

private theorem pt_filterMapConst {ι α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    (l : List ι) (f : α → ι → Option β)
    (hf : ∀ i ∈ l, ComputableInPolyTime
      (fun x => match f x i with | some b => [b] | none => []) encIn (encList encB)) :
    ComputableInPolyTime (fun x => l.filterMap (f x)) encIn (encList encB) :=
  pt_of_eq (flatMapConst l hf) fun x => list_filterMap_eq_flatMap l (f x)

private theorem pt_filterMapConst_of_constOpt {ι α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} (l : List ι) (sel : ι → Option (α → β))
    (hsel : ∀ i ∈ l, ∀ g, sel i = some g → ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => l.filterMap fun i => (sel i).map fun g => g x)
      encIn (encList encB) := by
  refine pt_filterMapConst l (fun x i => (sel i).map fun g => g x) fun i hi => ?_
  cases h : sel i with
  | none => simpa [h] using (ComputableInPolyTime.const ([] : List β))
  | some g => simpa [h] using pt_listSingleton (hsel i hi g h)

/-! ### Polynomial-time computability of `arithmetizeBSS` -/

section ArithPolyTime

variable (M : RationalBSSMachine)

private abbrev encNT : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

private theorem pt_L_S : ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).S)
    encNT encUnary :=
  .const (M.code.length + 3)

private theorem pt_L_H : ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).H)
    encNT encUnary :=
  unary_add' (.snd encUnary encUnary) (.const 1)

private theorem pt_L_W : ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).W)
    encNT encUnary :=
  unary_max.comp ((unary_add' (.fst encUnary encUnary) (.const 1)).prod
    (unary_add' (.snd encUnary encUnary) (.const 1)))

private theorem pt_L_Q : ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).Q)
    encNT encUnary :=
  unary_add' (.snd encUnary encUnary) (.const 1)

private theorem pt_L_offHead :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offHead) encNT encUnary :=
  unary_mul' (unary_add' (.snd encUnary encUnary) (.const 1)) (pt_L_S M)

private theorem pt_L_offReg :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offReg) encNT encUnary :=
  unary_add' (pt_L_offHead M)
    (unary_mul' (unary_add' (.snd encUnary encUnary) (.const 1)) (pt_L_H M))

private theorem pt_L_offTape :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offTape) encNT encUnary :=
  unary_add' (pt_L_offReg M)
    (unary_mul' (unary_add' (.snd encUnary encUnary) (.const 1)) (.const M.numRegs))

private theorem pt_L_offQlen :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offQlen) encNT encUnary :=
  unary_add' (pt_L_offTape M)
    (unary_mul' (unary_add' (.snd encUnary encUnary) (.const 1)) (pt_L_W M))

private theorem pt_L_offQtape :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offQtape) encNT encUnary :=
  unary_add' (pt_L_offQlen M)
    (unary_mul' (unary_add' (.snd encUnary encUnary) (.const 1)) (pt_L_Q M))

private theorem pt_L_offWit :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offWit) encNT encUnary :=
  unary_add' (pt_L_offQtape M)
    (unary_mul' (unary_add' (.snd encUnary encUnary) (.const 1)) (pt_L_Q M))

private theorem pt_L_offAux :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offAux) encNT encUnary :=
  unary_add' (pt_L_offWit M) (pt_L_H M)

private theorem pt_L_offDivW :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offDivW) encNT encUnary :=
  unary_add' (pt_L_offAux M) (unary_mul' (.snd encUnary encUnary) (.const 18))

private theorem pt_L_offDoSt :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offDoSt) encNT encUnary :=
  unary_add' (pt_L_offDivW M) (unary_mul' (.snd encUnary encUnary) (.const M.numRegs))

private theorem pt_L_offDoPu :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).offDoPu) encNT encUnary :=
  unary_add' (pt_L_offDoSt M) (unary_mul' (.snd encUnary encUnary) (pt_L_H M))

private theorem pt_L_numVars :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ArithLayout.of M p.1 p.2).numVars) encNT encUnary :=
  unary_add' (pt_L_offDoPu M) (unary_mul' (.snd encUnary encUnary) (pt_L_Q M))

private theorem pt_vState {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t s : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vState (t x) (s x))
      enc encUnary :=
  unary_add' (unary_mul' ht ((pt_L_S M).comp hnt)) hs

private theorem pt_vHead {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t h : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vHead (t x) (h x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offHead M).comp hnt) (unary_mul' ht ((pt_L_H M).comp hnt))) hh

private theorem pt_vReg {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t r : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vReg (t x) (r x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offReg M).comp hnt) (unary_mul' ht (.const M.numRegs))) hr

private theorem pt_vTape {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t j : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vTape (t x) (j x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offTape M).comp hnt) (unary_mul' ht ((pt_L_W M).comp hnt))) hj

private theorem pt_vQlen {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t q : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vQlen (t x) (q x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offQlen M).comp hnt) (unary_mul' ht ((pt_L_Q M).comp hnt))) hq

private theorem pt_vQtape {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t q : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vQtape (t x) (q x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offQtape M).comp hnt) (unary_mul' ht ((pt_L_Q M).comp hnt))) hq

private theorem pt_vWit {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {h : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vWit (h x))
      enc encUnary :=
  unary_add' ((pt_L_offWit M).comp hnt) hh

private theorem pt_vAux {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t a : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vAux (t x) (a x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offAux M).comp hnt) (unary_mul' ht (.const 18))) ha

private theorem pt_vDivW {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t r : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vDivW (t x) (r x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offDivW M).comp hnt) (unary_mul' ht (.const M.numRegs))) hr

private theorem pt_vDoSt {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t h : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vDoSt (t x) (h x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offDoSt M).comp hnt) (unary_mul' ht ((pt_L_H M).comp hnt))) hh

private theorem pt_vDoPu {α : Type} {enc : α ↪ List Bool}
    {nt : α → ℕ × ℕ} {t q : α → ℕ}
    (hnt : ComputableInPolyTime nt enc encNT) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => (ArithLayout.of M (nt x).1 (nt x).2).vDoPu (t x) (q x))
      enc encUnary :=
  unary_add' (unary_add' ((pt_L_offDoPu M).comp hnt) (unary_mul' ht ((pt_L_Q M).comp hnt))) hq

private theorem pt_initPolys :
    ComputableInPolyTime (fun p : ℕ × ℕ => initPolys (ArithLayout.of M p.1 p.2))
      encNT (encList encQuadPoly) := by
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (ArithLayout.of M p.1 p.2).S).map fun s =>
        qpConst ((ArithLayout.of M p.1 p.2).vState 0 s)
          (if s = clampPC (ArithLayout.of M p.1 p.2).C 0 then 1 else 0))
      encNT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun p : ℕ × ℕ => List.range (ArithLayout.of M p.1 p.2).S)
      (pt_qpConst (pt_vState M (.fst encNT encUnary) (.const 0) (.snd encNT encUnary))
        (pt_propIte
          (pt_unary_eq (.snd encNT encUnary) (.const (clampPC M.code.length 0)))
          (.const (1 : ℚ)) (.const (0 : ℚ))))
      .id' (unary_range' (pt_L_S M))
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (ArithLayout.of M p.1 p.2).H).map fun h =>
        qpConst ((ArithLayout.of M p.1 p.2).vHead 0 h) (if h = 0 then 1 else 0))
      encNT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun p : ℕ × ℕ => List.range (ArithLayout.of M p.1 p.2).H)
      (pt_qpConst (pt_vHead M (.fst encNT encUnary) (.const 0) (.snd encNT encUnary))
        (pt_propIte (pt_unary_eq (.snd encNT encUnary) (.const 0))
          (.const (1 : ℚ)) (.const (0 : ℚ))))
      .id' (unary_range' (pt_L_H M))
  have h3 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (ArithLayout.of M p.1 p.2).R).map fun r =>
        qpConst ((ArithLayout.of M p.1 p.2).vReg 0 r) 0)
      encNT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun p : ℕ × ℕ => List.range (ArithLayout.of M p.1 p.2).R)
      (pt_qpConst (pt_vReg M (.fst encNT encUnary) (.const 0) (.snd encNT encUnary))
        (.const (0 : ℚ)))
      .id' (.const (List.range M.numRegs))
  have h4 : ComputableInPolyTime
      (fun p : ℕ × ℕ => [qpConst ((ArithLayout.of M p.1 p.2).vTape 0 0)
        ((ArithLayout.of M p.1 p.2).n : ℚ)])
      encNT (encList encQuadPoly) :=
    pt_listSingleton (pt_qpConst (pt_vTape M .id' (.const 0) (.const 0))
      (pt_nat_to_rat (.fst encUnary encUnary)))
  have h5 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (ArithLayout.of M p.1 p.2).W).filterMap fun j =>
        if (ArithLayout.of M p.1 p.2).n < j then
          some (qpConst ((ArithLayout.of M p.1 p.2).vTape 0 j) 0)
        else none)
      encNT (encList encQuadPoly) := by
    have hf : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (ArithLayout.of M p.1 p.2).W).flatMap fun j =>
          if (ArithLayout.of M p.1 p.2).n < j then
            [qpConst ((ArithLayout.of M p.1 p.2).vTape 0 j) 0]
          else [])
        encNT (encList encQuadPoly) :=
      flatMapWithInput (unary_range' (pt_L_W M))
        (pt_propIte
          (pt_unary_lt ((ComputableInPolyTime.fst encUnary encUnary).comp (.fst encNT encUnary))
            (.snd encNT encUnary))
          (pt_listSingleton (pt_qpConst
            (pt_vTape M (.fst encNT encUnary) (.const 0) (.snd encNT encUnary)) (.const 0)))
          (.const []))
    refine pt_of_eq hf fun p => ?_
    rw [list_filterMap_eq_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    split_ifs <;> rfl
  have h6 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (ArithLayout.of M p.1 p.2).Q).map fun q =>
        qpConst ((ArithLayout.of M p.1 p.2).vQlen 0 q) (if q = 0 then 1 else 0))
      encNT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun p : ℕ × ℕ => List.range (ArithLayout.of M p.1 p.2).Q)
      (pt_qpConst (pt_vQlen M (.fst encNT encUnary) (.const 0) (.snd encNT encUnary))
        (pt_propIte (pt_unary_eq (.snd encNT encUnary) (.const 0))
          (.const (1 : ℚ)) (.const (0 : ℚ))))
      .id' (unary_range' (pt_L_Q M))
  have h7 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (ArithLayout.of M p.1 p.2).Q).map fun q =>
        qpConst ((ArithLayout.of M p.1 p.2).vQtape 0 q) 0)
      encNT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun p : ℕ × ℕ => List.range (ArithLayout.of M p.1 p.2).Q)
      (pt_qpConst (pt_vQtape M (.fst encNT encUnary) (.const 0) (.snd encNT encUnary))
        (.const (0 : ℚ)))
      .id' (unary_range' (pt_L_Q M))
  exact pt_listAppend (pt_listAppend (pt_listAppend (pt_listAppend (pt_listAppend
    (pt_listAppend h1 h2) h3) h4) h5) h6) h7

private abbrev encNTT : (ℕ × ℕ) × ℕ ↪ List Bool := encPair encNT encUnary
private abbrev encQuadTerm : (ℕ × ℕ) × ℚ ↪ List Bool := encPair (encPair encUnary encUnary) encRat
private abbrev encLinTerm : ℕ × ℚ ↪ List Bool := encPair encUnary encRat

private theorem pt_stepAuxPolys :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => stepAuxPolys M (ArithLayout.of M x.1.1 x.1.2) x.2)
      encNTT (encList encQuadPoly) := by
  have hnt : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1) encNTT encNT := .fst _ _
  have ht : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2) encNTT encUnary := .snd _ _
  have hDivDen : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (indexedCode M).filterMap fun p => match p.2 with
        | .div _ _ b _ =>
          some (((ArithLayout.of M x.1.1 x.1.2).vState x.2 p.1,
                 (ArithLayout.of M x.1.1 x.1.2).vReg x.2 b), (1 : ℚ))
        | _ => none) encNTT (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | div _ _ b _ =>
        exact pt_listSingleton
          (((pt_vState M hnt ht (.const p.1)).prod (pt_vReg M hnt ht (.const b))).prod (.const 1))
      | _ => exact .const []
  have hDivNum : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (indexedCode M).filterMap fun p => match p.2 with
        | .div _ a _ _ =>
          some (((ArithLayout.of M x.1.1 x.1.2).vState x.2 p.1,
                 (ArithLayout.of M x.1.1 x.1.2).vReg x.2 a), (1 : ℚ))
        | _ => none) encNTT (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | div _ a _ _ =>
        exact pt_listSingleton
          (((pt_vState M hnt ht (.const p.1)).prod (pt_vReg M hnt ht (.const a))).prod (.const 1))
      | _ => exact .const []
  have hMulA : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (indexedCode M).filterMap fun p => match p.2 with
        | .mul _ a _ _ =>
          some (((ArithLayout.of M x.1.1 x.1.2).vState x.2 p.1,
                 (ArithLayout.of M x.1.1 x.1.2).vReg x.2 a), (1 : ℚ))
        | _ => none) encNTT (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | mul _ a _ _ =>
        exact pt_listSingleton
          (((pt_vState M hnt ht (.const p.1)).prod (pt_vReg M hnt ht (.const a))).prod (.const 1))
      | _ => exact .const []
  have hMulB : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (indexedCode M).filterMap fun p => match p.2 with
        | .mul _ _ b _ =>
          some (((ArithLayout.of M x.1.1 x.1.2).vState x.2 p.1,
                 (ArithLayout.of M x.1.1 x.1.2).vReg x.2 b), (1 : ℚ))
        | _ => none) encNTT (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | mul _ _ b _ =>
        exact pt_listSingleton
          (((pt_vState M hnt ht (.const p.1)).prod (pt_vReg M hnt ht (.const b))).prod (.const 1))
      | _ => exact .const []
  have hHeadVal : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (List.range (ArithLayout.of M x.1.1 x.1.2).H).map fun h =>
        (((ArithLayout.of M x.1.1 x.1.2).vHead x.2 h,
          (ArithLayout.of M x.1.1 x.1.2).vTape x.2 h), (1 : ℚ)))
      encNTT (encList encQuadTerm) :=
    mapWith (par := id) (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).H)
      (((pt_vHead M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
          (.snd encNTT encUnary)).prod
        (pt_vTape M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
          (.snd encNTT encUnary))).prod (.const 1))
      .id' (unary_range' ((pt_L_H M).comp hnt))
  have hWitVal : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (List.range (ArithLayout.of M x.1.1 x.1.2).H).map fun h =>
        (((ArithLayout.of M x.1.1 x.1.2).vHead x.2 h,
          (ArithLayout.of M x.1.1 x.1.2).vWit h), (1 : ℚ)))
      encNTT (encList encQuadTerm) :=
    mapWith (par := id) (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).H)
      (((pt_vHead M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
          (.snd encNTT encUnary)).prod
        (pt_vWit M (hnt.comp (.fst encNTT encUnary)) (.snd encNTT encUnary))).prod (.const 1))
      .id' (unary_range' ((pt_L_H M).comp hnt))
  have hStoreVal : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (indexedCode M).filterMap fun p => match p.2 with
        | .store r _ =>
          some (((ArithLayout.of M x.1.1 x.1.2).vState x.2 p.1,
                 (ArithLayout.of M x.1.1 x.1.2).vReg x.2 r), (1 : ℚ))
        | _ => none) encNTT (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | store r _ =>
        exact pt_listSingleton
          (((pt_vState M hnt ht (.const p.1)).prod (pt_vReg M hnt ht (.const r))).prod (.const 1))
      | _ => exact .const []
  have hBrVal : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (indexedCode M).filterMap fun p => match p.2 with
        | .branchGe r _ _ =>
          some (((ArithLayout.of M x.1.1 x.1.2).vState x.2 p.1,
                 (ArithLayout.of M x.1.1 x.1.2).vReg x.2 r), (1 : ℚ))
        | _ => none) encNTT (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | branchGe r _ _ =>
        exact pt_listSingleton
          (((pt_vState M hnt ht (.const p.1)).prod (pt_vReg M hnt ht (.const r))).prod (.const 1))
      | _ => exact .const []
  have hPushVal : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => (indexedCode M).filterMap fun p => match p.2 with
        | .queryPush r _ =>
          some (((ArithLayout.of M x.1.1 x.1.2).vState x.2 p.1,
                 (ArithLayout.of M x.1.1 x.1.2).vReg x.2 r), (1 : ℚ))
        | _ => none) encNTT (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | queryPush r _ =>
        exact pt_listSingleton
          (((pt_vState M hnt ht (.const p.1)).prod (pt_vReg M hnt ht (.const r))).prod (.const 1))
      | _ => exact .const []
  have hAux (a : ℕ) := pt_vAux M hnt ht (.const a)
  have hpBr1 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        QuadPoly.mk 0 [(L.vAux x.2 aBrVal, -1)]
          [((L.vAux x.2 aBrGe, L.vAux x.2 aBrVal), 2),
           ((L.vAux x.2 aBrSq, L.vAux x.2 aBrSq), -1)]) encNTT encQuadPoly :=
    pt_mkQuadPoly (.const 0)
      (pt_listSingleton ((hAux aBrVal).prod (.const (-1 : ℚ))))
      (pt_listCons (((hAux aBrGe).prod (hAux aBrVal)).prod (.const (2 : ℚ)))
        (pt_listSingleton (((hAux aBrSq).prod (hAux aBrSq)).prod (.const (-1 : ℚ)))))
  have hpBr2 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        QuadPoly.mk (-1) [(L.vAux x.2 aBrGe, 1)]
          [((L.vAux x.2 aBrSq, L.vAux x.2 aBrInv), 1)]) encNTT encQuadPoly :=
    pt_mkQuadPoly (.const (-1 : ℚ))
      (pt_listSingleton ((hAux aBrGe).prod (.const (1 : ℚ))))
      (pt_listSingleton (((hAux aBrSq).prod (hAux aBrInv)).prod (.const (1 : ℚ))))
  have hDivWBody : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
        let L := ArithLayout.of M y.1.1.1 y.1.1.2
        (indexedCode M).filterMap fun p => match p.2 with
          | .div d _ _ _ => if d = y.2 then some ((L.vState y.1.2 p.1, L.vAux y.1.2 aDivOk), 1)
            else none
          | _ => none) (encPair encNTT encUnary) (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | div d _ _ _ =>
        dsimp only
        have hite : ComputableInPolyTime
            (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
              if d = y.2 then
                [(((ArithLayout.of M y.1.1.1 y.1.1.2).vState y.1.2 p.1,
                  (ArithLayout.of M y.1.1.1 y.1.1.2).vAux y.1.2 aDivOk), (1 : ℚ))]
              else [])
            (encPair encNTT encUnary) (encList encQuadTerm) :=
          pt_propIte
            (pt_unary_eq (.const d) (.snd encNTT encUnary))
            (pt_listSingleton
              (((pt_vState M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
                  (.const p.1)).prod
                (pt_vAux M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
                  (.const aDivOk))).prod (.const (1 : ℚ))))
            (.const [])
        exact pt_of_eq hite fun y => by split_ifs <;> rfl
      | _ => exact .const []
  have hDivW : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        (List.range L.R).map fun r =>
          qpAssign (L.vDivW x.2 r) 0 []
            ((indexedCode M).filterMap fun p => match p.2 with
              | .div d _ _ _ => if d = r then some ((L.vState x.2 p.1, L.vAux x.2 aDivOk), 1)
                else none
              | _ => none)) encNTT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun _ : (ℕ × ℕ) × ℕ => List.range M.numRegs)
      (pt_qpAssign
        (pt_vDivW M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
          (.snd encNTT encUnary))
        (.const 0) (.const []) hDivWBody)
      .id' (.const (List.range M.numRegs))
  have hDoStBody : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
        let L := ArithLayout.of M y.1.1.1 y.1.1.2
        (indexedCode M).filterMap fun p => match p.2 with
          | .store _ _ => some ((L.vState y.1.2 p.1, L.vHead y.1.2 y.2), 1)
          | _ => none) (encPair encNTT encUnary) (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | store _ _ =>
        dsimp only
        exact pt_listSingleton
          (((pt_vState M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
              (.const p.1)).prod
            (pt_vHead M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
              (.snd encNTT encUnary))).prod (.const 1))
      | _ => exact .const []
  have hDoSt : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        (List.range L.H).map fun h =>
          qpAssign (L.vDoSt x.2 h) 0 []
            ((indexedCode M).filterMap fun p => match p.2 with
              | .store _ _ => some ((L.vState x.2 p.1, L.vHead x.2 h), 1)
              | _ => none)) encNTT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).H)
      (pt_qpAssign
        (pt_vDoSt M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
          (.snd encNTT encUnary))
        (.const 0) (.const []) hDoStBody)
      .id' (unary_range' ((pt_L_H M).comp hnt))
  have hDoPuBody : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
        let L := ArithLayout.of M y.1.1.1 y.1.1.2
        (indexedCode M).filterMap fun p => match p.2 with
          | .queryPush _ _ => some ((L.vState y.1.2 p.1, L.vQlen y.1.2 y.2), 1)
          | _ => none) (encPair encNTT encUnary) (encList encQuadTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | queryPush _ _ =>
        dsimp only
        exact pt_listSingleton
          (((pt_vState M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
              (.const p.1)).prod
            (pt_vQlen M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
              (.snd encNTT encUnary))).prod (.const 1))
      | _ => exact .const []
  have hDoPu : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        (List.range L.Q).map fun q =>
          qpAssign (L.vDoPu x.2 q) 0 []
            ((indexedCode M).filterMap fun p => match p.2 with
              | .queryPush _ _ => some ((L.vState x.2 p.1, L.vQlen x.2 q), 1)
              | _ => none)) encNTT (encList encQuadPoly) :=
    mapWith (par := id) (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).Q)
      (pt_qpAssign
        (pt_vDoPu M (hnt.comp (.fst encNTT encUnary)) (ht.comp (.fst encNTT encUnary))
          (.snd encNTT encUnary))
        (.const 0) (.const []) hDoPuBody)
      .id' (unary_range' ((pt_L_Q M).comp hnt))
  have h17 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        let ic := indexedCode M
        [ qpAssign (L.vAux x.2 aDivDen) 0 []
            (ic.filterMap fun p => match p.2 with
              | .div _ _ b _ => some ((L.vState x.2 p.1, L.vReg x.2 b), 1) | _ => none),
          qpAssign (L.vAux x.2 aDivNum) 0 []
            (ic.filterMap fun p => match p.2 with
              | .div _ a _ _ => some ((L.vState x.2 p.1, L.vReg x.2 a), 1) | _ => none),
          qpBool (L.vAux x.2 aDivOk),
          qpMulEq (L.vAux x.2 aDivDen) (L.vAux x.2 aDivInv) (L.vAux x.2 aDivOk),
          qpComplMulZero (L.vAux x.2 aDivOk) (L.vAux x.2 aDivDen),
          qpMulEq (L.vAux x.2 aDivNum) (L.vAux x.2 aDivInv) (L.vAux x.2 aDivQuot),
          qpAssign (L.vAux x.2 aMulA) 0 []
            (ic.filterMap fun p => match p.2 with
              | .mul _ a _ _ => some ((L.vState x.2 p.1, L.vReg x.2 a), 1) | _ => none),
          qpAssign (L.vAux x.2 aMulB) 0 []
            (ic.filterMap fun p => match p.2 with
              | .mul _ _ b _ => some ((L.vState x.2 p.1, L.vReg x.2 b), 1) | _ => none),
          qpMulEq (L.vAux x.2 aMulA) (L.vAux x.2 aMulB) (L.vAux x.2 aMulProd),
          qpAssign (L.vAux x.2 aHeadVal) 0 []
            ((List.range L.H).map fun h => ((L.vHead x.2 h, L.vTape x.2 h), 1)),
          qpAssign (L.vAux x.2 aWitVal) 0 []
            ((List.range L.H).map fun h => ((L.vHead x.2 h, L.vWit h), 1)),
          qpAssign (L.vAux x.2 aStoreVal) 0 []
            (ic.filterMap fun p => match p.2 with
              | .store r _ => some ((L.vState x.2 p.1, L.vReg x.2 r), 1) | _ => none),
          qpAssign (L.vAux x.2 aBrVal) 0 []
            (ic.filterMap fun p => match p.2 with
              | .branchGe r _ _ => some ((L.vState x.2 p.1, L.vReg x.2 r), 1) | _ => none),
          qpBool (L.vAux x.2 aBrGe),
          ⟨0, [(L.vAux x.2 aBrVal, -1)],
            [((L.vAux x.2 aBrGe, L.vAux x.2 aBrVal), 2),
             ((L.vAux x.2 aBrSq, L.vAux x.2 aBrSq), -1)]⟩,
          ⟨-1, [(L.vAux x.2 aBrGe, 1)], [((L.vAux x.2 aBrSq, L.vAux x.2 aBrInv), 1)]⟩,
          qpAssign (L.vAux x.2 aPushVal) 0 []
            (ic.filterMap fun p => match p.2 with
              | .queryPush r _ => some ((L.vState x.2 p.1, L.vReg x.2 r), 1) | _ => none) ])
      encNTT (encList encQuadPoly) :=
    pt_listCons (pt_qpAssign (hAux aDivDen) (.const 0) (.const []) hDivDen) <|
    pt_listCons (pt_qpAssign (hAux aDivNum) (.const 0) (.const []) hDivNum) <|
    pt_listCons (pt_qpBool (hAux aDivOk)) <|
    pt_listCons (pt_qpMulEq (hAux aDivDen) (hAux aDivInv) (hAux aDivOk)) <|
    pt_listCons (pt_qpComplMulZero (hAux aDivOk) (hAux aDivDen)) <|
    pt_listCons (pt_qpMulEq (hAux aDivNum) (hAux aDivInv) (hAux aDivQuot)) <|
    pt_listCons (pt_qpAssign (hAux aMulA) (.const 0) (.const []) hMulA) <|
    pt_listCons (pt_qpAssign (hAux aMulB) (.const 0) (.const []) hMulB) <|
    pt_listCons (pt_qpMulEq (hAux aMulA) (hAux aMulB) (hAux aMulProd)) <|
    pt_listCons (pt_qpAssign (hAux aHeadVal) (.const 0) (.const []) hHeadVal) <|
    pt_listCons (pt_qpAssign (hAux aWitVal) (.const 0) (.const []) hWitVal) <|
    pt_listCons (pt_qpAssign (hAux aStoreVal) (.const 0) (.const []) hStoreVal) <|
    pt_listCons (pt_qpAssign (hAux aBrVal) (.const 0) (.const []) hBrVal) <|
    pt_listCons (pt_qpBool (hAux aBrGe)) <|
    pt_listCons hpBr1 <|
    pt_listCons hpBr2 <|
    pt_listSingleton (pt_qpAssign (hAux aPushVal) (.const 0) (.const []) hPushVal)
  exact pt_listAppend (pt_listAppend (pt_listAppend h17 hDivW) hDoSt) hDoPu

private abbrev encNTTS : ((ℕ × ℕ) × ℕ) × StepQuerySpec ↪ List Bool :=
  encPair encNTT encStepQuerySpec

private theorem pt_stepOraclePolys :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
        stepOraclePolys M (ArithLayout.of M x.1.1.1 x.1.1.2) x.2 x.1.2)
      encNTTS (encList encQuadPoly) := by
  let oraclePCs := (indexedCode M).filterMap fun p => match p.2 with
    | .queryOracle _ _ => some p.1 | _ => none
  have hnt : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec => x.1.1) encNTTS encNT :=
    (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec => x.1.2)
      encNTTS encUnary := (snd _ _).comp (fst _ _)
  have hsp : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec => x.2)
      encNTTS encStepQuerySpec := snd _ _
  have hb : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec => specBits x.2)
      encNTTS encBits := pt_specBits.comp hsp
  have hblen : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec => (specBits x.2).length) encNTTS encUnary :=
    (encoding_length encBits).comp hb
  have hk : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec => specNonBitIdx x.2)
      encNTTS encUnary := pt_specNonBitIdx.comp hsp
  have hOraLin (c : ℚ) : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
        oraclePCs.map fun i => ((ArithLayout.of M x.1.1.1 x.1.1.2).vState x.1.2 i, c))
      encNTTS (encList encLinTerm) :=
    mapConst oraclePCs fun i _ => (pt_vState M hnt ht (.const i)).prod (.const c)
  have hFallback : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
        [QuadPoly.mk 0 (oraclePCs.map fun i =>
          ((ArithLayout.of M x.1.1.1 x.1.1.2).vState x.1.2 i, (1 : ℚ))) []])
      encNTTS (encList encQuadPoly) :=
    pt_listSingleton (pt_mkQuadPoly (.const 0) (hOraLin 1) (.const []))
  have hBitBranch : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
        let L := ArithLayout.of M x.1.1.1 x.1.1.2
        let b := specBits x.2
        if b.length < L.Q then
          QuadPoly.mk 0
            (oraclePCs.map fun i => (L.vState x.1.2 i, (1 : ℚ)))
            (oraclePCs.map fun i => ((L.vState x.1.2 i, L.vQlen x.1.2 b.length), (-1 : ℚ))) ::
          (List.range b.length).map fun j =>
            let bit : ℚ := if b.getD j false then 1 else 0
            QuadPoly.mk 0
              (oraclePCs.map fun i => (L.vState x.1.2 i, -bit))
              (oraclePCs.map fun i => ((L.vState x.1.2 i, L.vQtape x.1.2 j), (1 : ℚ)))
        else
          [QuadPoly.mk 0 (oraclePCs.map fun i => (L.vState x.1.2 i, (1 : ℚ))) []])
      encNTTS (encList encQuadPoly) := by
    have hpLen : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          QuadPoly.mk 0
            (oraclePCs.map fun i => (L.vState x.1.2 i, (1 : ℚ)))
            (oraclePCs.map fun i =>
              ((L.vState x.1.2 i, L.vQlen x.1.2 (specBits x.2).length), (-1 : ℚ))))
        encNTTS encQuadPoly :=
      pt_mkQuadPoly (.const 0) (hOraLin 1)
        (mapConst oraclePCs fun i _ =>
          ((pt_vState M hnt ht (.const i)).prod (pt_vQlen M hnt ht hblen)).prod (.const (-1 : ℚ)))
    have hpBits : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          (List.range (specBits x.2).length).map fun j =>
            QuadPoly.mk 0
              (oraclePCs.map fun i =>
                (L.vState x.1.2 i, if (specBits x.2).getD j false then (-1 : ℚ) else 0))
              (oraclePCs.map fun i => ((L.vState x.1.2 i, L.vQtape x.1.2 j), (1 : ℚ))))
        encNTTS (encList encQuadPoly) :=
      mapWith (par := id)
        (list := fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec => List.range (specBits x.2).length)
        (pt_mkQuadPoly (.const 0)
          (mapConst oraclePCs fun i _ =>
            (pt_vState M (hnt.comp (.fst encNTTS encUnary)) (ht.comp (.fst encNTTS encUnary))
              (.const i)).prod
              (ComputableInPolyTime.ite'
                (bitsGetDWithInput (hb.comp (.fst encNTTS encUnary)) (.snd encNTTS encUnary) false)
                (.const (-1 : ℚ)) (.const (0 : ℚ))))
          (mapConst oraclePCs fun i _ =>
            ((pt_vState M (hnt.comp (.fst encNTTS encUnary)) (ht.comp (.fst encNTTS encUnary))
                (.const i)).prod
              (pt_vQtape M (hnt.comp (.fst encNTTS encUnary)) (ht.comp (.fst encNTTS encUnary))
                (.snd encNTTS encUnary))).prod (.const (1 : ℚ))))
        .id' (unary_range' hblen)
    have hpBits' : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          (List.range (specBits x.2).length).map fun j =>
            let bit : ℚ := if (specBits x.2).getD j false then 1 else 0
            QuadPoly.mk 0
              (oraclePCs.map fun i => (L.vState x.1.2 i, -bit))
              (oraclePCs.map fun i => ((L.vState x.1.2 i, L.vQtape x.1.2 j), (1 : ℚ))))
        encNTTS (encList encQuadPoly) := by
      refine pt_of_eq hpBits fun x => ?_
      refine List.map_congr_left fun j _ => ?_
      cases (specBits x.2).getD j false <;> rfl
    exact pt_propIte (pt_unary_lt hblen ((pt_L_Q M).comp hnt))
      (pt_listCons hpLen hpBits') hFallback
  have hNonBitBranch : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
        let L := ArithLayout.of M x.1.1.1 x.1.1.2
        let k := specNonBitIdx x.2
        if k < L.Q then
          let gtQs := (List.range L.Q).filter fun q => k < q
          let pGt : QuadPoly :=
            ⟨0, oraclePCs.map fun i => (L.vState x.1.2 i, (1 : ℚ)),
              oraclePCs.flatMap fun i =>
                gtQs.map fun q => ((L.vState x.1.2 i, L.vQlen x.1.2 q), -1)⟩
          let pDiff : QuadPoly :=
            qpAssign (L.vAux x.1.2 aNbDiff) 0 [(L.vQtape x.1.2 k, -1)]
              [((L.vQtape x.1.2 k, L.vQtape x.1.2 k), 1)]
          let pInv : QuadPoly :=
            ⟨0, oraclePCs.map fun i => (L.vState x.1.2 i, (-1 : ℚ)),
              [((L.vAux x.1.2 aNbDiff, L.vAux x.1.2 aNbInv), 1)]⟩
          [pGt, pDiff, pInv]
        else
          [QuadPoly.mk 0 (oraclePCs.map fun i => (L.vState x.1.2 i, (1 : ℚ))) []])
      encNTTS (encList encQuadPoly) := by
    have hGtQs : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
          (List.range (ArithLayout.of M x.1.1.1 x.1.1.2).Q).filter fun q =>
            specNonBitIdx x.2 < q)
        encNTTS (encList encUnary) :=
      filterWithInput (unary_range' ((pt_L_Q M).comp hnt))
        (pt_unary_lt (hk.comp (.fst encNTTS encUnary)) (.snd encNTTS encUnary))
    have hpGt : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          let gtQs := (List.range L.Q).filter fun q => specNonBitIdx x.2 < q
          QuadPoly.mk 0 (oraclePCs.map fun i => (L.vState x.1.2 i, (1 : ℚ)))
            (oraclePCs.flatMap fun i =>
              gtQs.map fun q => ((L.vState x.1.2 i, L.vQlen x.1.2 q), (-1 : ℚ))))
        encNTTS encQuadPoly :=
      pt_mkQuadPoly (.const 0) (hOraLin 1)
        (flatMapConst oraclePCs fun i _ =>
          mapWith (par := id)
            (list := fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
              (List.range (ArithLayout.of M x.1.1.1 x.1.1.2).Q).filter fun q =>
                specNonBitIdx x.2 < q)
            (((pt_vState M (hnt.comp (.fst encNTTS encUnary)) (ht.comp (.fst encNTTS encUnary))
                (.const i)).prod
              (pt_vQlen M (hnt.comp (.fst encNTTS encUnary)) (ht.comp (.fst encNTTS encUnary))
                (.snd encNTTS encUnary))).prod (.const (-1 : ℚ)))
            .id' hGtQs)
    have hqtK := pt_vQtape M hnt ht hk
    have hpDiff : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          let k := specNonBitIdx x.2
          qpAssign (L.vAux x.1.2 aNbDiff) 0 [(L.vQtape x.1.2 k, -1)]
            [((L.vQtape x.1.2 k, L.vQtape x.1.2 k), 1)])
        encNTTS encQuadPoly :=
      pt_qpAssign (pt_vAux M hnt ht (.const aNbDiff)) (.const 0)
        (pt_listSingleton (hqtK.prod (.const (-1 : ℚ))))
        (pt_listSingleton ((hqtK.prod hqtK).prod (.const (1 : ℚ))))
    have hpInv : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          QuadPoly.mk 0 (oraclePCs.map fun i => (L.vState x.1.2 i, (-1 : ℚ)))
            [((L.vAux x.1.2 aNbDiff, L.vAux x.1.2 aNbInv), 1)])
        encNTTS encQuadPoly :=
      pt_mkQuadPoly (.const 0) (hOraLin (-1))
        (pt_listSingleton (((pt_vAux M hnt ht (.const aNbDiff)).prod
          (pt_vAux M hnt ht (.const aNbInv))).prod (.const (1 : ℚ))))
    exact pt_propIte (pt_unary_lt hk ((pt_L_Q M).comp hnt))
      (pt_listCons hpGt (pt_listCons hpDiff (pt_listSingleton hpInv))) hFallback
  have hBoth := ComputableInPolyTime.ite' (pt_specIsNonBit.comp hsp) hNonBitBranch hBitBranch
  refine pt_of_eq hBoth fun x => ?_
  rcases x with ⟨⟨⟨n, T⟩, t⟩, spec⟩
  cases spec <;> rfl

private theorem pt_stepStatePolys :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × StepQuerySpec =>
        stepStatePolys M (ArithLayout.of M x.1.1.1 x.1.1.2) x.2 x.1.2)
      encNTTS (encList encQuadPoly) := by
  have hnt : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ => p.1.1.1)
      (encPair encNTTS encUnary) encNT := ((fst _ _).comp (fst _ _)).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ => p.1.1.2)
      (encPair encNTTS encUnary) encUnary := ((snd _ _).comp (fst _ _)).comp (fst _ _)
  have hsp : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ => p.1.2)
      (encPair encNTTS encUnary) encStepQuerySpec := (snd _ _).comp (fst _ _)
  have hs : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ => p.2)
      (encPair encNTTS encUnary) encUnary := snd _ _
  have hLinCode : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ =>
        let L := ArithLayout.of M x.1.1.1.1 x.1.1.1.2
        (indexedCode M).filterMap fun p =>
          match p.2 with
          | .const _ _ next | .copy _ _ next | .add _ _ _ next | .sub _ _ _ next
          | .mul _ _ _ next | .load _ next | .loadWitness _ next | .store _ next
          | .moveLeft next | .moveRight next | .queryClear next | .queryPush _ next =>
              if clampPC L.C next = x.2 then some (L.vState x.1.1.2 p.1, (1 : ℚ)) else none
          | .div _ _ _ _ =>
              if L.C + 2 = x.2 then some (L.vState x.1.1.2 p.1, (1 : ℚ)) else none
          | .branchGe _ _ nextLt =>
              if clampPC L.C nextLt = x.2 then some (L.vState x.1.1.2 p.1, (1 : ℚ)) else none
          | .queryOracle nY nN =>
              let tgt := if x.1.2.answer then nY else nN
              if clampPC L.C tgt = x.2 then some (L.vState x.1.1.2 p.1, (1 : ℚ)) else none
          | .accept => if L.C + 1 = x.2 then some (L.vState x.1.1.2 p.1, (1 : ℚ)) else none
          | .reject => if L.C + 2 = x.2 then some (L.vState x.1.1.2 p.1, (1 : ℚ)) else none)
      (encPair encNTTS encUnary) (encList encLinTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      have hConstTgt (tgt : ℕ) : ComputableInPolyTime
          (fun x : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ =>
            match if tgt = x.2 then
              some ((ArithLayout.of M x.1.1.1.1 x.1.1.1.2).vState x.1.1.2 p.1, (1 : ℚ))
            else none with
            | some b => [b] | none => [])
          (encPair encNTTS encUnary) (encList encLinTerm) := by
        have h : ComputableInPolyTime
            (fun x : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ =>
              if tgt = x.2 then
                [((ArithLayout.of M x.1.1.1.1 x.1.1.1.2).vState x.1.1.2 p.1, (1 : ℚ))]
              else [])
            (encPair encNTTS encUnary) (encList encLinTerm) :=
          pt_propIte (pt_unary_eq (.const tgt) hs)
            (pt_listSingleton ((pt_vState M hnt ht (.const p.1)).prod (.const (1 : ℚ))))
            (.const [])
        exact pt_of_eq h fun y => by split_ifs <;> rfl
      cases p.2 with
      | const _ _ next | copy _ _ next | add _ _ _ next | sub _ _ _ next | mul _ _ _ next
      | load _ next | loadWitness _ next | store _ next | moveLeft next | moveRight next
      | queryClear next | queryPush _ next =>
        exact pt_of_eq (hConstTgt (clampPC M.code.length next)) fun x => by
          by_cases hc : clampPC M.code.length next = x.2 <;> simp [hc]
      | div _ _ _ _ | reject =>
        exact pt_of_eq (hConstTgt (M.code.length + 2)) fun x => by
          by_cases hc : M.code.length + 2 = x.2 <;> simp [hc]
      | branchGe _ _ nextLt =>
        exact pt_of_eq (hConstTgt (clampPC M.code.length nextLt)) fun x => by
          by_cases hc : clampPC M.code.length nextLt = x.2 <;> simp [hc]
      | accept =>
        exact pt_of_eq (hConstTgt (M.code.length + 1)) fun x => by
          by_cases hc : M.code.length + 1 = x.2 <;> simp [hc]
      | queryOracle nY nN =>
        dsimp only
        have htgt : ComputableInPolyTime
            (fun x : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ =>
              clampPC M.code.length (if x.1.2.answer then nY else nN))
            (encPair encNTTS encUnary) encUnary :=
          pt_of_eq (ComputableInPolyTime.ite' (pt_specAnswer.comp hsp)
            (.const (clampPC M.code.length nY)) (.const (clampPC M.code.length nN)))
            fun x => by cases h : x.1.2.answer <;> simp [h]
        have h : ComputableInPolyTime
            (fun x : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ =>
              if clampPC M.code.length (if x.1.2.answer then nY else nN) = x.2 then
                [((ArithLayout.of M x.1.1.1.1 x.1.1.1.2).vState x.1.1.2 p.1, (1 : ℚ))]
              else [])
            (encPair encNTTS encUnary) (encList encLinTerm) :=
          pt_propIte (pt_unary_eq htgt hs)
            (pt_listSingleton ((pt_vState M hnt ht (.const p.1)).prod (.const (1 : ℚ))))
            (.const [])
        exact pt_of_eq h fun y => by simp only [ArithLayout.of_C]; split_ifs <;> rfl
  have hLinSpec : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ =>
        let L := ArithLayout.of M x.1.1.1.1 x.1.1.1.2
        (if x.2 = L.C + 2 then
          [(L.vState x.1.1.2 L.C, (1 : ℚ)), (L.vState x.1.1.2 (L.C + 2), (1 : ℚ))] else []) ++
        (if x.2 = L.C + 1 then [(L.vState x.1.1.2 (L.C + 1), (1 : ℚ))] else []))
      (encPair encNTTS encUnary) (encList encLinTerm) :=
    pt_listAppend
      (pt_propIte (pt_unary_eq hs (.const (M.code.length + 2)))
        (pt_listCons ((pt_vState M hnt ht (.const M.code.length)).prod (.const (1 : ℚ)))
          (pt_listSingleton
            ((pt_vState M hnt ht (.const (M.code.length + 2))).prod (.const (1 : ℚ)))))
        (.const []))
      (pt_propIte (pt_unary_eq hs (.const (M.code.length + 1)))
        (pt_listSingleton
          ((pt_vState M hnt ht (.const (M.code.length + 1))).prod (.const (1 : ℚ))))
        (.const []))
  have hQuadCode : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × ℕ) × StepQuerySpec) × ℕ =>
        let L := ArithLayout.of M x.1.1.1.1 x.1.1.1.2
        (indexedCode M).flatMap fun p =>
          match p.2 with
          | .div _ _ _ next =>
              (if clampPC L.C next = x.2 then [((L.vState x.1.1.2 p.1, L.vAux x.1.1.2 aDivOk), 1)]
                else []) ++
              (if L.C + 2 = x.2 then [((L.vState x.1.1.2 p.1, L.vAux x.1.1.2 aDivOk), -1)] else [])
          | .branchGe _ nextGe nextLt =>
              (if clampPC L.C nextGe = x.2 then [((L.vState x.1.1.2 p.1, L.vAux x.1.1.2 aBrGe), 1)]
                else []) ++
              (if clampPC L.C nextLt = x.2 then
                [((L.vState x.1.1.2 p.1, L.vAux x.1.1.2 aBrGe), -1)] else [])
          | _ => [])
      (encPair encNTTS encUnary) (encList encQuadTerm) :=
    flatMapConst (indexedCode M) fun p _ => by
      cases p.2 with
      | div _ _ _ next =>
        dsimp only
        exact pt_listAppend
          (pt_propIte (pt_unary_eq (.const (clampPC M.code.length next)) hs)
            (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vAux M hnt ht (.const aDivOk))).prod (.const (1 : ℚ))))
            (.const []))
          (pt_propIte (pt_unary_eq (.const (M.code.length + 2)) hs)
            (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vAux M hnt ht (.const aDivOk))).prod (.const (-1 : ℚ))))
            (.const []))
      | branchGe _ nextGe nextLt =>
        dsimp only
        exact pt_listAppend
          (pt_propIte (pt_unary_eq (.const (clampPC M.code.length nextGe)) hs)
            (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vAux M hnt ht (.const aBrGe))).prod (.const (1 : ℚ))))
            (.const []))
          (pt_propIte (pt_unary_eq (.const (clampPC M.code.length nextLt)) hs)
            (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vAux M hnt ht (.const aBrGe))).prod (.const (-1 : ℚ))))
            (.const []))
      | _ => dsimp only; exact .const []
  exact mapWith (par := id)
    (list := fun _ : ((ℕ × ℕ) × ℕ) × StepQuerySpec => List.range (M.code.length + 3))
    (pt_qpAssign (pt_vState M hnt (unary_add' ht (.const 1)) hs) (.const 0)
      (pt_listAppend hLinCode hLinSpec) hQuadCode)
    .id' (.const (List.range (M.code.length + 3)))

private theorem pt_stepHeadPolys :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => stepHeadPolys M (ArithLayout.of M x.1.1 x.1.2) x.2)
      encNTT (encList encQuadPoly) := by
  let leftPCs := (indexedCode M).filterMap fun p => match p.2 with
    | .moveLeft _ => some p.1 | _ => none
  let rightPCs := (indexedCode M).filterMap fun p => match p.2 with
    | .moveRight _ => some p.1 | _ => none
  have hnt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1)
      (encPair encNTT encUnary) encNT := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair encNTT encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hh : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2)
      (encPair encNTT encUnary) encUnary := .snd _ _
  have hMapPCs (pcs : List ℕ) (hidx : ((ℕ × ℕ) × ℕ) × ℕ → ℕ)
      (hhidx : ComputableInPolyTime hidx (encPair encNTT encUnary) encUnary) (c : ℚ) :
      ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
          pcs.map fun i =>
            (((ArithLayout.of M x.1.1.1 x.1.1.2).vState x.1.2 i,
              (ArithLayout.of M x.1.1.1 x.1.1.2).vHead x.1.2 (hidx x)), c))
        (encPair encNTT encUnary) (encList encQuadTerm) :=
    mapConst pcs fun i _ =>
      ((pt_vState M hnt ht (.const i)).prod (pt_vHead M hnt ht hhidx)).prod (.const c)
  have hQuadKeep := pt_listAppend (hMapPCs leftPCs Prod.snd hh (-1))
    (hMapPCs rightPCs Prod.snd hh (-1))
  have hQuadMove := pt_propIte (pt_unary_eq hh (.const 0))
    (pt_listAppend (hMapPCs leftPCs (fun _ => 0) (.const 0) 1)
      (pt_propIte (pt_unary_lt (.const 1) ((pt_L_H M).comp hnt))
        (hMapPCs leftPCs (fun _ => 1) (.const 1) 1) (.const [])))
    (pt_listAppend (hMapPCs rightPCs (fun x => x.2 - 1) (unary_sub' hh (.const 1)) 1)
      (pt_propIte (pt_unary_lt (unary_add' hh (.const 1)) ((pt_L_H M).comp hnt))
        (hMapPCs leftPCs (fun x => x.2 + 1) (unary_add' hh (.const 1)) 1) (.const [])))
  exact mapWith (par := id)
    (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).H)
    (pt_qpAssign (pt_vHead M hnt (unary_add' ht (.const 1)) hh) (.const 0)
      (pt_listSingleton ((pt_vHead M hnt ht hh).prod (.const (1 : ℚ))))
      (pt_listAppend hQuadKeep hQuadMove))
    .id' (unary_range' ((pt_L_H M).comp (.fst encNT encUnary)))

private theorem pt_stepRegPolys :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => stepRegPolys M (ArithLayout.of M x.1.1 x.1.2) x.2)
      encNTT (encList encQuadPoly) := by
  have hnt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1)
      (encPair encNTT encUnary) encNT := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair encNTT encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2)
      (encPair encNTT encUnary) encUnary := .snd _ _
  have hNonDivKeep : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1.1 x.1.1.2
        ((indexedCode M).filterMap fun p => match p.2 with
          | .const d _ _ | .copy d _ _ | .add d _ _ _ | .sub d _ _ _ | .mul d _ _ _
          | .load d _ | .loadWitness d _ => if d = x.2 then some p.1 else none
          | _ => none).map fun i => ((L.vState x.1.2 i, L.vReg x.1.2 x.2), (-1 : ℚ)))
      (encPair encNTT encUnary) (encList encQuadTerm) := by
    have hfm : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          (indexedCode M).flatMap fun p => match p.2 with
            | .const d _ _ | .copy d _ _ | .add d _ _ _ | .sub d _ _ _ | .mul d _ _ _
            | .load d _ | .loadWitness d _ =>
                if d = x.2 then [((L.vState x.1.2 p.1, L.vReg x.1.2 x.2), (-1 : ℚ))] else []
            | _ => [])
        (encPair encNTT encUnary) (encList encQuadTerm) :=
      flatMapConst (indexedCode M) fun p _ => by
        have hIf (d : ℕ) : ComputableInPolyTime
            (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
              if d = x.2 then
                [(((ArithLayout.of M x.1.1.1 x.1.1.2).vState x.1.2 p.1,
                   (ArithLayout.of M x.1.1.1 x.1.1.2).vReg x.1.2 x.2), (-1 : ℚ))]
              else [])
            (encPair encNTT encUnary) (encList encQuadTerm) :=
          pt_propIte (pt_unary_eq (.const d) hr)
            (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vReg M hnt ht hr)).prod (.const (-1 : ℚ))))
            (.const [])
        cases p.2 with
        | const d _ _ => dsimp only; exact hIf d
        | copy d _ _ => dsimp only; exact hIf d
        | add d _ _ _ => dsimp only; exact hIf d
        | sub d _ _ _ => dsimp only; exact hIf d
        | mul d _ _ _ => dsimp only; exact hIf d
        | load d _ => dsimp only; exact hIf d
        | loadWitness d _ => dsimp only; exact hIf d
        | _ => dsimp only; exact .const []
    refine pt_of_eq hfm fun x => ?_
    rw [list_filterMap_eq_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    cases p.2 <;> simp only [] <;> (try split_ifs) <;> rfl
  have hLinWrite : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1.1 x.1.1.2
        (indexedCode M).filterMap fun p => match p.2 with
          | .const d c _ => if d = x.2 then some (L.vState x.1.2 p.1, c) else none
          | _ => none)
      (encPair encNTT encUnary) (encList encLinTerm) :=
    pt_filterMapConst (indexedCode M) _ fun p _ => by
      cases p.2 with
      | const d c _ =>
        dsimp only
        have h : ComputableInPolyTime
            (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
              if d = x.2 then [((ArithLayout.of M x.1.1.1 x.1.1.2).vState x.1.2 p.1, c)] else [])
            (encPair encNTT encUnary) (encList encLinTerm) :=
          pt_propIte (pt_unary_eq (.const d) hr)
            (pt_listSingleton ((pt_vState M hnt ht (.const p.1)).prod (.const c))) (.const [])
        exact pt_of_eq h fun y => by split_ifs <;> rfl
      | _ => dsimp only; exact .const []
  have hQuadWrite : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1.1 x.1.1.2
        (indexedCode M).flatMap fun p =>
          match p.2 with
          | .copy d s _ => if d = x.2 then [((L.vState x.1.2 p.1, L.vReg x.1.2 s), 1)] else []
          | .add d a b _ =>
              if d = x.2 then
                [((L.vState x.1.2 p.1, L.vReg x.1.2 a), 1),
                 ((L.vState x.1.2 p.1, L.vReg x.1.2 b), 1)]
              else []
          | .sub d a b _ =>
              if d = x.2 then
                [((L.vState x.1.2 p.1, L.vReg x.1.2 a), 1),
                 ((L.vState x.1.2 p.1, L.vReg x.1.2 b), -1)]
              else []
          | .mul d _ _ _ =>
              if d = x.2 then [((L.vState x.1.2 p.1, L.vAux x.1.2 aMulProd), 1)] else []
          | .load d _ =>
              if d = x.2 then [((L.vState x.1.2 p.1, L.vAux x.1.2 aHeadVal), 1)] else []
          | .loadWitness d _ =>
              if d = x.2 then [((L.vState x.1.2 p.1, L.vAux x.1.2 aWitVal), 1)] else []
          | _ => [])
      (encPair encNTT encUnary) (encList encQuadTerm) :=
    flatMapConst (indexedCode M) fun p _ => by
      cases p.2 with
      | copy d s _ =>
        dsimp only
        exact pt_propIte (pt_unary_eq (.const d) hr)
          (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
            (pt_vReg M hnt ht (.const s))).prod (.const (1 : ℚ)))) (.const [])
      | add d a b _ =>
        dsimp only
        exact pt_propIte (pt_unary_eq (.const d) hr)
          (pt_listCons (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vReg M hnt ht (.const a))).prod (.const (1 : ℚ)))
            (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vReg M hnt ht (.const b))).prod (.const (1 : ℚ))))) (.const [])
      | sub d a b _ =>
        dsimp only
        exact pt_propIte (pt_unary_eq (.const d) hr)
          (pt_listCons (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vReg M hnt ht (.const a))).prod (.const (1 : ℚ)))
            (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
              (pt_vReg M hnt ht (.const b))).prod (.const (-1 : ℚ))))) (.const [])
      | mul d _ _ _ =>
        dsimp only
        exact pt_propIte (pt_unary_eq (.const d) hr)
          (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
            (pt_vAux M hnt ht (.const aMulProd))).prod (.const (1 : ℚ)))) (.const [])
      | load d _ =>
        dsimp only
        exact pt_propIte (pt_unary_eq (.const d) hr)
          (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
            (pt_vAux M hnt ht (.const aHeadVal))).prod (.const (1 : ℚ)))) (.const [])
      | loadWitness d _ =>
        dsimp only
        exact pt_propIte (pt_unary_eq (.const d) hr)
          (pt_listSingleton (((pt_vState M hnt ht (.const p.1)).prod
            (pt_vAux M hnt ht (.const aWitVal))).prod (.const (1 : ℚ)))) (.const [])
      | _ => dsimp only; exact .const []
  exact mapWith (par := id) (list := fun _ : (ℕ × ℕ) × ℕ => List.range M.numRegs)
    (pt_qpAssign (pt_vReg M hnt (unary_add' ht (.const 1)) hr) (.const 0)
      (pt_listAppend (pt_listSingleton ((pt_vReg M hnt ht hr).prod (.const (1 : ℚ)))) hLinWrite)
      (pt_listAppend
        (pt_listAppend hNonDivKeep
          (pt_listSingleton (((pt_vDivW M hnt ht hr).prod (pt_vReg M hnt ht hr)).prod
            (.const (-1 : ℚ)))))
        (pt_listAppend hQuadWrite
          (pt_listSingleton (((pt_vDivW M hnt ht hr).prod
            (pt_vAux M hnt ht (.const aDivQuot))).prod (.const (1 : ℚ)))))))
    .id' (.const (List.range M.numRegs))

private theorem pt_stepTapePolys :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => stepTapePolys (ArithLayout.of M x.1.1 x.1.2) x.2)
      encNTT (encList encQuadPoly) := by
  have hnt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1)
      (encPair encNTT encUnary) encNT := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair encNTT encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2)
      (encPair encNTT encUnary) encUnary := .snd _ _
  exact mapWith (par := id)
    (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).W)
    (pt_propIte (pt_unary_lt hj ((pt_L_H M).comp hnt))
      (pt_qpAssign (pt_vTape M hnt (unary_add' ht (.const 1)) hj) (.const 0)
        (pt_listSingleton ((pt_vTape M hnt ht hj).prod (.const (1 : ℚ))))
        (pt_listCons (((pt_vDoSt M hnt ht hj).prod (pt_vTape M hnt ht hj)).prod (.const (-1 : ℚ)))
          (pt_listSingleton (((pt_vDoSt M hnt ht hj).prod
            (pt_vAux M hnt ht (.const aStoreVal))).prod (.const (1 : ℚ))))))
      (pt_qpAssign (pt_vTape M hnt (unary_add' ht (.const 1)) hj) (.const 0)
        (pt_listSingleton ((pt_vTape M hnt ht hj).prod (.const (1 : ℚ)))) (.const [])))
    .id' (unary_range' ((pt_L_W M).comp (.fst encNT encUnary)))

private theorem pt_stepQueryTransPolys :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => stepQueryTransPolys M (ArithLayout.of M x.1.1 x.1.2) x.2)
      encNTT (encList encQuadPoly) := by
  let pushPCs := (indexedCode M).filterMap fun p => match p.2 with
    | .queryPush _ _ => some p.1 | _ => none
  let clearPCs := (indexedCode M).filterMap fun p => match p.2 with
    | .queryClear _ | .queryOracle _ _ => some p.1 | _ => none
  have hnt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1)
      (encPair encNTT encUnary) encNT := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair encNTT encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2)
      (encPair encNTT encUnary) encUnary := .snd _ _
  have hQlen : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        (List.range L.Q).map fun q =>
          let linKeep := [(L.vQlen x.2 q, (1 : ℚ))]
          let quadKeep :=
            (pushPCs.map fun i => ((L.vState x.2 i, L.vQlen x.2 q), (-1 : ℚ))) ++
            (clearPCs.map fun i => ((L.vState x.2 i, L.vQlen x.2 q), (-1 : ℚ)))
          if q = 0 then
            qpAssign (L.vQlen (x.2 + 1) 0) 0
              (linKeep ++ clearPCs.map fun i => (L.vState x.2 i, (1 : ℚ))) quadKeep
          else
            qpAssign (L.vQlen (x.2 + 1) q) 0 linKeep
              (quadKeep ++ pushPCs.map fun i => ((L.vState x.2 i, L.vQlen x.2 (q - 1)), (1 : ℚ))))
      encNTT (encList encQuadPoly) := by
    have hQuadKeep : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
          let L := ArithLayout.of M x.1.1.1 x.1.1.2
          (pushPCs.map fun i => ((L.vState x.1.2 i, L.vQlen x.1.2 x.2), (-1 : ℚ))) ++
          (clearPCs.map fun i => ((L.vState x.1.2 i, L.vQlen x.1.2 x.2), (-1 : ℚ))))
        (encPair encNTT encUnary) (encList encQuadTerm) :=
      pt_listAppend
        (mapConst pushPCs fun i _ =>
          ((pt_vState M hnt ht (.const i)).prod (pt_vQlen M hnt ht hq)).prod (.const (-1 : ℚ)))
        (mapConst clearPCs fun i _ =>
          ((pt_vState M hnt ht (.const i)).prod (pt_vQlen M hnt ht hq)).prod (.const (-1 : ℚ)))
    exact mapWith (par := id)
      (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).Q)
      (pt_propIte (pt_unary_eq hq (.const 0))
        (pt_qpAssign (pt_vQlen M hnt (unary_add' ht (.const 1)) (.const 0)) (.const 0)
          (pt_listAppend (pt_listSingleton ((pt_vQlen M hnt ht hq).prod (.const (1 : ℚ))))
            (mapConst clearPCs fun i _ => (pt_vState M hnt ht (.const i)).prod (.const (1 : ℚ))))
          hQuadKeep)
        (pt_qpAssign (pt_vQlen M hnt (unary_add' ht (.const 1)) hq) (.const 0)
          (pt_listSingleton ((pt_vQlen M hnt ht hq).prod (.const (1 : ℚ))))
          (pt_listAppend hQuadKeep
            (mapConst pushPCs fun i _ =>
              ((pt_vState M hnt ht (.const i)).prod
                (pt_vQlen M hnt ht (unary_sub' hq (.const 1)))).prod (.const (1 : ℚ))))))
      .id' (unary_range' ((pt_L_Q M).comp (.fst encNT encUnary)))
  have hQtape : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let L := ArithLayout.of M x.1.1 x.1.2
        (List.range L.Q).map fun q =>
          qpAssign (L.vQtape (x.2 + 1) q) 0 [(L.vQtape x.2 q, 1)]
            [((L.vDoPu x.2 q, L.vQtape x.2 q), -1), ((L.vDoPu x.2 q, L.vAux x.2 aPushVal), 1)])
      encNTT (encList encQuadPoly) :=
    mapWith (par := id)
      (list := fun x : (ℕ × ℕ) × ℕ => List.range (ArithLayout.of M x.1.1 x.1.2).Q)
      (pt_qpAssign (pt_vQtape M hnt (unary_add' ht (.const 1)) hq) (.const 0)
        (pt_listSingleton ((pt_vQtape M hnt ht hq).prod (.const (1 : ℚ))))
        (pt_listCons (((pt_vDoPu M hnt ht hq).prod (pt_vQtape M hnt ht hq)).prod (.const (-1 : ℚ)))
          (pt_listSingleton (((pt_vDoPu M hnt ht hq).prod
            (pt_vAux M hnt ht (.const aPushVal))).prod (.const (1 : ℚ))))))
      .id' (unary_range' ((pt_L_Q M).comp (.fst encNT encUnary)))
  exact pt_listAppend hQlen hQtape

/-- **Polynomial-time computability of scheduled BSS arithmetization**: for any fixed rational BSS
machine `M` and polynomial step bound `p`, the map `(w, sched) ↦ arithmetizeBSS M w (p(|w|)) sched`
is computable in polynomial time. -/
theorem computableInPolyTime_arithmetizeBSS_sched (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun x : List Bool × List StepQuerySpec => arithmetizeBSS M x.1 (p.eval x.1.length) x.2)
      (encPair encBits (encList encStepQuerySpec)) encQPS := by
  let encIn := encPair encBits (encList encStepQuerySpec)
  have hw : ComputableInPolyTime (fun x : List Bool × List StepQuerySpec => x.1) encIn encBits :=
    .fst _ _
  have hsched : ComputableInPolyTime (fun x : List Bool × List StepQuerySpec => x.2)
      encIn (encList encStepQuerySpec) := .snd _ _
  have hn : ComputableInPolyTime (fun x : List Bool × List StepQuerySpec => x.1.length)
      encIn encUnary := (encoding_length encBits).comp hw
  have hT : ComputableInPolyTime (fun x : List Bool × List StepQuerySpec => p.eval x.1.length)
      encIn encUnary := (unary_eval p).comp hn
  have hnt : ComputableInPolyTime
      (fun x : List Bool × List StepQuerySpec => (x.1.length, p.eval x.1.length))
      encIn encNT := hn.prod hT
  have hSteps : ComputableInPolyTime
      (fun x : List Bool × List StepQuerySpec =>
        (List.range (p.eval x.1.length)).flatMap fun t =>
          stepPolys M (ArithLayout.of M x.1.length (p.eval x.1.length)) x.2 t)
      encIn (encList encQuadPoly) := by
    let encInT := encPair encIn encUnary
    have hnt' : ComputableInPolyTime (fun y : (List Bool × List StepQuerySpec) × ℕ =>
        (y.1.1.length, p.eval y.1.1.length)) encInT encNT := hnt.comp (fst _ _)
    have ht' : ComputableInPolyTime (fun y : (List Bool × List StepQuerySpec) × ℕ => y.2)
        encInT encUnary := snd _ _
    have hntt' : ComputableInPolyTime (fun y : (List Bool × List StepQuerySpec) × ℕ =>
        ((y.1.1.length, p.eval y.1.1.length), y.2)) encInT encNTT := hnt'.prod ht'
    have hspec' : ComputableInPolyTime (fun y : (List Bool × List StepQuerySpec) × ℕ =>
        y.1.2.getD y.2 (.nonBit 0)) encInT encStepQuerySpec :=
      listGetDWithInput (hsched.comp (fst _ _)) ht' (.nonBit 0)
    have hntts' := hntt'.prod hspec'
    have hStepBody : ComputableInPolyTime
        (fun y : (List Bool × List StepQuerySpec) × ℕ =>
          stepPolys M (ArithLayout.of M y.1.1.length (p.eval y.1.1.length)) y.1.2 y.2)
        encInT (encList encQuadPoly) :=
      pt_of_eq
        (pt_listAppend
          (pt_listAppend
            (pt_listAppend
              (pt_listAppend
                (pt_listAppend
                  (pt_listAppend ((pt_stepAuxPolys M).comp hntt')
                    ((pt_stepOraclePolys M).comp hntts'))
                  ((pt_stepStatePolys M).comp hntts'))
                ((pt_stepHeadPolys M).comp hntt'))
              ((pt_stepRegPolys M).comp hntt'))
            ((pt_stepTapePolys M).comp hntt'))
          ((pt_stepQueryTransPolys M).comp hntt'))
        fun _ => rfl
    exact flatMapWithInput (unary_range' hT) hStepBody
  have hAcc : ComputableInPolyTime
      (fun x : List Bool × List StepQuerySpec =>
        [qpConst ((ArithLayout.of M x.1.length (p.eval x.1.length)).vState
          (p.eval x.1.length) ((ArithLayout.of M x.1.length (p.eval x.1.length)).C + 1)) 1])
      encIn (encList encQuadPoly) :=
    pt_listSingleton (pt_qpConst (pt_vState M hnt hT (.const (M.code.length + 1))) (.const 1))
  have hInput : ComputableInPolyTime
      (fun x : List Bool × List StepQuerySpec =>
        (List.range x.1.length).map fun i =>
          qpConst ((ArithLayout.of M x.1.length (p.eval x.1.length)).vTape 0 (i + 1))
            (if x.1.getD i false then 1 else 0))
      encIn (encList encQuadPoly) :=
    mapWith (par := id) (list := fun x : List Bool × List StepQuerySpec => List.range x.1.length)
      (pt_qpConst
        (pt_vTape M (hnt.comp (fst encIn encUnary)) (.const 0)
          (unary_add' (snd encIn encUnary) (.const 1)))
        (ComputableInPolyTime.ite'
          (bitsGetDWithInput (hw.comp (fst encIn encUnary)) (snd encIn encUnary) false)
          (.const (1 : ℚ)) (.const (0 : ℚ))))
      .id' (unary_range' hn)
  exact pt_of_eq
    (pt_mkQPS ((pt_L_numVars M).comp hnt)
      (pt_listAppend (pt_listAppend (pt_listAppend ((pt_initPolys M).comp hnt) hSteps) hAcc)
        hInput))
    fun _ => rfl

/-- **Polynomial-time computability of oracle-free BSS arithmetization** (encoding directly into
`QPS⁰` bitstrings). -/
theorem computableInPolyTime_arithmetizeBSS (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun w : List Bool => encQPS (arithmetizeBSS M w (p.eval w.length) []))
      encBits encBits :=
  pt_of_eq (encoding_comp (pt_of_eq ((computableInPolyTime_arithmetizeBSS_sched M p).comp
    (ComputableInPolyTime.id'.prod (.const ([] : List StepQuerySpec)))) fun _ => rfl))
    fun _ => rfl

end ArithPolyTime

/-- **Forward direction of Theorem 1**: `BP(NP_R^0) ⊆ ∃ℝ`. -/
theorem BP_NPR0_subset_ExistsR : BP_NPR0 ⊆ ExistsR := by
  rintro L ⟨M, hfree, p, hM⟩
  rw [mem_ExistsR_iff]
  refine ⟨fun w => encQPS (arithmetizeBSS M w (p.eval w.length) []),
    computableInPolyTime_arithmetizeBSS M p, fun w => ?_⟩
  rw [encQPS_mem_QPS0_iff, isSolvable_arithmetizeBSS_oracleFree_iff hfree, hM w]

end Papers.arxiv_2502_00680
