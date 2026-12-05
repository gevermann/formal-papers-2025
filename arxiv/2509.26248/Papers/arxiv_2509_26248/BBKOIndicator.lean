module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.ConnectedComponents
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# BBKO21 Indicator-Structure Reduction (`PMC_n(Pol(A, B)) ≤_p PCSP(A, B)`)

This module proves the Barto–Bulín–Krokhin–Opršal (2021) polynomial-time reduction from the
Promise Minor Condition problem (`GeneralPMC_n(Pol(A, B))` and `PMC_n(Pol(A, B))`) to `PCSP(A, B)`
for every finite nonempty template `(A, B)` over a finite nonempty signature, without requiring an
equality relation in the signature.

## Main results

- `polyTimeReducible_generalPMC_pcsp`: `GeneralPMC n (Pol T.left T.right) ≤_p PCSP T`.
- `polyTimeReducible_pmc_pcsp`: `PMC n (Pol T.left T.right) ≤_p PCSP T` (BBKO21 Theorem 3.1 /
  used in §2 of `arXiv:2509.26248`).
- `nonempty_rel_of_layeredChoiceCondition`, `nonempty_rel_of_randomTwoToOneCondition`: any template
  whose polymorphism minion satisfies the layered or random 2-to-1 choice condition has a nonempty
  relational signature.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private lemma getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ### Executable well-formedness, symbol bounds, and arity lookup -/

private def isWellFormedGeneralBool (n : ℕ) (mc : MinorCondition n) : Bool :=
  mc.all (fun e ↦
    decide (0 < e.lhsAr) && decide (e.lhsAr ≤ n) &&
    decide (0 < e.rhsAr) && decide (e.rhsAr ≤ n) &&
    decide (e.mapList.length = e.lhsAr) &&
    e.mapList.all (fun y ↦ decide (y < e.rhsAr))) &&
  mc.all (fun e₁ ↦ mc.all (fun e₂ ↦
    (!(e₁.lhs == e₂.lhs) || (e₁.lhsAr == e₂.lhsAr)) &&
    (!(e₁.rhs == e₂.rhs) || (e₁.rhsAr == e₂.rhsAr)) &&
    (!(e₁.lhs == e₂.rhs) || (e₁.lhsAr == e₂.rhsAr))))

private theorem isWellFormedGeneralBool_eq_true_iff (n : ℕ) (mc : MinorCondition n) :
    isWellFormedGeneralBool n mc = true ↔ GeneralMinorCondition.WellFormed mc := by
  simp only [isWellFormedGeneralBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    generalMinorCondition_wellFormed_iff, minorIdentity_wellFormed_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
    · obtain ⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h1 e he
      exact ⟨h11, h12, h13, h14, h15, h16⟩
    · obtain ⟨⟨h21, h22⟩, h23⟩ := h2 e₁ he₁ e₂ he₂
      refine ⟨fun h ↦ h21.resolve_left (not_not.2 h),
        fun h ↦ h22.resolve_left (not_not.2 h),
        fun h ↦ h23.resolve_left (not_not.2 h)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
    · obtain ⟨h11, h12, h13, h14, h15, h16⟩ := h1 e he
      exact ⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
    · obtain ⟨h21, h22, h23⟩ := h2 e₁ he₁ e₂ he₂
      refine ⟨⟨by by_cases h : e₁.lhs = e₂.lhs <;> [exact Or.inr (h21 h); exact Or.inl h],
        by by_cases h : e₁.rhs = e₂.rhs <;> [exact Or.inr (h22 h); exact Or.inl h]⟩,
        by by_cases h : e₁.lhs = e₂.rhs <;> [exact Or.inr (h23 h); exact Or.inl h]⟩

private theorem polyTime_isWellFormedGeneralBool (n : ℕ) :
    ComputableInPolyTime (isWellFormedGeneralBool n) (encMinorCondition n) encBool := by
  rw [encMinorCondition_eq]
  let encId := encMinorIdentity n
  have h1 : ComputableInPolyTime
      (fun e : MinorIdentity n ↦
        decide (0 < e.lhsAr) && decide (e.lhsAr ≤ n) &&
        decide (0 < e.rhsAr) && decide (e.rhsAr ≤ n) &&
        decide (e.mapList.length = e.lhsAr) &&
        e.mapList.all (fun y ↦ decide (y < e.rhsAr)))
      encId encBool := by
    have hlhsAr := polyTime_minorId_lhsAr (n := n) ComputableInPolyTime.id'
    have hrhsAr := polyTime_minorId_rhsAr (n := n) ComputableInPolyTime.id'
    have hmap := polyTime_minorId_mapList (n := n) ComputableInPolyTime.id'
    have hall : ComputableInPolyTime
        (fun e : MinorIdentity n ↦ e.mapList.all (fun y ↦ decide (y < e.rhsAr)))
        encId encBool :=
      ComputableInPolyTime.allWith
        (test := fun p : ℕ × ℕ ↦ decide (p.2 < p.1)) (by fun_prop) hrhsAr hmap
    have hb1 : ComputableInPolyTime (fun e : MinorIdentity n ↦ decide (0 < e.lhsAr))
        encId encBool := by fun_prop
    have hb2 : ComputableInPolyTime (fun e : MinorIdentity n ↦ decide (e.lhsAr ≤ n))
        encId encBool := by fun_prop
    have hb3 : ComputableInPolyTime (fun e : MinorIdentity n ↦ decide (0 < e.rhsAr))
        encId encBool := by fun_prop
    have hb4 : ComputableInPolyTime (fun e : MinorIdentity n ↦ decide (e.rhsAr ≤ n))
        encId encBool := by fun_prop
    have hb5 : ComputableInPolyTime (fun e : MinorIdentity n ↦ decide (e.mapList.length = e.lhsAr))
        encId encBool := by fun_prop
    fun_prop
  have hpair : ComputableInPolyTime
      (fun p : MinorIdentity n × MinorIdentity n ↦
        (!(p.1.lhs == p.2.lhs) || (p.1.lhsAr == p.2.lhsAr)) &&
        (!(p.1.rhs == p.2.rhs) || (p.1.rhsAr == p.2.rhsAr)) &&
        (!(p.1.lhs == p.2.rhs) || (p.1.lhsAr == p.2.rhsAr)))
      (encPair encId encId) encBool := by
    have hf := ComputableInPolyTime.fst encId encId
    have hs := ComputableInPolyTime.snd encId encId
    have h1l := polyTime_minorId_lhs hf
    have h2l := polyTime_minorId_lhs hs
    have h1r := polyTime_minorId_rhs hf
    have h2r := polyTime_minorId_rhs hs
    have h1la := polyTime_minorId_lhsAr hf
    have h2la := polyTime_minorId_lhsAr hs
    have h1ra := polyTime_minorId_rhsAr hf
    have h2ra := polyTime_minorId_rhsAr hs
    have hll := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (h1l.unary_beq h2l)) (h1la.unary_beq h2la)
    have hrr := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (h1r.unary_beq h2r)) (h1ra.unary_beq h2ra)
    have hlr := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (h1l.unary_beq h2r)) (h1la.unary_beq h2ra)
    fun_prop
  have hall1 : ComputableInPolyTime
      (fun mc : MinorCondition n ↦ mc.all (fun e ↦
        decide (0 < e.lhsAr) && decide (e.lhsAr ≤ n) &&
        decide (0 < e.rhsAr) && decide (e.rhsAr ≤ n) &&
        decide (e.mapList.length = e.lhsAr) &&
        e.mapList.all (fun y ↦ decide (y < e.rhsAr))))
      (encList encId) encBool :=
    ComputableInPolyTime.allWith (h1.comp (ComputableInPolyTime.snd encBool encId))
      (ComputableInPolyTime.const true) ComputableInPolyTime.id'
  have hall_inner : ComputableInPolyTime
      (fun p : MinorCondition n × MinorIdentity n ↦
        p.1.all (fun e₂ ↦
          (!(p.2.lhs == e₂.lhs) || (p.2.lhsAr == e₂.lhsAr)) &&
          (!(p.2.rhs == e₂.rhs) || (p.2.rhsAr == e₂.rhsAr)) &&
          (!(p.2.lhs == e₂.rhs) || (p.2.lhsAr == e₂.rhsAr))))
      (encPair (encList encId) encId) encBool :=
    ComputableInPolyTime.allWith hpair (ComputableInPolyTime.snd (encList encId) encId)
      (ComputableInPolyTime.fst (encList encId) encId)
  have hall2 : ComputableInPolyTime
      (fun mc : MinorCondition n ↦ mc.all (fun e₁ ↦ mc.all (fun e₂ ↦
        (!(e₁.lhs == e₂.lhs) || (e₁.lhsAr == e₂.lhsAr)) &&
        (!(e₁.rhs == e₂.rhs) || (e₁.rhsAr == e₂.rhsAr)) &&
        (!(e₁.lhs == e₂.rhs) || (e₁.lhsAr == e₂.rhsAr)))))
      (encList encId) encBool :=
    ComputableInPolyTime.allWith hall_inner ComputableInPolyTime.id' ComputableInPolyTime.id'
  unfold isWellFormedGeneralBool
  fun_prop

private def symBound {n : ℕ} (mc : MinorCondition n) : ℕ :=
  mc.foldl (fun acc e ↦ max acc (max (e.lhs + 1) (e.rhs + 1))) 0

private theorem lt_symBound_of_mem {n : ℕ} {mc : MinorCondition n} {e : MinorIdentity n}
    (he : e ∈ mc) : e.lhs < symBound mc ∧ e.rhs < symBound mc := by
  have haux : ∀ (l : List (MinorIdentity n)) (init : ℕ),
      init ≤ l.foldl (fun acc e' ↦ max acc (max (e'.lhs + 1) (e'.rhs + 1))) init ∧
      ∀ e' ∈ l,
        e'.lhs + 1 ≤ l.foldl (fun acc e'' ↦ max acc (max (e''.lhs + 1) (e''.rhs + 1))) init ∧
        e'.rhs + 1 ≤ l.foldl (fun acc e'' ↦ max acc (max (e''.lhs + 1) (e''.rhs + 1))) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons a ls ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (max (a.lhs + 1) (a.rhs + 1)))
      refine ⟨(le_max_left _ _).trans h1, fun e' he' ↦ ?_⟩
      rcases List.mem_cons.1 he' with rfl | hmem
      · exact ⟨((le_max_left _ _).trans (le_max_right _ _)).trans h1,
          ((le_max_right _ _).trans (le_max_right _ _)).trans h1⟩
      · exact h2 e' hmem
  have h := (haux mc 0).2 e he
  unfold symBound
  omega

private theorem polyTime_symBound (n : ℕ) :
    ComputableInPolyTime (symBound (n := n)) (encMinorCondition n) encUnary := by
  rw [encMinorCondition_eq]
  have hstep : ComputableInPolyTime
      (fun p : ℕ × MinorIdentity n ↦ max p.1 (max (p.2.lhs + 1) (p.2.rhs + 1)))
      (encPair encUnary (encMinorIdentity n)) encUnary := by
    have hl := polyTime_minorId_lhs (ComputableInPolyTime.snd encUnary (encMinorIdentity n))
    have hr := polyTime_minorId_rhs (ComputableInPolyTime.snd encUnary (encMinorIdentity n))
    have hl1 := ComputableInPolyTime.unary_add' hl (ComputableInPolyTime.const 1)
    have hr1 := ComputableInPolyTime.unary_add' hr (ComputableInPolyTime.const 1)
    have hlr := ComputableInPolyTime.unary_max.comp (hl1.prod hr1)
    exact ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.fst _ _).prod hlr)
  refine (ComputableInPolyTime.foldl_spec
    (encIn := encList (encMinorIdentity n)) (encA := encMinorIdentity n) (encB := encUnary)
    (list := id) (init := fun _ ↦ 0)
    (step := fun acc e ↦ max acc (max (e.lhs + 1) (e.rhs + 1)))
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
    (fun mc _ acc ↦ acc ≤ (encList (encMinorIdentity n) mc).length + 1)
    (fun _ ↦ by omega)
    (fun mc _ acc e hpref hacc ↦ ?_)
    (size := fun mc ↦ (encList (encMinorIdentity n) mc).length + 1)
    (PolyBounded.self.add (PolyBounded.const 1))
    (fun mc _ acc _ hle ↦ by simpa using hle)).1
  have he_mem : e ∈ mc := hpref.subset (by simp)
  have he_len : (encMinorIdentity n e).length ≤ (encList (encMinorIdentity n) mc).length :=
    (inferInstance : SizedListEncoding (encMinorIdentity n)
      (encList (encMinorIdentity n))).length_elem_le mc e he_mem
  have he_eq := encMinorIdentity_apply n e
  have hl_le : e.lhs ≤ (encMinorIdentity n e).length := by
    rw [he_eq]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hr_le : e.rhs ≤ (encMinorIdentity n e).length := by
    rw [he_eq]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  omega

private def arOf {n : ℕ} (mc : MinorCondition n) (s : ℕ) : ℕ :=
  match mc.find? (fun e ↦ (e.lhs == s) || (e.rhs == s)) with
  | some e => if e.lhs == s then e.lhsAr else e.rhsAr
  | none => 1

private theorem arOf_lhs {n : ℕ} {mc : MinorCondition n}
    (hwf : GeneralMinorCondition.WellFormed mc) {e : MinorIdentity n} (he : e ∈ mc) :
    arOf mc e.lhs = e.lhsAr := by
  rw [generalMinorCondition_wellFormed_iff] at hwf
  unfold arOf
  cases hfind : mc.find? (fun e' ↦ (e'.lhs == e.lhs) || (e'.rhs == e.lhs)) with
  | none =>
    have h := List.find?_eq_none.1 hfind e he
    simp at h
  | some e' =>
    have he'_mem : e' ∈ mc := List.mem_of_find?_eq_some hfind
    have he'_pred := List.find?_some hfind
    simp only [Bool.or_eq_true, beq_iff_eq] at he'_pred
    by_cases h1 : e'.lhs = e.lhs
    · simp only [h1, beq_self_eq_true, ite_true]
      exact (hwf.2 e' he'_mem e he).1 h1
    · simp only [beq_eq_false_iff_ne.2 h1, Bool.false_eq_true, ite_false]
      have h2 : e'.rhs = e.lhs := he'_pred.resolve_left h1
      exact ((hwf.2 e he e' he'_mem).2.2 h2.symm).symm

private theorem arOf_rhs {n : ℕ} {mc : MinorCondition n}
    (hwf : GeneralMinorCondition.WellFormed mc) {e : MinorIdentity n} (he : e ∈ mc) :
    arOf mc e.rhs = e.rhsAr := by
  rw [generalMinorCondition_wellFormed_iff] at hwf
  unfold arOf
  cases hfind : mc.find? (fun e' ↦ (e'.lhs == e.rhs) || (e'.rhs == e.rhs)) with
  | none =>
    have h := List.find?_eq_none.1 hfind e he
    simp at h
  | some e' =>
    have he'_mem : e' ∈ mc := List.mem_of_find?_eq_some hfind
    have he'_pred := List.find?_some hfind
    simp only [Bool.or_eq_true, beq_iff_eq] at he'_pred
    by_cases h1 : e'.lhs = e.rhs
    · simp only [h1, beq_self_eq_true, ite_true]
      exact (hwf.2 e' he'_mem e he).2.2 h1
    · simp only [beq_eq_false_iff_ne.2 h1, Bool.false_eq_true, ite_false]
      have h2 : e'.rhs = e.rhs := he'_pred.resolve_left h1
      exact (hwf.2 e' he'_mem e he).2.1 h2

private theorem polyTime_arOf (n : ℕ) :
    ComputableInPolyTime (fun p : MinorCondition n × ℕ ↦ arOf p.1 p.2)
      (encPair (encMinorCondition n) encUnary) encUnary := by
  rw [encMinorCondition_eq]
  let encP := encPair (encList (encMinorIdentity n)) encUnary
  have hfind : ComputableInPolyTime
      (fun p : MinorCondition n × ℕ ↦ p.1.find? (fun e ↦ (e.lhs == p.2) || (e.rhs == p.2)))
      encP (encOption (encMinorIdentity n)) := by
    refine ComputableInPolyTime.findWith
      (test := fun q : ℕ × MinorIdentity n ↦ (q.2.lhs == q.1) || (q.2.rhs == q.1))
      ?_ (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    have hl := polyTime_minorId_lhs (ComputableInPolyTime.snd encUnary (encMinorIdentity n))
    have hr := polyTime_minorId_rhs (ComputableInPolyTime.snd encUnary (encMinorIdentity n))
    exact ComputableInPolyTime.bool_or'
      (hl.unary_beq (ComputableInPolyTime.fst _ _))
      (hr.unary_beq (ComputableInPolyTime.fst _ _))
  let dflt : MinorIdentity n := ⟨0, 0, 1, 1, []⟩
  have heq : (fun p : MinorCondition n × ℕ ↦ arOf p.1 p.2) = fun p ↦
      let opt := p.1.find? (fun e ↦ (e.lhs == p.2) || (e.rhs == p.2))
      if opt.isSome then
        let e := opt.getD dflt
        if e.lhs == p.2 then e.lhsAr else e.rhsAr
      else 1 := by
    funext ⟨mc, s⟩
    unfold arOf
    cases mc.find? (fun e ↦ (e.lhs == s) || (e.rhs == s)) <;> rfl
  rw [heq]
  have hget : ComputableInPolyTime
      (fun p : MinorCondition n × ℕ ↦
        (p.1.find? (fun e ↦ (e.lhs == p.2) || (e.rhs == p.2))).getD dflt)
      encP (encMinorIdentity n) :=
    ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const dflt)
  have hisSome : ComputableInPolyTime
      (fun p : MinorCondition n × ℕ ↦
        (p.1.find? (fun e ↦ (e.lhs == p.2) || (e.rhs == p.2))).isSome)
      encP encBool :=
    ComputableInPolyTime.optionIsSome hfind
  have hcond : ComputableInPolyTime
      (fun p : MinorCondition n × ℕ ↦
        ((p.1.find? (fun e ↦ (e.lhs == p.2) || (e.rhs == p.2))).getD dflt).lhs == p.2)
      encP encBool :=
    (polyTime_minorId_lhs hget).unary_beq (ComputableInPolyTime.snd _ _)
  exact hisSome.ite'
    (hcond.ite' (polyTime_minorId_lhsAr hget) (polyTime_minorId_rhsAr hget))
    (ComputableInPolyTime.const 1)

/-! ### Tuple padding, pullback, and finite-table packing -/

private def padTuple {A : Type*} {n m : ℕ} (a₀ : A) (x : Fin m → A) : Fin n → A :=
  fun i ↦ if h : i.1 < m then x ⟨i.1, h⟩ else a₀

private def truncTuple {A : Type*} {n : ℕ} (a₀ : A) (m : ℕ) (y : Fin n → A) : Fin n → A :=
  fun i ↦ if i.1 < m then y i else a₀

private def pullTuple {A : Type*} {n : ℕ} (a₀ : A) (m₁ : ℕ) (mapList : List ℕ)
    (y : Fin n → A) : Fin n → A :=
  fun i ↦
    if i.1 < m₁ then
      let idx := mapList.getD i.1 0
      if h : idx < n then y ⟨idx, h⟩ else a₀
    else a₀

private theorem pullTuple_eq_padTuple {A : Type*} {n : ℕ} (a₀ : A) {e : MinorIdentity n}
    (hwf : e.WellFormed) (y : Fin e.rhsAr → A) :
    pullTuple a₀ e.lhsAr e.mapList (padTuple (n := n) a₀ y) =
      padTuple (n := n) a₀ (y ∘ e.toMap hwf) := by
  funext i
  unfold pullTuple padTuple
  by_cases hi : i.1 < e.lhsAr
  · have hidx_eq : e.mapList.getD i.1 0 = (e.toMap hwf ⟨i.1, hi⟩).1 := by
      rw [minorIdentity_toMap_val, getD_of_lt _ _ _ (hwf.2.2.2.2.1.symm ▸ hi)]
    have hlt_rhs : (e.toMap hwf ⟨i.1, hi⟩).1 < e.rhsAr := (e.toMap hwf ⟨i.1, hi⟩).2
    have hlt_n : (e.toMap hwf ⟨i.1, hi⟩).1 < n := lt_of_lt_of_le hlt_rhs hwf.2.2.2.1
    simp only [hi, dite_true, ite_true, hidx_eq, hlt_n, hlt_rhs, Function.comp_apply]
  · simp only [hi, dite_false, ite_false]

private theorem truncTuple_padTuple {A : Type*} {n m : ℕ} (a₀ : A) (y : Fin m → A) :
    truncTuple a₀ m (padTuple (n := n) a₀ y) = padTuple (n := n) a₀ y := by
  funext i
  unfold truncTuple padTuple
  by_cases hi : i.1 < m <;> simp [hi]

private def packPullKey (n : ℕ) (m : ℕ) (mapList : List ℕ) : ℕ :=
  min m (n + 1) + (n + 2) *
    ((List.finRange n).foldl (fun acc i ↦ acc + min (mapList.getD i.1 0) n * (n + 1) ^ i.1) 0)

private theorem packPullKey_sum_lt (n : ℕ) (mapList : List ℕ) (k : ℕ) :
    ((List.finRange k).foldl
      (fun acc (i : Fin k) ↦ acc + min (mapList.getD i.1 0) n * (n + 1) ^ i.1) 0) <
      (n + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmap : ((List.finRange k).map Fin.castSucc).foldl
        (fun acc (i : Fin (k + 1)) ↦ acc + min (mapList.getD i.1 0) n * (n + 1) ^ i.1) 0 =
        (List.finRange k).foldl
        (fun acc (i : Fin k) ↦ acc + min (mapList.getD i.1 0) n * (n + 1) ^ i.1) 0 := by
      rw [List.foldl_map]; rfl
    rw [hmap]
    have h2 := Nat.mul_le_mul_right ((n + 1) ^ k) (Nat.min_le_right (mapList.getD k 0) n)
    simp only [Fin.val_last]
    calc _ + min (mapList.getD k 0) n * (n + 1) ^ k
        < (n + 1) ^ k + n * (n + 1) ^ k := by omega
      _ = (n + 1) ^ (k + 1) := by ring

private theorem packPullKey_lt (n : ℕ) (m : ℕ) (mapList : List ℕ) :
    packPullKey n m mapList < (n + 2) * (n + 1) ^ n := by
  have h1 := packPullKey_sum_lt n mapList n
  have h2 : min m (n + 1) < n + 2 := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  unfold packPullKey
  have h3 : ((List.finRange n).foldl
      (fun acc i ↦ acc + min (mapList.getD i.1 0) n * (n + 1) ^ i.1) 0) + 1 ≤ (n + 1) ^ n := h1
  nlinarith

private theorem packPullKey_div_mod (n : ℕ) (m : ℕ) (mapList : List ℕ) :
    packPullKey n m mapList % (n + 2) = min m (n + 1) ∧
    ∀ i : Fin n, (packPullKey n m mapList / (n + 2) / (n + 1) ^ i.1) % (n + 1) =
      min (mapList.getD i.1 0) n := by
  let S := (List.finRange n).foldl
    (fun acc i ↦ acc + min (mapList.getD i.1 0) n * (n + 1) ^ i.1) 0
  have hm : min m (n + 1) < n + 2 := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hmod : packPullKey n m mapList % (n + 2) = min m (n + 1) := by
    unfold packPullKey
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  have hdiv : packPullKey n m mapList / (n + 2) = S := by
    unfold packPullKey
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < n + 2), Nat.div_eq_of_lt hm, Nat.zero_add]
  refine ⟨hmod, fun i ↦ ?_⟩
  rw [hdiv]
  have hdigit : ∀ (k : ℕ) (j : Fin k),
      (((List.finRange k).foldl
        (fun acc (r : Fin k) ↦ acc + min (mapList.getD r.1 0) n * (n + 1) ^ r.1) 0) /
          (n + 1) ^ j.1) % (n + 1) = min (mapList.getD j.1 0) n := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmap : ((List.finRange k).map Fin.castSucc).foldl
          (fun acc (r : Fin (k + 1)) ↦ acc + min (mapList.getD r.1 0) n * (n + 1) ^ r.1) 0 =
          (List.finRange k).foldl
          (fun acc (r : Fin k) ↦ acc + min (mapList.getD r.1 0) n * (n + 1) ^ r.1) 0 := by
        rw [List.foldl_map]; rfl
      rw [hmap]
      set Sk := (List.finRange k).foldl
        (fun acc (r : Fin k) ↦ acc + min (mapList.getD r.1 0) n * (n + 1) ^ r.1) 0
      have hSk_lt : Sk < (n + 1) ^ k := packPullKey_sum_lt n mapList k
      simp only [Fin.val_last]
      by_cases hj : j.1 < k
      · have hpow : (n + 1) ^ k = (n + 1) ^ j.1 * ((n + 1) * (n + 1) ^ (k - 1 - j.1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (min (mapList.getD k 0) n), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity : 0 < (n + 1) ^ j.1)]
        have hmul_mod : min (mapList.getD k 0) n * ((n + 1) * (n + 1) ^ (k - 1 - j.1)) =
            (n + 1) * (min (mapList.getD k 0) n * (n + 1) ^ (k - 1 - j.1)) := by ring
        rw [hmul_mod, Nat.add_mul_mod_self_left]
        exact ih ⟨j.1, hj⟩
      · have hjk : j.1 = k := by omega
        rw [hjk, Nat.add_mul_div_right _ _ (by positivity : 0 < (n + 1) ^ k),
          Nat.div_eq_of_lt hSk_lt, Nat.zero_add,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.min_le_right _ _) (by omega))]
  exact hdigit n i

private theorem polyTime_packPullKey (n : ℕ) :
    ComputableInPolyTime (fun e : MinorIdentity n ↦ packPullKey n e.lhsAr e.mapList)
      (encMinorIdentity n) encUnary := by
  have hm : ComputableInPolyTime (fun e : MinorIdentity n ↦ min e.lhsAr (n + 1))
      (encMinorIdentity n) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((polyTime_minorId_lhsAr ComputableInPolyTime.id').prod
        (ComputableInPolyTime.const (n + 1)))
  have haux : ∀ (l' : List (Fin n)) (init : MinorIdentity n → ℕ),
      ComputableInPolyTime init (encMinorIdentity n) encUnary →
      ComputableInPolyTime
        (fun e : MinorIdentity n ↦
          l'.foldl (fun acc i ↦ acc + min (e.mapList.getD i.1 0) n * (n + 1) ^ i.1) (init e))
        (encMinorIdentity n) encUnary := by
    intro l'
    induction l' with
    | nil => intro init hi; exact hi
    | cons i ls ih =>
      intro init hi
      refine ih (fun e ↦ init e + min (e.mapList.getD i.1 0) n * (n + 1) ^ i.1) ?_
      have hget : ComputableInPolyTime (fun e : MinorIdentity n ↦ e.mapList.getD i.1 0)
          (encMinorIdentity n) encUnary :=
        ComputableInPolyTime.listGetDWithInput
          (polyTime_minorId_mapList ComputableInPolyTime.id')
          (ComputableInPolyTime.const i.1) 0
      have hmin : ComputableInPolyTime (fun e : MinorIdentity n ↦ min (e.mapList.getD i.1 0) n)
          (encMinorIdentity n) encUnary :=
        ComputableInPolyTime.unary_min.comp (hget.prod (ComputableInPolyTime.const n))
      exact ComputableInPolyTime.unary_add' hi
        (ComputableInPolyTime.unary_mul' hmin (ComputableInPolyTime.const ((n + 1) ^ i.1)))
  unfold packPullKey
  exact ComputableInPolyTime.unary_add' hm
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (n + 2))
      (haux (List.finRange n) (fun _ ↦ 0) (ComputableInPolyTime.const 0)))

/-! ### Indicator-structure reduction (`GeneralPMC ≤_p PCSP`) -/

private noncomputable def bbkoEdges {A : Type} [Fintype A] [Nonempty A] (n : ℕ)
    (mc : MinorCondition n) : List (ℕ × ℕ) :=
  let a₀ : A := Classical.arbitrary A
  let eFin := Fintype.equivFin (Fin n → A)
  let C := Fintype.card (Fin n → A)
  let allTuples := (Finset.univ : Finset (Fin n → A)).toList
  mc.flatMap fun e ↦
    allTuples.map fun y ↦
      (e.lhs * C + (eFin (pullTuple a₀ e.lhsAr e.mapList y)).1,
       e.rhs * C + (eFin (truncTuple a₀ e.rhsAr y)).1)

private noncomputable def bbkoConstraints {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Fintype A] [Nonempty A] [Fintype Rel] (n : ℕ) (T : PCSPTemplate Rel arity A B)
    (mc : MinorCondition n) : CSP Rel ℕ :=
  let a₀ : A := Classical.arbitrary A
  let eFin := Fintype.equivFin (Fin n → A)
  let C := Fintype.card (Fin n → A)
  let S := symBound mc
  let reps := computeReps (S * C) (bbkoEdges (A := A) n mc)
  let allRels := (Finset.univ : Finset Rel).toList
  (List.range S).flatMap fun s ↦
    let m := arOf mc s
    allRels.flatMap fun r ↦
      let allMats := (Finset.univ : Finset (Fin n → Fin (arity r) → A)).toList
      (allMats.filter fun M ↦
        @decide (∀ j : Fin n, j.1 < m → M j ∈ T.left.rel r) (Classical.propDecidable _)).map
        fun M ↦
          (⟨r, (List.finRange (arity r)).map fun i ↦
            reps.getD (s * C + (eFin (truncTuple a₀ m (fun j ↦ M j i))).1) 0⟩ :
            Constraint Rel ℕ)

private theorem bbkoEdges_bd {A : Type} [Fintype A] [Nonempty A] (n : ℕ)
    (mc : MinorCondition n) :
    ∀ p ∈ bbkoEdges (A := A) n mc,
      p.1 < symBound mc * Fintype.card (Fin n → A) ∧
      p.2 < symBound mc * Fintype.card (Fin n → A) := by
  intro p hp
  simp only [bbkoEdges, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨e, he, y, _, rfl⟩
  obtain ⟨hl, hr⟩ := lt_symBound_of_mem he
  set C := Fintype.card (Fin n → A)
  have h1 :
      (Fintype.equivFin (Fin n → A)
        (pullTuple (Classical.arbitrary A) e.lhsAr e.mapList y)).1 < C :=
    (Fintype.equivFin (Fin n → A) _).2
  have h2 : (Fintype.equivFin (Fin n → A) (truncTuple (Classical.arbitrary A) e.rhsAr y)).1 <
      C := (Fintype.equivFin (Fin n → A) _).2
  have hm1 : (e.lhs + 1) * C ≤ symBound mc * C := Nat.mul_le_mul_right C hl
  have hm2 : (e.rhs + 1) * C ≤ symBound mc * C := Nat.mul_le_mul_right C hr
  exact ⟨by nlinarith, by nlinarith⟩

private theorem polyTime_bbkoEdges {A : Type} [Fintype A] [Nonempty A] (n : ℕ) :
    ComputableInPolyTime (bbkoEdges (A := A) n) (encMinorCondition n)
      (encList (encPair encUnary encUnary)) := by
  rw [encMinorCondition_eq]
  let a₀ : A := Classical.arbitrary A
  let eFin := Fintype.equivFin (Fin n → A)
  let C := Fintype.card (Fin n → A)
  let allTuples := (Finset.univ : Finset (Fin n → A)).toList
  have hinner : ComputableInPolyTime
      (fun e : MinorIdentity n ↦ allTuples.map fun y ↦
        (e.lhs * C + (eFin (pullTuple a₀ e.lhsAr e.mapList y)).1,
         e.rhs * C + (eFin (truncTuple a₀ e.rhsAr y)).1))
      (encMinorIdentity n) (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.mapConst allTuples fun y _ ↦ ?_
    let pullTbl : List ℕ :=
      (List.range ((n + 2) * (n + 1) ^ n)).map fun k ↦
        let m := k % (n + 2)
        let q := k / (n + 2)
        (eFin (fun i : Fin n ↦
          if i.1 < m then
            let idx := (q / (n + 1) ^ i.1) % (n + 1)
            if h : idx < n then y ⟨idx, h⟩ else a₀
          else a₀)).1
    have hpull_eq : ∀ e : MinorIdentity n,
        (eFin (pullTuple a₀ e.lhsAr e.mapList y)).1 =
          pullTbl.getD (packPullKey n e.lhsAr e.mapList) 0 := by
      intro e
      have hlt := packPullKey_lt n e.lhsAr e.mapList
      obtain ⟨hmod, hdig⟩ := packPullKey_div_mod n e.lhsAr e.mapList
      rw [getD_of_lt _ _ _ (by simp [pullTbl, hlt])]
      simp only [pullTbl, List.getElem_map, List.getElem_range, hmod]
      congr 2; funext i
      unfold pullTuple
      have hd := hdig i
      have hi_iff : (i.1 < e.lhsAr) ↔ (i.1 < min e.lhsAr (n + 1)) := by have := i.2; omega
      simp only [hi_iff]
      split_ifs with h1 h2 h3
      · congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
      · exfalso; omega
      · exfalso; omega
      · rfl
      · rfl
    have hpull_pt : ComputableInPolyTime
        (fun e : MinorIdentity n ↦ (eFin (pullTuple a₀ e.lhsAr e.mapList y)).1)
        (encMinorIdentity n) encUnary := by
      simp_rw [hpull_eq]
      exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const pullTbl)
        (polyTime_packPullKey n) 0
    let truncTbl : List ℕ :=
      (List.range (n + 2)).map fun m ↦ (eFin (truncTuple a₀ m y)).1
    have htrunc_eq : ∀ e : MinorIdentity n,
        (eFin (truncTuple a₀ e.rhsAr y)).1 = truncTbl.getD (min e.rhsAr (n + 1)) 0 := by
      intro e
      have hlt : min e.rhsAr (n + 1) < n + 2 := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
      rw [getD_of_lt _ _ _ (by simp [truncTbl, hlt])]
      simp only [truncTbl, List.getElem_map, List.getElem_range]
      congr 2; funext i
      unfold truncTuple
      have hi_iff : (i.1 < e.rhsAr) ↔ (i.1 < min e.rhsAr (n + 1)) := by have := i.2; omega
      simp only [hi_iff]
    have htrunc_pt : ComputableInPolyTime
        (fun e : MinorIdentity n ↦ (eFin (truncTuple a₀ e.rhsAr y)).1)
        (encMinorIdentity n) encUnary := by
      simp_rw [htrunc_eq]
      exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const truncTbl)
        (ComputableInPolyTime.unary_min.comp
          ((polyTime_minorId_rhsAr ComputableInPolyTime.id').prod
            (ComputableInPolyTime.const (n + 1)))) 0
    have hlhs_pt := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (polyTime_minorId_lhs ComputableInPolyTime.id')
        (ComputableInPolyTime.const C)) hpull_pt
    have hrhs_pt := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (polyTime_minorId_rhs ComputableInPolyTime.id')
        (ComputableInPolyTime.const C)) htrunc_pt
    exact hlhs_pt.prod hrhs_pt
  exact ComputableInPolyTime.flatMapWith (hinner.comp (ComputableInPolyTime.snd encBool _))
    (ComputableInPolyTime.const true) ComputableInPolyTime.id'

private theorem polyTime_bbkoConstraints {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Fintype A] [Nonempty A] [Fintype Rel] (n : ℕ)
    (T : PCSPTemplate Rel arity A B) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (bbkoConstraints n T)
      (encMinorCondition n) (encCSP encRel encNat) := by
  classical
  let a₀ : A := Classical.arbitrary A
  let eFin := Fintype.equivFin (Fin n → A)
  let C := Fintype.card (Fin n → A)
  let allRels := (Finset.univ : Finset Rel).toList
  have hreps_pt : ComputableInPolyTime
      (fun mc : MinorCondition n ↦ computeReps (symBound mc * C) (bbkoEdges (A := A) n mc))
      (encMinorCondition n) (encList encUnary) :=
    computableInPolyTime_computeReps
      (ComputableInPolyTime.unary_mul' (polyTime_symBound n) (ComputableInPolyTime.const C))
      (polyTime_bbkoEdges n) (bbkoEdges_bd n)
  let encPar := encPair (encMinorCondition n) (encList encUnary)
  let encCtx := encPair encPar encUnary
  have hpar : ComputableInPolyTime
      (fun mc : MinorCondition n ↦
        (mc, computeReps (symBound mc * C) (bbkoEdges (A := A) n mc)))
      (encMinorCondition n) encPar :=
    ComputableInPolyTime.id'.prod hreps_pt
  have hrange : ComputableInPolyTime (fun mc : MinorCondition n ↦ List.range (symBound mc))
      (encMinorCondition n) (encList encUnary) :=
    ComputableInPolyTime.range.comp (polyTime_symBound n)
  have hsymStep : ComputableInPolyTime
      (fun q : (MinorCondition n × List ℕ) × ℕ ↦
        let m := arOf q.1.1 q.2
        allRels.flatMap fun r ↦
          let allMats := (Finset.univ : Finset (Fin n → Fin (arity r) → A)).toList
          (allMats.filter fun M ↦ decide (∀ j : Fin n, j.1 < m → M j ∈ T.left.rel r)).map
            fun M ↦
              (⟨r, (List.finRange (arity r)).map fun i ↦
                q.1.2.getD (q.2 * C + (eFin (truncTuple a₀ m (fun j ↦ M j i))).1) 0⟩ :
                Constraint Rel ℕ))
      encCtx (encCSP encRel encNat) := by
    have hm_pt : ComputableInPolyTime (fun q : (MinorCondition n × List ℕ) × ℕ ↦ arOf q.1.1 q.2)
        encCtx encUnary :=
      (polyTime_arOf n).comp
        (((ComputableInPolyTime.fst encPar encUnary).fst').prod
          (ComputableInPolyTime.snd encPar encUnary))
    have hm_cap := ComputableInPolyTime.unary_min.comp
      (hm_pt.prod (ComputableInPolyTime.const (n + 1)))
    have hreps_q : ComputableInPolyTime (fun q : (MinorCondition n × List ℕ) × ℕ ↦ q.1.2)
        encCtx (encList encUnary) :=
      (ComputableInPolyTime.fst encPar encUnary).snd'
    have hs_q : ComputableInPolyTime (fun q : (MinorCondition n × List ℕ) × ℕ ↦ q.2)
        encCtx encUnary :=
      ComputableInPolyTime.snd encPar encUnary
    refine ComputableInPolyTime.flatMapConst allRels fun r _ ↦ ?_
    let allMats := (Finset.univ : Finset (Fin n → Fin (arity r) → A)).toList
    refine ComputableInPolyTime.mapFilterConst allMats
      (test := fun (q : (MinorCondition n × List ℕ) × ℕ) (M : Fin n → Fin (arity r) → A) ↦
        decide (∀ j : Fin n, j.1 < arOf q.1.1 q.2 → M j ∈ T.left.rel r))
      (f := fun (q : (MinorCondition n × List ℕ) × ℕ) (M : Fin n → Fin (arity r) → A) ↦
        (⟨r, (List.finRange (arity r)).map fun i ↦
          q.1.2.getD (q.2 * C + (eFin (truncTuple a₀ (arOf q.1.1 q.2) (fun j ↦ M j i))).1) 0⟩ :
          Constraint Rel ℕ))
      (fun M _ ↦ ?_) (fun M _ ↦ ?_)
    · let testTbl : List Bool :=
        (List.range (n + 2)).map fun m ↦ decide (∀ j : Fin n, j.1 < m → M j ∈ T.left.rel r)
      have htest_eq : ∀ q : (MinorCondition n × List ℕ) × ℕ,
          decide (∀ j : Fin n, j.1 < arOf q.1.1 q.2 → M j ∈ T.left.rel r) =
            testTbl.getD (min (arOf q.1.1 q.2) (n + 1)) false := by
        intro q
        have hlt : min (arOf q.1.1 q.2) (n + 1) < n + 2 :=
          lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
        rw [getD_of_lt _ _ _ (by simp [testTbl, hlt])]
        simp only [testTbl, List.getElem_map, List.getElem_range]
        congr 1; apply propext
        refine forall_congr' fun j ↦ ?_
        have hj : (j.1 < arOf q.1.1 q.2) ↔ (j.1 < min (arOf q.1.1 q.2) (n + 1)) := by
          have := j.2; omega
        rw [hj]
      simp_rw [htest_eq]
      exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const testTbl) hm_cap _
    · refine encConstraint_mk_polyTime (ComputableInPolyTime.const r) ?_
      refine ComputableInPolyTime.mapConst (List.finRange (arity r)) fun i _ ↦ ?_
      let codeTbl : List ℕ :=
        (List.range (n + 2)).map fun m ↦ (eFin (truncTuple a₀ m (fun j ↦ M j i))).1
      have hcode_eq : ∀ q : (MinorCondition n × List ℕ) × ℕ,
          (eFin (truncTuple a₀ (arOf q.1.1 q.2) (fun j ↦ M j i))).1 =
            codeTbl.getD (min (arOf q.1.1 q.2) (n + 1)) 0 := by
        intro q
        have hlt : min (arOf q.1.1 q.2) (n + 1) < n + 2 :=
          lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
        rw [getD_of_lt _ _ _ (by simp [codeTbl, hlt])]
        simp only [codeTbl, List.getElem_map, List.getElem_range]
        congr 2; funext j
        unfold truncTuple
        have hj : (j.1 < arOf q.1.1 q.2) ↔ (j.1 < min (arOf q.1.1 q.2) (n + 1)) := by
          have := j.2; omega
        simp only [hj]
      have hcode_pt : ComputableInPolyTime
          (fun q : (MinorCondition n × List ℕ) × ℕ ↦
            (eFin (truncTuple a₀ (arOf q.1.1 q.2) (fun j ↦ M j i))).1)
          encCtx encUnary := by
        simp_rw [hcode_eq]
        exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const codeTbl) hm_cap 0
      have hidx_pt := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hs_q (ComputableInPolyTime.const C)) hcode_pt
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.listGetDWithInput hreps_q hidx_pt 0)
  have hmain := ComputableInPolyTime.flatMapWith hsymStep hpar hrange
  have heq : (fun mc : MinorCondition n ↦
      (List.range (symBound mc)).flatMap fun s ↦
        let m := arOf mc s
        allRels.flatMap fun r ↦
          let allMats := (Finset.univ : Finset (Fin n → Fin (arity r) → A)).toList
          (allMats.filter fun M ↦ decide (∀ j : Fin n, j.1 < m → M j ∈ T.left.rel r)).map
            fun M ↦
              (⟨r, (List.finRange (arity r)).map fun i ↦
                (computeReps (symBound mc * C) (bbkoEdges (A := A) n mc)).getD
                  (s * C + (eFin (truncTuple a₀ m (fun j ↦ M j i))).1) 0⟩ :
                Constraint Rel ℕ)) = bbkoConstraints n T := by
    funext mc
    unfold bbkoConstraints
    dsimp only
    congr 1; funext s; congr 1; funext r; congr 2; funext M
    exact decide_eq_decide.2 Iff.rfl
  exact heq ▸ hmain

private theorem bbkoConstraints_yes {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Fintype A] [Nonempty A] [Fintype Rel] {n : ℕ} (hn : 0 < n)
    (T : PCSPTemplate Rel arity A B) {mc : MinorCondition n}
    (htriv : GeneralMinorCondition.IsTrivial mc) :
    (bbkoConstraints n T mc).WellFormed arity ∧ CSPHasHom T.left (bbkoConstraints n T mc) := by
  classical
  let a₀ : A := Classical.arbitrary A
  let eFin := Fintype.equivFin (Fin n → A)
  let C := Fintype.card (Fin n → A)
  have hC_pos : 0 < C := Fintype.card_pos
  have hwf_c : (bbkoConstraints n T mc).WellFormed arity := by
    intro c hc
    simp only [bbkoConstraints, List.mem_flatMap, List.mem_map, List.mem_filter] at hc
    rcases hc with ⟨_, _, r, _, M, _, rfl⟩
    simp
  refine ⟨hwf_c, ?_⟩
  rw [generalMinorCondition_isTrivial_iff, generalMinorCondition_satisfiedIn_iff] at htriv
  obtain ⟨hwf, ζ, hζ⟩ := htriv
  have hwf' := generalMinorCondition_wellFormed_iff.1 hwf
  have hζ_congr : ∀ {s₁ s₂ a₁ a₂ : ℕ} {h₁ : 0 < a₁} {h₂ : 0 < a₂} {k : ℕ}
      (_hs : s₁ = s₂) (_ha : a₁ = a₂) (hk₁ : k < a₁) (hk₂ : k < a₂),
      ζ s₁ a₁ h₁ = (fun x ↦ x ⟨k, hk₁⟩) → ζ s₂ a₂ h₂ = (fun x ↦ x ⟨k, hk₂⟩) := by
    rintro s₁ _ a₁ _ h₁ h₂ k rfl rfl hk₁ hk₂ h; exact h
  have hproj_eq : ∀ {m : ℕ} {i j : Fin m},
      (fun x : Fin m → Bool ↦ x i) = (fun x ↦ x j) → i = j := by
    intro m i j heq
    by_contra hne
    have hval := congrFun heq (fun k ↦ decide (k = i))
    simp at hval
    exact hne hval.symm
  have hcoord_ex : ∀ s : ℕ, ∃ c : Fin n,
      ((∀ e ∈ mc, e.lhs ≠ s ∧ e.rhs ≠ s) → c = ⟨0, hn⟩) ∧
      ∀ (e : MinorIdentity n) (he : e ∈ mc) (hwfe : e.WellFormed),
        (e.lhs = s → ∃ hc : c.1 < e.lhsAr, ζ e.lhs e.lhsAr hwfe.1 = fun x ↦ x ⟨c.1, hc⟩) ∧
        (e.rhs = s → ∃ hc : c.1 < e.rhsAr, ζ e.rhs e.rhsAr hwfe.2.2.1 = fun x ↦ x ⟨c.1, hc⟩) := by
    intro s
    by_cases hex : ∃ e ∈ mc, e.lhs = s ∨ e.rhs = s
    · rcases hex with ⟨e₀, he₀, hside⟩
      have hwfe₀ : e₀.WellFormed := hwf'.1 e₀ he₀
      obtain ⟨hL₀, hR₀, _⟩ := hζ e₀ he₀ hwfe₀
      have hnot_absent : ¬ (∀ e ∈ mc, e.lhs ≠ s ∧ e.rhs ≠ s) := fun h ↦ by
        rcases hside with h1 | h2
        · exact (h e₀ he₀).1 h1
        · exact (h e₀ he₀).2 h2
      rcases hside with hls | hrs
      · obtain ⟨i₀, hi₀⟩ := mem_projMinion_iff.1 hL₀
        refine ⟨⟨i₀.1, lt_of_lt_of_le i₀.2 hwfe₀.2.1⟩, fun h ↦ (hnot_absent h).elim,
          fun e he hwfe ↦ ⟨?_, ?_⟩⟩
        · intro hl
          have har : e₀.lhsAr = e.lhsAr := (hwf'.2 e₀ he₀ e he).1 (hls.trans hl.symm)
          exact ⟨har ▸ i₀.2, hζ_congr (hls.trans hl.symm) har i₀.2 (har ▸ i₀.2) hi₀⟩
        · intro hr
          have har : e₀.lhsAr = e.rhsAr := (hwf'.2 e₀ he₀ e he).2.2 (hls.trans hr.symm)
          exact ⟨har ▸ i₀.2, hζ_congr (hls.trans hr.symm) har i₀.2 (har ▸ i₀.2) hi₀⟩
      · obtain ⟨j₀, hj₀⟩ := mem_projMinion_iff.1 hR₀
        refine ⟨⟨j₀.1, lt_of_lt_of_le j₀.2 hwfe₀.2.2.2.1⟩, fun h ↦ (hnot_absent h).elim,
          fun e he hwfe ↦ ⟨?_, ?_⟩⟩
        · intro hl
          have har : e₀.rhsAr = e.lhsAr := ((hwf'.2 e he e₀ he₀).2.2 (hl.trans hrs.symm)).symm
          exact ⟨har ▸ j₀.2, hζ_congr (hrs.trans hl.symm) har j₀.2 (har ▸ j₀.2) hj₀⟩
        · intro hr
          have har : e₀.rhsAr = e.rhsAr := (hwf'.2 e₀ he₀ e he).2.1 (hrs.trans hr.symm)
          exact ⟨har ▸ j₀.2, hζ_congr (hrs.trans hr.symm) har j₀.2 (har ▸ j₀.2) hj₀⟩
    · push Not at hex
      exact ⟨⟨0, hn⟩, fun _ ↦ rfl,
        fun e he _ ↦ ⟨fun h ↦ ((hex e he).1 h).elim, fun h ↦ ((hex e he).2 h).elim⟩⟩
  choose coord hcoord_zero hcoord using hcoord_ex
  let ψ : ℕ → A := fun v ↦ eFin.symm ⟨v % C, Nat.mod_lt v hC_pos⟩ (coord (v / C))
  have hψ_var : ∀ (s : ℕ) (x : Fin n → A), ψ (s * C + (eFin x).1) = x (coord s) := by
    intro s x
    have hx : (eFin x).1 < C := (eFin x).2
    have hdiv : (s * C + (eFin x).1) / C = s := by
      rw [Nat.mul_comm s C, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hmod : (s * C + (eFin x).1) % C = (eFin x).1 := by
      rw [Nat.mul_comm s C, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    dsimp only [ψ]
    rw [hdiv]
    have hfin : (⟨(s * C + (eFin x).1) % C, Nat.mod_lt _ hC_pos⟩ : Fin C) = eFin x := Fin.ext hmod
    rw [hfin, Equiv.symm_apply_apply]
  have hψ_edge : ∀ p ∈ bbkoEdges (A := A) n mc, ψ p.1 = ψ p.2 := by
    intro p hp
    simp only [bbkoEdges, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨e, he, y, _, rfl⟩
    rw [hψ_var, hψ_var]
    have hwfe : e.WellFormed := hwf'.1 e he
    obtain ⟨hcL, hζL⟩ := (hcoord e.lhs e he hwfe).1 rfl
    obtain ⟨hcR, hζR⟩ := (hcoord e.rhs e he hwfe).2 rfl
    have hid := (hζ e he hwfe).2.2
    rw [hζL, hζR] at hid
    have hmap : e.toMap hwfe ⟨(coord e.lhs).1, hcL⟩ = ⟨(coord e.rhs).1, hcR⟩ := hproj_eq hid
    have hidx_eq : e.mapList.getD (coord e.lhs).1 0 = (coord e.rhs).1 := by
      have hv := congrArg Fin.val hmap
      rw [minorIdentity_toMap_val] at hv
      rw [getD_of_lt _ _ _ (hwfe.2.2.2.2.1.symm ▸ hcL)]
      exact hv
    unfold pullTuple truncTuple
    simp only [hcL, hcR, ite_true, hidx_eq, (coord e.rhs).2, dite_true]
  have hψ_eqv : ∀ {u v : ℕ},
      Relation.EqvGen (fun a b ↦ (a, b) ∈ bbkoEdges (A := A) n mc) u v → ψ u = ψ v := by
    intro u v h
    induction h with
    | rel a b hab => exact hψ_edge (a, b) hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hspec := computeReps_spec (symBound mc * C) (bbkoEdges (A := A) n mc) (bbkoEdges_bd n mc)
  rw [cspHasHom_iff]
  refine ⟨ψ, fun c hc hlen ↦ ?_⟩
  simp only [bbkoConstraints, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hc
  rcases hc with ⟨s, hs, r, _, M, ⟨_, hMrel⟩, rfl⟩
  have hfun : (fun i : Fin (arity r) ↦
      ψ (((List.finRange (arity r)).map fun j ↦
        (computeReps (symBound mc * C) (bbkoEdges (A := A) n mc)).getD
          (s * C + (eFin (truncTuple a₀ (arOf mc s) (fun k ↦ M k j))).1) 0)[i.1]'(
            hlen.symm ▸ i.2))) =
      fun i : Fin (arity r) ↦
        (truncTuple a₀ (arOf mc s) (fun k ↦ M k i)) (coord s) := by
    funext i
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
    have hv_lt : s * C + (eFin (truncTuple a₀ (arOf mc s) (fun k ↦ M k i))).1 <
        symBound mc * C := by
      have hx := (eFin (truncTuple a₀ (arOf mc s) (fun k ↦ M k i))).2
      have hm := Nat.mul_le_mul_right C hs
      nlinarith
    rw [← hψ_eqv (hspec.2.2.1 _ hv_lt), hψ_var]
  rw [hfun]
  have hcs_lt : (coord s).1 < arOf mc s := by
    by_cases hex : ∃ e ∈ mc, e.lhs = s ∨ e.rhs = s
    · rcases hex with ⟨e, he, rfl | rfl⟩
      · rw [arOf_lhs hwf he]; exact ((hcoord e.lhs e he (hwf'.1 e he)).1 rfl).1
      · rw [arOf_rhs hwf he]; exact ((hcoord e.rhs e he (hwf'.1 e he)).2 rfl).1
    · have har1 : arOf mc s = 1 := by
        unfold arOf
        have hnone : mc.find? (fun e ↦ (e.lhs == s) || (e.rhs == s)) = none := by
          rw [List.find?_eq_none]
          intro e he
          simp only [Bool.or_eq_true, beq_iff_eq, not_or]
          push Not at hex
          exact hex e he
        rw [hnone]
      have hcz : coord s = ⟨0, hn⟩ := hcoord_zero s (by push Not at hex; exact hex)
      rw [har1, hcz]; simp
  have hM_eq : (fun i : Fin (arity r) ↦
      (truncTuple a₀ (arOf mc s) (fun k ↦ M k i)) (coord s)) = M (coord s) := by
    funext i; unfold truncTuple; simp [hcs_lt]
  rw [hM_eq]
  exact hMrel (coord s) hcs_lt

private theorem bbkoConstraints_sound {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Fintype A] [Nonempty A] [Fintype Rel] {n : ℕ}
    (T : PCSPTemplate Rel arity A B) {mc : MinorCondition n}
    (hwf : GeneralMinorCondition.WellFormed mc)
    (hhom : CSPHasHom T.right (bbkoConstraints n T mc)) :
    GeneralMinorCondition.SatisfiedIn (Pol T.left T.right) mc := by
  classical
  let a₀ : A := Classical.arbitrary A
  let eFin := Fintype.equivFin (Fin n → A)
  let C := Fintype.card (Fin n → A)
  rw [generalMinorCondition_satisfiedIn_iff]
  refine ⟨hwf, ?_⟩
  rw [cspHasHom_iff] at hhom
  obtain ⟨φ, hφ⟩ := hhom
  obtain ⟨hT⟩ := T.hom
  let reps := computeReps (symBound mc * C) (bbkoEdges (A := A) n mc)
  have hspec := computeReps_spec (symBound mc * C) (bbkoEdges (A := A) n mc) (bbkoEdges_bd n mc)
  let ζ : ∀ (_s ar : ℕ), 0 < ar → (Fin ar → A) → B := fun s ar har x ↦
    if ar ≤ n then φ (reps.getD (s * C + (eFin (padTuple (n := n) a₀ x)).1) 0)
    else hT.toFun (x ⟨0, har⟩)
  refine ⟨ζ, fun e he hwfe ↦ ?_⟩
  obtain ⟨hsL, hsR⟩ := lt_symBound_of_mem he
  have harL : arOf mc e.lhs = e.lhsAr := arOf_lhs hwf he
  have harR : arOf mc e.rhs = e.rhsAr := arOf_rhs hwf he
  have hpol_at : ∀ (s ar : ℕ) (hs : s < symBound mc) (har_pos : 0 < ar) (har_le : ar ≤ n)
      (har_eq : arOf mc s = ar),
      ζ s ar har_pos ∈ (Pol T.left T.right).ops ar := by
    intro s ar hs har_pos har_le har_eq
    rw [mem_pol_iff, isRelPolymorphism_iff]
    refine ⟨har_pos, fun r M hM ↦ ?_⟩
    let M' : Fin n → Fin (arity r) → A := fun j ↦
      if hj : j.1 < ar then M ⟨j.1, hj⟩ else M ⟨0, har_pos⟩
    have hM'_rel : ∀ j : Fin n, j.1 < arOf mc s → M' j ∈ T.left.rel r := by
      intro j hj
      rw [har_eq] at hj
      simp only [M', hj, dite_true]
      exact hM ⟨j.1, hj⟩
    let c : Constraint Rel ℕ :=
      ⟨r, (List.finRange (arity r)).map fun i ↦
        reps.getD (s * C + (eFin (truncTuple a₀ (arOf mc s) (fun j ↦ M' j i))).1) 0⟩
    have hc_mem : c ∈ bbkoConstraints n T mc := by
      simp only [bbkoConstraints, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      refine ⟨s, hs, r, Finset.mem_toList.2 (Finset.mem_univ r), M',
        ⟨Finset.mem_toList.2 (Finset.mem_univ M'), hM'_rel⟩, rfl⟩
    have hsat := hφ c hc_mem (by simp [c])
    have hEq : (fun i : Fin (arity r) ↦ ζ s ar har_pos (fun j ↦ M j i)) =
        (fun i : Fin (arity r) ↦ φ (c.scope[i.1]'(by simp [c]))) := by
      funext i
      simp only [ζ, har_le, ite_true, c, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
        Fin.eta]
      congr 5
      funext j
      unfold padTuple truncTuple
      rw [har_eq]
      by_cases hj : j.1 < ar
      · simp [M', hj]
      · simp [hj]
    rw [hEq]
    exact hsat
  refine ⟨hpol_at e.lhs e.lhsAr hsL hwfe.1 hwfe.2.1 harL,
    hpol_at e.rhs e.rhsAr hsR hwfe.2.2.1 hwfe.2.2.2.1 harR, ?_⟩
  funext y
  simp only [minor, ζ, hwfe.2.1, hwfe.2.2.2.1, ite_true]
  have hedge : (e.lhs * C + (eFin (padTuple (n := n) a₀ (y ∘ e.toMap hwfe))).1,
      e.rhs * C + (eFin (padTuple (n := n) a₀ y)).1) ∈ bbkoEdges (A := A) n mc := by
    have hL := pullTuple_eq_padTuple a₀ hwfe y
    have hR := truncTuple_padTuple (n := n) a₀ y
    simp only [bbkoEdges, List.mem_flatMap, List.mem_map]
    refine ⟨e, he, padTuple (n := n) a₀ y, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
    exact Prod.ext
      (by dsimp only [a₀, eFin, C]; rw [hL])
      (by dsimp only [a₀, eFin, C]; rw [hR])
  have hrep_eq := hspec.2.2.2 _ hedge
  dsimp only at hrep_eq
  rw [hrep_eq]

/-- **BBKO21 Indicator-Structure Reduction** (`GeneralPMC n (Pol T.left T.right) ≤_p PCSP T`):
every finite nonempty PCSP template `(A, B)` over a finite nonempty signature reduces from
`GeneralPMC n` in polynomial time (using canonical binary encoding `encCSP encRel encNat`). -/
theorem polyTimeReducible_generalPMC_pcsp {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Finite A] [Nonempty A] [Finite Rel] [Nonempty Rel]
    (n : ℕ) (hn : 0 < n) (T : PCSPTemplate Rel arity A B) (encRel : Rel ↪ List Bool) :
    PromiseProblem.PolyTimeReducible (encMinorCondition n) (encCSP encRel encNat)
      (GeneralPMC n (Pol T.left T.right) T.pol_isNonempty) (PCSP T) := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype Rel := Fintype.ofFinite Rel
  let r₀ : Rel := Classical.arbitrary Rel
  let noInst : CSP Rel ℕ := [⟨r₀, List.replicate (arity r₀ + 1) 0⟩]
  let red : MinorCondition n → CSP Rel ℕ := fun mc ↦
    if isWellFormedGeneralBool n mc then bbkoConstraints n T mc else noInst
  have hred_pt : ComputableInPolyTime red (encMinorCondition n) (encCSP encRel encNat) :=
    (polyTime_isWellFormedGeneralBool n).ite'
      (polyTime_bbkoConstraints n T encRel) (ComputableInPolyTime.const noInst)
  refine ⟨red, hred_pt, fun mc hmc ↦ ?_, fun mc hmc ↦ ?_⟩
  · rw [mem_generalPMC_yes_iff] at hmc
    have hwf_b : isWellFormedGeneralBool n mc = true :=
      (isWellFormedGeneralBool_eq_true_iff n mc).2
        (generalMinorCondition_satisfiedIn_iff.1 (generalMinorCondition_isTrivial_iff.1 hmc)).1
    rw [mem_pcsp_yes_iff]
    simp only [red, hwf_b, ite_true]
    exact bbkoConstraints_yes hn T hmc
  · rw [mem_generalPMC_no_iff] at hmc
    rw [mem_pcsp_no_iff]
    by_cases hwf_b : isWellFormedGeneralBool n mc = true
    · have hwf : GeneralMinorCondition.WellFormed mc :=
        (isWellFormedGeneralBool_eq_true_iff n mc).1 hwf_b
      have hnotSat := hmc.resolve_left (not_not.2 hwf)
      simp only [red, hwf_b, ite_true]
      exact Or.inr fun hhom ↦ hnotSat (bbkoConstraints_sound T hwf hhom)
    · simp only [red, hwf_b]
      left
      intro hwf_c
      have hlen := hwf_c ⟨r₀, List.replicate (arity r₀ + 1) 0⟩ List.mem_cons_self
      simp at hlen

/-- **BBKO21 Reduction for Bipartite `PMC`** (§2, `s.random_condition.tex:19-20`):
`PMC n (Pol T.left T.right) ≤_p PCSP T` for every finite nonempty template `T` over a finite
nonempty signature. -/
theorem polyTimeReducible_pmc_pcsp {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Finite A] [Nonempty A] [Finite Rel] [Nonempty Rel]
    (n : ℕ) (hn : 0 < n) (T : PCSPTemplate Rel arity A B) (encRel : Rel ↪ List Bool) :
    PromiseProblem.PolyTimeReducible (encMinorCondition n) (encCSP encRel encNat)
      (PMC n (Pol T.left T.right) T.pol_isNonempty) (PCSP T) :=
  (polyTimeReducible_pmc_generalPMC n (Pol T.left T.right) T.pol_isNonempty).trans
    (polyTimeReducible_generalPMC_pcsp n hn T encRel)

/-! ### Nonempty signature from choice conditions -/

/-- If `Pol T.left T.right` satisfies `LayeredChoiceCondition`, then the signature `Rel` is
nonempty (otherwise constant polymorphisms contradict the layered choice condition). -/
theorem nonempty_rel_of_layeredChoiceCondition {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    [Nonempty A] (T : PCSPTemplate Rel arity A B)
    (hL : LayeredChoiceCondition (Pol T.left T.right)) : Nonempty Rel := by
  by_contra hempty
  have hI : IsEmpty Rel := not_nonempty_iff.1 hempty
  obtain ⟨hT⟩ := T.hom
  let b₀ : B := hT.toFun (Classical.arbitrary A)
  have hconst_mem : ∀ m : ℕ, 0 < m → (fun _ : Fin m → A ↦ b₀) ∈ (Pol T.left T.right).ops m := by
    intro m hm
    rw [mem_pol_iff, isRelPolymorphism_iff]
    exact ⟨hm, fun r ↦ hI.elim r⟩
  rw [layeredChoiceCondition_iff] at hL
  obtain ⟨K, C, hK2, hcard, hchain⟩ := hL
  let n : ℕ := K + 1
  have hn : 0 < n := by omega
  let S : Finset (Fin n) := C n (fun _ ↦ b₀) (hconst_mem n hn)
  have hS_lt : S.card < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (hcard n _ (hconst_mem n hn)) (by omega)
  have hne_univ : S ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ] at hS_lt; exact lt_irrefl _ hS_lt
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n, x₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.2 hall)
  have hres := hchain (fun _ ↦ n) (fun _ _ ↦ hn) (fun _ _ ↦ b₀) (fun _ _ ↦ hconst_mem n hn)
    (fun _ _ ↦ x₀) (fun _ _ ↦ rfl)
  obtain ⟨i, d, hd, hid, ⟨y, hy⟩⟩ := hres
  rw [Finset.mem_inter, Finset.mem_image] at hy
  obtain ⟨⟨z, _, rfl⟩, hyS⟩ := hy
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [chainMap_succ] at hyS
  exact hx₀ hyS

/-- If `Pol T.left T.right` satisfies `RandomTwoToOneCondition`, then the signature `Rel` is
nonempty (otherwise constant polymorphisms contradict the random 2-to-1 choice condition). -/
theorem nonempty_rel_of_randomTwoToOneCondition {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    [Nonempty A] (T : PCSPTemplate Rel arity A B)
    (hR : RandomTwoToOneCondition (Pol T.left T.right)) : Nonempty Rel := by
  classical
  by_contra hempty
  have hI : IsEmpty Rel := not_nonempty_iff.1 hempty
  obtain ⟨hT⟩ := T.hom
  let b₀ : B := hT.toFun (Classical.arbitrary A)
  have hconst_mem : ∀ m : ℕ, 0 < m → (fun _ : Fin m → A ↦ b₀) ∈ (Pol T.left T.right).ops m := by
    intro m hm
    rw [mem_pol_iff, isRelPolymorphism_iff]
    exact ⟨hm, fun r ↦ hI.elim r⟩
  rw [randomTwoToOneCondition_iff] at hR
  obtain ⟨K, τ, C, hτ, hcard, hrand⟩ := hR
  let n : ℕ := max 1 (Nat.ceil ((K : ℝ) ^ 2 / τ) + 1)
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have h2n : 0 < 2 * n := by omega
  have hlb := hrand n hn (fun _ ↦ b₀) (hconst_mem (2 * n) h2n)
  have hfiber_card : ∀ (a : Fin (2 * n)) (b : Fin n),
      n * ((twoToOneMaps n).filter (fun π ↦ π a = b)).card = (twoToOneMaps n).card := by
    intro a b
    have hconst_b : ∀ y : Fin n,
        ((twoToOneMaps n).filter (fun π ↦ π a = y)).card =
          ((twoToOneMaps n).filter (fun π ↦ π a = b)).card := by
      intro y
      refine Finset.card_bij (fun π _ ↦ Equiv.swap y b ∘ π) ?_ ?_ ?_
      · intro π hπ
        rw [Finset.mem_filter, mem_twoToOneMaps_iff] at hπ ⊢
        refine ⟨?_, by simp [Function.comp, hπ.2]⟩
        intro z
        have hbij : (Finset.univ.filter (fun x : Fin (2 * n) ↦ (Equiv.swap y b ∘ π) x = z)).card =
            (Finset.univ.filter (fun x : Fin (2 * n) ↦ π x = Equiv.swap y b z)).card := by
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          exact (Equiv.eq_symm_apply (Equiv.swap y b)).symm
        exact hbij.trans (hπ.1 _)
      · intro π₁ _ π₂ _ h
        funext x
        exact (Equiv.swap y b).injective (congrFun h x)
      · intro π hπ
        rw [Finset.mem_filter, mem_twoToOneMaps_iff] at hπ
        refine ⟨Equiv.swap y b ∘ π, Finset.mem_filter.2 ⟨mem_twoToOneMaps_iff.2 ?_, ?_⟩, ?_⟩
        · intro z
          have hbij : (Finset.univ.filter (fun x : Fin (2 * n) ↦ (Equiv.swap y b ∘ π) x = z)).card =
              (Finset.univ.filter (fun x : Fin (2 * n) ↦ π x = Equiv.swap y b z)).card := by
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            exact (Equiv.eq_symm_apply (Equiv.swap y b)).symm
          exact hbij.trans (hπ.1 _)
        · simp [Function.comp, hπ.2]
        · funext x; simp [Function.comp]
    have hsum : ∑ y : Fin n, ((twoToOneMaps n).filter (fun π ↦ π a = y)).card =
        (twoToOneMaps n).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π; simp
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [← hsum]
    calc n * ((twoToOneMaps n).filter (fun π ↦ π a = b)).card
        = ∑ _y : Fin n, ((twoToOneMaps n).filter (fun π ↦ π a = b)).card := by
            simp [Finset.sum_const, Finset.card_univ]
      _ = ∑ y : Fin n, ((twoToOneMaps n).filter (fun π ↦ π a = y)).card :=
            Finset.sum_congr rfl fun y _ ↦ (hconst_b y).symm
  let SL := C (2 * n) (fun _ ↦ b₀) (hconst_mem (2 * n) h2n)
  let SR := C n (fun _ ↦ b₀) (hconst_mem n hn)
  have hsub : (twoToOneMaps n).filter (fun π ↦
        (SL.image π ∩ C n (minor (fun _ ↦ b₀) π)
          ((Pol T.left T.right).minor_closed h2n hn π (hconst_mem (2 * n) h2n))).Nonempty) ⊆
      (SL ×ˢ SR).biUnion (fun ab ↦ (twoToOneMaps n).filter (fun π ↦ π ab.1 = ab.2)) := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    obtain ⟨b, hb⟩ := hπ.2
    rw [Finset.mem_inter, Finset.mem_image] at hb
    obtain ⟨⟨a, ha, rfl⟩, hbR⟩ := hb
    rw [Finset.mem_biUnion]
    exact ⟨(a, π a), Finset.mem_product.2 ⟨ha, hbR⟩, Finset.mem_filter.2 ⟨hπ.1, rfl⟩⟩
  have hcard_le : n * ((twoToOneMaps n).filter (fun π ↦
        (SL.image π ∩ C n (minor (fun _ ↦ b₀) π)
          ((Pol T.left T.right).minor_closed h2n hn π (hconst_mem (2 * n) h2n))).Nonempty)).card ≤
      (K * K) * (twoToOneMaps n).card := by
    calc n * ((twoToOneMaps n).filter _).card
        ≤ n * ((SL ×ˢ SR).biUnion
            (fun ab ↦ (twoToOneMaps n).filter (fun π ↦ π ab.1 = ab.2))).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hsub)
      _ ≤ n * ∑ ab ∈ SL ×ˢ SR, ((twoToOneMaps n).filter (fun π ↦ π ab.1 = ab.2)).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ ab ∈ SL ×ˢ SR, n * ((twoToOneMaps n).filter (fun π ↦ π ab.1 = ab.2)).card :=
          Finset.mul_sum _ _ _
      _ = ∑ _ab ∈ SL ×ˢ SR, (twoToOneMaps n).card :=
          Finset.sum_congr rfl fun ab _ ↦ hfiber_card ab.1 ab.2
      _ = (SL.card * SR.card) * (twoToOneMaps n).card := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
      _ ≤ (K * K) * (twoToOneMaps n).card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (hcard _ _ _) (hcard _ _ _))
  have hcard_le_R : (n : ℝ) * (((twoToOneMaps n).filter (fun π ↦
        (SL.image π ∩ C n (minor (fun _ ↦ b₀) π)
          ((Pol T.left T.right).minor_closed h2n hn π (hconst_mem (2 * n) h2n))).Nonempty)).card :
          ℝ) ≤
      (K : ℝ) ^ 2 * ((twoToOneMaps n).card : ℝ) := by
    have h' : ((n * ((twoToOneMaps n).filter _).card : ℕ) : ℝ) ≤
        (((K * K) * (twoToOneMaps n).card : ℕ) : ℝ) := Nat.cast_le.2 hcard_le
    push_cast at h'
    linarith [sq (K : ℝ)]
  have h21_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (twoToOneMaps_nonempty n))
  have hn_gt : (K : ℝ) ^ 2 / τ < (n : ℝ) := by
    have h1 : Nat.ceil ((K : ℝ) ^ 2 / τ) + 1 ≤ n := le_max_right _ _
    have h2 : (Nat.ceil ((K : ℝ) ^ 2 / τ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil ((K : ℝ) ^ 2 / τ)]
  have h1 : (K : ℝ) ^ 2 < τ * (n : ℝ) := by
    have := (div_lt_iff₀ hτ).1 hn_gt
    linarith
  have h2 : (K : ℝ) ^ 2 * ((twoToOneMaps n).card : ℝ) <
      (n : ℝ) * (τ * ((twoToOneMaps n).card : ℝ)) := by nlinarith
  have h3 : (n : ℝ) * (τ * ((twoToOneMaps n).card : ℝ)) ≤
      (n : ℝ) * (((twoToOneMaps n).filter _).card : ℝ) :=
    mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg n)
  linarith

end Papers.arxiv_2509_26248
