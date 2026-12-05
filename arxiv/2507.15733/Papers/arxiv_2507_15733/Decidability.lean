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

public import Papers.arxiv_2507_15733.AutomaticTheory
public import Papers.arxiv_2507_15733.FOSyntaxPrimrec
public import Mathlib.Computability.RE
import Mathlib.Tactic.Linarith

/-!
# Uniform Decidability of First-Order Theories (`T-semi-main`, `T-main`, Section 5 Remark)

This module proves primitive recursiveness (`Primrec`) of the formula automata compiler
`FinTPDS.evalTraceFOFormulaNFA` and sentence decision procedures in `AutomaticTheory`, and
establishes:

* **Theorem `T-semi-main`** (`main.tex` lines 512–523, Section 5 lines 1494–1515): uniform
  decidability (`Computable` / `ComputablePred`) of the first-order theory of `𝒮(𝒫)` for all
  loop-connected tPDSs.
* **Theorem `T-main`** (`main.tex` lines 525–534): uniform decidability (`Computable` /
  `ComputablePred`) of the first-order theory of `ConfGraph(𝒫)` for all loop-connected tPDSs.
* **Section 5 Remark** (`main.tex` lines 1517–1543): uniform decidability for `𝒮(𝒫)` and
  `ConfGraph(𝒫)` extended with any `k`-ary fnf-automatic relation (and fixed state tuple), any
  unary fnf-automatic or recognizable pushdown property `Q × 𝔏`, or the reachability relation of
  any loop-connected sub-system `Δ' ⊆ Δ`.
-/

public section

namespace Papers.arxiv_2507_15733

private theorem primrec_translateExtra :
    Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) =>
      match q.1.2 with
      | .none => TraceFOFormula.falsum
      | .fixedTuple ps =>
        if q.2.2.map (ConfFOTerm.stateOf q.2.1) == ps then
          .extra 0 (q.2.2.map ConfFOTerm.toTraceTerm)
        else .falsum
      | .anyStateUnary => .extra 0 (q.2.2.map ConfFOTerm.toTraceTerm)
      | .statePairRel =>
        match q.2.2 with
        | [t₁, t₂] =>
          .extra (t₁.stateOf q.2.1 * q.1.1 + t₂.stateOf q.2.1) [t₁.toTraceTerm, t₂.toTraceTerm]
        | _ => .falsum := by
  have hNQ : Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) => q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hmode : Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hqs : Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hargs : Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  refine ConfExtraMode.primrec_cases
    (m := fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) => q.1.2)
    hmode (Primrec.const TraceFOFormula.falsum) ?_ ?_ ?_
  · unfold Primrec₂
    have hst : Primrec fun r : ((ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm)) × List ℕ =>
        r.1.2.2.map (ConfFOTerm.stateOf r.1.2.1) :=
      Primrec.list_map (hargs.comp Primrec.fst)
        (ConfFOTerm.primrec_stateOf.comp (hqs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
    have htr : Primrec fun r : ((ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm)) × List ℕ =>
        r.1.2.2.map ConfFOTerm.toTraceTerm :=
      Primrec.list_map (hargs.comp Primrec.fst)
        (ConfFOTerm.primrec_toTraceTerm.comp Primrec.snd).to₂
    have hbeq : Primrec fun r : ((ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm)) × List ℕ =>
        (r.1.2.2.map (ConfFOTerm.stateOf r.1.2.1) == r.2) :=
      (Primrec.eq.decide.comp hst Primrec.snd).of_eq fun _ => by rw [Bool.eq_iff_iff]; simp
    exact primrec_ite_bool hbeq
      (TraceFOFormula.primrec_extra.comp (Primrec.const 0) htr)
      (Primrec.const TraceFOFormula.falsum)
  · exact TraceFOFormula.primrec_extra.comp (Primrec.const 0)
      (Primrec.list_map hargs (ConfFOTerm.primrec_toTraceTerm.comp Primrec.snd).to₂)
  · have hpair : Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) =>
        if q.2.2.length = 2 then
          let t₁ := q.2.2.getD 0 (.var 0)
          let t₂ := q.2.2.getD 1 (.var 0)
          TraceFOFormula.extra (t₁.stateOf q.2.1 * q.1.1 + t₂.stateOf q.2.1)
            [t₁.toTraceTerm, t₂.toTraceTerm]
        else TraceFOFormula.falsum := by
      have ht1 : Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) =>
          q.2.2.getD 0 (.var 0) :=
        primrec_list_getD hargs (Primrec.const 0) (Primrec.const (ConfFOTerm.var 0))
      have ht2 : Primrec fun q : (ℕ × ConfExtraMode) × (List ℕ × List ConfFOTerm) =>
          q.2.2.getD 1 (.var 0) :=
        primrec_list_getD hargs (Primrec.const 1) (Primrec.const (ConfFOTerm.var 0))
      exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hargs) (Primrec.const 2))
        (TraceFOFormula.primrec_extra.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (ConfFOTerm.primrec_stateOf.comp hqs ht1) hNQ)
            (ConfFOTerm.primrec_stateOf.comp hqs ht2))
          (Primrec.list_cons.comp (ConfFOTerm.primrec_toTraceTerm.comp ht1)
            (Primrec.list_cons.comp (ConfFOTerm.primrec_toTraceTerm.comp ht2)
              (Primrec.const []))))
        (Primrec.const TraceFOFormula.falsum)
    refine hpair.of_eq fun ⟨⟨NQ, mode⟩, ⟨qs, args⟩⟩ => ?_
    cases args with
    | nil => rfl
    | cons t₁ rest =>
      cases rest with
      | nil => rfl
      | cons t₂ rest' =>
        cases rest' <;> simp

theorem primrec_translateConfFOFormula :
    Primrec fun p : (ℕ × ConfExtraMode) × (List ℕ × ConfFOFormula) =>
      translateConfFOFormula p.1.1 p.1.2 p.2.1 p.2.2 := by
  let f : (ℕ × ConfExtraMode) → (List ℕ × ConfFOFormula) → TraceFOFormula :=
    fun a b => translateConfFOFormula a.1 a.2 b.1 b.2
  let m : (ℕ × ConfExtraMode) → (List ℕ × ConfFOFormula) → ℕ :=
    fun _ b => Encodable.encode b.2
  let l : (ℕ × ConfExtraMode) → (List ℕ × ConfFOFormula) → List (List ℕ × ConfFOFormula) :=
    fun a b =>
      let c := Encodable.encode b.2
      if c = 0 then []
      else
        let p := Nat.unpair (c - 1)
        if p.1 = 5 then
          Option.casesOn (Encodable.decode (α := ConfFOFormula) (Nat.unpair p.2).1) [] fun φ₁ =>
            Option.casesOn (Encodable.decode (α := ConfFOFormula) (Nat.unpair p.2).2) [] fun φ₂ =>
              [(b.1, φ₁), (b.1, φ₂)]
        else if p.1 = 6 then
          Option.casesOn (Encodable.decode (α := ConfFOFormula) p.2) [] fun φ₁ =>
            (List.range a.1).map fun q => (b.1 ++ [q], φ₁)
        else []
  let g : (ℕ × ConfExtraMode) → (List ℕ × ConfFOFormula) × List TraceFOFormula →
      Option TraceFOFormula :=
    fun a q =>
      let NQ := a.1
      let mode := a.2
      let qs := q.1.1
      let c := Encodable.encode q.1.2
      some <|
        if c = 0 then .falsum
        else
          let p := Nat.unpair (c - 1)
          if p.1 = 0 then
            Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) .falsum fun x =>
              if x.1.stateOf qs == x.2.stateOf qs then
                .equal x.1.toTraceTerm x.2.toTraceTerm
              else .falsum
          else if p.1 = 1 then
            Option.casesOn (Encodable.decode (α := ℕ × ConfFOTerm) p.2) .falsum fun x =>
              if x.2.stateOf qs == x.1 then .top else .falsum
          else if p.1 = 2 then
            Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) .falsum fun x =>
              .step (x.1.stateOf qs) (x.2.stateOf qs) x.1.toTraceTerm x.2.toTraceTerm
          else if p.1 = 3 then
            Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) .falsum fun x =>
              .reach (x.1.stateOf qs) (x.2.stateOf qs) x.1.toTraceTerm x.2.toTraceTerm
          else if p.1 = 4 then
            Option.casesOn (Encodable.decode (α := List ConfFOTerm) p.2) .falsum fun args =>
              match mode with
              | .none => .falsum
              | .fixedTuple ps =>
                if args.map (ConfFOTerm.stateOf qs) == ps then
                  .extra 0 (args.map ConfFOTerm.toTraceTerm)
                else .falsum
              | .anyStateUnary => .extra 0 (args.map ConfFOTerm.toTraceTerm)
              | .statePairRel =>
                match args with
                | [t₁, t₂] =>
                  .extra (t₁.stateOf qs * NQ + t₂.stateOf qs) [t₁.toTraceTerm, t₂.toTraceTerm]
                | _ => .falsum
          else if p.1 = 5 then
            .imp (q.2.getD 0 .falsum) (q.2.getD 1 .falsum)
          else if p.1 = 6 then
            (q.2.map TraceFOFormula.all).foldr TraceFOFormula.and TraceFOFormula.top
          else .falsum
  have hm : Primrec₂ m := (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)).to₂
  have hl : Primrec₂ l := by
    unfold Primrec₂
    have hc : Primrec fun z : (ℕ × ConfExtraMode) × (List ℕ × ConfFOFormula) =>
        Encodable.encode z.2.2 := Primrec.encode.comp (Primrec.snd.comp Primrec.snd)
    have hp : Primrec fun z : (ℕ × ConfExtraMode) × (List ℕ × ConfFOFormula) =>
        Nat.unpair (Encodable.encode z.2.2 - 1) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hc (Primrec.const 1))
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const []) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp) (Primrec.const 5)) ?_ ?_
    · have hq := Primrec.unpair.comp (Primrec.snd.comp hp)
      refine Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOFormula)).comp (Primrec.fst.comp hq))
        (Primrec.const []) ?_
      unfold Primrec₂
      refine Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOFormula)).comp (Primrec.snd.comp (hq.comp Primrec.fst)))
        (Primrec.const []) ?_
      unfold Primrec₂
      have hqs : Primrec fun z :
          (((ℕ × ConfExtraMode) × (List ℕ × ConfFOFormula)) × ConfFOFormula) × ConfFOFormula =>
          z.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      exact Primrec.list_cons.comp
        (hqs.pair (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (hqs.pair Primrec.snd) (Primrec.const []))
    · refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp) (Primrec.const 6)) ?_
        (Primrec.const [])
      refine Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOFormula)).comp (Primrec.snd.comp hp))
        (Primrec.const []) ?_
      unfold Primrec₂
      refine Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
      unfold Primrec₂
      exact (Primrec.list_append.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).pair
        (Primrec.snd.comp Primrec.fst)
  have hg : Primrec₂ g := by
    unfold Primrec₂
    refine Primrec.option_some.comp ?_
    have hNQ : Primrec fun z :
        (ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula) =>
        z.1.1 := Primrec.fst.comp Primrec.fst
    have hmode : Primrec fun z :
        (ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula) =>
        z.1.2 := Primrec.snd.comp Primrec.fst
    have hqs : Primrec fun z :
        (ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula) =>
        z.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hc : Primrec fun z :
        (ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula) =>
        Encodable.encode z.2.1.2 :=
      Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hp : Primrec fun z :
        (ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula) =>
        Nat.unpair (Encodable.encode z.2.1.2 - 1) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hc (Primrec.const 1))
    have htag := Primrec.fst.comp hp
    have hpay := Primrec.snd.comp hp
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const TraceFOFormula.falsum) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const TraceFOFormula.falsum) ?_
      unfold Primrec₂
      have hs1 : Primrec fun q :
          ((ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula)) ×
            (ConfFOTerm × ConfFOTerm) => q.2.1.stateOf q.1.2.1.1 :=
        ConfFOTerm.primrec_stateOf.comp (hqs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      have hs2 : Primrec fun q :
          ((ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula)) ×
            (ConfFOTerm × ConfFOTerm) => q.2.2.stateOf q.1.2.1.1 :=
        ConfFOTerm.primrec_stateOf.comp (hqs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      exact primrec_ite_bool (Primrec.beq.comp hs1 hs2)
        (TraceFOFormula.primrec_equal.comp
          (ConfFOTerm.primrec_toTraceTerm.comp (Primrec.fst.comp Primrec.snd))
          (ConfFOTerm.primrec_toTraceTerm.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const TraceFOFormula.falsum)
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := ℕ × ConfFOTerm)).comp hpay)
        (Primrec.const TraceFOFormula.falsum) ?_
      unfold Primrec₂
      exact primrec_ite_bool
        (Primrec.beq.comp
          (ConfFOTerm.primrec_stateOf.comp (hqs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.const TraceFOFormula.top) (Primrec.const TraceFOFormula.falsum)
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const TraceFOFormula.falsum) ?_
      unfold Primrec₂
      exact TraceFOFormula.primrec_step.comp
        (((ConfFOTerm.primrec_stateOf.comp (hqs.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)).pair
          (ConfFOTerm.primrec_stateOf.comp (hqs.comp Primrec.fst)
            (Primrec.snd.comp Primrec.snd))).pair
        ((ConfFOTerm.primrec_toTraceTerm.comp (Primrec.fst.comp Primrec.snd)).pair
          (ConfFOTerm.primrec_toTraceTerm.comp (Primrec.snd.comp Primrec.snd))))
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const TraceFOFormula.falsum) ?_
      unfold Primrec₂
      exact TraceFOFormula.primrec_reach.comp
        (((ConfFOTerm.primrec_stateOf.comp (hqs.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)).pair
          (ConfFOTerm.primrec_stateOf.comp (hqs.comp Primrec.fst)
            (Primrec.snd.comp Primrec.snd))).pair
        ((ConfFOTerm.primrec_toTraceTerm.comp (Primrec.fst.comp Primrec.snd)).pair
          (ConfFOTerm.primrec_toTraceTerm.comp (Primrec.snd.comp Primrec.snd))))
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := List ConfFOTerm)).comp hpay)
        (Primrec.const TraceFOFormula.falsum) ?_
      unfold Primrec₂
      exact primrec_translateExtra.comp
        (((hNQ.comp Primrec.fst).pair (hmode.comp Primrec.fst)).pair
          ((hqs.comp Primrec.fst).pair Primrec.snd))
    have hr0 : Primrec fun z :
        (ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula) =>
        z.2.2.getD 0 .falsum :=
      primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
        (Primrec.const TraceFOFormula.falsum)
    have hr1 : Primrec fun z :
        (ℕ × ConfExtraMode) × ((List ℕ × ConfFOFormula) × List TraceFOFormula) =>
        z.2.2.getD 1 .falsum :=
      primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
        (Primrec.const TraceFOFormula.falsum)
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (TraceFOFormula.primrec_imp.comp hr0 hr1) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) ?_
      (Primrec.const TraceFOFormula.falsum)
    exact Primrec.list_foldr
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (TraceFOFormula.primrec_all.comp Primrec.snd).to₂)
      (Primrec.const TraceFOFormula.top)
      (TraceFOFormula.primrec_and.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hrec : Primrec₂ f := by
    refine Primrec.nat_omega_rec f hm hl hg ?_ ?_
    · rintro ⟨NQ, mode⟩ ⟨qs, φ⟩ b' hb'
      cases φ with
      | falsum => simp [l, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_falsum] at hb'
      | equal _ _ => simp [l, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_equal] at hb'
      | state _ _ => simp [l, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_state] at hb'
      | step _ _ => simp [l, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_step] at hb'
      | reach _ _ => simp [l, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_reach] at hb'
      | extra _ => simp [l, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_extra] at hb'
      | imp φ₁ φ₂ =>
        simp only [l, m, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_imp, Nat.succ_ne_zero,
          ↓reduceIte,
          Nat.add_sub_cancel, Nat.unpair_pair,
          show Encodable.decode (α :=
            ConfFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          show Encodable.decode (α :=
            ConfFOFormula) φ₂.encodeNat = some φ₂ from φ₂.decodeNat_encodeNat,
          List.mem_cons, List.not_mem_nil, or_false] at hb' ⊢
        rcases hb' with rfl | rfl
        · exact Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair 5 _))
        · exact Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair 5 _))
      | all φ₁ =>
        simp only [l, m, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_all, Nat.succ_ne_zero,
          Nat.reduceEqDiff, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair,
          show Encodable.decode (α := ConfFOFormula) φ₁.encodeNat = some φ₁ from
            φ₁.decodeNat_encodeNat,
          List.mem_map] at hb' ⊢
        obtain ⟨q, _, rfl⟩ := hb'
        exact Nat.lt_succ_of_le (Nat.right_le_pair 6 _)
    · rintro ⟨NQ, mode⟩ ⟨qs, φ⟩
      cases φ with
      | falsum =>
        simp [f, l, g, translateConfFOFormula_falsum, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat_falsum]
      | equal t₁ t₂ =>
        simp [f, l, g, translateConfFOFormula_equal, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat_equal, Encodable.encodek]
      | state p t =>
        simp [f, l, g, translateConfFOFormula_state, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat_state, Encodable.encodek]
      | step t₁ t₂ =>
        simp [f, l, g, translateConfFOFormula_step, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat_step, Encodable.encodek]
      | reach t₁ t₂ =>
        simp [f, l, g, translateConfFOFormula_reach, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat_reach, Encodable.encodek]
      | extra args =>
        cases mode with
        | none =>
          simp [f, l, g, translateConfFOFormula_extra_none, ConfFOFormula.encode_eq,
            ConfFOFormula.encodeNat_extra, Encodable.encodek]
        | fixedTuple _ =>
          simp [f, l, g, translateConfFOFormula_extra_fixedTuple, ConfFOFormula.encode_eq,
            ConfFOFormula.encodeNat_extra, Encodable.encodek]
        | anyStateUnary =>
          simp [f, l, g, translateConfFOFormula_extra_anyStateUnary, ConfFOFormula.encode_eq,
            ConfFOFormula.encodeNat_extra, Encodable.encodek]
        | statePairRel =>
          cases args with
          | nil =>
            simp [f, l, g, translateConfFOFormula_extra_statePairRel_nil, ConfFOFormula.encode_eq,
              ConfFOFormula.encodeNat_extra]
          | cons t₁ rest =>
            cases rest with
            | nil =>
              simp [f, l, g, translateConfFOFormula_extra_statePairRel_singleton,
                ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_extra, Encodable.encodek]
            | cons t₂ rest' =>
              cases rest' with
              | nil =>
                simp [f, l, g, translateConfFOFormula_extra_statePairRel_pair,
                  ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_extra, Encodable.encodek]
              | cons _ _ =>
                simp [f, l, g, translateConfFOFormula_extra_statePairRel_cons3,
                  ConfFOFormula.encode_eq, ConfFOFormula.encodeNat_extra, Encodable.encodek]
      | imp φ₁ φ₂ =>
        simp [f, l, g, translateConfFOFormula_imp, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat_imp,
          show Encodable.decode (α :=
            ConfFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          show Encodable.decode (α :=
            ConfFOFormula) φ₂.encodeNat = some φ₂ from φ₂.decodeNat_encodeNat]
      | all φ₁ =>
        simp [f, l, g, translateConfFOFormula_all, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat_all,
          show Encodable.decode (α :=
            ConfFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          List.map_map, Function.comp_def]
  exact hrec

namespace FinNFA

theorem primrec_projLastMany {α : Type*} [Primcodable α]
    {M emptyIdx n r : α → ℕ} {A : α → FinNFA}
    (hM : Primrec M) (he : Primrec emptyIdx) (hn : Primrec n) (hr : Primrec r) (hA : Primrec A) :
    Primrec fun a => projLastMany (M a) (emptyIdx a) (n a) (r a) (A a) := by
  have hfold : Primrec fun a =>
      (List.range (r a)).reverse.foldl
        (fun acc j => projLastNFA (M a) (n a + j) (emptyIdx a) acc) (A a) := by
    refine Primrec.list_foldl
      (h := fun a (p : FinNFA × ℕ) => projLastNFA (M a) (n a + p.2) (emptyIdx a) p.1)
      (Primrec.list_reverse.comp (Primrec.list_range.comp hr)) hA ?_
    unfold Primrec₂
    exact primrec_projLastNFA (hM.comp Primrec.fst)
      (Primrec.nat_add.comp (hn.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (he.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  refine hfold.of_eq fun a => ?_
  have hgen : ∀ k B,
      (List.range k).reverse.foldl
        (fun acc j => projLastNFA (M a) (n a + j) (emptyIdx a) acc) B =
        projLastMany (M a) (emptyIdx a) (n a) k B := by
    intro k
    induction k with
    | zero => intro B; rfl
    | succ k ih =>
      intro B
      simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.foldl_cons, projLastMany_succ]
      exact ih _
  exact hgen (r a) (A a)

theorem primrec_constTraceNFA {α : Type*} [Primcodable α]
    {S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ} {w : α → List ℕ}
    (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hefnf : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx) (hw : Primrec w) :
    Primrec fun a => constTraceNFA (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (w a) :=
  primrec_recToFNFNFA hS hM he hdep hefnf hind hidx (primrec_traceWordNFA hS hdep hw)

theorem primrec_applyTermsNFA {α : Type*} [Primcodable α]
    {S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ} {n : α → ℕ} {args : α → List TraceFOTerm} {A_R : α → FinNFA}
    (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hefnf : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (hn : Primrec n) (hargs : Primrec args) (hR : Primrec A_R) :
    Primrec fun a => applyTermsNFA (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (n a) (args a) (A_R a) := by
  have hr : Primrec fun a => (args a).length := Primrec.list_length.comp hargs
  have htot : Primrec fun a => n a + (args a).length := Primrec.nat_add.comp hn hr
  have hbase : Primrec fun a =>
      liftRelNFA (M a) (efnfStep a) (n a + (args a).length)
        ((List.range (args a).length).map (n a + ·)) (A_R a) :=
    primrec_liftRelNFA hM hefnf htot
      (Primrec.list_map (Primrec.list_range.comp hr)
        (Primrec.nat_add.comp (hn.comp Primrec.fst) Primrec.snd).to₂)
      hR
  have hfold : Primrec fun a =>
      (args a).zipIdx.foldl
        (fun acc p =>
          let step :=
            match p.1 with
            | .var i => eqTrackNFA (M a) (efnfStep a) (n a + (args a).length) (n a + p.2) i
            | .const w =>
              liftRelNFA (M a) (efnfStep a) (n a + (args a).length) [n a + p.2]
                (constTraceNFA (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
                  (indepMask a) (maskToIdx a) w)
          acc.inter step)
        (liftRelNFA (M a) (efnfStep a) (n a + (args a).length)
          ((List.range (args a).length).map (n a + ·)) (A_R a)) := by
    refine Primrec.list_foldl
      (h := fun a (sb : FinNFA × (TraceFOTerm × ℕ)) =>
        sb.1.inter
          (match sb.2.1 with
          | .var i => eqTrackNFA (M a) (efnfStep a) (n a + (args a).length) (n a + sb.2.2) i
          | .const w =>
            liftRelNFA (M a) (efnfStep a) (n a + (args a).length) [n a + sb.2.2]
              (constTraceNFA (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
                (indepMask a) (maskToIdx a) w)))
      (primrec_list_zipIdx hargs) hbase ?_
    unfold Primrec₂
    have hstep : Primrec fun q : α × (FinNFA × (TraceFOTerm × ℕ)) =>
        match q.2.2.1 with
        | .var i => eqTrackNFA (M q.1) (efnfStep q.1) (n q.1 + (args q.1).length) (n q.1 +
          q.2.2.2) i
        | .const w =>
          liftRelNFA (M q.1) (efnfStep q.1) (n q.1 + (args q.1).length) [n q.1 + q.2.2.2]
            (constTraceNFA (S q.1) (M q.1) (emptyIdx q.1) (dep q.1) (efnfStep q.1)
              (indepMask q.1) (maskToIdx q.1) w) := by
      refine TraceFOTerm.primrec_cases (t := fun q : α × (FinNFA × (TraceFOTerm × ℕ)) => q.2.2.1)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) ?_ ?_
      · unfold Primrec₂
        exact primrec_eqTrackNFA
          (M := fun z : (α × (FinNFA × (TraceFOTerm × ℕ))) × ℕ => M z.1.1)
          (efnfStep := fun z : (α × (FinNFA × (TraceFOTerm × ℕ))) × ℕ => efnfStep z.1.1)
          (hM.comp (Primrec.fst.comp Primrec.fst))
          (hefnf.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
          (htot.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp (hn.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          Primrec.snd
      · unfold Primrec₂
        have hct := primrec_constTraceNFA
          (S := fun z : (α × (FinNFA × (TraceFOTerm × ℕ))) × List ℕ => S z.1.1)
          (M := fun z => M z.1.1) (emptyIdx := fun z => emptyIdx z.1.1)
          (dep := fun z => dep z.1.1) (efnfStep := fun z => efnfStep z.1.1)
          (indepMask := fun z => indepMask z.1.1) (maskToIdx := fun z => maskToIdx z.1.1)
          (hS.comp (Primrec.fst.comp Primrec.fst))
          (hM.comp (Primrec.fst.comp Primrec.fst))
          (he.comp (Primrec.fst.comp Primrec.fst))
          (hdep.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
          (hefnf.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
          (hind.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
          (hidx.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
          Primrec.snd
        exact primrec_liftRelNFA
          (M := fun z : (α × (FinNFA × (TraceFOTerm × ℕ))) × List ℕ => M z.1.1)
          (efnfStep := fun z : (α × (FinNFA × (TraceFOTerm × ℕ))) × List ℕ => efnfStep z.1.1)
          (hM.comp (Primrec.fst.comp Primrec.fst))
          (hefnf.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
          (htot.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.list_cons.comp
            (Primrec.nat_add.comp (hn.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.const []))
          hct
    exact primrec₂_inter.comp (Primrec.fst.comp Primrec.snd) hstep
  exact primrec_projLastMany hM he hn hr hfold

end FinNFA

namespace FinTPDS

private theorem primrec_idRelNFA_gen {α : Type*} [Primcodable α]
    {P : α → FinTPDS} (hP : Primrec P) :
    Primrec fun a => FinNFA.idRelNFA (P a).numIndepSets (P a).efnfStepFn :=
  FinNFA.primrec_idRelNFA (efnfStep := fun a => (P a).efnfStepFn)
    (primrec_numIndepSets.comp hP)
    (primrec_efnfStepFn.comp ((hP.comp Primrec.fst).pair Primrec.snd))

private theorem primrec_stepRelNFA_gen {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {p q : α → ℕ}
    (hP : Primrec P) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a =>
      FinNFA.stepRelNFA (P a).numAlpha (P a).numIndepSets 0 (P a).depFn (P a).efnfStepFn
        (P a).indepMaskFn (P a).maskToIdxFn (P a).validTrans (p a) (q a) :=
  FinNFA.primrec_stepRelNFA
    (dep := fun a => (P a).depFn) (efnfStep := fun a => (P a).efnfStepFn)
    (indepMask := fun a => (P a).indepMaskFn) (maskToIdx := fun a => (P a).maskToIdxFn)
    (primrec_numAlpha.comp hP) (primrec_numIndepSets.comp hP) (Primrec.const 0)
    (primrec_depFn.comp ((hP.comp Primrec.fst).pair Primrec.snd))
    (primrec_efnfStepFn.comp ((hP.comp Primrec.fst).pair Primrec.snd))
    (primrec₂_indepMaskFn.comp (hP.comp Primrec.fst) Primrec.snd).to₂
    (primrec₂_maskToIdxFn.comp (hP.comp Primrec.fst) Primrec.snd).to₂
    (primrec_validTrans.comp hP) hp hq

private theorem primrec_reachRelNFA_gen {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {p q : α → ℕ}
    (hP : Primrec P) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => (P a).reachRelNFA (p a) (q a) :=
  primrec_reachRelNFA.comp (hP.pair (hp.pair hq))

private theorem primrec_complRelNFA_gen {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {n : α → ℕ} {A : α → FinNFA}
    (hP : Primrec P) (hn : Primrec n) (hA : Primrec A) :
    Primrec fun a => FinNFA.complRelNFA (P a).numIndepSets (P a).efnfStepFn (n a) (A a) :=
  FinNFA.primrec_complRelNFA (efnfStep := fun a => (P a).efnfStepFn)
    (primrec_numIndepSets.comp hP)
    (primrec_efnfStepFn.comp ((hP.comp Primrec.fst).pair Primrec.snd)) hn hA

private theorem primrec_projLastNFA_gen {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {n : α → ℕ} {A : α → FinNFA}
    (hP : Primrec P) (hn : Primrec n) (hA : Primrec A) :
    Primrec fun a => FinNFA.projLastNFA (P a).numIndepSets (n a) 0 (A a) :=
  FinNFA.primrec_projLastNFA (primrec_numIndepSets.comp hP) hn (Primrec.const 0) hA

private theorem primrec_applyTermsNFA_gen {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {n : α → ℕ} {args : α → List TraceFOTerm} {A_R : α → FinNFA}
    (hP : Primrec P) (hn : Primrec n) (hargs : Primrec args) (hR : Primrec A_R) :
    Primrec fun a =>
      FinNFA.applyTermsNFA (P a).numAlpha (P a).numIndepSets 0 (P a).depFn (P a).efnfStepFn
        (P a).indepMaskFn (P a).maskToIdxFn (n a) (args a) (A_R a) :=
  FinNFA.primrec_applyTermsNFA
    (dep := fun a => (P a).depFn) (efnfStep := fun a => (P a).efnfStepFn)
    (indepMask := fun a => (P a).indepMaskFn) (maskToIdx := fun a => (P a).maskToIdxFn)
    (primrec_numAlpha.comp hP) (primrec_numIndepSets.comp hP) (Primrec.const 0)
    (primrec_depFn.comp ((hP.comp Primrec.fst).pair Primrec.snd))
    (primrec_efnfStepFn.comp ((hP.comp Primrec.fst).pair Primrec.snd))
    (primrec₂_indepMaskFn.comp (hP.comp Primrec.fst) Primrec.snd).to₂
    (primrec₂_maskToIdxFn.comp (hP.comp Primrec.fst) Primrec.snd).to₂
    hn hargs hR

private def evalStepG (a : FinTPDS × List (ℕ × FinNFA))
    (q : (ℕ × TraceFOFormula) × List FinNFA) : Option FinNFA :=
  let P := a.1
  let extraNFAs := a.2
  let n := q.1.1
  let c := Encodable.encode q.1.2
  some <|
    if c = 0 then FinNFA.empty
    else
      let p := Nat.unpair (c - 1)
      if p.1 = 0 then
        Option.casesOn (Encodable.decode (α := TraceFOTerm × TraceFOTerm) p.2) FinNFA.empty
          fun x =>
            FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
              P.indepMaskFn P.maskToIdxFn n [x.1, x.2]
              (FinNFA.idRelNFA P.numIndepSets P.efnfStepFn)
      else if p.1 = 1 then
        Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2)
          FinNFA.empty fun x =>
            FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
              P.indepMaskFn P.maskToIdxFn n [x.2.1, x.2.2]
              (FinNFA.stepRelNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
                P.indepMaskFn P.maskToIdxFn P.validTrans x.1.1 x.1.2)
      else if p.1 = 2 then
        Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2)
          FinNFA.empty fun x =>
            FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
              P.indepMaskFn P.maskToIdxFn n [x.2.1, x.2.2]
              (P.reachRelNFA x.1.1 x.1.2)
      else if p.1 = 3 then
        Option.casesOn (Encodable.decode (α := ℕ × List TraceFOTerm) p.2) FinNFA.empty
          fun x =>
            FinNFA.applyTermsNFA P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
              P.indepMaskFn P.maskToIdxFn n x.2 (extraNFAs.getD x.1 (0, FinNFA.empty)).2
      else if p.1 = 4 then
        (FinNFA.complRelNFA P.numIndepSets P.efnfStepFn n (q.2.getD 0 FinNFA.empty)).union
          (q.2.getD 1 FinNFA.empty)
      else if p.1 = 5 then
        FinNFA.complRelNFA P.numIndepSets P.efnfStepFn n
          (FinNFA.projLastNFA P.numIndepSets n 0
            (FinNFA.complRelNFA P.numIndepSets P.efnfStepFn (n + 1) (q.2.getD 0 FinNFA.empty)))
      else FinNFA.empty

private theorem primrec_evalStepG_atom0 {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {n pay : α → ℕ} (hP : Primrec P) (hn : Primrec n) (hpay : Primrec pay) :
    Primrec fun z =>
      Option.casesOn (motive := fun _ => FinNFA)
        (Encodable.decode (α := TraceFOTerm × TraceFOTerm) (pay z)) FinNFA.empty
        fun x =>
          FinNFA.applyTermsNFA (P z).numAlpha (P z).numIndepSets 0 (P z).depFn (P z).efnfStepFn
            (P z).indepMaskFn (P z).maskToIdxFn (n z) [x.1, x.2]
            (FinNFA.idRelNFA (P z).numIndepSets (P z).efnfStepFn) := by
  refine Primrec.option_casesOn
    ((Primrec.decode (α := TraceFOTerm × TraceFOTerm)).comp hpay) (Primrec.const FinNFA.empty) ?_
  unfold Primrec₂
  exact primrec_applyTermsNFA_gen (hP.comp Primrec.fst) (hn.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
    (primrec_idRelNFA_gen (hP.comp Primrec.fst))

private theorem primrec_evalStepG_atom1 {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {n pay : α → ℕ} (hP : Primrec P) (hn : Primrec n) (hpay : Primrec pay) :
    Primrec fun z =>
      Option.casesOn (motive := fun _ => FinNFA)
        (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) (pay z))
        FinNFA.empty fun x =>
          FinNFA.applyTermsNFA (P z).numAlpha (P z).numIndepSets 0 (P z).depFn (P z).efnfStepFn
            (P z).indepMaskFn (P z).maskToIdxFn (n z) [x.2.1, x.2.2]
            (FinNFA.stepRelNFA (P z).numAlpha (P z).numIndepSets 0 (P z).depFn (P z).efnfStepFn
              (P z).indepMaskFn (P z).maskToIdxFn (P z).validTrans x.1.1 x.1.2) := by
  refine Primrec.option_casesOn
    ((Primrec.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm))).comp hpay)
    (Primrec.const FinNFA.empty) ?_
  unfold Primrec₂
  exact primrec_applyTermsNFA_gen (hP.comp Primrec.fst) (hn.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])))
    (primrec_stepRelNFA_gen (hP.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))

private theorem primrec_evalStepG_atom2 {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {n pay : α → ℕ} (hP : Primrec P) (hn : Primrec n) (hpay : Primrec pay) :
    Primrec fun z =>
      Option.casesOn (motive := fun _ => FinNFA)
        (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) (pay z))
        FinNFA.empty fun x =>
          FinNFA.applyTermsNFA (P z).numAlpha (P z).numIndepSets 0 (P z).depFn (P z).efnfStepFn
            (P z).indepMaskFn (P z).maskToIdxFn (n z) [x.2.1, x.2.2]
            ((P z).reachRelNFA x.1.1 x.1.2) := by
  refine Primrec.option_casesOn
    ((Primrec.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm))).comp hpay)
    (Primrec.const FinNFA.empty) ?_
  unfold Primrec₂
  exact primrec_applyTermsNFA_gen (hP.comp Primrec.fst) (hn.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])))
    (primrec_reachRelNFA_gen (hP.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))

private theorem primrec_evalStepG_atom3 {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {ex : α → List (ℕ × FinNFA)} {n pay : α → ℕ}
    (hP : Primrec P) (hex : Primrec ex) (hn : Primrec n) (hpay : Primrec pay) :
    Primrec fun z =>
      Option.casesOn (motive := fun _ => FinNFA)
        (Encodable.decode (α := ℕ × List TraceFOTerm) (pay z)) FinNFA.empty
        fun x =>
          FinNFA.applyTermsNFA (P z).numAlpha (P z).numIndepSets 0 (P z).depFn (P z).efnfStepFn
            (P z).indepMaskFn (P z).maskToIdxFn (n z) x.2
            ((ex z).getD x.1 (0, FinNFA.empty)).2 := by
  refine Primrec.option_casesOn
    ((Primrec.decode (α := ℕ × List TraceFOTerm)).comp hpay) (Primrec.const FinNFA.empty) ?_
  unfold Primrec₂
  exact primrec_applyTermsNFA_gen (hP.comp Primrec.fst) (hn.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd)
    (Primrec.snd.comp
      (primrec_list_getD (hex.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
        (Primrec.const (0, FinNFA.empty))))

private theorem primrec_evalStepG : Primrec₂ evalStepG := by
  unfold Primrec₂ evalStepG
  refine Primrec.option_some.comp ?_
  have hP : Primrec fun z :
      (FinTPDS × List (ℕ × FinNFA)) × ((ℕ × TraceFOFormula) × List FinNFA) => z.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hex : Primrec fun z :
      (FinTPDS × List (ℕ × FinNFA)) × ((ℕ × TraceFOFormula) × List FinNFA) => z.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hn : Primrec fun z :
      (FinTPDS × List (ℕ × FinNFA)) × ((ℕ × TraceFOFormula) × List FinNFA) => z.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec fun z :
      (FinTPDS × List (ℕ × FinNFA)) × ((ℕ × TraceFOFormula) × List FinNFA) =>
      Encodable.encode z.2.1.2 :=
    Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hp : Primrec fun z :
      (FinTPDS × List (ℕ × FinNFA)) × ((ℕ × TraceFOFormula) × List FinNFA) =>
      Nat.unpair (Encodable.encode z.2.1.2 - 1) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp hc (Primrec.const 1))
  have htag := Primrec.fst.comp hp
  have hpay := Primrec.snd.comp hp
  have hr0 : Primrec fun z :
      (FinTPDS × List (ℕ × FinNFA)) × ((ℕ × TraceFOFormula) × List FinNFA) =>
      z.2.2.getD 0 FinNFA.empty :=
    primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
      (Primrec.const FinNFA.empty)
  have hr1 : Primrec fun z :
      (FinTPDS × List (ℕ × FinNFA)) × ((ℕ × TraceFOFormula) × List FinNFA) =>
      z.2.2.getD 1 FinNFA.empty :=
    primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
      (Primrec.const FinNFA.empty)
  exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const FinNFA.empty)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (primrec_evalStepG_atom0 hP hn hpay)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) (primrec_evalStepG_atom1 hP hn hpay)
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) (primrec_evalStepG_atom2 hP hn hpay)
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
            (primrec_evalStepG_atom3 hP hex hn hpay)
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
              (FinNFA.primrec₂_union.comp (primrec_complRelNFA_gen hP hn hr0) hr1)
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
                (primrec_complRelNFA_gen hP hn
                  (primrec_projLastNFA_gen hP hn
                    (primrec_complRelNFA_gen hP (Primrec.succ.comp hn) hr0)))
                (Primrec.const FinNFA.empty)))))))

theorem primrec_evalTraceFOFormulaNFA :
    Primrec fun p : (FinTPDS × List (ℕ × FinNFA)) × (ℕ × TraceFOFormula) =>
      p.1.1.evalTraceFOFormulaNFA p.1.2 p.2.1 p.2.2 := by
  let f : (FinTPDS × List (ℕ × FinNFA)) → (ℕ × TraceFOFormula) → FinNFA :=
    fun a b => a.1.evalTraceFOFormulaNFA a.2 b.1 b.2
  let m : (FinTPDS × List (ℕ × FinNFA)) → (ℕ × TraceFOFormula) → ℕ :=
    fun _ b => Encodable.encode b.2
  let l : (FinTPDS × List (ℕ × FinNFA)) → (ℕ × TraceFOFormula) → List (ℕ × TraceFOFormula) :=
    fun _ b =>
      let c := Encodable.encode b.2
      if c = 0 then []
      else
        let p := Nat.unpair (c - 1)
        if p.1 = 4 then
          Option.casesOn (Encodable.decode (α := TraceFOFormula) (Nat.unpair p.2).1) [] fun φ₁ =>
            Option.casesOn (Encodable.decode (α := TraceFOFormula) (Nat.unpair p.2).2) [] fun φ₂ =>
              [(b.1, φ₁), (b.1, φ₂)]
        else if p.1 = 5 then
          Option.casesOn (Encodable.decode (α := TraceFOFormula) p.2) [] fun φ₁ =>
            [(b.1 + 1, φ₁)]
        else []
  have hm : Primrec₂ m := (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)).to₂
  have hl : Primrec₂ l := by
    unfold Primrec₂
    have hc : Primrec fun z : (FinTPDS × List (ℕ × FinNFA)) × (ℕ × TraceFOFormula) =>
        Encodable.encode z.2.2 := Primrec.encode.comp (Primrec.snd.comp Primrec.snd)
    have hp : Primrec fun z : (FinTPDS × List (ℕ × FinNFA)) × (ℕ × TraceFOFormula) =>
        Nat.unpair (Encodable.encode z.2.2 - 1) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hc (Primrec.const 1))
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const []) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp) (Primrec.const 4)) ?_ ?_
    · have hq := Primrec.unpair.comp (Primrec.snd.comp hp)
      refine Primrec.option_casesOn
        ((Primrec.decode (α := TraceFOFormula)).comp (Primrec.fst.comp hq))
        (Primrec.const []) ?_
      unfold Primrec₂
      refine Primrec.option_casesOn
        ((Primrec.decode (α := TraceFOFormula)).comp (Primrec.snd.comp (hq.comp Primrec.fst)))
        (Primrec.const []) ?_
      unfold Primrec₂
      have hn : Primrec fun z :
          (((FinTPDS × List (ℕ × FinNFA)) × (ℕ × TraceFOFormula)) × TraceFOFormula) ×
            TraceFOFormula => z.1.1.2.1 :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      exact Primrec.list_cons.comp
        (hn.pair (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (hn.pair Primrec.snd) (Primrec.const []))
    · refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp) (Primrec.const 5)) ?_
        (Primrec.const [])
      refine Primrec.option_casesOn
        ((Primrec.decode (α := TraceFOFormula)).comp (Primrec.snd.comp hp))
        (Primrec.const []) ?_
      unfold Primrec₂
      exact Primrec.list_cons.comp
        ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
        (Primrec.const [])
  have hrec : Primrec₂ f := by
    refine Primrec.nat_omega_rec f hm hl primrec_evalStepG ?_ ?_
    · rintro a ⟨n, φ⟩ b' hb'
      cases φ with
      | falsum => simp [l, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat_falsum] at hb'
      | equal _ _ => simp [l, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat_equal] at hb'
      | step _ _ _ _ => simp [l, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat_step] at hb'
      | reach _ _ _ _ => simp [l, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat_reach] at hb'
      | extra _ _ => simp [l, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat_extra] at hb'
      | imp φ₁ φ₂ =>
        simp only [l, m, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat_imp, Nat.succ_ne_zero,
          ↓reduceIte,
          Nat.add_sub_cancel, Nat.unpair_pair,
          show Encodable.decode (α :=
            TraceFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          show Encodable.decode (α :=
            TraceFOFormula) φ₂.encodeNat = some φ₂ from φ₂.decodeNat_encodeNat,
          List.mem_cons, List.not_mem_nil, or_false] at hb' ⊢
        rcases hb' with rfl | rfl
        · exact Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair 4 _))
        · exact Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair 4 _))
      | all φ₁ =>
        simp only [l, m, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat_all, Nat.succ_ne_zero,
          Nat.reduceEqDiff, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair,
          show Encodable.decode (α := TraceFOFormula) φ₁.encodeNat = some φ₁ from
            φ₁.decodeNat_encodeNat,
          List.mem_singleton] at hb' ⊢
        rw [hb']
        exact Nat.lt_succ_of_le (Nat.right_le_pair 5 _)
    · rintro ⟨P, extraNFAs⟩ ⟨n, φ⟩
      cases φ with
      | falsum =>
        simp [f, evalStepG, FinTPDS.evalTraceFOFormulaNFA_falsum, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat_falsum]
      | equal t₁ t₂ =>
        simp [f, evalStepG, FinTPDS.evalTraceFOFormulaNFA_equal, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat_equal, Encodable.encodek]
      | step p q t₁ t₂ =>
        simp [f, evalStepG, FinTPDS.evalTraceFOFormulaNFA_step, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat_step, Encodable.encodek]
      | reach p q t₁ t₂ =>
        simp [f, evalStepG, FinTPDS.evalTraceFOFormulaNFA_reach, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat_reach, Encodable.encodek]
      | extra id args =>
        simp [f, evalStepG, FinTPDS.evalTraceFOFormulaNFA_extra, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat_extra, Encodable.encodek]
      | imp φ₁ φ₂ =>
        simp [f, l, evalStepG, FinTPDS.evalTraceFOFormulaNFA_imp, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat_imp,
          show Encodable.decode (α :=
            TraceFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          show Encodable.decode (α :=
            TraceFOFormula) φ₂.encodeNat = some φ₂ from φ₂.decodeNat_encodeNat]
      | all φ₁ =>
        simp [f, l, evalStepG, FinTPDS.evalTraceFOFormulaNFA_all, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat_all,
          show Encodable.decode (α :=
            TraceFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat]
  exact hrec

theorem primrec_decideTraceFOSentenceWithExtra :
    Primrec fun p : (FinTPDS × List (ℕ × FinNFA)) × TraceFOFormula =>
      p.1.1.decideTraceFOSentenceWithExtra p.1.2 p.2 :=
  FinNFA.primrec_acceptsNil.comp
    (primrec_evalTraceFOFormulaNFA.comp (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd)))

theorem primrec_decideTraceFOSentence :
    Primrec₂ FinTPDS.decideTraceFOSentence := by
  unfold Primrec₂
  exact primrec_decideTraceFOSentenceWithExtra.comp
    ((Primrec.fst.pair (Primrec.const [])).pair Primrec.snd)

private theorem primrec_decideTrace_gen {α : Type*} [Primcodable α]
    {P : α → FinTPDS} {ex : α → List (ℕ × FinNFA)} {φ : α → TraceFOFormula}
    (hP : Primrec P) (hex : Primrec ex) (hφ : Primrec φ) :
    Primrec fun a => (P a).decideTraceFOSentenceWithExtra (ex a) (φ a) :=
  primrec_decideTraceFOSentenceWithExtra.comp ((hP.pair hex).pair hφ)

private theorem decideConfFOSentenceWithExtra_eq (P : FinTPDS) (mode : ConfExtraMode)
    (extraNFAs : List (ℕ × FinNFA)) (φ : ConfFOFormula) :
    P.decideConfFOSentenceWithExtra mode extraNFAs φ =
      P.decideTraceFOSentenceWithExtra extraNFAs (translateConfFOFormula P.numStates mode [] φ) :=
  rfl

private theorem primrec_translateConf_gen {α : Type*} [Primcodable α]
    {NQ : α → ℕ} {mode : α → ConfExtraMode} {qs : α → List ℕ} {φ : α → ConfFOFormula}
    (hNQ : Primrec NQ) (hmode : Primrec mode) (hqs : Primrec qs) (hφ : Primrec φ) :
    Primrec fun a => translateConfFOFormula (NQ a) (mode a) (qs a) (φ a) :=
  primrec_translateConfFOFormula.comp ((hNQ.pair hmode).pair (hqs.pair hφ))

theorem primrec_decideConfFOSentenceWithExtra :
    Primrec fun p : ((FinTPDS × ConfExtraMode) × List (ℕ × FinNFA)) × ConfFOFormula =>
      p.1.1.1.decideConfFOSentenceWithExtra p.1.1.2 p.1.2 p.2 := by
  have hP : Primrec fun p : ((FinTPDS × ConfExtraMode) × List (ℕ × FinNFA)) × ConfFOFormula =>
      p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hmode : Primrec fun p : ((FinTPDS × ConfExtraMode) × List (ℕ × FinNFA)) × ConfFOFormula =>
      p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hex : Primrec fun p : ((FinTPDS × ConfExtraMode) × List (ℕ × FinNFA)) × ConfFOFormula =>
      p.1.2 := Primrec.snd.comp Primrec.fst
  have htr : Primrec fun p : ((FinTPDS × ConfExtraMode) × List (ℕ × FinNFA)) × ConfFOFormula =>
      translateConfFOFormula p.1.1.1.numStates p.1.1.2 [] p.2 :=
    primrec_translateConf_gen (primrec_numStates.comp hP) hmode
      (Primrec.const ([] : List ℕ)) Primrec.snd
  exact (primrec_decideTrace_gen hP hex htr).of_eq fun p =>
    (decideConfFOSentenceWithExtra_eq p.1.1.1 p.1.1.2 p.1.2 p.2).symm

theorem primrec_decideConfFOSentence :
    Primrec₂ FinTPDS.decideConfFOSentence := by
  unfold Primrec₂
  exact (primrec_decideConfFOSentenceWithExtra.comp
    (((Primrec.fst.pair (Primrec.const ConfExtraMode.none)).pair (Primrec.const [])).pair
      Primrec.snd)).of_eq fun _ => rfl

/-! ### Section 5 Main Theorems: `T-semi-main`, `T-main`, and Section 5 Remark -/

/-- **Theorem `T-semi-main`** (uniform version, `main.tex` lines 512–523 & Section 5 lines
1494–1515): there is a single computable procedure (`decideTraceFOSentence`) deciding the
first-order theory of `𝒮(𝒫)` uniformly over all loop-connected tPDSs `𝒫`. Moreover, every Mathlib
`FirstOrder.Language.Sentence (traceStructLang P.toPushdownSystem)` is represented by a valid
`TraceFOFormula` sentence. -/
theorem theorem_semi_main_uniform :
    ∃ decide : FinTPDS × TraceFOFormula → Bool,
      Computable decide ∧
      (∀ (P : FinTPDS), P.IsLoopConnectedTPDS →
        ∀ (φ : TraceFOFormula) (hφ : φ.Valid P.numStates P.numAlpha [] 0),
          decide (P, φ) = true ↔ P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ) ∧
      (∀ (P : FinTPDS) (σ : (PushdownSystem.traceStructLang P.toPushdownSystem).Sentence),
        ∃ (φ : TraceFOFormula) (hφ : φ.Valid P.numStates P.numAlpha [] 0),
          (P.toPushdownSystem.D.TraceMonoid ⊨ σ) ↔
            (P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ)) := by
  refine ⟨fun p => p.1.decideTraceFOSentence p.2, primrec_decideTraceFOSentence.to_comp,
    fun P hP φ hφ => P.decideTraceFOSentence_eq_true_iff hP φ hφ, fun P σ => ?_⟩
  obtain ⟨φ, hφ, hsem⟩ := exists_traceFOFormula_of_boundedFormula P σ
  refine ⟨φ, hφ, ?_⟩
  have h1 : (P.toPushdownSystem.D.TraceMonoid ⊨ σ) ↔
      FirstOrder.Language.BoundedFormula.Realize σ
        (Empty.elim : Empty → P.toPushdownSystem.D.TraceMonoid) Fin.elim0 := by
    change FirstOrder.Language.BoundedFormula.Realize σ
      (default : Empty → P.toPushdownSystem.D.TraceMonoid)
      (default : Fin 0 → P.toPushdownSystem.D.TraceMonoid) ↔ _
    have he : (default : Empty → P.toPushdownSystem.D.TraceMonoid) = Empty.elim :=
      funext fun e => Empty.elim e
    have hf : (default : Fin 0 → P.toPushdownSystem.D.TraceMonoid) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [he, hf]
  have h2 : (P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ) ↔
      FirstOrder.Language.BoundedFormula.Realize (φ.toBoundedFormula P hφ)
        (Empty.elim : Empty → P.toPushdownSystem.D.TraceMonoid) Fin.elim0 := by
    change FirstOrder.Language.BoundedFormula.Realize (φ.toBoundedFormula P hφ)
      (default : Empty → P.toPushdownSystem.D.TraceMonoid)
      (default : Fin 0 → P.toPushdownSystem.D.TraceMonoid) ↔ _
    have he : (default : Empty → P.toPushdownSystem.D.TraceMonoid) = Empty.elim :=
      funext fun e => Empty.elim e
    have hf : (default : Fin 0 → P.toPushdownSystem.D.TraceMonoid) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [he, hf]
  rw [h1, h2, hsem Fin.elim0]

/-- **Theorem `T-semi-main`** (fixed loop-connected `P`): the first-order theory of `𝒮(𝒫)` is a
`ComputablePred` over `TraceFOFormula`. -/
theorem computablePred_traceFOTheory_of_loopConnected (P : FinTPDS) (hP : P.IsLoopConnectedTPDS) :
    ComputablePred fun φ : TraceFOFormula =>
      ∃ hφ : φ.Valid P.numStates P.numAlpha [] 0,
        P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ := by
  have hdec : Primrec fun φ : TraceFOFormula =>
      φ.isValid P.numStates P.numAlpha [] 0 && P.decideTraceFOSentence φ :=
    Primrec.and.comp
      (TraceFOFormula.primrec_isValid.comp
        ((Primrec.const ((P.numStates, P.numAlpha), ([] : List ℕ))).pair
          ((Primrec.const 0).pair Primrec.id)))
      (primrec_decideTraceFOSentence.comp (Primrec.const P) Primrec.id)
  have hpred : PrimrecPred fun φ : TraceFOFormula =>
      ∃ hφ : φ.Valid P.numStates P.numAlpha [] 0,
        P.toPushdownSystem.D.TraceMonoid ⊨ φ.toBoundedFormula P hφ := by
    refine PrimrecPred.of_eq (Primrec.eq.comp hdec (Primrec.const true)) fun φ => ?_
    simp only [Bool.and_eq_true, ← TraceFOFormula.valid_iff_isValid]
    constructor
    · rintro ⟨hφ, hsat⟩
      exact ⟨hφ, (P.decideTraceFOSentence_eq_true_iff hP φ hφ).mp hsat⟩
    · rintro ⟨hφ, hsat⟩
      exact ⟨hφ, (P.decideTraceFOSentence_eq_true_iff hP φ hφ).mpr hsat⟩
  exact hpred.computablePred

/-- **Theorem `T-main`** (uniform version, `main.tex` lines 525–534): there is a single computable
procedure (`decideConfFOSentence`) deciding the first-order theory of `ConfGraph(𝒫)` uniformly over
all loop-connected tPDSs `𝒫`. Moreover, every Mathlib
`FirstOrder.Language.Sentence (confGraphLang P.toPushdownSystem)` is represented by a valid
`ConfFOFormula` sentence. -/
theorem theorem_main_uniform :
    ∃ decide : FinTPDS × ConfFOFormula → Bool,
      Computable decide ∧
      (∀ (P : FinTPDS), P.IsLoopConnectedTPDS →
        ∀ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha none 0),
          decide (P, φ) = true ↔ P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ) ∧
      (∀ (P : FinTPDS) (σ : (PushdownSystem.confGraphLang P.toPushdownSystem).Sentence),
        ∃ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha none 0),
          (P.toPushdownSystem.Conf ⊨ σ) ↔
            (P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ)) := by
  refine ⟨fun p => p.1.decideConfFOSentence p.2, primrec_decideConfFOSentence.to_comp,
    fun P hP φ hφ => P.decideConfFOSentence_eq_true_iff hP φ hφ, fun P σ => ?_⟩
  obtain ⟨φ, hφ, hsem⟩ := exists_confFOFormula_of_boundedFormula P σ
  refine ⟨φ, hφ, ?_⟩
  have h1 : (P.toPushdownSystem.Conf ⊨ σ) ↔
      FirstOrder.Language.BoundedFormula.Realize σ
        (Empty.elim : Empty → P.toPushdownSystem.Conf) Fin.elim0 := by
    change FirstOrder.Language.BoundedFormula.Realize σ
      (default : Empty → P.toPushdownSystem.Conf)
      (default : Fin 0 → P.toPushdownSystem.Conf) ↔ _
    have he : (default : Empty → P.toPushdownSystem.Conf) = Empty.elim :=
      funext fun e => Empty.elim e
    have hf : (default : Fin 0 → P.toPushdownSystem.Conf) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [he, hf]
  have h2 : (P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ) ↔
      FirstOrder.Language.BoundedFormula.Realize (φ.toBoundedFormula P hφ)
        (Empty.elim : Empty → P.toPushdownSystem.Conf) Fin.elim0 := by
    change FirstOrder.Language.BoundedFormula.Realize (φ.toBoundedFormula P hφ)
      (default : Empty → P.toPushdownSystem.Conf)
      (default : Fin 0 → P.toPushdownSystem.Conf) ↔ _
    have he : (default : Empty → P.toPushdownSystem.Conf) = Empty.elim :=
      funext fun e => Empty.elim e
    have hf : (default : Fin 0 → P.toPushdownSystem.Conf) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [he, hf]
  rw [h1, h2, hsem Fin.elim0]

/-- **Theorem `T-main`** (fixed loop-connected `P`): the first-order theory of `ConfGraph(𝒫)` is a
`ComputablePred` over `ConfFOFormula`. -/
theorem computablePred_confFOTheory_of_loopConnected (P : FinTPDS) (hP : P.IsLoopConnectedTPDS) :
    ComputablePred fun φ : ConfFOFormula =>
      ∃ hφ : φ.Valid P.numStates P.numAlpha none 0,
        P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ := by
  have hdec : Primrec fun φ : ConfFOFormula =>
      φ.isValid P.numStates P.numAlpha none 0 && P.decideConfFOSentence φ :=
    Primrec.and.comp
      (ConfFOFormula.primrec_isValid.comp
        ((Primrec.const ((P.numStates, P.numAlpha), (none : Option ℕ))).pair
          ((Primrec.const 0).pair Primrec.id)))
      (primrec_decideConfFOSentence.comp (Primrec.const P) Primrec.id)
  have hpred : PrimrecPred fun φ : ConfFOFormula =>
      ∃ hφ : φ.Valid P.numStates P.numAlpha none 0,
        P.toPushdownSystem.Conf ⊨ φ.toBoundedFormula P hφ := by
    refine PrimrecPred.of_eq (Primrec.eq.comp hdec (Primrec.const true)) fun φ => ?_
    simp only [Bool.and_eq_true, ← ConfFOFormula.valid_iff_isValid]
    constructor
    · rintro ⟨hφ, hsat⟩
      exact ⟨hφ, (P.decideConfFOSentence_eq_true_iff hP φ hφ).mp hsat⟩
    · rintro ⟨hφ, hsat⟩
      exact ⟨hφ, (P.decideConfFOSentence_eq_true_iff hP φ hφ).mpr hsat⟩
  exact hpred.computablePred

/-- **Section 5 Remark (general `k`-ary fnf-automatic relation on `𝒮(𝒫)`)** (`main.tex` lines
1517–1525): extending `𝒮(𝒫)` with a `k`-ary fnf-automatic relation `ℛ ⊆ 𝕄^k` (given by a `FinNFA`
`A_R`) preserves uniform decidability of the first-order theory. -/
theorem remark_extra_relation_trace_uniform :
    ∃ decide : ((FinTPDS × (ℕ × FinNFA)) × TraceFOFormula) → Bool,
      Computable decide ∧
      ∀ (P : FinTPDS), P.IsLoopConnectedTPDS →
        ∀ (k : ℕ) (A_R : FinNFA)
          (R : Set (Fin k → P.toDependenceAlphabet.TraceMonoid)),
          P.toDependenceAlphabet.AcceptsRel P.equivIndepSet A_R R →
          ∀ (φ : TraceFOFormula), φ.Valid P.numStates P.numAlpha [k] 0 →
            (decide ((P, (k, A_R)), φ) = true ↔
              φ.Realize P (fun _ ts => ∃ v : Fin k → P.toDependenceAlphabet.TraceMonoid,
                List.ofFn v = ts ∧ v ∈ R) Fin.elim0) := by
  let dec : ((FinTPDS × (ℕ × FinNFA)) × TraceFOFormula) → Bool :=
    fun p => p.1.1.decideTraceFOSentenceWithExtra [p.1.2] p.2
  have hcomp : Computable dec :=
    (primrec_decideTraceFOSentenceWithExtra.comp
      (((Primrec.fst.comp Primrec.fst).pair
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const []))).pair
        Primrec.snd)).to_comp
  refine ⟨dec, hcomp, ?_⟩
  intro P hP k A_R R hAR φ hφ
  have hex : P.ExtraNFAsValid [(k, A_R)]
      (fun _ ts => ∃ v : Fin k → P.toDependenceAlphabet.TraceMonoid,
        List.ofFn v = ts ∧ v ∈ R) := by
    intro id hid
    have hid0 : id = 0 := by simp at hid; omega
    subst hid0
    have hset : {v : Fin k → P.toDependenceAlphabet.TraceMonoid |
        ∃ w : Fin k → P.toDependenceAlphabet.TraceMonoid,
          List.ofFn w = List.ofFn v ∧ w ∈ R} = R := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, hwR⟩
        have hweq : w = v := List.ofFn_injective hw
        exact hweq ▸ hwR
      · intro hv; exact ⟨v, rfl, hv⟩
    change P.toDependenceAlphabet.AcceptsRel P.equivIndepSet A_R
      {v : Fin k → P.toDependenceAlphabet.TraceMonoid |
        ∃ w : Fin k → P.toDependenceAlphabet.TraceMonoid, List.ofFn w = List.ofFn v ∧ w ∈ R}
    rw [hset]
    exact hAR
  exact P.decideTraceFOSentenceWithExtra_eq_true_iff hP [(k, A_R)] _ hex φ hφ

/-- **Section 5 Remark (general `k`-ary fnf-automatic relation with fixed state tuple on
`ConfGraph(𝒫)`)** (`main.tex` lines 1517–1525): extending `ConfGraph(𝒫)` with
`{(pᵢ, tᵢ)_{1≤i≤k} | (t₁,…,tₖ) ∈ ℛ}` preserves uniform decidability of the first-order theory. -/
theorem remark_extra_relation_conf_uniform :
    ∃ decide : (((FinTPDS × List ℕ) × FinNFA) × ConfFOFormula) → Bool,
      Computable decide ∧
      ∀ (P : FinTPDS), P.IsLoopConnectedTPDS →
        ∀ (ps : List ℕ) (A_R : FinNFA)
          (R : Set (Fin ps.length → P.toDependenceAlphabet.TraceMonoid)),
          P.toDependenceAlphabet.AcceptsRel P.equivIndepSet A_R R →
          ∀ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha (some ps.length) 0),
            decide (((P, ps), A_R), φ) = true ↔
              φ.Realize P (some ps.length)
                (fun cs => cs.map (fun c => c.1.val) = ps ∧
                  ∃ v : Fin ps.length → P.toDependenceAlphabet.TraceMonoid,
                    List.ofFn v = cs.map Prod.snd ∧ v ∈ R)
                hφ Fin.elim0 := by
  let dec : (((FinTPDS × List ℕ) × FinNFA) × ConfFOFormula) → Bool :=
    fun p => p.1.1.1.decideConfFOSentenceWithExtra (.fixedTuple p.1.1.2)
      [(p.1.1.2.length, p.1.2)] p.2
  have hmode : Primrec fun p : (((FinTPDS × List ℕ) × FinNFA) × ConfFOFormula) =>
      ConfExtraMode.fixedTuple p.1.1.2 :=
    ConfExtraMode.primrec_fixedTuple.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hcomp : Computable dec :=
    (primrec_decideConfFOSentenceWithExtra.comp
      ((((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair hmode).pair
        (Primrec.list_cons.comp
          ((Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.snd.comp Primrec.fst))
          (Primrec.const []))).pair
        Primrec.snd)).to_comp
  refine ⟨dec, hcomp, fun P hP ps A_R R hAR φ hφ => ?_⟩
  let traceExtra : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop :=
    fun _ ts => ∃ v : Fin ps.length → P.toDependenceAlphabet.TraceMonoid,
      List.ofFn v = ts ∧ v ∈ R
  have hex : P.ExtraNFAsValid [(ps.length, A_R)] traceExtra := by
    intro id hid
    have hid0 : id = 0 := by simp at hid; omega
    subst hid0
    have hset : {v : Fin ps.length → P.toDependenceAlphabet.TraceMonoid |
        traceExtra 0 (List.ofFn v)} = R := by
      ext v
      simp only [Set.mem_ofPred_eq, traceExtra]
      constructor
      · rintro ⟨w, hw, hwR⟩
        exact (List.ofFn_injective hw) ▸ hwR
      · intro hv; exact ⟨v, rfl, hv⟩
    simpa [hset] using hAR
  have hcompat : ConfExtraCompatible P (.fixedTuple ps)
      (fun cs => cs.map (fun c => c.1.val) = ps ∧ traceExtra 0 (cs.map Prod.snd)) traceExtra := by
    intro cs _; exact Iff.rfl
  exact P.decideConfFOSentenceWithExtra_eq_true_iff hP (.fixedTuple ps) [(ps.length, A_R)] rfl
    _ traceExtra hex hcompat φ hφ

/-- **Section 5 Remark, Bullet 1 (fnf-automatic unary pushdown property `Q × 𝔏`)** (`main.tex` lines
1529–1535): extending `ConfGraph(𝒫)` with unary `Q × 𝔏` for any fnf-automatic `𝔏 ⊆ 𝕄` preserves
uniform decidability of the first-order theory. -/
theorem remark_unary_pushdown_property_uniform :
    ∃ decide : ((FinTPDS × FinNFA) × ConfFOFormula) → Bool,
      Computable decide ∧
      ∀ (P : FinTPDS), P.IsLoopConnectedTPDS →
        ∀ (A_L : FinNFA) (L : Set P.toDependenceAlphabet.TraceMonoid),
          P.toDependenceAlphabet.AcceptsRel₁ P.equivIndepSet A_L L →
          ∀ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha (some 1) 0),
            decide ((P, A_L), φ) = true ↔
              φ.Realize P (some 1) (fun cs => ∃ c, cs = [c] ∧ c.2 ∈ L) hφ Fin.elim0 := by
  let dec : ((FinTPDS × FinNFA) × ConfFOFormula) → Bool :=
    fun p => p.1.1.decideConfFOSentenceWithExtra .anyStateUnary [(1, p.1.2)] p.2
  have hcomp : Computable dec :=
    (primrec_decideConfFOSentenceWithExtra.comp
      ((((Primrec.fst.comp Primrec.fst).pair (Primrec.const ConfExtraMode.anyStateUnary)).pair
        (Primrec.list_cons.comp
          ((Primrec.const 1).pair (Primrec.snd.comp Primrec.fst))
          (Primrec.const []))).pair
        Primrec.snd)).to_comp
  refine ⟨dec, hcomp, fun P hP A_L L hAL φ hφ => ?_⟩
  let traceExtra : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop :=
    fun _ ts => ∃ t, ts = [t] ∧ t ∈ L
  have hex : P.ExtraNFAsValid [(1, A_L)] traceExtra := by
    intro id hid
    have hid0 : id = 0 := by simp at hid; omega
    subst hid0
    rw [DependenceAlphabet.acceptsRel₁_def] at hAL
    have hset : {v : Fin 1 → P.toDependenceAlphabet.TraceMonoid | traceExtra 0 (List.ofFn v)} =
        P.toDependenceAlphabet.unaryRel L := by
      ext v
      simp [traceExtra, DependenceAlphabet.mem_unaryRel, List.ofFn_succ]
    exact hset ▸ hAL
  have hcompat : ConfExtraCompatible P .anyStateUnary
      (fun cs => ∃ c, cs = [c] ∧ c.2 ∈ L) traceExtra := by
    intro c
    simp only [traceExtra, List.cons.injEq, and_true]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨c.2, rfl, ha ▸ h⟩
    · rintro ⟨t, ht, h⟩
      injection ht with ht'
      exact ⟨c, rfl, ht' ▸ h⟩
  exact P.decideConfFOSentenceWithExtra_eq_true_iff hP .anyStateUnary [(1, A_L)] rfl
    _ traceExtra hex hcompat φ hφ

/-- **Section 5 Remark, Bullet 1 (recognizable unary pushdown property `Q × 𝔏`)** (`main.tex` lines
1529–1535): extending `ConfGraph(𝒫)` with unary `Q × 𝔏` for any recognizable trace language `𝔏 ⊆ 𝕄`
(given by a word-level `FinNFA` `A_L` via `AcceptsTrace`, compiled to FNF by `recToFNFNFA`)
preserves uniform decidability of the first-order theory. -/
theorem remark_unary_recognizable_property_uniform :
    ∃ decide : ((FinTPDS × FinNFA) × ConfFOFormula) → Bool,
      Computable decide ∧
      ∀ (P : FinTPDS), P.IsLoopConnectedTPDS →
        ∀ (A_L : FinNFA) (L : Set P.toDependenceAlphabet.TraceMonoid),
          P.toDependenceAlphabet.AcceptsTrace (Equiv.refl _) A_L L →
          ∀ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha (some 1) 0),
            decide ((P, A_L), φ) = true ↔
              φ.Realize P (some 1) (fun cs => ∃ c, cs = [c] ∧ c.2 ∈ L) hφ Fin.elim0 := by
  let compile : FinTPDS × FinNFA → FinNFA := fun p =>
    FinNFA.recToFNFNFA p.1.numAlpha p.1.numIndepSets 0 p.1.depFn p.1.efnfStepFn
      p.1.indepMaskFn p.1.maskToIdxFn p.2
  have hcompile : Primrec compile :=
    FinNFA.primrec_recToFNFNFA
      (dep := fun p : FinTPDS × FinNFA => p.1.depFn)
      (efnfStep := fun p : FinTPDS × FinNFA => p.1.efnfStepFn)
      (indepMask := fun p : FinTPDS × FinNFA => p.1.indepMaskFn)
      (maskToIdx := fun p : FinTPDS × FinNFA => p.1.maskToIdxFn)
      (primrec_numAlpha.comp Primrec.fst) (primrec_numIndepSets.comp Primrec.fst) (Primrec.const 0)
      (primrec_depFn.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      (primrec_efnfStepFn.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      (primrec₂_indepMaskFn.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (primrec₂_maskToIdxFn.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      Primrec.snd
  obtain ⟨decFNF, hcompFNF, hspecFNF⟩ := remark_unary_pushdown_property_uniform
  refine ⟨fun p => decFNF ((p.1.1, compile p.1), p.2),
    hcompFNF.comp (((Primrec.fst.comp Primrec.fst).pair (hcompile.comp Primrec.fst)).pair
      Primrec.snd).to_comp,
    fun P hP A_L L hAL φ hφ => ?_⟩
  have hrec := P.toDependenceAlphabet.acceptsRel₁_recToFNFNFA (Equiv.refl _) P.equivIndepSet hAL
  rw [P.equivIndepSet_empty, P.depFn_eq, P.efnfStepFn_eq, P.indepMaskFn_eq, P.maskToIdxFn_eq]
    at hrec
  exact hspecFNF P hP (compile (P, A_L)) L hrec φ hφ

/-- **Section 5 Remark, Bullet 2 (restricted reachability for a loop-connected sub-system
`Δ' ⊆ Δ`)** (`main.tex` lines 1536–1542): extending `ConfGraph(𝒫)` with the reachability relation
of any loop-connected restricted system `P' = P.restrictTrans trans'` preserves uniform decidability
of the first-order theory. -/
theorem remark_restricted_reachability_uniform :
    ∃ decide : ((FinTPDS × List (ℕ × ℕ × List ℕ × ℕ)) × ConfFOFormula) → Bool,
      Computable decide ∧
      ∀ (P : FinTPDS), P.IsLoopConnectedTPDS →
        ∀ (trans' : List (ℕ × ℕ × List ℕ × ℕ)),
          (P.restrictTrans trans').IsLoopConnectedTPDS →
          ∀ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha (some 2) 0),
            decide ((P, trans'), φ) = true ↔
              φ.Realize P (some 2)
                (fun cs => ∃ c₁ c₂, cs = [c₁, c₂] ∧
                  (P.restrictTrans trans').toPushdownSystem.Reach c₁ c₂)
                hφ Fin.elim0 := by
  let buildExtras : FinTPDS × List (ℕ × ℕ × List ℕ × ℕ) → List (ℕ × FinNFA) := fun p =>
    let P' := p.1.restrictTrans p.2
    let NQ := p.1.numStates
    (List.range (NQ * NQ)).map fun id => (2, P'.reachRelNFA (id / NQ) (id % NQ))
  have hbuild : Primrec buildExtras := by
    refine Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_mul.comp (primrec_numStates.comp Primrec.fst)
          (primrec_numStates.comp Primrec.fst))) ?_
    unfold Primrec₂
    have hP' : Primrec fun z : (FinTPDS × List (ℕ × ℕ × List ℕ × ℕ)) × ℕ =>
        z.1.1.restrictTrans z.1.2 :=
      primrec₂_restrictTrans.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    have hNQ : Primrec fun z : (FinTPDS × List (ℕ × ℕ × List ℕ × ℕ)) × ℕ => z.1.1.numStates :=
      primrec_numStates.comp (Primrec.fst.comp Primrec.fst)
    exact (Primrec.const 2).pair
      (primrec_reachRelNFA.comp
        (hP'.pair
          ((Primrec.nat_div.comp Primrec.snd hNQ).pair (Primrec.nat_mod.comp Primrec.snd hNQ))))
  let dec : ((FinTPDS × List (ℕ × ℕ × List ℕ × ℕ)) × ConfFOFormula) → Bool := fun p =>
    p.1.1.decideConfFOSentenceWithExtra .statePairRel (buildExtras p.1) p.2
  have hcomp : Computable dec :=
    (primrec_decideConfFOSentenceWithExtra.comp
      ((((Primrec.fst.comp Primrec.fst).pair (Primrec.const ConfExtraMode.statePairRel)).pair
        (hbuild.comp Primrec.fst)).pair
        Primrec.snd)).to_comp
  refine ⟨dec, hcomp, fun P hP trans' hP' φ hφ => ?_⟩
  let P' := P.restrictTrans trans'
  let traceExtra : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop := fun id ts =>
    ∃ (hp : id / P.numStates < P.numStates) (hq : id % P.numStates < P.numStates),
      ∃ s t, ts = [s, t] ∧ P'.toPushdownSystem.Reach (⟨id / P.numStates, hp⟩, s)
        (⟨id % P.numStates, hq⟩, t)
  have harities : (buildExtras (P, trans')).map Prod.fst =
      ConfExtraMode.statePairRel.traceArities P.numStates := by
    apply List.ext_getElem
    · simp [buildExtras, ConfExtraMode.traceArities_statePairRel]
    · intro i hi1 hi2
      simp [buildExtras, ConfExtraMode.traceArities_statePairRel]
  have hex : P.ExtraNFAsValid (buildExtras (P, trans')) traceExtra := by
    intro id hid
    have hid_lt : id < P.numStates * P.numStates := by simpa [buildExtras] using hid
    have hNQ_pos : 0 < P.numStates := by
      by_contra h0
      have h0' : P.numStates = 0 := by omega
      simp [h0'] at hid_lt
    have hp : id / P.numStates < P.numStates := Nat.div_lt_of_lt_mul hid_lt
    have hq : id % P.numStates < P.numStates := Nat.mod_lt id hNQ_pos
    have hreach := P.acceptsRel₂_reachRelNFA_restrictTrans trans' hP'
      ⟨id / P.numStates, hp⟩ ⟨id % P.numStates, hq⟩
    have hreach' : P.toDependenceAlphabet.AcceptsRel P.equivIndepSet
        (P'.reachRelNFA (id / P.numStates) (id % P.numStates))
        (P.toDependenceAlphabet.binaryRel
          (P'.toPushdownSystem.reachRel ⟨id / P.numStates, hp⟩ ⟨id % P.numStates, hq⟩)) :=
      (DependenceAlphabet.acceptsRel₂_def P.toDependenceAlphabet).mp hreach
    have hset :
        {v : Fin 2 → P.toDependenceAlphabet.TraceMonoid | traceExtra id (List.ofFn v)} =
          P.toDependenceAlphabet.binaryRel
            ((P.restrictTrans trans').toPushdownSystem.reachRel
              ⟨id / P.numStates, hp⟩ ⟨id % P.numStates, hq⟩) := by
      ext v
      have hbin : v ∈ P.toDependenceAlphabet.binaryRel
          ((P.restrictTrans trans').toPushdownSystem.reachRel
            ⟨id / P.numStates, hp⟩ ⟨id % P.numStates, hq⟩) ↔
          (P.restrictTrans trans').toPushdownSystem.Reach
            (⟨id / P.numStates, hp⟩, v 0) (⟨id % P.numStates, hq⟩, v 1) :=
        (DependenceAlphabet.mem_binaryRel P.toDependenceAlphabet).trans
          (PushdownSystem.mem_reachRel (P.restrictTrans trans').toPushdownSystem)
      rw [hbin]
      simp only [Set.mem_ofPred_eq, traceExtra, P', List.ofFn_succ, Fin.isValue,
        Fin.succ_zero_eq_one, List.ofFn_zero, List.cons.injEq, and_true]
      constructor
      · rintro ⟨_, _, s, t, ⟨rfl, rfl⟩, h⟩; exact h
      · intro h; exact ⟨hp, hq, v 0, v 1, ⟨rfl, rfl⟩, h⟩
    have hget : (buildExtras (P, trans'))[id]'hid =
        (2, (P.restrictTrans trans').reachRelNFA (id / P.numStates) (id % P.numStates)) := by
      simp [buildExtras]
    change P.toDependenceAlphabet.AcceptsRel P.equivIndepSet
        ((buildExtras (P, trans'))[id]'hid).2
        {v : Fin ((buildExtras (P, trans'))[id]'hid).1 → P.toDependenceAlphabet.TraceMonoid |
          traceExtra id (List.ofFn v)}
    rw [hget]
    exact hset ▸ hreach'
  have hcompat : ConfExtraCompatible P .statePairRel
      (fun cs => ∃ c₁ c₂, cs = [c₁, c₂] ∧ P'.toPushdownSystem.Reach c₁ c₂) traceExtra := by
    intro c₁ c₂
    have hNQ_pos : 0 < P.numStates := Nat.zero_lt_of_lt c₁.1.isLt
    have hdiv : (c₁.1.val * P.numStates + c₂.1.val) / P.numStates = c₁.1.val := by
      rw [mul_comm c₁.1.val, Nat.mul_add_div hNQ_pos, Nat.div_eq_of_lt c₂.1.isLt, add_zero]
    have hmod : (c₁.1.val * P.numStates + c₂.1.val) % P.numStates = c₂.1.val := by
      rw [mul_comm c₁.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt c₂.1.isLt]
    simp only [traceExtra, hdiv, hmod, c₁.1.isLt, c₂.1.isLt, exists_true_left]
    constructor
    · rintro ⟨a, b, h, hr⟩
      have hab : c₁ = a ∧ c₂ = b := by simpa only [List.cons.injEq, and_true] using h
      rcases hab with ⟨rfl, rfl⟩
      exact ⟨c₁.2, c₂.2, rfl, hr⟩
    · rintro ⟨s, t, h, hr⟩
      injection h with hs h2
      injection h2 with ht _
      subst hs; subst ht
      exact ⟨c₁, c₂, rfl, hr⟩
  exact P.decideConfFOSentenceWithExtra_eq_true_iff hP .statePairRel (buildExtras (P, trans'))
    harities _ traceExtra hex hcompat φ hφ

end FinTPDS

end Papers.arxiv_2507_15733
