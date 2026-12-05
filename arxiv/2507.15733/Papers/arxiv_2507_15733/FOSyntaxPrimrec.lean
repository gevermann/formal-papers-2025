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

public import Papers.arxiv_2507_15733.FOSyntax
import Mathlib.Tactic.Linarith

/-!
# Primitive-Recursive Encodings and Translation for First-Order Syntax

This module equips `TraceFOTerm`, `TraceFOFormula`, `ConfFOTerm`, `ConfFOFormula`, and
`ConfExtraMode` with `Primcodable` instances and proves primitive recursiveness (`Primrec`) of
formula well-formedness (`isValid`).
-/

public section

namespace Papers.arxiv_2507_15733

/-! ### `Primcodable` Instances for First-Order Syntax -/

/-- Sum equivalence realizing `Primcodable TraceFOTerm`. -/
def TraceFOTerm.equivSum : TraceFOTerm ≃ ℕ ⊕ List ℕ where
  toFun
    | .var i => .inl i
    | .const w => .inr w
  invFun
    | .inl i => .var i
    | .inr w => .const w
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

instance TraceFOTerm.instPrimcodable : Primcodable TraceFOTerm :=
  Primcodable.ofEquiv _ TraceFOTerm.equivSum

theorem TraceFOTerm.primrec_var : Primrec TraceFOTerm.var :=
  (Primrec.of_equiv_symm (e := equivSum)).comp Primrec.sumInl

theorem TraceFOTerm.primrec_const : Primrec TraceFOTerm.const :=
  (Primrec.of_equiv_symm (e := equivSum)).comp Primrec.sumInr

theorem TraceFOTerm.primrec_cases {α σ : Type*} [Primcodable α] [Primcodable σ]
    {t : α → TraceFOTerm} {fVar : α → ℕ → σ} {fConst : α → List ℕ → σ}
    (ht : Primrec t) (hfV : Primrec₂ fVar) (hfC : Primrec₂ fConst) :
    Primrec fun a =>
      match t a with
      | .var i => fVar a i
      | .const w => fConst a w :=
  (Primrec.sumCasesOn ((Primrec.of_equiv (e := equivSum)).comp ht) hfV hfC).of_eq fun a => by
    cases t a <;> rfl

theorem TraceFOTerm.primrec_isValid :
    Primrec fun p : (ℕ × ℕ) × TraceFOTerm => p.2.isValid p.1.1 p.1.2 := by
  refine TraceFOTerm.primrec_cases (t := Prod.snd) Primrec.snd ?_ ?_
  · unfold Primrec₂
    exact PrimrecPred.decide
      (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  · unfold Primrec₂
    refine Primrec.list_all Primrec.snd ?_
    unfold Primrec₂
    exact PrimrecPred.decide
      (Primrec.nat_lt.comp Primrec.snd
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))

private theorem primrec_all_traceFOTerm_isValid {α : Type*} [Primcodable α]
    {S n : α → ℕ} {args : α → List TraceFOTerm}
    (hS : Primrec S) (hn : Primrec n) (hargs : Primrec args) :
    Primrec fun a => (args a).all (TraceFOTerm.isValid (S a) (n a)) :=
  Primrec.list_all hargs
    (TraceFOTerm.primrec_isValid.comp
      (((hS.comp Primrec.fst).pair (hn.comp Primrec.fst)).pair Primrec.snd)).to₂

/-- Sum equivalence realizing `Primcodable ConfFOTerm`. -/
def ConfFOTerm.equivSum : ConfFOTerm ≃ ℕ ⊕ (ℕ × List ℕ) where
  toFun
    | .var i => .inl i
    | .const p w => .inr (p, w)
  invFun
    | .inl i => .var i
    | .inr (p, w) => .const p w
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

instance ConfFOTerm.instPrimcodable : Primcodable ConfFOTerm :=
  Primcodable.ofEquiv _ ConfFOTerm.equivSum

theorem ConfFOTerm.primrec_cases {α σ : Type*} [Primcodable α] [Primcodable σ]
    {t : α → ConfFOTerm} {fVar : α → ℕ → σ} {fConst : α → ℕ × List ℕ → σ}
    (ht : Primrec t) (hfV : Primrec₂ fVar) (hfC : Primrec₂ fConst) :
    Primrec fun a =>
      match t a with
      | .var i => fVar a i
      | .const p w => fConst a (p, w) :=
  (Primrec.sumCasesOn ((Primrec.of_equiv (e := equivSum)).comp ht) hfV hfC).of_eq fun a => by
    cases t a <;> rfl

theorem ConfFOTerm.primrec_stateOf : Primrec₂ ConfFOTerm.stateOf := by
  unfold Primrec₂
  refine (ConfFOTerm.primrec_cases (t := fun p : List ℕ × ConfFOTerm => p.2)
    (fVar := fun p i => p.1.getD i 0) (fConst := fun _ x => x.1)
    Primrec.snd
    (primrec_list_getD (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.const 0)).to₂
    (Primrec.fst.comp Primrec.snd).to₂).of_eq fun ⟨qs, t⟩ => by cases t <;> rfl

theorem ConfFOTerm.primrec_toTraceTerm : Primrec ConfFOTerm.toTraceTerm := by
  refine (ConfFOTerm.primrec_cases (t := (id : ConfFOTerm → ConfFOTerm))
    (fVar := fun _ i => TraceFOTerm.var i) (fConst := fun _ x => TraceFOTerm.const x.2)
    Primrec.id
    (TraceFOTerm.primrec_var.comp Primrec.snd).to₂
    (TraceFOTerm.primrec_const.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun t => by
      cases t <;> rfl

theorem ConfFOTerm.primrec_isValid :
    Primrec fun p : ((ℕ × ℕ) × ℕ) × ConfFOTerm => p.2.isValid p.1.1.1 p.1.1.2 p.1.2 := by
  refine (ConfFOTerm.primrec_cases (t := fun p : ((ℕ × ℕ) × ℕ) × ConfFOTerm => p.2)
    (fVar := fun p i => decide (i < p.1.2))
    (fConst := fun p x => decide (x.1 < p.1.1.1) && x.2.all fun a => decide (a < p.1.1.2))
    Primrec.snd ?_ ?_).of_eq fun ⟨⟨⟨NQ, S⟩, n⟩, t⟩ => by cases t <;> rfl
  · unfold Primrec₂
    exact PrimrecPred.decide
      (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  · unfold Primrec₂
    have hp : Primrec fun q : (((ℕ × ℕ) × ℕ) × ConfFOTerm) × (ℕ × List ℕ) =>
        decide (q.2.1 < q.1.1.1.1) :=
      PrimrecPred.decide
        (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    have hw : Primrec fun q : (((ℕ × ℕ) × ℕ) × ConfFOTerm) × (ℕ × List ℕ) =>
        q.2.2.all fun a => decide (a < q.1.1.1.2) := by
      refine Primrec.list_all (Primrec.snd.comp Primrec.snd) ?_
      unfold Primrec₂
      exact PrimrecPred.decide
        (Primrec.nat_lt.comp Primrec.snd
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
    exact Primrec.and.comp hp hw

private theorem primrec_all_confFOTerm_isValid {α : Type*} [Primcodable α]
    {NQ S n : α → ℕ} {args : α → List ConfFOTerm}
    (hNQ : Primrec NQ) (hS : Primrec S) (hn : Primrec n) (hargs : Primrec args) :
    Primrec fun a => (args a).all (ConfFOTerm.isValid (NQ a) (S a) (n a)) :=
  Primrec.list_all hargs
    (ConfFOTerm.primrec_isValid.comp
      ((((hNQ.comp Primrec.fst).pair (hS.comp Primrec.fst)).pair
        (hn.comp Primrec.fst)).pair Primrec.snd)).to₂

/-- Sum equivalence realizing `Primcodable ConfExtraMode`. -/
def ConfExtraMode.equivSum : ConfExtraMode ≃ Unit ⊕ List ℕ ⊕ Unit ⊕ Unit where
  toFun
    | .none => .inl ()
    | .fixedTuple ps => .inr (.inl ps)
    | .anyStateUnary => .inr (.inr (.inl ()))
    | .statePairRel => .inr (.inr (.inr ()))
  invFun
    | .inl () => .none
    | .inr (.inl ps) => .fixedTuple ps
    | .inr (.inr (.inl ())) => .anyStateUnary
    | .inr (.inr (.inr ())) => .statePairRel
  left_inv m := by cases m <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ps | ⟨⟩ | ⟨⟩ <;> rfl

instance ConfExtraMode.instPrimcodable : Primcodable ConfExtraMode :=
  Primcodable.ofEquiv _ ConfExtraMode.equivSum

theorem ConfExtraMode.primrec_fixedTuple : Primrec ConfExtraMode.fixedTuple :=
  (Primrec.of_equiv_symm (e := equivSum)).comp (Primrec.sumInr.comp Primrec.sumInl)

theorem ConfExtraMode.primrec_cases {α σ : Type*} [Primcodable α] [Primcodable σ]
    {m : α → ConfExtraMode} {fNone fUnary fPair : α → σ} {fFixed : α → List ℕ → σ}
    (hm : Primrec m) (h0 : Primrec fNone) (h1 : Primrec₂ fFixed)
    (h2 : Primrec fUnary) (h3 : Primrec fPair) :
    Primrec fun a =>
      match m a with
      | .none => fNone a
      | .fixedTuple ps => fFixed a ps
      | .anyStateUnary => fUnary a
      | .statePairRel => fPair a := by
  have h := Primrec.sumCasesOn ((Primrec.of_equiv (e := equivSum)).comp hm)
    (h0.comp Primrec.fst).to₂
    (Primrec.sumCasesOn Primrec.snd
      (h1.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.sumCasesOn Primrec.snd
        (h2.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to₂
        (h3.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂).to₂
  refine h.of_eq fun a => ?_
  cases m a <;> rfl

/-! ### `Primcodable` for Recursive `TraceFOFormula` and `ConfFOFormula` -/

/-- Canonical pairing code for `TraceFOFormula` with strictly smaller subformula codes. -/
@[expose] def TraceFOFormula.encodeNat : TraceFOFormula → ℕ
  | .falsum => 0
  | .equal t₁ t₂ => Nat.pair 0 (Encodable.encode (t₁, t₂)) + 1
  | .step p q t₁ t₂ => Nat.pair 1 (Encodable.encode ((p, q), (t₁, t₂))) + 1
  | .reach p q t₁ t₂ => Nat.pair 2 (Encodable.encode ((p, q), (t₁, t₂))) + 1
  | .extra id args => Nat.pair 3 (Encodable.encode (id, args)) + 1
  | .imp φ ψ => Nat.pair 4 (Nat.pair φ.encodeNat ψ.encodeNat) + 1
  | .all φ => Nat.pair 5 φ.encodeNat + 1

theorem TraceFOFormula.encodeNat_falsum : TraceFOFormula.falsum.encodeNat = 0 := rfl

theorem TraceFOFormula.encodeNat_equal (t₁ t₂ : TraceFOTerm) :
    (TraceFOFormula.equal t₁ t₂).encodeNat = Nat.pair 0 (Encodable.encode (t₁, t₂)) + 1 := rfl

theorem TraceFOFormula.encodeNat_step (p q : ℕ) (t₁ t₂ : TraceFOTerm) :
    (TraceFOFormula.step p q t₁ t₂).encodeNat =
      Nat.pair 1 (Encodable.encode ((p, q), (t₁, t₂))) + 1 := rfl

theorem TraceFOFormula.encodeNat_reach (p q : ℕ) (t₁ t₂ : TraceFOTerm) :
    (TraceFOFormula.reach p q t₁ t₂).encodeNat =
      Nat.pair 2 (Encodable.encode ((p, q), (t₁, t₂))) + 1 := rfl

theorem TraceFOFormula.encodeNat_extra (id : ℕ) (args : List TraceFOTerm) :
    (TraceFOFormula.extra id args).encodeNat = Nat.pair 3 (Encodable.encode (id, args)) + 1 := rfl

theorem TraceFOFormula.encodeNat_imp (φ ψ : TraceFOFormula) :
    (TraceFOFormula.imp φ ψ).encodeNat = Nat.pair 4 (Nat.pair φ.encodeNat ψ.encodeNat) + 1 := rfl

theorem TraceFOFormula.encodeNat_all (φ : TraceFOFormula) :
    (TraceFOFormula.all φ).encodeNat = Nat.pair 5 φ.encodeNat + 1 := rfl

/-- Partial decoder inverting `TraceFOFormula.encodeNat`. -/
@[expose] def TraceFOFormula.decodeNat : ℕ → Option TraceFOFormula
  | 0 => some .falsum
  | n + 1 =>
    let p := Nat.unpair n
    match p.1 with
    | 0 =>
      (Encodable.decode (α := TraceFOTerm × TraceFOTerm) p.2).map fun x => .equal x.1 x.2
    | 1 =>
      (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2).map fun x =>
        .step x.1.1 x.1.2 x.2.1 x.2.2
    | 2 =>
      (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2).map fun x =>
        .reach x.1.1 x.1.2 x.2.1 x.2.2
    | 3 =>
      (Encodable.decode (α := ℕ × List TraceFOTerm) p.2).map fun x => .extra x.1 x.2
    | 4 =>
      let q := Nat.unpair p.2
      match decodeNat q.1, decodeNat q.2 with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
    | 5 =>
      (decodeNat p.2).map .all
    | _ => none
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

theorem TraceFOFormula.decodeNat_encodeNat (φ : TraceFOFormula) :
    TraceFOFormula.decodeNat φ.encodeNat = some φ := by
  induction φ with
  | falsum => simp [encodeNat, decodeNat]
  | equal t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | step p q t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | reach p q t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | extra id args => simp [encodeNat, decodeNat, Encodable.encodek]
  | imp φ ψ ih₁ ih₂ => simp [encodeNat, decodeNat, ih₁, ih₂]
  | all φ ih => simp [encodeNat, decodeNat, ih]

instance TraceFOFormula.instEncodable : Encodable TraceFOFormula where
  encode := TraceFOFormula.encodeNat
  decode := TraceFOFormula.decodeNat
  encodek := TraceFOFormula.decodeNat_encodeNat

theorem TraceFOFormula.encode_eq (φ : TraceFOFormula) :
    Encodable.encode φ = φ.encodeNat := rfl

theorem primrec_traceFO_decode_encode :
    Primrec fun n : ℕ => Encodable.encode (TraceFOFormula.decodeNat n) := by
  let l : ℕ → List ℕ := fun n =>
    if n = 0 then []
    else
      let p := Nat.unpair (n - 1)
      if p.1 = 4 then [(Nat.unpair p.2).1, (Nat.unpair p.2).2]
      else if p.1 = 5 then [p.2]
      else []
  let g : ℕ → List ℕ → Option ℕ := fun n rs =>
    some <|
      if n = 0 then 1
      else
        let p := Nat.unpair (n - 1)
        if p.1 = 0 then
          Option.casesOn (Encodable.decode (α := TraceFOTerm × TraceFOTerm) p.2) 0
            fun x => Nat.pair 0 (Encodable.encode x) + 2
        else if p.1 = 1 then
          Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2) 0
            fun x => Nat.pair 1 (Encodable.encode x) + 2
        else if p.1 = 2 then
          Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2) 0
            fun x => Nat.pair 2 (Encodable.encode x) + 2
        else if p.1 = 3 then
          Option.casesOn (Encodable.decode (α := ℕ × List TraceFOTerm) p.2) 0
            fun x => Nat.pair 3 (Encodable.encode x) + 2
        else if p.1 = 4 then
          let r₁ := rs.getD 0 0
          let r₂ := rs.getD 1 0
          if r₁ = 0 ∨ r₂ = 0 then 0 else Nat.pair 4 (Nat.pair (r₁ - 1) (r₂ - 1)) + 2
        else if p.1 = 5 then
          let r := rs.getD 0 0
          if r = 0 then 0 else Nat.pair 5 (r - 1) + 2
        else 0
  have hp_unp : Primrec fun n : ℕ => Nat.unpair (n - 1) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have hl : Primrec l := by
    refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 4)) ?_ ?_
    · have hq := Primrec.unpair.comp (Primrec.snd.comp hp_unp)
      exact Primrec.list_cons.comp (Primrec.fst.comp hq)
        (Primrec.list_cons.comp (Primrec.snd.comp hq) (Primrec.const []))
    · refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 5)) ?_
        (Primrec.const [])
      exact Primrec.list_cons.comp (Primrec.snd.comp hp_unp) (Primrec.const [])
  have hg : Primrec₂ g := by
    unfold Primrec₂
    refine Primrec.option_some.comp ?_
    have hp1 : Primrec fun z : ℕ × List ℕ => Nat.unpair (z.1 - 1) := hp_unp.comp Primrec.fst
    have htag : Primrec fun z : ℕ × List ℕ => (Nat.unpair (z.1 - 1)).1 := Primrec.fst.comp hp1
    have hpay : Primrec fun z : ℕ × List ℕ => (Nat.unpair (z.1 - 1)).2 := Primrec.snd.comp hp1
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.option_casesOn
        ((Primrec.decode (α := TraceFOTerm × TraceFOTerm)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.option_casesOn
        ((Primrec.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm))).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 1) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.option_casesOn
        ((Primrec.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm))).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 2) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ℕ × List TraceFOTerm)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 3) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    have hr0 : Primrec fun z : ℕ × List ℕ => z.2.getD 0 0 :=
      primrec_list_getD Primrec.snd (Primrec.const 0) (Primrec.const 0)
    have hr1 : Primrec fun z : ℕ × List ℕ => z.2.getD 1 0 :=
      primrec_list_getD Primrec.snd (Primrec.const 1) (Primrec.const 0)
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.ite
        ((Primrec.eq.comp hr0 (Primrec.const 0)).or (Primrec.eq.comp hr1 (Primrec.const 0)))
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 4)
            (Primrec₂.natPair.comp
              (Primrec.nat_sub.comp hr0 (Primrec.const 1))
              (Primrec.nat_sub.comp hr1 (Primrec.const 1))))
          (Primrec.const 2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.ite (Primrec.eq.comp hr0 (Primrec.const 0)) (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 5) (Primrec.nat_sub.comp hr0 (Primrec.const 1)))
          (Primrec.const 2)))
      (Primrec.const 0)
  refine Primrec.nat_omega_rec' _ (m := id) (l := l) (g := g) Primrec.id hl hg ?_ ?_
  · intro n c hc
    cases n with
    | zero => simp [l] at hc
    | succ m =>
      simp only [l, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hc
      split_ifs at hc with h4 h5
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m))
        · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m))
      · simp only [List.mem_singleton] at hc
        rw [hc]
        exact Nat.lt_succ_of_le (Nat.unpair_right_le m)
      · simp at hc
  · intro n
    cases n with
    | zero =>
      simp [g, TraceFOFormula.decodeNat, Encodable.encode, TraceFOFormula.encodeNat]
    | succ m =>
      simp only [l, g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, TraceFOFormula.decodeNat]
      generalize hp : Nat.unpair m = p
      rcases p with ⟨tag, pay⟩
      match tag with
      | 0 =>
        cases hdec : Encodable.decode (α := TraceFOTerm × TraceFOTerm) pay <;>
          simp [Encodable.encode, TraceFOFormula.encodeNat]
      | 1 =>
        cases hdec : Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) pay <;>
          simp [Encodable.encode, TraceFOFormula.encodeNat]
      | 2 =>
        cases hdec : Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) pay <;>
          simp [Encodable.encode, TraceFOFormula.encodeNat]
      | 3 =>
        cases hdec : Encodable.decode (α := ℕ × List TraceFOTerm) pay <;>
          simp [Encodable.encode, TraceFOFormula.encodeNat]
      | 4 =>
        cases h1 : TraceFOFormula.decodeNat (Nat.unpair pay).1 <;>
          cases h2 : TraceFOFormula.decodeNat (Nat.unpair pay).2 <;>
          simp [h1, h2, Encodable.encode, TraceFOFormula.encodeNat]
      | 5 =>
        cases h1 : TraceFOFormula.decodeNat pay <;>
          simp [h1, Encodable.encode, TraceFOFormula.encodeNat]
      | n + 6 =>
        simp [Encodable.encode]

instance TraceFOFormula.instPrimcodable : Primcodable TraceFOFormula where
  prim := Primrec.nat_iff.mp primrec_traceFO_decode_encode

theorem TraceFOFormula.primrec_imp : Primrec₂ TraceFOFormula.imp := by
  have h : Primrec₂ fun φ ψ : TraceFOFormula =>
      (Encodable.decode (α := TraceFOFormula)
        (Nat.pair 4 (Nat.pair (Encodable.encode φ) (Encodable.encode ψ)) + 1)).getD .falsum := by
    unfold Primrec₂
    exact Primrec.option_getD.comp
      ((Primrec.decode (α := TraceFOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 4)
            (Primrec₂.natPair.comp
              (Primrec.encode.comp Primrec.fst)
              (Primrec.encode.comp Primrec.snd)))
          (Primrec.const 1)))
      (Primrec.const TraceFOFormula.falsum)
  refine h.of_eq fun φ ψ => ?_
  change (TraceFOFormula.decodeNat (TraceFOFormula.imp φ ψ).encodeNat).getD .falsum = _
  rw [TraceFOFormula.decodeNat_encodeNat]
  rfl

theorem TraceFOFormula.primrec_all : Primrec TraceFOFormula.all := by
  have h : Primrec fun φ : TraceFOFormula =>
      (Encodable.decode (α := TraceFOFormula)
        (Nat.pair 5 (Encodable.encode φ) + 1)).getD .falsum :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := TraceFOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 5) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const TraceFOFormula.falsum)
  refine h.of_eq fun φ => ?_
  change (TraceFOFormula.decodeNat (TraceFOFormula.all φ).encodeNat).getD .falsum = _
  rw [TraceFOFormula.decodeNat_encodeNat]
  rfl

theorem TraceFOFormula.primrec_equal : Primrec₂ TraceFOFormula.equal := by
  have h : Primrec₂ fun t₁ t₂ : TraceFOTerm =>
      (Encodable.decode (α := TraceFOFormula)
        (Nat.pair 0 (Encodable.encode (t₁, t₂)) + 1)).getD .falsum := by
    unfold Primrec₂
    exact Primrec.option_getD.comp
      ((Primrec.decode (α := TraceFOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 0) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const TraceFOFormula.falsum)
  refine h.of_eq fun t₁ t₂ => ?_
  change (TraceFOFormula.decodeNat (TraceFOFormula.equal t₁ t₂).encodeNat).getD .falsum = _
  rw [TraceFOFormula.decodeNat_encodeNat]
  rfl

theorem TraceFOFormula.primrec_step :
    Primrec fun p : (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm) =>
      TraceFOFormula.step p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h : Primrec fun p : (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm) =>
      (Encodable.decode (α := TraceFOFormula)
        (Nat.pair 1 (Encodable.encode p) + 1)).getD .falsum :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := TraceFOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 1) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const TraceFOFormula.falsum)
  refine h.of_eq fun ⟨⟨p, q⟩, ⟨t₁, t₂⟩⟩ => ?_
  change (TraceFOFormula.decodeNat (TraceFOFormula.step p q t₁ t₂).encodeNat).getD .falsum = _
  rw [TraceFOFormula.decodeNat_encodeNat]
  rfl

theorem TraceFOFormula.primrec_reach :
    Primrec fun p : (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm) =>
      TraceFOFormula.reach p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h : Primrec fun p : (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm) =>
      (Encodable.decode (α := TraceFOFormula)
        (Nat.pair 2 (Encodable.encode p) + 1)).getD .falsum :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := TraceFOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 2) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const TraceFOFormula.falsum)
  refine h.of_eq fun ⟨⟨p, q⟩, ⟨t₁, t₂⟩⟩ => ?_
  change (TraceFOFormula.decodeNat (TraceFOFormula.reach p q t₁ t₂).encodeNat).getD .falsum = _
  rw [TraceFOFormula.decodeNat_encodeNat]
  rfl

theorem TraceFOFormula.primrec_extra : Primrec₂ TraceFOFormula.extra := by
  have h : Primrec₂ fun (id : ℕ) (args : List TraceFOTerm) =>
      (Encodable.decode (α := TraceFOFormula)
        (Nat.pair 3 (Encodable.encode (id, args)) + 1)).getD .falsum := by
    unfold Primrec₂
    exact Primrec.option_getD.comp
      ((Primrec.decode (α := TraceFOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 3) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const TraceFOFormula.falsum)
  refine h.of_eq fun id args => ?_
  change (TraceFOFormula.decodeNat (TraceFOFormula.extra id args).encodeNat).getD .falsum = _
  rw [TraceFOFormula.decodeNat_encodeNat]
  rfl

theorem TraceFOFormula.primrec_not : Primrec TraceFOFormula.not :=
  primrec_imp.comp Primrec.id (Primrec.const TraceFOFormula.falsum)

theorem TraceFOFormula.primrec_and : Primrec₂ TraceFOFormula.and :=
  (primrec_not.comp (primrec_imp.comp Primrec.fst (primrec_not.comp Primrec.snd))).to₂

/-- Canonical pairing code for `ConfFOFormula` with strictly smaller subformula codes. -/
@[expose] def ConfFOFormula.encodeNat : ConfFOFormula → ℕ
  | .falsum => 0
  | .equal t₁ t₂ => Nat.pair 0 (Encodable.encode (t₁, t₂)) + 1
  | .state p t => Nat.pair 1 (Encodable.encode (p, t)) + 1
  | .step t₁ t₂ => Nat.pair 2 (Encodable.encode (t₁, t₂)) + 1
  | .reach t₁ t₂ => Nat.pair 3 (Encodable.encode (t₁, t₂)) + 1
  | .extra args => Nat.pair 4 (Encodable.encode args) + 1
  | .imp φ ψ => Nat.pair 5 (Nat.pair φ.encodeNat ψ.encodeNat) + 1
  | .all φ => Nat.pair 6 φ.encodeNat + 1

theorem ConfFOFormula.encodeNat_falsum : ConfFOFormula.falsum.encodeNat = 0 := rfl

theorem ConfFOFormula.encodeNat_equal (t₁ t₂ : ConfFOTerm) :
    (ConfFOFormula.equal t₁ t₂).encodeNat = Nat.pair 0 (Encodable.encode (t₁, t₂)) + 1 := rfl

theorem ConfFOFormula.encodeNat_state (p : ℕ) (t : ConfFOTerm) :
    (ConfFOFormula.state p t).encodeNat = Nat.pair 1 (Encodable.encode (p, t)) + 1 := rfl

theorem ConfFOFormula.encodeNat_step (t₁ t₂ : ConfFOTerm) :
    (ConfFOFormula.step t₁ t₂).encodeNat = Nat.pair 2 (Encodable.encode (t₁, t₂)) + 1 := rfl

theorem ConfFOFormula.encodeNat_reach (t₁ t₂ : ConfFOTerm) :
    (ConfFOFormula.reach t₁ t₂).encodeNat = Nat.pair 3 (Encodable.encode (t₁, t₂)) + 1 := rfl

theorem ConfFOFormula.encodeNat_extra (args : List ConfFOTerm) :
    (ConfFOFormula.extra args).encodeNat = Nat.pair 4 (Encodable.encode args) + 1 := rfl

theorem ConfFOFormula.encodeNat_imp (φ ψ : ConfFOFormula) :
    (ConfFOFormula.imp φ ψ).encodeNat = Nat.pair 5 (Nat.pair φ.encodeNat ψ.encodeNat) + 1 := rfl

theorem ConfFOFormula.encodeNat_all (φ : ConfFOFormula) :
    (ConfFOFormula.all φ).encodeNat = Nat.pair 6 φ.encodeNat + 1 := rfl

/-- Partial decoder inverting `ConfFOFormula.encodeNat`. -/
@[expose] def ConfFOFormula.decodeNat : ℕ → Option ConfFOFormula
  | 0 => some .falsum
  | n + 1 =>
    let p := Nat.unpair n
    match p.1 with
    | 0 => (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2).map fun x => .equal x.1 x.2
    | 1 => (Encodable.decode (α := ℕ × ConfFOTerm) p.2).map fun x => .state x.1 x.2
    | 2 => (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2).map fun x => .step x.1 x.2
    | 3 => (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2).map fun x => .reach x.1 x.2
    | 4 => (Encodable.decode (α := List ConfFOTerm) p.2).map .extra
    | 5 =>
      let q := Nat.unpair p.2
      match decodeNat q.1, decodeNat q.2 with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
    | 6 =>
      (decodeNat p.2).map .all
    | _ => none
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

theorem ConfFOFormula.decodeNat_encodeNat (φ : ConfFOFormula) :
    ConfFOFormula.decodeNat φ.encodeNat = some φ := by
  induction φ with
  | falsum => simp [encodeNat, decodeNat]
  | equal t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | state p t => simp [encodeNat, decodeNat, Encodable.encodek]
  | step t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | reach t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | extra args => simp [encodeNat, decodeNat, Encodable.encodek]
  | imp φ ψ ih₁ ih₂ => simp [encodeNat, decodeNat, ih₁, ih₂]
  | all φ ih => simp [encodeNat, decodeNat, ih]

instance ConfFOFormula.instEncodable : Encodable ConfFOFormula where
  encode := ConfFOFormula.encodeNat
  decode := ConfFOFormula.decodeNat
  encodek := ConfFOFormula.decodeNat_encodeNat

theorem ConfFOFormula.encode_eq (φ : ConfFOFormula) :
    Encodable.encode φ = φ.encodeNat := rfl

theorem primrec_confFO_decode_encode :
    Primrec fun n : ℕ => Encodable.encode (ConfFOFormula.decodeNat n) := by
  let l : ℕ → List ℕ := fun n =>
    if n = 0 then []
    else
      let p := Nat.unpair (n - 1)
      if p.1 = 5 then [(Nat.unpair p.2).1, (Nat.unpair p.2).2]
      else if p.1 = 6 then [p.2]
      else []
  let g : ℕ → List ℕ → Option ℕ := fun n rs =>
    some <|
      if n = 0 then 1
      else
        let p := Nat.unpair (n - 1)
        if p.1 = 0 then
          Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) 0
            fun x => Nat.pair 0 (Encodable.encode x) + 2
        else if p.1 = 1 then
          Option.casesOn (Encodable.decode (α := ℕ × ConfFOTerm) p.2) 0
            fun x => Nat.pair 1 (Encodable.encode x) + 2
        else if p.1 = 2 then
          Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) 0
            fun x => Nat.pair 2 (Encodable.encode x) + 2
        else if p.1 = 3 then
          Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) 0
            fun x => Nat.pair 3 (Encodable.encode x) + 2
        else if p.1 = 4 then
          Option.casesOn (Encodable.decode (α := List ConfFOTerm) p.2) 0
            fun x => Nat.pair 4 (Encodable.encode x) + 2
        else if p.1 = 5 then
          let r₁ := rs.getD 0 0
          let r₂ := rs.getD 1 0
          if r₁ = 0 ∨ r₂ = 0 then 0 else Nat.pair 5 (Nat.pair (r₁ - 1) (r₂ - 1)) + 2
        else if p.1 = 6 then
          let r := rs.getD 0 0
          if r = 0 then 0 else Nat.pair 6 (r - 1) + 2
        else 0
  have hp_unp : Primrec fun n : ℕ => Nat.unpair (n - 1) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have hl : Primrec l := by
    refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 5)) ?_ ?_
    · have hq := Primrec.unpair.comp (Primrec.snd.comp hp_unp)
      exact Primrec.list_cons.comp (Primrec.fst.comp hq)
        (Primrec.list_cons.comp (Primrec.snd.comp hq) (Primrec.const []))
    · refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 6)) ?_
        (Primrec.const [])
      exact Primrec.list_cons.comp (Primrec.snd.comp hp_unp) (Primrec.const [])
  have hg : Primrec₂ g := by
    unfold Primrec₂
    refine Primrec.option_some.comp ?_
    have hp1 : Primrec fun z : ℕ × List ℕ => Nat.unpair (z.1 - 1) := hp_unp.comp Primrec.fst
    have htag : Primrec fun z : ℕ × List ℕ => (Nat.unpair (z.1 - 1)).1 := Primrec.fst.comp hp1
    have hpay : Primrec fun z : ℕ × List ℕ => (Nat.unpair (z.1 - 1)).2 := Primrec.snd.comp hp1
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ℕ × ConfFOTerm)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 1) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 2) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 3) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.option_casesOn
        ((Primrec.decode (α := List ConfFOTerm)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 4) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    have hr0 : Primrec fun z : ℕ × List ℕ => z.2.getD 0 0 :=
      primrec_list_getD Primrec.snd (Primrec.const 0) (Primrec.const 0)
    have hr1 : Primrec fun z : ℕ × List ℕ => z.2.getD 1 0 :=
      primrec_list_getD Primrec.snd (Primrec.const 1) (Primrec.const 0)
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.ite
        ((Primrec.eq.comp hr0 (Primrec.const 0)).or (Primrec.eq.comp hr1 (Primrec.const 0)))
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 5)
            (Primrec₂.natPair.comp
              (Primrec.nat_sub.comp hr0 (Primrec.const 1))
              (Primrec.nat_sub.comp hr1 (Primrec.const 1))))
          (Primrec.const 2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 6))
      (Primrec.ite (Primrec.eq.comp hr0 (Primrec.const 0)) (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 6) (Primrec.nat_sub.comp hr0 (Primrec.const 1)))
          (Primrec.const 2)))
      (Primrec.const 0)
  refine Primrec.nat_omega_rec' _ (m := id) (l := l) (g := g) Primrec.id hl hg ?_ ?_
  · intro n c hc
    cases n with
    | zero => simp [l] at hc
    | succ m =>
      simp only [l, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hc
      split_ifs at hc with h5 h6
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m))
        · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m))
      · simp only [List.mem_singleton] at hc
        rw [hc]
        exact Nat.lt_succ_of_le (Nat.unpair_right_le m)
      · simp at hc
  · intro n
    cases n with
    | zero =>
      simp [g, ConfFOFormula.decodeNat, Encodable.encode, ConfFOFormula.encodeNat]
    | succ m =>
      simp only [l, g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ConfFOFormula.decodeNat]
      generalize hp : Nat.unpair m = p
      rcases p with ⟨tag, pay⟩
      match tag with
      | 0 =>
        cases hdec : Encodable.decode (α := ConfFOTerm × ConfFOTerm) pay <;>
          simp [Encodable.encode, ConfFOFormula.encodeNat]
      | 1 =>
        cases hdec : Encodable.decode (α := ℕ × ConfFOTerm) pay <;>
          simp [Encodable.encode, ConfFOFormula.encodeNat]
      | 2 =>
        cases hdec : Encodable.decode (α := ConfFOTerm × ConfFOTerm) pay <;>
          simp [Encodable.encode, ConfFOFormula.encodeNat]
      | 3 =>
        cases hdec : Encodable.decode (α := ConfFOTerm × ConfFOTerm) pay <;>
          simp [Encodable.encode, ConfFOFormula.encodeNat]
      | 4 =>
        cases hdec : Encodable.decode (α := List ConfFOTerm) pay <;>
          simp [Encodable.encode, ConfFOFormula.encodeNat]
      | 5 =>
        cases h1 : ConfFOFormula.decodeNat (Nat.unpair pay).1 <;>
          cases h2 : ConfFOFormula.decodeNat (Nat.unpair pay).2 <;>
          simp [h1, h2, Encodable.encode, ConfFOFormula.encodeNat]
      | 6 =>
        cases h1 : ConfFOFormula.decodeNat pay <;>
          simp [h1, Encodable.encode, ConfFOFormula.encodeNat]
      | n + 7 =>
        simp [Encodable.encode]

instance ConfFOFormula.instPrimcodable : Primcodable ConfFOFormula where
  prim := Primrec.nat_iff.mp primrec_confFO_decode_encode

/-! ### `Primrec` for `isValid`, `translateConfFOFormula`, and Formula Automata -/

theorem TraceFOFormula.primrec_isValid :
    Primrec fun p : ((ℕ × ℕ) × List ℕ) × (ℕ × TraceFOFormula) =>
      p.2.2.isValid p.1.1.1 p.1.1.2 p.1.2 p.2.1 := by
  let f : ((ℕ × ℕ) × List ℕ) → (ℕ × TraceFOFormula) → Bool :=
    fun a b => b.2.isValid a.1.1 a.1.2 a.2 b.1
  let m : ((ℕ × ℕ) × List ℕ) → (ℕ × TraceFOFormula) → ℕ :=
    fun _ b => Encodable.encode b.2
  let l : ((ℕ × ℕ) × List ℕ) → (ℕ × TraceFOFormula) → List (ℕ × TraceFOFormula) :=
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
  let g : ((ℕ × ℕ) × List ℕ) → (ℕ × TraceFOFormula) × List Bool → Option Bool :=
    fun a q =>
      let NQ := a.1.1
      let S := a.1.2
      let extraArities := a.2
      let n := q.1.1
      let c := Encodable.encode q.1.2
      some <|
        if c = 0 then true
        else
          let p := Nat.unpair (c - 1)
          if p.1 = 0 then
            Option.casesOn (Encodable.decode (α := TraceFOTerm × TraceFOTerm) p.2) false
              fun x => x.1.isValid S n && x.2.isValid S n
          else if p.1 = 1 then
            Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2) false
              fun x => decide (x.1.1 < NQ) && decide (x.1.2 < NQ) &&
                x.2.1.isValid S n && x.2.2.isValid S n
          else if p.1 = 2 then
            Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2) false
              fun x => decide (x.1.1 < NQ) && decide (x.1.2 < NQ) &&
                x.2.1.isValid S n && x.2.2.isValid S n
          else if p.1 = 3 then
            Option.casesOn (Encodable.decode (α := ℕ × List TraceFOTerm) p.2) false fun x =>
              Option.casesOn (extraArities[x.1]?) false fun k =>
                decide (x.2.length = k) && x.2.all (TraceFOTerm.isValid S n)
          else if p.1 = 4 then
            q.2.getD 0 false && q.2.getD 1 false
          else if p.1 = 5 then
            q.2.getD 0 false
          else false
  have hm : Primrec₂ m := (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)).to₂
  have hl : Primrec₂ l := by
    unfold Primrec₂
    have hc : Primrec fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × TraceFOFormula) =>
        Encodable.encode z.2.2 := Primrec.encode.comp (Primrec.snd.comp Primrec.snd)
    have hp : Primrec fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × TraceFOFormula) =>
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
          ((((ℕ × ℕ) × List ℕ) × (ℕ × TraceFOFormula)) × TraceFOFormula) × TraceFOFormula =>
          z.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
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
  have hg : Primrec₂ g := by
    unfold Primrec₂
    refine Primrec.option_some.comp ?_
    have hNQ : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hS : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hea : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        z.1.2 := Primrec.snd.comp Primrec.fst
    have hn : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        z.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hc : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        Encodable.encode z.2.1.2 :=
          Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hp : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        Nat.unpair (Encodable.encode z.2.1.2 - 1) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hc (Primrec.const 1))
    have htag := Primrec.fst.comp hp
    have hpay := Primrec.snd.comp hp
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const true) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := TraceFOTerm × TraceFOTerm)).comp hpay)
        (Primrec.const false) ?_
      unfold Primrec₂
      have hSn : Primrec fun z :
          (((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool)) ×
            (TraceFOTerm × TraceFOTerm) => (z.1.1.1.2, z.1.2.1.1) :=
        (hS.comp Primrec.fst).pair (hn.comp Primrec.fst)
      exact Primrec.and.comp
        (TraceFOTerm.primrec_isValid.comp (hSn.pair (Primrec.fst.comp Primrec.snd)))
        (TraceFOTerm.primrec_isValid.comp (hSn.pair (Primrec.snd.comp Primrec.snd)))
    have hStepReach : Primrec fun z :
        (((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool)) ×
          ((ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) =>
        decide (z.2.1.1 < z.1.1.1.1) && decide (z.2.1.2 < z.1.1.1.1) &&
          z.2.2.1.isValid z.1.1.1.2 z.1.2.1.1 && z.2.2.2.isValid z.1.1.1.2 z.1.2.1.1 := by
      have hSn : Primrec fun z :
          (((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool)) ×
            ((ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) => (z.1.1.1.2, z.1.2.1.1) :=
        (hS.comp Primrec.fst).pair (hn.comp Primrec.fst)
      exact Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (PrimrecPred.decide
              (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
                (hNQ.comp Primrec.fst)))
            (PrimrecPred.decide
              (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
                (hNQ.comp Primrec.fst))))
          (TraceFOTerm.primrec_isValid.comp
            (hSn.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        (TraceFOTerm.primrec_isValid.comp
          (hSn.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.option_casesOn
        ((Primrec.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm))).comp hpay)
        (Primrec.const false) hStepReach.to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.option_casesOn
        ((Primrec.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm))).comp hpay)
        (Primrec.const false) hStepReach.to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := ℕ × List TraceFOTerm)).comp hpay)
        (Primrec.const false) ?_
      unfold Primrec₂
      refine Primrec.option_casesOn
        (Primrec.list_getElem?.comp (hea.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const false) ?_
      unfold Primrec₂
      have hlen : Primrec fun q :
          ((((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool)) ×
            (ℕ × List TraceFOTerm)) × ℕ =>
          decide (q.1.2.2.length = q.2) :=
        PrimrecPred.decide
          (Primrec.eq.comp
            (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            Primrec.snd)
      have hall : Primrec fun q :
          ((((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool)) ×
            (ℕ × List TraceFOTerm)) × ℕ =>
          q.1.2.2.all (TraceFOTerm.isValid q.1.1.1.1.2 q.1.1.2.1.1) :=
        primrec_all_traceFOTerm_isValid
          (hS.comp (Primrec.fst.comp Primrec.fst))
          (hn.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      exact Primrec.and.comp hlen hall
    have hr0 : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        z.2.2.getD 0 false :=
      primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 0) (Primrec.const false)
    have hr1 : Primrec fun z : ((ℕ × ℕ) × List ℕ) × ((ℕ × TraceFOFormula) × List Bool) =>
        z.2.2.getD 1 false :=
      primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const false)
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) (Primrec.and.comp hr0 hr1) ?_
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) hr0 (Primrec.const false)
  have hrec : Primrec₂ f := by
    refine Primrec.nat_omega_rec f hm hl hg ?_ ?_
    · rintro a ⟨n, φ⟩ b' hb'
      cases φ with
      | falsum | equal _ _ | step _ _ _ _ | reach _ _ _ _ | extra _ _ =>
        simp [l, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat] at hb'
      | imp φ₁ φ₂ =>
        simp only [l, m, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat, Nat.succ_ne_zero,
          ↓reduceIte,
          Nat.add_sub_cancel, Nat.unpair_pair,
          show Encodable.decode (α :=
            TraceFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          show Encodable.decode (α :=
            TraceFOFormula) φ₂.encodeNat = some φ₂ from φ₂.decodeNat_encodeNat,
          List.mem_cons, List.not_mem_nil, or_false] at hb' ⊢
        rcases hb' with rfl | rfl
        · exact Nat.lt_succ_of_le
            ((Nat.left_le_pair _ _).trans (Nat.right_le_pair 4 _))
        · exact Nat.lt_succ_of_le
            ((Nat.right_le_pair _ _).trans (Nat.right_le_pair 4 _))
      | all φ₁ =>
        simp only [l, m, TraceFOFormula.encode_eq, TraceFOFormula.encodeNat, Nat.succ_ne_zero,
          Nat.reduceEqDiff, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair,
          show Encodable.decode (α := TraceFOFormula) φ₁.encodeNat = some φ₁ from
            φ₁.decodeNat_encodeNat,
          List.mem_singleton] at hb' ⊢
        rw [hb']
        exact Nat.lt_succ_of_le (Nat.right_le_pair 5 _)
    · rintro ⟨⟨NQ, S⟩, ea⟩ ⟨n, φ⟩
      cases φ with
      | falsum => simp [f, l, g, TraceFOFormula.isValid_falsum, TraceFOFormula.encode_eq,
        TraceFOFormula.encodeNat]
      | equal t₁ t₂ =>
        simp [f, l, g, TraceFOFormula.isValid_equal, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat, Encodable.encodek]
      | step p q t₁ t₂ =>
        simp [f, l, g, TraceFOFormula.isValid_step, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat, Encodable.encodek]
      | reach p q t₁ t₂ =>
        simp [f, l, g, TraceFOFormula.isValid_reach, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat, Encodable.encodek]
      | extra id args =>
        simp only [f, l, g, TraceFOFormula.isValid_extra, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat,
          Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair, Encodable.encodek]
        cases ea[id]? <;> rfl
      | imp φ₁ φ₂ =>
        simp [f, l, g, TraceFOFormula.isValid_imp, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat,
          show Encodable.decode (α :=
            TraceFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          show Encodable.decode (α :=
            TraceFOFormula) φ₂.encodeNat = some φ₂ from φ₂.decodeNat_encodeNat]
      | all φ₁ =>
        simp [f, l, g, TraceFOFormula.isValid_all, TraceFOFormula.encode_eq,
          TraceFOFormula.encodeNat,
          show Encodable.decode (α :=
            TraceFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat]
  exact hrec

theorem ConfFOFormula.primrec_isValid :
    Primrec fun p : ((ℕ × ℕ) × Option ℕ) × (ℕ × ConfFOFormula) =>
      p.2.2.isValid p.1.1.1 p.1.1.2 p.1.2 p.2.1 := by
  let f : ((ℕ × ℕ) × Option ℕ) → (ℕ × ConfFOFormula) → Bool :=
    fun a b => b.2.isValid a.1.1 a.1.2 a.2 b.1
  let m : ((ℕ × ℕ) × Option ℕ) → (ℕ × ConfFOFormula) → ℕ :=
    fun _ b => Encodable.encode b.2
  let l : ((ℕ × ℕ) × Option ℕ) → (ℕ × ConfFOFormula) → List (ℕ × ConfFOFormula) :=
    fun _ b =>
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
            [(b.1 + 1, φ₁)]
        else []
  let g : ((ℕ × ℕ) × Option ℕ) → (ℕ × ConfFOFormula) × List Bool → Option Bool :=
    fun a q =>
      let NQ := a.1.1
      let S := a.1.2
      let extraArity := a.2
      let n := q.1.1
      let c := Encodable.encode q.1.2
      some <|
        if c = 0 then true
        else
          let p := Nat.unpair (c - 1)
          if p.1 = 0 then
            Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) false
              fun x => x.1.isValid NQ S n && x.2.isValid NQ S n
          else if p.1 = 1 then
            Option.casesOn (Encodable.decode (α := ℕ × ConfFOTerm) p.2) false
              fun x => decide (x.1 < NQ) && x.2.isValid NQ S n
          else if p.1 = 2 then
            Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) false
              fun x => x.1.isValid NQ S n && x.2.isValid NQ S n
          else if p.1 = 3 then
            Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) false
              fun x => x.1.isValid NQ S n && x.2.isValid NQ S n
          else if p.1 = 4 then
            Option.casesOn (Encodable.decode (α := List ConfFOTerm) p.2) false fun args =>
              Option.casesOn extraArity false fun k =>
                decide (args.length = k) && args.all (ConfFOTerm.isValid NQ S n)
          else if p.1 = 5 then
            q.2.getD 0 false && q.2.getD 1 false
          else if p.1 = 6 then
            q.2.getD 0 false
          else false
  have hm : Primrec₂ m := (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)).to₂
  have hl : Primrec₂ l := by
    unfold Primrec₂
    have hc : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × (ℕ × ConfFOFormula) =>
        Encodable.encode z.2.2 := Primrec.encode.comp (Primrec.snd.comp Primrec.snd)
    have hp : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × (ℕ × ConfFOFormula) =>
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
      have hn : Primrec fun z :
          ((((ℕ × ℕ) × Option ℕ) × (ℕ × ConfFOFormula)) × ConfFOFormula) × ConfFOFormula =>
          z.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      exact Primrec.list_cons.comp
        (hn.pair (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (hn.pair Primrec.snd) (Primrec.const []))
    · refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp) (Primrec.const 6)) ?_
        (Primrec.const [])
      refine Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOFormula)).comp (Primrec.snd.comp hp))
        (Primrec.const []) ?_
      unfold Primrec₂
      exact Primrec.list_cons.comp
        ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
        (Primrec.const [])
  have hg : Primrec₂ g := by
    unfold Primrec₂
    refine Primrec.option_some.comp ?_
    have hNQS : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool) =>
        z.1.1 := Primrec.fst.comp Primrec.fst
    have hea : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool) =>
        z.1.2 := Primrec.snd.comp Primrec.fst
    have hn : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool) =>
        z.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hc : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool) =>
        Encodable.encode z.2.1.2 :=
      Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hp : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool) =>
        Nat.unpair (Encodable.encode z.2.1.2 - 1) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hc (Primrec.const 1))
    have htag := Primrec.fst.comp hp
    have hpay := Primrec.snd.comp hp
    have hpairValid : Primrec fun z :
        (((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool)) ×
          (ConfFOTerm × ConfFOTerm) =>
        z.2.1.isValid z.1.1.1.1 z.1.1.1.2 z.1.2.1.1 &&
          z.2.2.isValid z.1.1.1.1 z.1.1.1.2 z.1.2.1.1 := by
      have hctx : Primrec fun z :
          (((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool)) ×
            (ConfFOTerm × ConfFOTerm) => (z.1.1.1, z.1.2.1.1) :=
        (hNQS.comp Primrec.fst).pair (hn.comp Primrec.fst)
      exact Primrec.and.comp
        (ConfFOTerm.primrec_isValid.comp (hctx.pair (Primrec.fst.comp Primrec.snd)))
        (ConfFOTerm.primrec_isValid.comp (hctx.pair (Primrec.snd.comp Primrec.snd)))
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const true) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const false) hpairValid.to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := ℕ × ConfFOTerm)).comp hpay)
        (Primrec.const false) ?_
      unfold Primrec₂
      have hctx : Primrec fun z :
          (((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool)) × (ℕ × ConfFOTerm) =>
          (z.1.1.1, z.1.2.1.1) :=
        (hNQS.comp Primrec.fst).pair (hn.comp Primrec.fst)
      exact Primrec.and.comp
        (PrimrecPred.decide
          (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (hNQS.comp Primrec.fst))))
        (ConfFOTerm.primrec_isValid.comp (hctx.pair (Primrec.snd.comp Primrec.snd)))
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const false) hpairValid.to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
        (Primrec.const false) hpairValid.to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) ?_ ?_
    · refine Primrec.option_casesOn
        ((Primrec.decode (α := List ConfFOTerm)).comp hpay)
        (Primrec.const false) ?_
      unfold Primrec₂
      refine Primrec.option_casesOn (hea.comp Primrec.fst) (Primrec.const false) ?_
      unfold Primrec₂
      have hlen : Primrec fun q :
          ((((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool)) × List ConfFOTerm) × ℕ =>
          decide (q.1.2.length = q.2) :=
        PrimrecPred.decide
          (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      have hall : Primrec fun q :
          ((((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool)) × List ConfFOTerm) × ℕ =>
          q.1.2.all (ConfFOTerm.isValid q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1.1) :=
        primrec_all_confFOTerm_isValid
          (Primrec.fst.comp (hNQS.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (hNQS.comp (Primrec.fst.comp Primrec.fst)))
          (hn.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)
      exact Primrec.and.comp hlen hall
    have hr0 : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool) =>
        z.2.2.getD 0 false :=
      primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 0) (Primrec.const false)
    have hr1 : Primrec fun z : ((ℕ × ℕ) × Option ℕ) × ((ℕ × ConfFOFormula) × List Bool) =>
        z.2.2.getD 1 false :=
      primrec_list_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const false)
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) (Primrec.and.comp hr0 hr1) ?_
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) hr0 (Primrec.const false)
  have hrec : Primrec₂ f := by
    refine Primrec.nat_omega_rec f hm hl hg ?_ ?_
    · rintro a ⟨n, φ⟩ b' hb'
      cases φ with
      | falsum | equal _ _ | state _ _ | step _ _ | reach _ _ | extra _ =>
        simp [l, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat] at hb'
      | imp φ₁ φ₂ =>
        simp only [l, m, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat, Nat.succ_ne_zero,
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
        simp only [l, m, ConfFOFormula.encode_eq, ConfFOFormula.encodeNat, Nat.succ_ne_zero,
          Nat.reduceEqDiff, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair,
          show Encodable.decode (α := ConfFOFormula) φ₁.encodeNat = some φ₁ from
            φ₁.decodeNat_encodeNat,
          List.mem_singleton] at hb' ⊢
        rw [hb']
        exact Nat.lt_succ_of_le (Nat.right_le_pair 6 _)
    · rintro ⟨⟨NQ, S⟩, ea⟩ ⟨n, φ⟩
      cases φ with
      | falsum => simp [f, l, g, ConfFOFormula.isValid_falsum, ConfFOFormula.encode_eq,
        ConfFOFormula.encodeNat]
      | equal t₁ t₂ =>
        simp [f, l, g, ConfFOFormula.isValid_equal, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat, Encodable.encodek]
      | state p t =>
        simp [f, l, g, ConfFOFormula.isValid_state, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat, Encodable.encodek]
      | step t₁ t₂ =>
        simp [f, l, g, ConfFOFormula.isValid_step, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat, Encodable.encodek]
      | reach t₁ t₂ =>
        simp [f, l, g, ConfFOFormula.isValid_reach, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat, Encodable.encodek]
      | extra args =>
        simp only [f, l, g, ConfFOFormula.isValid_extra, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat,
          Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair, Encodable.encodek]
        cases ea <;> rfl
      | imp φ₁ φ₂ =>
        simp [f, l, g, ConfFOFormula.isValid_imp, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat,
          show Encodable.decode (α :=
            ConfFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat,
          show Encodable.decode (α :=
            ConfFOFormula) φ₂.encodeNat = some φ₂ from φ₂.decodeNat_encodeNat]
      | all φ₁ =>
        simp [f, l, g, ConfFOFormula.isValid_all, ConfFOFormula.encode_eq,
          ConfFOFormula.encodeNat,
          show Encodable.decode (α :=
            ConfFOFormula) φ₁.encodeNat = some φ₁ from φ₁.decodeNat_encodeNat]
  exact hrec

end Papers.arxiv_2507_15733
