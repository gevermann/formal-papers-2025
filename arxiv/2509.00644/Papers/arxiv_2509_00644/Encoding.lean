module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Suzuki, Katsuhiko Sano, "Undecidability
   of Linear Logics without Weakening", arXiv:2509.00644, https://arxiv.org/abs/2509.00644.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Papers.arxiv_2509_00644.CLLRReduction
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Pairing

/-!
# Primitive Recursive Encodings for Linear Logic Formulas and Sequents

This module equips the linear logic formula types (`Formula`, `FormulaMinus`, `IFormula`,
`IFormulaMinus`) and multiset sequent types (`Sequent`, `SequentMinus`, `ISequent`,
`ISequentMinus`) with canonical `Primcodable` instances (over any `[Primcodable α]`, in particular
`α = ℕ`), and establishes `Primrec` closure lemmas for formula translations, multiset construction,
and the Section 3 many-one reduction from $\mathbf{CLL}$ to $\mathbf{CLLR}$.
-/

public section

namespace Papers.arxiv_2509_00644

/-! ## Primitive Recursive Encoding of `Formula α` -/

/-- Natural-number Gödel encoding of `Formula α` using `Nat.pair`. -/
@[expose]
def encodeFormula {α : Type*} [Encodable α] : Formula α → ℕ
  | .var p => Nat.pair 0 (Encodable.encode p) + 1
  | .one => Nat.pair 1 0 + 1
  | .bot => Nat.pair 2 0 + 1
  | .top => Nat.pair 3 0 + 1
  | .zero => Nat.pair 4 0 + 1
  | .neg A => Nat.pair 5 (encodeFormula A) + 1
  | .tensor A B => Nat.pair 6 (Nat.pair (encodeFormula A) (encodeFormula B)) + 1
  | .parr A B => Nat.pair 7 (Nat.pair (encodeFormula A) (encodeFormula B)) + 1
  | .amp A B => Nat.pair 8 (Nat.pair (encodeFormula A) (encodeFormula B)) + 1
  | .oplus A B => Nat.pair 9 (Nat.pair (encodeFormula A) (encodeFormula B)) + 1
  | .lolli A B => Nat.pair 10 (Nat.pair (encodeFormula A) (encodeFormula B)) + 1
  | .bang A => Nat.pair 11 (encodeFormula A) + 1
  | .quest A => Nat.pair 12 (encodeFormula A) + 1

private theorem unpair_snd_lt_succ (m : ℕ) : (Nat.unpair m).2 < m + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_right_le m)

private theorem unpair_snd_fst_lt_succ (m : ℕ) : (Nat.unpair (Nat.unpair m).2).1 < m + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m))

private theorem unpair_snd_snd_lt_succ (m : ℕ) : (Nat.unpair (Nat.unpair m).2).2 < m + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m))

/-- Partial inverse decoding `ℕ → Option (Formula α)` to `encodeFormula`. -/
@[expose]
def decodeFormula {α : Type*} [Encodable α] : ℕ → Option (Formula α)
  | 0 => none
  | m + 1 =>
      let tag := (Nat.unpair m).1
      let body := (Nat.unpair m).2
      have : body < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have : (Nat.unpair body).1 < m + 1 :=
        Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m))
      have : (Nat.unpair body).2 < m + 1 :=
        Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m))
      match tag with
      | 0 => (Encodable.decode₂ α body).map Formula.var
      | 1 => if body = 0 then some .one else none
      | 2 => if body = 0 then some .bot else none
      | 3 => if body = 0 then some .top else none
      | 4 => if body = 0 then some .zero else none
      | 5 => (decodeFormula body).map Formula.neg
      | 6 => (decodeFormula (Nat.unpair body).1).bind fun A =>
          (decodeFormula (Nat.unpair body).2).map (Formula.tensor A)
      | 7 => (decodeFormula (Nat.unpair body).1).bind fun A =>
          (decodeFormula (Nat.unpair body).2).map (Formula.parr A)
      | 8 => (decodeFormula (Nat.unpair body).1).bind fun A =>
          (decodeFormula (Nat.unpair body).2).map (Formula.amp A)
      | 9 => (decodeFormula (Nat.unpair body).1).bind fun A =>
          (decodeFormula (Nat.unpair body).2).map (Formula.oplus A)
      | 10 => (decodeFormula (Nat.unpair body).1).bind fun A =>
          (decodeFormula (Nat.unpair body).2).map (Formula.lolli A)
      | 11 => (decodeFormula body).map Formula.bang
      | 12 => (decodeFormula body).map Formula.quest
      | _ => none
termination_by n => n

/-- Round-trip identity `decodeFormula (encodeFormula A) = some A`. -/
theorem decodeFormula_encodeFormula {α : Type*} [Encodable α] (A : Formula α) :
    decodeFormula (encodeFormula A) = some A := by
  induction A with
  | var p =>
      simp only [encodeFormula, decodeFormula, Nat.unpair_pair, Encodable.decode₂_encode,
        Option.map_some]
  | one | bot | top | zero =>
      simp only [encodeFormula, decodeFormula, Nat.unpair_pair, ↓reduceIte]
  | neg _ ih | bang _ ih | quest _ ih =>
      simp only [encodeFormula, decodeFormula, Nat.unpair_pair, ih, Option.map_some]
  | tensor _ _ ih₁ ih₂ | parr _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂
    | lolli _ _ ih₁ ih₂ =>
      simp only [encodeFormula, decodeFormula, Nat.unpair_pair, ih₁, ih₂, Option.bind_some,
        Option.map_some]

private theorem encodeFormula_of_decodeFormula {α : Type*} [Encodable α] {n : ℕ} {A : Formula α}
    (h : decodeFormula n = some A) : encodeFormula A = n := by
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
      cases n with
      | zero => simp [decodeFormula] at h
      | succ m =>
          have hpair : Nat.pair (Nat.unpair m).1 (Nat.unpair m).2 = m := Nat.pair_unpair m
          simp only [decodeFormula] at h
          split at h
          · rcases Option.map_eq_some_iff.mp h with ⟨p, hp, rfl⟩
            have hpe : Encodable.encode p = (Nat.unpair m).2 :=
              Encodable.mem_decode₂.mp hp
            simp only [encodeFormula, hpe, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 0›] using hpair
          · split_ifs at h with hb
            cases h
            simp only [encodeFormula, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 1›, hb] using hpair
          · split_ifs at h with hb
            cases h
            simp only [encodeFormula, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 2›, hb] using hpair
          · split_ifs at h with hb
            cases h
            simp only [encodeFormula, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 3›, hb] using hpair
          · split_ifs at h with hb
            cases h
            simp only [encodeFormula, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 4›, hb] using hpair
          · rcases Option.map_eq_some_iff.mp h with ⟨B, hB, rfl⟩
            have hBe := ih _ (unpair_snd_lt_succ m) hB
            simp only [encodeFormula, hBe, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 5›] using hpair
          · rcases Option.bind_eq_some_iff.mp h with ⟨B, hB, hC'⟩
            rcases Option.map_eq_some_iff.mp hC' with ⟨C, hC, rfl⟩
            have hBe := ih _ (unpair_snd_fst_lt_succ m) hB
            have hCe := ih _ (unpair_snd_snd_lt_succ m) hC
            simp only [encodeFormula, hBe, hCe, Nat.pair_unpair, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 6›] using hpair
          · rcases Option.bind_eq_some_iff.mp h with ⟨B, hB, hC'⟩
            rcases Option.map_eq_some_iff.mp hC' with ⟨C, hC, rfl⟩
            have hBe := ih _ (unpair_snd_fst_lt_succ m) hB
            have hCe := ih _ (unpair_snd_snd_lt_succ m) hC
            simp only [encodeFormula, hBe, hCe, Nat.pair_unpair, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 7›] using hpair
          · rcases Option.bind_eq_some_iff.mp h with ⟨B, hB, hC'⟩
            rcases Option.map_eq_some_iff.mp hC' with ⟨C, hC, rfl⟩
            have hBe := ih _ (unpair_snd_fst_lt_succ m) hB
            have hCe := ih _ (unpair_snd_snd_lt_succ m) hC
            simp only [encodeFormula, hBe, hCe, Nat.pair_unpair, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 8›] using hpair
          · rcases Option.bind_eq_some_iff.mp h with ⟨B, hB, hC'⟩
            rcases Option.map_eq_some_iff.mp hC' with ⟨C, hC, rfl⟩
            have hBe := ih _ (unpair_snd_fst_lt_succ m) hB
            have hCe := ih _ (unpair_snd_snd_lt_succ m) hC
            simp only [encodeFormula, hBe, hCe, Nat.pair_unpair, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 9›] using hpair
          · rcases Option.bind_eq_some_iff.mp h with ⟨B, hB, hC'⟩
            rcases Option.map_eq_some_iff.mp hC' with ⟨C, hC, rfl⟩
            have hBe := ih _ (unpair_snd_fst_lt_succ m) hB
            have hCe := ih _ (unpair_snd_snd_lt_succ m) hC
            simp only [encodeFormula, hBe, hCe, Nat.pair_unpair, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 10›] using hpair
          · rcases Option.map_eq_some_iff.mp h with ⟨B, hB, rfl⟩
            have hBe := ih _ (unpair_snd_lt_succ m) hB
            simp only [encodeFormula, hBe, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 11›] using hpair
          · rcases Option.map_eq_some_iff.mp h with ⟨B, hB, rfl⟩
            have hBe := ih _ (unpair_snd_lt_succ m) hB
            simp only [encodeFormula, hBe, Nat.succ.injEq]
            simpa only [‹(Nat.unpair m).1 = 12›] using hpair
          · cases h

private theorem primrec_option_isSome {β : Type*} [Primcodable β] :
    Primrec (Option.isSome : Option β → Bool) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const false)
    (Primrec₂.const true)).of_eq fun x => by cases x <;> rfl

private theorem primrec_nat_pair : Primrec₂ Nat.pair :=
  (Primrec.encode (α := ℕ × ℕ)).of_eq fun _ => rfl

/-- Generic primitive-recursive fold evaluator over encoded formulas `n : ℕ`. -/
private theorem primrec_formula_code_rec {σ : Type*} [Primcodable σ]
    (f : ℕ → Option σ)
    (hstep : ∃ g : ℕ × List (Option σ) → Option σ, Primrec g ∧
      ∀ m, f (m + 1) = g (m, (List.range (m + 1)).map f))
    (h0 : f 0 = none) :
    Primrec f := by
  rcases hstep with ⟨g, hg, hstep⟩
  let h : Unit → List (Option σ) → Option (Option σ) := fun _ L =>
    match L.length with
    | 0 => some none
    | m + 1 => some (g (m, L))
  have hh : Primrec₂ h := by
    have hcases :=
      Primrec.nat_casesOn (α := Unit × List (Option σ)) (β := Option σ)
        (Primrec.list_length.comp Primrec.snd)
        (Primrec.const (none : Option σ))
        (hg.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
    exact (((Primrec.option_some (α := Option σ)).comp hcases).of_eq
      (g := fun p => h p.1 p.2) fun p => by
        dsimp only [h]
        cases p.2.length <;> simp).to₂
  have hmain : Primrec₂ (fun (_ : Unit) (n : ℕ) => f n) := by
    refine Primrec.nat_strong_rec (fun _ n => f n) hh fun _ n => ?_
    simp only [h, List.length_map, List.length_range]
    cases n with
    | zero => simp [h0]
    | succ m => simp [hstep m]
  exact hmain.comp (Primrec.const ()) Primrec.id

private theorem primrec_isValidFormulaCode (α : Type*) [Primcodable α] :
    Primrec (fun n : ℕ => (decodeFormula (α := α) n).isSome) := by
  have hf : Primrec fun n : ℕ => (decodeFormula (α := α) n).map (fun _ => ()) := by
    refine primrec_formula_code_rec (fun n => (decodeFormula (α := α) n).map fun _ => ()) ?_
      (by simp [decodeFormula])
    let step : ℕ × List (Option Unit) → Option Unit := fun p =>
      let m := p.1
      let L := p.2
      let tag := (Nat.unpair m).1
      let body := (Nat.unpair m).2
      let a := (Nat.unpair body).1
      let b := (Nat.unpair body).2
      if tag = 0 then (Encodable.decode₂ α body).map fun _ => ()
      else if tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 then if body = 0 then some () else none
      else if tag = 5 ∨ tag = 11 ∨ tag = 12 then L.getD body none
      else if tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9 ∨ tag = 10 then
        if (L.getD a none).isSome ∧ (L.getD b none).isSome then some () else none
      else none
    refine ⟨step, ?_, ?_⟩
    · have hm : Primrec (fun p : ℕ × List (Option Unit) => p.1) := Primrec.fst
      have hL : Primrec (fun p : ℕ × List (Option Unit) => p.2) := Primrec.snd
      have htag : Primrec (fun p : ℕ × List (Option Unit) => (Nat.unpair p.1).1) :=
        Primrec.fst.comp (Primrec.unpair.comp hm)
      have hbody : Primrec (fun p : ℕ × List (Option Unit) => (Nat.unpair p.1).2) :=
        Primrec.snd.comp (Primrec.unpair.comp hm)
      have ha : Primrec (fun p : ℕ × List (Option Unit) => (Nat.unpair (Nat.unpair p.1).2).1) :=
        Primrec.fst.comp (Primrec.unpair.comp hbody)
      have hb : Primrec (fun p : ℕ × List (Option Unit) => (Nat.unpair (Nat.unpair p.1).2).2) :=
        Primrec.snd.comp (Primrec.unpair.comp hbody)
      have hEq : ∀ k : ℕ, PrimrecPred (fun p : ℕ × List (Option Unit) => (Nat.unpair p.1).1 = k) :=
        fun k => Primrec.eq.comp htag (Primrec.const k)
      have hgetBody :
          Primrec (fun p : ℕ × List (Option Unit) => p.2.getD (Nat.unpair p.1).2 none) :=
        (Primrec.list_getD none).comp hL hbody
      have hgetA : Primrec (fun p : ℕ × List (Option Unit) =>
          p.2.getD (Nat.unpair (Nat.unpair p.1).2).1 none) :=
        (Primrec.list_getD none).comp hL ha
      have hgetB : Primrec (fun p : ℕ × List (Option Unit) =>
          p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none) :=
        (Primrec.list_getD none).comp hL hb
      have h0b : Primrec (fun p : ℕ × List (Option Unit) =>
          (Encodable.decode₂ α (Nat.unpair p.1).2).map fun _ => ()) :=
        Primrec.option_map (Primrec.decode₂.comp hbody) (Primrec₂.const ())
      have h1b : Primrec (fun p : ℕ × List (Option Unit) =>
          if (Nat.unpair p.1).2 = 0 then some () else none) :=
        Primrec.ite (Primrec.eq.comp hbody (Primrec.const 0))
          (Primrec.const (some ())) (Primrec.const none)
      have hbin : Primrec (fun p : ℕ × List (Option Unit) =>
          if (p.2.getD (Nat.unpair (Nat.unpair p.1).2).1 none).isSome ∧
              (p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none).isSome then
            some ()
          else none) :=
        Primrec.ite
          ((PrimrecPred.and
            (Primrec.eq.comp (primrec_option_isSome.comp hgetA) (Primrec.const true))
            (Primrec.eq.comp (primrec_option_isSome.comp hgetB) (Primrec.const true))).of_eq
            fun _ => by simp)
          (Primrec.const (some ())) (Primrec.const none)
      exact Primrec.ite (hEq 0) h0b <|
        Primrec.ite ((hEq 1).or ((hEq 2).or ((hEq 3).or (hEq 4)))) h1b <|
        Primrec.ite ((hEq 5).or ((hEq 11).or (hEq 12))) hgetBody <|
        Primrec.ite ((hEq 6).or ((hEq 7).or ((hEq 8).or ((hEq 9).or (hEq 10))))) hbin
          (Primrec.const none)
    · intro m
      have hget : ∀ k < m + 1,
          ((List.range (m + 1)).map fun n => (decodeFormula (α := α) n).map fun _ => ()).getD k
            none = (decodeFormula (α := α) k).map fun _ => () := fun k hk => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        rfl
      have hgb := hget _ (unpair_snd_lt_succ m)
      have hga := hget _ (unpair_snd_fst_lt_succ m)
      have hgc := hget _ (unpair_snd_snd_lt_succ m)
      simp only [decodeFormula, step, hgb, hga, hgc]
      generalize (Nat.unpair m).1 = t
      match t with
      | 0 => simp [Option.map_map]
      | 1 | 2 | 3 | 4 =>
          by_cases hb : (Nat.unpair m).2 = 0 <;> simp [hb]
      | 5 | 11 | 12 => simp [Option.map_map]
      | 6 | 7 | 8 | 9 | 10 =>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).1 <;>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).2 <;> simp
      | t + 13 => simp
  exact (primrec_option_isSome.comp hf).of_eq fun n => by
    cases decodeFormula (α := α) n <;> rfl

/-- Canonical `Primcodable` instance on classical linear logic formulas `Formula α`. -/
instance instPrimcodableFormula {α : Type*} [Primcodable α] : Primcodable (Formula α) where
  encode := encodeFormula
  decode := decodeFormula
  encodek := decodeFormula_encodeFormula
  prim := by
    have h1 : Primrec fun n : ℕ =>
        if (decodeFormula (α := α) n).isSome = true then n + 1 else 0 :=
      Primrec.ite (Primrec.eq.comp (primrec_isValidFormulaCode α) (Primrec.const true))
        (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 0)
    refine Primrec.nat_iff.mp (h1.of_eq fun n => ?_)
    cases h : decodeFormula (α := α) n with
    | none => simp [Encodable.encode]
    | some A =>
        have hA : encodeFormula A = n := encodeFormula_of_decodeFormula h
        simp [Option.isSome, Encodable.encode, hA]

/-! ## `Primrec` Formula Constructors and Structural Translations -/

/-- `Formula.var` is primitive recursive. -/
theorem primrec_formula_var {α : Type*} [Primcodable α] :
    Primrec (Formula.var : α → Formula α) := by
  have h : Primrec fun p : α => Nat.pair 0 (Encodable.encode p) + 1 :=
    Primrec.nat_add.comp (primrec_nat_pair.comp (Primrec.const 0) Primrec.encode) (Primrec.const 1)
  exact Primrec.encode_iff.mp (h.of_eq fun _ => rfl)

/-- `Formula.neg` is primitive recursive. -/
theorem primrec_formula_neg {α : Type*} [Primcodable α] :
    Primrec (Formula.neg : Formula α → Formula α) := by
  have h : Primrec fun A : Formula α => Nat.pair 5 (Encodable.encode A) + 1 :=
    Primrec.nat_add.comp (primrec_nat_pair.comp (Primrec.const 5) Primrec.encode) (Primrec.const 1)
  exact Primrec.encode_iff.mp (h.of_eq fun _ => rfl)

/-- `Formula.bang` is primitive recursive. -/
theorem primrec_formula_bang {α : Type*} [Primcodable α] :
    Primrec (Formula.bang : Formula α → Formula α) := by
  have h : Primrec fun A : Formula α => Nat.pair 11 (Encodable.encode A) + 1 :=
    Primrec.nat_add.comp (primrec_nat_pair.comp (Primrec.const 11) Primrec.encode) (Primrec.const 1)
  exact Primrec.encode_iff.mp (h.of_eq fun _ => rfl)

/-- `Formula.quest` is primitive recursive. -/
theorem primrec_formula_quest {α : Type*} [Primcodable α] :
    Primrec (Formula.quest : Formula α → Formula α) := by
  have h : Primrec fun A : Formula α => Nat.pair 12 (Encodable.encode A) + 1 :=
    Primrec.nat_add.comp (primrec_nat_pair.comp (Primrec.const 12) Primrec.encode) (Primrec.const 1)
  exact Primrec.encode_iff.mp (h.of_eq fun _ => rfl)

private theorem primrec_formula_bin {α : Type*} [Primcodable α] (tag : ℕ)
    (op : Formula α → Formula α → Formula α)
    (hcode : ∀ A B, encodeFormula (op A B) =
      Nat.pair tag (Nat.pair (encodeFormula A) (encodeFormula B)) + 1) :
    Primrec₂ op := by
  have h : Primrec fun p : Formula α × Formula α =>
      Nat.pair tag (Nat.pair (Encodable.encode p.1) (Encodable.encode p.2)) + 1 :=
    Primrec.nat_add.comp
      (primrec_nat_pair.comp (Primrec.const tag)
        (primrec_nat_pair.comp
          (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 1)
  exact (Primrec.encode_iff (f := fun p : Formula α × Formula α => op p.1 p.2).mp
    (h.of_eq fun p => (hcode p.1 p.2).symm)).to₂

/-- `Formula.tensor` is primitive recursive. -/
theorem primrec_formula_tensor {α : Type*} [Primcodable α] :
    Primrec₂ (Formula.tensor : Formula α → Formula α → Formula α) :=
  primrec_formula_bin 6 Formula.tensor fun _ _ => rfl

/-- `Formula.parr` is primitive recursive. -/
theorem primrec_formula_parr {α : Type*} [Primcodable α] :
    Primrec₂ (Formula.parr : Formula α → Formula α → Formula α) :=
  primrec_formula_bin 7 Formula.parr fun _ _ => rfl

/-- `Formula.amp` is primitive recursive. -/
theorem primrec_formula_amp {α : Type*} [Primcodable α] :
    Primrec₂ (Formula.amp : Formula α → Formula α → Formula α) :=
  primrec_formula_bin 8 Formula.amp fun _ _ => rfl

/-- `Formula.oplus` is primitive recursive. -/
theorem primrec_formula_oplus {α : Type*} [Primcodable α] :
    Primrec₂ (Formula.oplus : Formula α → Formula α → Formula α) :=
  primrec_formula_bin 9 Formula.oplus fun _ _ => rfl

/-- `Formula.lolli` is primitive recursive. -/
theorem primrec_formula_lolli {α : Type*} [Primcodable α] :
    Primrec₂ (Formula.lolli : Formula α → Formula α → Formula α) :=
  primrec_formula_bin 10 Formula.lolli fun _ _ => rfl

/-- Primitive recursive structural recursion on `Formula α`. -/
theorem primrec_formula_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : Formula α → σ)
    (fVar : α → σ) (fOne fBot fTop fZero : σ)
    (fNeg fBang fQuest : σ → σ)
    (fTensor fParr fAmp fOplus fLolli : σ → σ → σ)
    (hVar : Primrec fVar)
    (hNeg : Primrec fNeg) (hBang : Primrec fBang) (hQuest : Primrec fQuest)
    (hTensor : Primrec₂ fTensor) (hParr : Primrec₂ fParr) (hAmp : Primrec₂ fAmp)
    (hOplus : Primrec₂ fOplus) (hLolli : Primrec₂ fLolli)
    (heqVar : ∀ p, f (.var p) = fVar p)
    (heqOne : f .one = fOne) (heqBot : f .bot = fBot)
    (heqTop : f .top = fTop) (heqZero : f .zero = fZero)
    (heqNeg : ∀ A, f (.neg A) = fNeg (f A))
    (heqTensor : ∀ A B, f (.tensor A B) = fTensor (f A) (f B))
    (heqParr : ∀ A B, f (.parr A B) = fParr (f A) (f B))
    (heqAmp : ∀ A B, f (.amp A B) = fAmp (f A) (f B))
    (heqOplus : ∀ A B, f (.oplus A B) = fOplus (f A) (f B))
    (heqLolli : ∀ A B, f (.lolli A B) = fLolli (f A) (f B))
    (heqBang : ∀ A, f (.bang A) = fBang (f A))
    (heqQuest : ∀ A, f (.quest A) = fQuest (f A)) :
    Primrec f := by
  have hcode : Primrec fun n : ℕ => (decodeFormula (α := α) n).map f := by
    refine primrec_formula_code_rec (fun n => (decodeFormula (α := α) n).map f) ?_
      (by simp [decodeFormula])
    let step : ℕ × List (Option σ) → Option σ := fun p =>
      let m := p.1
      let L := p.2
      let tag := (Nat.unpair m).1
      let body := (Nat.unpair m).2
      let a := (Nat.unpair body).1
      let b := (Nat.unpair body).2
      if tag = 0 then (Encodable.decode₂ α body).map fVar
      else if tag = 1 then if body = 0 then some fOne else none
      else if tag = 2 then if body = 0 then some fBot else none
      else if tag = 3 then if body = 0 then some fTop else none
      else if tag = 4 then if body = 0 then some fZero else none
      else if tag = 5 then (L.getD body none).map fNeg
      else if tag = 6 then (L.getD a none).bind fun x => (L.getD b none).map (fTensor x)
      else if tag = 7 then (L.getD a none).bind fun x => (L.getD b none).map (fParr x)
      else if tag = 8 then (L.getD a none).bind fun x => (L.getD b none).map (fAmp x)
      else if tag = 9 then (L.getD a none).bind fun x => (L.getD b none).map (fOplus x)
      else if tag = 10 then (L.getD a none).bind fun x => (L.getD b none).map (fLolli x)
      else if tag = 11 then (L.getD body none).map fBang
      else if tag = 12 then (L.getD body none).map fQuest
      else none
    refine ⟨step, ?_, ?_⟩
    · have hm : Primrec (fun p : ℕ × List (Option σ) => p.1) := Primrec.fst
      have hL : Primrec (fun p : ℕ × List (Option σ) => p.2) := Primrec.snd
      have htag : Primrec (fun p : ℕ × List (Option σ) => (Nat.unpair p.1).1) :=
        Primrec.fst.comp (Primrec.unpair.comp hm)
      have hbody : Primrec (fun p : ℕ × List (Option σ) => (Nat.unpair p.1).2) :=
        Primrec.snd.comp (Primrec.unpair.comp hm)
      have ha : Primrec (fun p : ℕ × List (Option σ) => (Nat.unpair (Nat.unpair p.1).2).1) :=
        Primrec.fst.comp (Primrec.unpair.comp hbody)
      have hb : Primrec (fun p : ℕ × List (Option σ) => (Nat.unpair (Nat.unpair p.1).2).2) :=
        Primrec.snd.comp (Primrec.unpair.comp hbody)
      have hEq : ∀ k : ℕ, PrimrecPred (fun p : ℕ × List (Option σ) => (Nat.unpair p.1).1 = k) :=
        fun k => Primrec.eq.comp htag (Primrec.const k)
      have hgetBody : Primrec (fun p : ℕ × List (Option σ) => p.2.getD (Nat.unpair p.1).2 none) :=
        (Primrec.list_getD none).comp hL hbody
      have hgetA : Primrec (fun p : ℕ × List (Option σ) =>
          p.2.getD (Nat.unpair (Nat.unpair p.1).2).1 none) :=
        (Primrec.list_getD none).comp hL ha
      have hgetB : Primrec (fun p : ℕ × List (Option σ) =>
          p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none) :=
        (Primrec.list_getD none).comp hL hb
      have mkNull : ∀ c : σ, Primrec (fun p : ℕ × List (Option σ) =>
          if (Nat.unpair p.1).2 = 0 then some c else none) := fun c =>
        Primrec.ite (Primrec.eq.comp hbody (Primrec.const 0))
          (Primrec.const (some c)) (Primrec.const none)
      have mkBin : ∀ {op : σ → σ → σ}, Primrec₂ op →
          Primrec (fun p : ℕ × List (Option σ) =>
            (p.2.getD (Nat.unpair (Nat.unpair p.1).2).1 none).bind fun x =>
              (p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none).map (op x)) := fun {op} hop =>
        Primrec.option_bind hgetA
          (Primrec.option_map (hgetB.comp Primrec.fst)
            (hop.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
      exact Primrec.ite (hEq 0)
          (Primrec.option_map (Primrec.decode₂.comp hbody) (hVar.comp Primrec.snd).to₂) <|
        Primrec.ite (hEq 1) (mkNull fOne) <|
        Primrec.ite (hEq 2) (mkNull fBot) <|
        Primrec.ite (hEq 3) (mkNull fTop) <|
        Primrec.ite (hEq 4) (mkNull fZero) <|
        Primrec.ite (hEq 5) (Primrec.option_map hgetBody (hNeg.comp Primrec.snd).to₂) <|
        Primrec.ite (hEq 6) (mkBin hTensor) <|
        Primrec.ite (hEq 7) (mkBin hParr) <|
        Primrec.ite (hEq 8) (mkBin hAmp) <|
        Primrec.ite (hEq 9) (mkBin hOplus) <|
        Primrec.ite (hEq 10) (mkBin hLolli) <|
        Primrec.ite (hEq 11) (Primrec.option_map hgetBody (hBang.comp Primrec.snd).to₂) <|
        Primrec.ite (hEq 12) (Primrec.option_map hgetBody (hQuest.comp Primrec.snd).to₂)
          (Primrec.const none)
    · intro m
      have hget : ∀ k < m + 1,
          ((List.range (m + 1)).map fun n => (decodeFormula (α := α) n).map f).getD k none =
            (decodeFormula (α := α) k).map f := fun k hk => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        rfl
      have hgb := hget _ (unpair_snd_lt_succ m)
      have hga := hget _ (unpair_snd_fst_lt_succ m)
      have hgc := hget _ (unpair_snd_snd_lt_succ m)
      simp only [decodeFormula, step, hgb, hga, hgc]
      generalize (Nat.unpair m).1 = t
      match t with
      | 0 => cases Encodable.decode₂ α (Nat.unpair m).2 <;> simp [heqVar]
      | 1 => by_cases hb : (Nat.unpair m).2 = 0 <;> simp [hb, heqOne]
      | 2 => by_cases hb : (Nat.unpair m).2 = 0 <;> simp [hb, heqBot]
      | 3 => by_cases hb : (Nat.unpair m).2 = 0 <;> simp [hb, heqTop]
      | 4 => by_cases hb : (Nat.unpair m).2 = 0 <;> simp [hb, heqZero]
      | 5 => cases decodeFormula (α := α) (Nat.unpair m).2 <;> simp [heqNeg]
      | 6 =>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).1 <;>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).2 <;> simp [heqTensor]
      | 7 =>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).1 <;>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).2 <;> simp [heqParr]
      | 8 =>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).1 <;>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).2 <;> simp [heqAmp]
      | 9 =>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).1 <;>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).2 <;> simp [heqOplus]
      | 10 =>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).1 <;>
          cases decodeFormula (α := α) (Nat.unpair (Nat.unpair m).2).2 <;> simp [heqLolli]
      | 11 => cases decodeFormula (α := α) (Nat.unpair m).2 <;> simp [heqBang]
      | 12 => cases decodeFormula (α := α) (Nat.unpair m).2 <;> simp [heqQuest]
      | t + 13 => simp
  have hcomp : Primrec fun A : Formula α => some (f A) :=
    (hcode.comp Primrec.encode).of_eq fun A => by
      change (decodeFormula (encodeFormula A)).map f = some (f A)
      rw [decodeFormula_encodeFormula, Option.map_some]
  exact Primrec.option_some_iff.mp hcomp

/-- Both polarized translations `transL` and `transR` are primitive recursive. -/
theorem primrec_transL_transR {α : Type*} [Primcodable α] :
    Primrec (fun A : Formula α => (transL A, transR A)) := by
  refine primrec_formula_rec (fun A => (transL A, transR A))
    (fun p => (.var p, .var p)) (.one, .one) (.bot, .bot) (.top, .top) (.zero, .zero)
    (fun x => (.neg x.2, .neg x.1))
    (fun x => (.bang (.amp x.1 .one), .bang x.2))
    (fun x => (.quest x.1, .quest (.oplus x.2 .bot)))
    (fun x y => (.tensor x.1 y.1, .tensor x.2 y.2))
    (fun x y => (.parr x.1 y.1, .parr x.2 y.2))
    (fun x y => (.amp x.1 y.1, .amp x.2 y.2))
    (fun x y => (.oplus x.1 y.1, .oplus x.2 y.2))
    (fun x y => (.lolli x.2 y.1, .lolli x.1 y.2))
    (Primrec.pair primrec_formula_var primrec_formula_var)
    (Primrec.pair (primrec_formula_neg.comp Primrec.snd)
      (primrec_formula_neg.comp Primrec.fst))
    (Primrec.pair
      (primrec_formula_bang.comp
        (primrec_formula_amp.comp Primrec.fst (Primrec.const (Formula.one : Formula α))))
      (primrec_formula_bang.comp Primrec.snd))
    (Primrec.pair
      (primrec_formula_quest.comp Primrec.fst)
      (primrec_formula_quest.comp
        (primrec_formula_oplus.comp Primrec.snd (Primrec.const (Formula.bot : Formula α)))))
    (Primrec.pair
      (primrec_formula_tensor.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_formula_tensor.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂
    (Primrec.pair
      (primrec_formula_parr.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_formula_parr.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂
    (Primrec.pair
      (primrec_formula_amp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_formula_amp.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂
    (Primrec.pair
      (primrec_formula_oplus.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_formula_oplus.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂
    (Primrec.pair
      (primrec_formula_lolli.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_formula_lolli.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂
    (fun _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `transL` is primitive recursive. -/
theorem primrec_transL {α : Type*} [Primcodable α] : Primrec (transL : Formula α → Formula α) :=
  Primrec.fst.comp primrec_transL_transR

/-- `transR` is primitive recursive. -/
theorem primrec_transR {α : Type*} [Primcodable α] : Primrec (transR : Formula α → Formula α) :=
  Primrec.snd.comp primrec_transL_transR

/-! ## `Primcodable` for Fragment Formula Types (`FormulaMinus`, `IFormula`, `IFormulaMinus`) -/

/-- Decidable predicate characterizing formulas of $\mathcal{L}^-$ inside $\mathcal{L}$. -/
@[expose]
def isMinusFormula {α : Type*} : Formula α → Bool
  | .var _ | .top | .zero => true
  | .one | .bot => false
  | .neg A | .bang A | .quest A => isMinusFormula A
  | .tensor A B | .parr A B | .amp A B | .oplus A B | .lolli A B =>
      isMinusFormula A && isMinusFormula B

/-- Decidable predicate characterizing formulas of $\mathcal{L}_{\mathbf{I}}$ inside
$\mathcal{L}$. -/
@[expose]
def isIFormula {α : Type*} : Formula α → Bool
  | .var _ | .one | .top | .zero => true
  | .bot | .neg _ | .parr _ _ | .quest _ => false
  | .bang A => isIFormula A
  | .tensor A B | .amp A B | .oplus A B | .lolli A B =>
      isIFormula A && isIFormula B

/-- Decidable predicate characterizing formulas of $\mathcal{L}_{\mathbf{I}}^-$ inside
$\mathcal{L}$. -/
@[expose]
def isIMinusFormula {α : Type*} : Formula α → Bool
  | .var _ | .top | .zero => true
  | .one | .bot | .neg _ | .parr _ _ | .quest _ => false
  | .bang A => isIMinusFormula A
  | .tensor A B | .amp A B | .oplus A B | .lolli A B =>
      isIMinusFormula A && isIMinusFormula B

/-- `isMinusFormula` is primitive recursive. -/
theorem primrec_isMinusFormula {α : Type*} [Primcodable α] :
    Primrec (isMinusFormula : Formula α → Bool) :=
  primrec_formula_rec isMinusFormula
    (fun _ => true) false false true true id id id
    and and and and and
    (Primrec.const true) Primrec.id Primrec.id Primrec.id
    Primrec.and Primrec.and Primrec.and Primrec.and Primrec.and
    (fun _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `isIFormula` is primitive recursive. -/
theorem primrec_isIFormula {α : Type*} [Primcodable α] :
    Primrec (isIFormula : Formula α → Bool) :=
  primrec_formula_rec isIFormula
    (fun _ => true) true false true true (fun _ => false) id (fun _ => false)
    and (fun _ _ => false) and and and
    (Primrec.const true) (Primrec.const false) Primrec.id (Primrec.const false)
    Primrec.and (Primrec₂.const false) Primrec.and Primrec.and Primrec.and
    (fun _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `isIMinusFormula` is primitive recursive. -/
theorem primrec_isIMinusFormula {α : Type*} [Primcodable α] :
    Primrec (isIMinusFormula : Formula α → Bool) :=
  primrec_formula_rec isIMinusFormula
    (fun _ => true) false false true true (fun _ => false) id (fun _ => false)
    and (fun _ _ => false) and and and
    (Primrec.const true) (Primrec.const false) Primrec.id (Primrec.const false)
    Primrec.and (Primrec₂.const false) Primrec.and Primrec.and Primrec.and
    (fun _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Every embedded $\mathcal{L}^-$ formula satisfies `isMinusFormula`. -/
theorem isMinusFormula_toFormula {α : Type*} (A : FormulaMinus α) :
    isMinusFormula A.toFormula = true := by
  induction A with
  | var _ | top | zero => rfl
  | neg _ ih | bang _ ih | quest _ ih => simpa [isMinusFormula] using ih
  | tensor _ _ ih₁ ih₂ | parr _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂
    | lolli _ _ ih₁ ih₂ =>
      simp [isMinusFormula, ih₁, ih₂]

/-- Retraction from valid unit-free formulas to `FormulaMinus α`. -/
@[expose]
def ofFormulaMinus {α : Type*} : ∀ A : Formula α, isMinusFormula A = true → FormulaMinus α
  | .var p, _ => .var p
  | .top, _ => .top
  | .zero, _ => .zero
  | .neg A, h => .neg (ofFormulaMinus A h)
  | .tensor A B, h =>
      .tensor (ofFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .parr A B, h =>
      .parr (ofFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .amp A B, h =>
      .amp (ofFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .oplus A B, h =>
      .oplus (ofFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .lolli A B, h =>
      .lolli (ofFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .bang A, h => .bang (ofFormulaMinus A h)
  | .quest A, h => .quest (ofFormulaMinus A h)

/-- Equivalence between `FormulaMinus α` and the subtype `{ A : Formula α // isMinusFormula A }`. -/
@[expose]
def formulaMinusEquivSubtype (α : Type*) :
    FormulaMinus α ≃ { A : Formula α // isMinusFormula A = true } where
  toFun A := ⟨A.toFormula, isMinusFormula_toFormula A⟩
  invFun s := ofFormulaMinus s.1 s.2
  left_inv A := by
    induction A with
    | var _ | top | zero => rfl
    | neg _ ih | bang _ ih | quest _ ih => simp [ofFormulaMinus, ih]
    | tensor _ _ ih₁ ih₂ | parr _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂
      | lolli _ _ ih₁ ih₂ =>
        simp [ofFormulaMinus, ih₁, ih₂]
  right_inv := by
    rintro ⟨A, hA⟩
    apply Subtype.ext
    change (ofFormulaMinus A hA).toFormula = A
    induction A with
    | var _ | top | zero => rfl
    | one | bot => cases hA
    | neg _ ih | bang _ ih | quest _ ih =>
        simp [ofFormulaMinus, ih hA]
    | tensor _ _ ih₁ ih₂ | parr _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂
      | lolli _ _ ih₁ ih₂ =>
        have h := Bool.and_eq_true_iff.mp hA
        simp [ofFormulaMinus, ih₁ h.1, ih₂ h.2]

/-- Canonical `Primcodable` instance on $\mathcal{L}^-$ formulas `FormulaMinus α`. -/
instance instPrimcodableFormulaMinus {α : Type*} [Primcodable α] :
    Primcodable (FormulaMinus α) :=
  let _ : Primcodable { A : Formula α // isMinusFormula A = true } :=
    Primcodable.subtype (Primrec.eq.comp primrec_isMinusFormula (Primrec.const true))
  Primcodable.ofEquiv _ (formulaMinusEquivSubtype α)

/-- Every embedded $\mathcal{L}_{\mathbf{I}}$ formula satisfies `isIFormula`. -/
theorem isIFormula_toFormula {α : Type*} (A : IFormula α) :
    isIFormula A.toFormula = true := by
  induction A with
  | var _ | one | top | zero => rfl
  | bang _ ih => simpa [isIFormula] using ih
  | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
      simp [isIFormula, ih₁, ih₂]

/-- Retraction from valid intuitionistic formulas to `IFormula α`. -/
@[expose]
def ofIFormula {α : Type*} : ∀ A : Formula α, isIFormula A = true → IFormula α
  | .var p, _ => .var p
  | .one, _ => .one
  | .top, _ => .top
  | .zero, _ => .zero
  | .tensor A B, h =>
      .tensor (ofIFormula A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormula B (Bool.and_eq_true_iff.mp h).2)
  | .amp A B, h =>
      .amp (ofIFormula A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormula B (Bool.and_eq_true_iff.mp h).2)
  | .oplus A B, h =>
      .oplus (ofIFormula A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormula B (Bool.and_eq_true_iff.mp h).2)
  | .lolli A B, h =>
      .lolli (ofIFormula A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormula B (Bool.and_eq_true_iff.mp h).2)
  | .bang A, h => .bang (ofIFormula A h)

/-- Equivalence between `IFormula α` and `{ A : Formula α // isIFormula A = true }`. -/
@[expose]
def iFormulaEquivSubtype (α : Type*) :
    IFormula α ≃ { A : Formula α // isIFormula A = true } where
  toFun A := ⟨A.toFormula, isIFormula_toFormula A⟩
  invFun s := ofIFormula s.1 s.2
  left_inv A := by
    induction A with
    | var _ | one | top | zero => rfl
    | bang _ ih => simp [ofIFormula, ih]
    | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
        simp [ofIFormula, ih₁, ih₂]
  right_inv := by
    rintro ⟨A, hA⟩
    apply Subtype.ext
    change (ofIFormula A hA).toFormula = A
    induction A with
    | var _ | one | top | zero => rfl
    | bot | neg _ | parr _ _ | quest _ => cases hA
    | bang _ ih => simp [ofIFormula, ih hA]
    | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
        have h := Bool.and_eq_true_iff.mp hA
        simp [ofIFormula, ih₁ h.1, ih₂ h.2]

/-- Canonical `Primcodable` instance on $\mathcal{L}_{\mathbf{I}}$ formulas `IFormula α`. -/
instance instPrimcodableIFormula {α : Type*} [Primcodable α] : Primcodable (IFormula α) :=
  let _ : Primcodable { A : Formula α // isIFormula A = true } :=
    Primcodable.subtype (Primrec.eq.comp primrec_isIFormula (Primrec.const true))
  Primcodable.ofEquiv _ (iFormulaEquivSubtype α)

/-- Every embedded $\mathcal{L}_{\mathbf{I}}^-$ formula satisfies `isIMinusFormula`. -/
theorem isIMinusFormula_toFormula {α : Type*} (A : IFormulaMinus α) :
    isIMinusFormula A.toIFormula.toFormula = true := by
  induction A with
  | var _ | top | zero => rfl
  | bang _ ih => simpa [isIMinusFormula] using ih
  | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
      simp [isIMinusFormula, ih₁, ih₂]

/-- Retraction from valid unit-free intuitionistic formulas to `IFormulaMinus α`. -/
@[expose]
def ofIFormulaMinus {α : Type*} :
    ∀ A : Formula α, isIMinusFormula A = true → IFormulaMinus α
  | .var p, _ => .var p
  | .top, _ => .top
  | .zero, _ => .zero
  | .tensor A B, h =>
      .tensor (ofIFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .amp A B, h =>
      .amp (ofIFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .oplus A B, h =>
      .oplus (ofIFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .lolli A B, h =>
      .lolli (ofIFormulaMinus A (Bool.and_eq_true_iff.mp h).1)
        (ofIFormulaMinus B (Bool.and_eq_true_iff.mp h).2)
  | .bang A, h => .bang (ofIFormulaMinus A h)

/-- Equivalence between `IFormulaMinus α` and `{ A : Formula α // isIMinusFormula A = true }`. -/
@[expose]
def iFormulaMinusEquivSubtype (α : Type*) :
    IFormulaMinus α ≃ { A : Formula α // isIMinusFormula A = true } where
  toFun A := ⟨A.toIFormula.toFormula, isIMinusFormula_toFormula A⟩
  invFun s := ofIFormulaMinus s.1 s.2
  left_inv A := by
    induction A with
    | var _ | top | zero => rfl
    | bang _ ih => simp [ofIFormulaMinus, ih]
    | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
        simp [ofIFormulaMinus, ih₁, ih₂]
  right_inv := by
    rintro ⟨A, hA⟩
    apply Subtype.ext
    change (ofIFormulaMinus A hA).toIFormula.toFormula = A
    induction A with
    | var _ | top | zero => rfl
    | one | bot | neg _ | parr _ _ | quest _ => cases hA
    | bang _ ih =>
        simp [ofIFormulaMinus, ih hA]
    | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
        have h := Bool.and_eq_true_iff.mp hA
        simp [ofIFormulaMinus, ih₁ h.1, ih₂ h.2]

/-- Canonical `Primcodable` instance on $\mathcal{L}_{\mathbf{I}}^-$ formulas
`IFormulaMinus α`. -/
instance instPrimcodableIFormulaMinus {α : Type*} [Primcodable α] :
    Primcodable (IFormulaMinus α) :=
  let _ : Primcodable { A : Formula α // isIMinusFormula A = true } :=
    Primcodable.subtype (Primrec.eq.comp primrec_isIMinusFormula (Primrec.const true))
  Primcodable.ofEquiv _ (iFormulaMinusEquivSubtype α)

/-- `IFormula.toFormula` is primitive recursive. -/
theorem primrec_iFormula_toFormula {α : Type*} [Primcodable α] :
    Primrec (IFormula.toFormula : IFormula α → Formula α) := by
  let _ : Primcodable { A : Formula α // isIFormula A = true } :=
    Primcodable.subtype (Primrec.eq.comp primrec_isIFormula (Primrec.const true))
  have h1 : Primrec (fun s : { A : Formula α // isIFormula A = true } => s.1) :=
    Primrec.subtype_val
  have h2 : Primrec (iFormulaEquivSubtype α : IFormula α → _) :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)
  exact h1.comp h2

/-- A function `f : IFormula α → IFormula α` is primitive recursive whenever `toFormula ∘ f`
matches a primitive recursive function on `Formula α`. -/
theorem primrec_iFormula_of_toFormula {α : Type*} [Primcodable α]
    {f : IFormula α → IFormula α} {g : Formula α → Formula α}
    (hg : Primrec g) (hfg : ∀ A, (f A).toFormula = g A.toFormula) :
    Primrec f := by
  let _ : Primcodable { A : Formula α // isIFormula A = true } :=
    Primcodable.subtype (Primrec.eq.comp primrec_isIFormula (Primrec.const true))
  have hsub : Primrec fun A : IFormula α =>
      (⟨(f A).toFormula, isIFormula_toFormula (f A)⟩ : { A : Formula α // isIFormula A = true }) :=
    Primrec.subtype_mk ((hg.comp primrec_iFormula_toFormula).of_eq fun A => (hfg A).symm)
  exact Primrec.encode_iff.mp ((Primrec.encode.comp hsub).of_eq fun _ => rfl)

/-! ## Sorted-Code Multiset Encoding and `Primcodable` for Sequents -/

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- Decidable sortedness predicate on `List ℕ`. -/
@[expose]
def isSortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => decide (x ≤ y) && isSortedNat (y :: ys)

private theorem isSortedNat_eq_true_iff (l : List ℕ) :
    isSortedNat l = true ↔ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [isSortedNat]
  | cons x xs ih =>
      cases xs with
      | nil => simp [isSortedNat]
      | cons y ys =>
          simp only [isSortedNat, Bool.and_eq_true, decide_eq_true_eq, ih,
            List.pairwise_cons]
          constructor
          · rintro ⟨hxy, hy, hys⟩
            refine ⟨?_, hy, hys⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hzy
            · exact hxy
            · exact hxy.trans (hy z hzy)
          · rintro ⟨hx, hy, hys⟩
            exact ⟨hx y (List.mem_cons_self ..), hy, hys⟩

private theorem perm_insertNat (x : ℕ) (l : List ℕ) : List.Perm (insertNat x l) (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      simp only [insertNat]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem pairwise_insertNat {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertNat x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih =>
      simp only [insertNat]
      rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hxy
        · exact hxy.trans (hy z hzy)
      · refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
        intro z hz
        have hz' := (perm_insertNat x ys).mem_iff.mp hz
        rcases List.mem_cons.mp hz' with rfl | hzy
        · exact Nat.le_of_not_ge hxy
        · exact hy z hzy

private theorem perm_sortNat (l : List ℕ) : List.Perm (sortNat l) l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (perm_insertNat x _).trans (List.Perm.cons x ih)

private theorem pairwise_sortNat (l : List ℕ) : (sortNat l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih => exact pairwise_insertNat ih

private theorem sortNat_eq_multiset_sort (l : List ℕ) :
    sortNat l = (Multiset.ofList l).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (pairwise_sortNat l) (Multiset.pairwise_sort _ _) ?_
  have h1 : (Multiset.ofList (sortNat l)) = Multiset.ofList l :=
    Quotient.sound (perm_sortNat l)
  have h2 : (Multiset.ofList ((Multiset.ofList l).sort (· ≤ ·))) = Multiset.ofList l :=
    Multiset.sort_eq (s := Multiset.ofList l) (r := (· ≤ ·))
  exact Multiset.coe_eq_coe.mp (h1.trans h2.symm)

private theorem primrec_insertNat : Primrec₂ insertNat := by
  have hstep : Primrec fun p : (ℕ × List ℕ) × (ℕ × List ℕ × List ℕ) =>
      if p.1.1 ≤ p.2.1 then p.1.1 :: p.2.1 :: p.2.2.1 else p.2.1 :: p.2.2.2 :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hrec := Primrec.list_rec (α := ℕ × List ℕ) (β := ℕ) (σ := List ℕ) Primrec.snd
    (Primrec.list_cons.comp Primrec.fst (Primrec.const ([] : List ℕ))) hstep.to₂
  exact (Primrec.of_eq (g := fun p : ℕ × List ℕ => insertNat p.1 p.2) hrec fun p => by
    rcases p with ⟨x, l⟩
    induction l with
    | nil => rfl
    | cons y ys ih =>
        dsimp only at ih ⊢
        simp only [insertNat, ih]).to₂

private theorem primrec_sortNat : Primrec sortNat := by
  have hrec := Primrec.list_rec (α := List ℕ) (β := ℕ) (σ := List ℕ) Primrec.id
    (Primrec.const ([] : List ℕ))
    (primrec_insertNat.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  exact hrec.of_eq fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih =>
        dsimp only [id_eq] at ih ⊢
        rw [ih, sortNat]

private theorem primrec_isSortedNat : Primrec isSortedNat := by
  have hstep :=
    Primrec.list_casesOn (α := List ℕ × (ℕ × List ℕ × Bool)) (β := ℕ) (σ := Bool)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const true)
      (Primrec.and.comp
        (Primrec.ite
          (Primrec.nat_le.comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd))
          (Primrec.const true) (Primrec.const false))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  have hrec := Primrec.list_rec (α := List ℕ) (β := ℕ) (σ := Bool) Primrec.id
    (Primrec.const true) hstep.to₂
  exact hrec.of_eq fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys =>
            dsimp only [id_eq] at ih ⊢
            rw [ih, isSortedNat]
            by_cases hxy : x ≤ y <;> simp [hxy]

/-- Predicate testing that a list of natural numbers is sorted and consists of valid `β` codes. -/
@[expose]
def validSortedCodes (β : Type*) [Primcodable β] (l : List ℕ) : Bool :=
  isSortedNat l && l.all fun n => (Encodable.decode₂ β n).isSome

/-- `validSortedCodes β` is primitive recursive. -/
theorem primrec_validSortedCodes (β : Type*) [Primcodable β] :
    Primrec (validSortedCodes β) :=
  Primrec.and.comp primrec_isSortedNat
    (Primrec.list_all Primrec.id
      (primrec_option_isSome.comp (Primrec.decode₂.comp Primrec.snd)).to₂)

/-- Sorted lists of valid `β` codes, in bijection with `Multiset β`. -/
abbrev SortedCodes (β : Type*) [Primcodable β] :=
  { l : List ℕ // validSortedCodes β l = true }

/-- Non-instance `Primcodable` dictionary on `SortedCodes β`. -/
@[instance_reducible, expose]
def primcodableSortedCodes (β : Type*) [Primcodable β] :
    Primcodable (SortedCodes β) :=
  Primcodable.subtype (Primrec.eq.comp (primrec_validSortedCodes β) (Primrec.const true))

/-- Sorting the encodings of elements of a multiset yields a valid sorted code list. -/
theorem validSortedCodes_sort {β : Type*} [Primcodable β] (m : Multiset β) :
    validSortedCodes β ((m.map Encodable.encode).sort (· ≤ ·)) = true := by
  simp only [validSortedCodes, Bool.and_eq_true, isSortedNat_eq_true_iff, List.all_eq_true]
  refine ⟨Multiset.pairwise_sort _ _, fun n hn => ?_⟩
  rw [Multiset.mem_sort, Multiset.mem_map] at hn
  rcases hn with ⟨b, _, rfl⟩
  simp [Encodable.decode₂_encode]

/-- Equivalence between `Multiset β` and sorted lists of valid `β` codes. -/
@[expose]
noncomputable def multisetEquivSortedCodes (β : Type*) [Primcodable β] :
    Multiset β ≃ SortedCodes β where
  toFun m := ⟨(m.map Encodable.encode).sort (· ≤ ·), validSortedCodes_sort m⟩
  invFun s := Multiset.ofList (s.1.filterMap (Encodable.decode₂ β))
  left_inv m := by
    induction m using Quotient.inductionOn with
    | _ l =>
        change Multiset.ofList
          (((Multiset.ofList (l.map Encodable.encode)).sort (· ≤ ·)).filterMap
            (Encodable.decode₂ β)) = Multiset.ofList l
        apply Multiset.coe_eq_coe.mpr
        have hp : List.Perm ((Multiset.ofList (l.map Encodable.encode)).sort (· ≤ ·))
            (l.map Encodable.encode) :=
          Multiset.coe_eq_coe.mp (Multiset.sort_eq (s := Multiset.ofList (l.map Encodable.encode))
            (r := (· ≤ ·)))
        have hfm := hp.filterMap (Encodable.decode₂ β)
        have hmap : (l.map Encodable.encode).filterMap (Encodable.decode₂ β) = l := by
          induction l with
          | nil => rfl
          | cons b bs _ => simp [Encodable.decode₂_encode]
        rwa [hmap] at hfm
  right_inv := by
    rintro ⟨l, hl⟩
    apply Subtype.ext
    simp only [validSortedCodes, Bool.and_eq_true, isSortedNat_eq_true_iff, List.all_eq_true] at hl
    have hmap : ∀ ks : List ℕ, (∀ n ∈ ks, (Encodable.decode₂ β n).isSome = true) →
        (ks.filterMap (Encodable.decode₂ β)).map Encodable.encode = ks := by
      intro ks hks
      induction ks with
      | nil => rfl
      | cons n ns ih =>
          have hn : (Encodable.decode₂ β n).isSome = true := hks n (List.mem_cons_self ..)
          rcases Option.isSome_iff_exists.mp hn with ⟨b, hb⟩
          have henc : Encodable.encode b = n := Encodable.mem_decode₂.mp hb
          simp only [List.filterMap_cons, hb, List.map_cons, henc]
          congr 1
          exact ih fun k hk => hks k (List.mem_cons_of_mem _ hk)
    change ((Multiset.ofList (l.filterMap (Encodable.decode₂ β))).map Encodable.encode).sort
      (· ≤ ·) = l
    rw [Multiset.map_coe, hmap l hl.2]
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hl.1 ?_
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (s := Multiset.ofList l) (r := (· ≤ ·)))

/-- Non-instance `Primcodable` dictionary on `Multiset β` (kept non-instance to avoid orphan
typeclass instances on Mathlib's `Multiset`). -/
@[instance_reducible, expose]
noncomputable def primcodableMultiset (β : Type*) [Primcodable β] : Primcodable (Multiset β) :=
  let _ := primcodableSortedCodes β
  Primcodable.ofEquiv (SortedCodes β) (multisetEquivSortedCodes β)

/-- Canonical `Primcodable` instance on classical sequents `Sequent α`. -/
noncomputable instance instPrimcodableSequent {α : Type*} [Primcodable α] :
    Primcodable (Sequent α) :=
  let _ := primcodableMultiset (Formula α)
  Primcodable.ofEquiv (Multiset (Formula α) × Multiset (Formula α))
    { toFun := fun s => (s.ant, s.suc)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Canonical `Primcodable` instance on $\mathcal{L}^-$ sequents `SequentMinus α`. -/
noncomputable instance instPrimcodableSequentMinus {α : Type*} [Primcodable α] :
    Primcodable (SequentMinus α) :=
  let _ := primcodableMultiset (FormulaMinus α)
  Primcodable.ofEquiv (Multiset (FormulaMinus α) × Multiset (FormulaMinus α))
    { toFun := fun s => (s.ant, s.suc)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Canonical `Primcodable` instance on intuitionistic sequents `ISequent α`. -/
noncomputable instance instPrimcodableISequent {α : Type*} [Primcodable α] :
    Primcodable (ISequent α) :=
  let _ := primcodableMultiset (IFormula α)
  Primcodable.ofEquiv (Multiset (IFormula α) × IFormula α)
    { toFun := fun s => (s.ant, s.suc)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Canonical `Primcodable` instance on $\mathcal{L}_{\mathbf{I}}^-$ sequents
`ISequentMinus α`. -/
noncomputable instance instPrimcodableISequentMinus {α : Type*} [Primcodable α] :
    Primcodable (ISequentMinus α) :=
  let _ := primcodableMultiset (IFormulaMinus α)
  Primcodable.ofEquiv (Multiset (IFormulaMinus α) × IFormulaMinus α)
    { toFun := fun s => (s.ant, s.suc)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ## `Primrec` Operations on Sequents and Multiset Constructions -/

private theorem primrec_multiset_ofList {β : Type*} [Primcodable β] :
    let _ := primcodableMultiset β
    Primrec (Multiset.ofList : List β → Multiset β) := by
  let _ := primcodableSortedCodes β
  let _ := primcodableMultiset β
  have h1 : Primrec fun xs : List β => sortNat (xs.map Encodable.encode) :=
    primrec_sortNat.comp (Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂)
  have h2 : Primrec fun xs : List β => multisetEquivSortedCodes β (Multiset.ofList xs) := by
    refine Primrec.subtype_mk (h1.of_eq fun xs => ?_)
    change sortNat (xs.map Encodable.encode) =
      ((Multiset.ofList xs).map Encodable.encode).sort (· ≤ ·)
    rw [Multiset.map_coe, sortNat_eq_multiset_sort]
  exact Primrec.encode_iff (f := (Multiset.ofList : List β → Multiset β)).mp
    ((Primrec.encode.comp h2).of_eq fun _ => rfl)

private theorem primrec_multiset_map {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → γ} (hf : Primrec f) :
    let _ := primcodableMultiset β
    let _ := primcodableMultiset γ
    Primrec (Multiset.map f : Multiset β → Multiset γ) := by
  let _ := primcodableSortedCodes β
  let _ := primcodableSortedCodes γ
  let _ := primcodableMultiset β
  let _ := primcodableMultiset γ
  have hval : Primrec fun m : Multiset β => (multisetEquivSortedCodes β m).1 :=
    Primrec.subtype_val.comp
      (Primrec.encode_iff (f := (multisetEquivSortedCodes β : Multiset β → SortedCodes β)).mp
        (Primrec.encode.of_eq fun _ => rfl))
  have hlist : Primrec fun m : Multiset β =>
      (multisetEquivSortedCodes β m).1.filterMap (Encodable.decode₂ β) :=
    Primrec.listFilterMap hval (Primrec.decode₂.comp Primrec.snd).to₂
  have hmap : Primrec fun m : Multiset β =>
      ((multisetEquivSortedCodes β m).1.filterMap (Encodable.decode₂ β)).map f :=
    Primrec.list_map hlist (hf.comp Primrec.snd).to₂
  refine (primrec_multiset_ofList.comp hmap).of_eq fun m => ?_
  rw [← Multiset.map_coe]
  exact congrArg (Multiset.map f) ((multisetEquivSortedCodes β).left_inv m)

/-- `List.replicate` is primitive recursive. -/
theorem primrec_list_replicate {β : Type*} [Primcodable β] :
    Primrec₂ (List.replicate : ℕ → β → List β) := by
  have h : Primrec fun p : ℕ × β => (List.range p.1).map fun _ => p.2 :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst).to₂
  exact (Primrec.of_eq (g := fun p : ℕ × β => List.replicate p.1 p.2) h fun p => by
    simp).to₂

/-- Building a `Sequent α` from lists of formulas is primitive recursive. -/
theorem primrec_sequent_ofLists {α : Type*} [Primcodable α] :
    Primrec₂ (fun (l₁ l₂ : List (Formula α)) =>
      (⟨Multiset.ofList l₁, Multiset.ofList l₂⟩ : Sequent α)) := by
  let _ := primcodableMultiset (Formula α)
  have hp : Primrec fun p : List (Formula α) × List (Formula α) =>
      (Multiset.ofList p.1, Multiset.ofList p.2) :=
    Primrec.pair (primrec_multiset_ofList.comp Primrec.fst)
      (primrec_multiset_ofList.comp Primrec.snd)
  exact (Primrec.encode_iff
    (f := fun p : List (Formula α) × List (Formula α) =>
      (⟨Multiset.ofList p.1, Multiset.ofList p.2⟩ : Sequent α)).mp
    ((Primrec.encode.comp hp).of_eq fun _ => rfl)).to₂

/-- Building a `SequentMinus α` from lists of formulas is primitive recursive. -/
theorem primrec_sequentMinus_ofLists {α : Type*} [Primcodable α] :
    Primrec₂ (fun (l₁ l₂ : List (FormulaMinus α)) =>
      (⟨Multiset.ofList l₁, Multiset.ofList l₂⟩ : SequentMinus α)) := by
  let _ := primcodableMultiset (FormulaMinus α)
  have hp : Primrec fun p : List (FormulaMinus α) × List (FormulaMinus α) =>
      (Multiset.ofList p.1, Multiset.ofList p.2) :=
    Primrec.pair (primrec_multiset_ofList.comp Primrec.fst)
      (primrec_multiset_ofList.comp Primrec.snd)
  exact (Primrec.encode_iff
    (f := fun p : List (FormulaMinus α) × List (FormulaMinus α) =>
      (⟨Multiset.ofList p.1, Multiset.ofList p.2⟩ : SequentMinus α)).mp
    ((Primrec.encode.comp hp).of_eq fun _ => rfl)).to₂

/-- Building an `ISequent α` from a list of antecedent formulas and a succedent formula is
primitive recursive. -/
theorem primrec_isequent_ofList {α : Type*} [Primcodable α] :
    Primrec₂ (fun (l : List (IFormula α)) (C : IFormula α) =>
      (⟨Multiset.ofList l, C⟩ : ISequent α)) := by
  let _ := primcodableMultiset (IFormula α)
  have hp : Primrec fun p : List (IFormula α) × IFormula α =>
      (Multiset.ofList p.1, p.2) :=
    Primrec.pair (primrec_multiset_ofList.comp Primrec.fst) Primrec.snd
  exact (Primrec.encode_iff
    (f := fun p : List (IFormula α) × IFormula α =>
      (⟨Multiset.ofList p.1, p.2⟩ : ISequent α)).mp
    ((Primrec.encode.comp hp).of_eq fun _ => rfl)).to₂

/-- Building an `ISequentMinus α` from a list of antecedent formulas and a succedent formula is
primitive recursive. -/
theorem primrec_isequentMinus_ofList {α : Type*} [Primcodable α] :
    Primrec₂ (fun (l : List (IFormulaMinus α)) (C : IFormulaMinus α) =>
      (⟨Multiset.ofList l, C⟩ : ISequentMinus α)) := by
  let _ := primcodableMultiset (IFormulaMinus α)
  have hp : Primrec fun p : List (IFormulaMinus α) × IFormulaMinus α =>
      (Multiset.ofList p.1, p.2) :=
    Primrec.pair (primrec_multiset_ofList.comp Primrec.fst) Primrec.snd
  exact (Primrec.encode_iff
    (f := fun p : List (IFormulaMinus α) × IFormulaMinus α =>
      (⟨Multiset.ofList p.1, p.2⟩ : ISequentMinus α)).mp
    ((Primrec.encode.comp hp).of_eq fun _ => rfl)).to₂

/-- Mapping a pair of primitive recursive formula translations over a `Sequent α` is primitive
recursive. -/
theorem primrec_sequent_map {α : Type*} [Primcodable α]
    {f g : Formula α → Formula α} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun s : Sequent α => (⟨s.ant.map f, s.suc.map g⟩ : Sequent α)) := by
  let _ := primcodableMultiset (Formula α)
  have hpair : Primrec fun s : Sequent α => (s.ant, s.suc) :=
    Primrec.encode_iff (f := fun s : Sequent α => (s.ant, s.suc)).mp
      (Primrec.encode.of_eq fun _ => rfl)
  have hm : Primrec fun s : Sequent α => (s.ant.map f, s.suc.map g) :=
    Primrec.pair ((primrec_multiset_map hf).comp (Primrec.fst.comp hpair))
      ((primrec_multiset_map hg).comp (Primrec.snd.comp hpair))
  exact Primrec.encode_iff
    (f := fun s : Sequent α => (⟨s.ant.map f, s.suc.map g⟩ : Sequent α)).mp
    ((Primrec.encode.comp hm).of_eq fun _ => rfl)

/-- Mapping a primitive recursive intuitionistic formula translation over an `ISequent α` is
primitive recursive. -/
theorem primrec_isequent_map {α : Type*} [Primcodable α]
    {f : IFormula α → IFormula α} (hf : Primrec f) :
    Primrec (fun s : ISequent α => (⟨s.ant.map f, f s.suc⟩ : ISequent α)) := by
  let _ := primcodableMultiset (IFormula α)
  have hpair : Primrec fun s : ISequent α => (s.ant, s.suc) :=
    Primrec.encode_iff (f := fun s : ISequent α => (s.ant, s.suc)).mp
      (Primrec.encode.of_eq fun _ => rfl)
  have hm : Primrec fun s : ISequent α => (s.ant.map f, f s.suc) :=
    Primrec.pair ((primrec_multiset_map hf).comp (Primrec.fst.comp hpair))
      (hf.comp (Primrec.snd.comp hpair))
  exact Primrec.encode_iff
    (f := fun s : ISequent α => (⟨s.ant.map f, f s.suc⟩ : ISequent α)).mp
    ((Primrec.encode.comp hm).of_eq fun _ => rfl)

/-- Section 3 many-one reduction: $\mathbf{CLL}$ provability many-one reduces to $\mathbf{CLLR}$
provability via $(\Gamma \Rightarrow \Delta) \mapsto (t_l[\Gamma] \Rightarrow t_r[\Delta])$. -/
theorem cll_manyOneReducible_cllr {α : Type*} [Primcodable α] :
    (fun s : Sequent α => CLLProvable s.ant s.suc) ≤₀
      (fun s : Sequent α => CLLRProvable s.ant s.suc) := by
  refine ⟨fun s => ⟨s.ant.map transL, s.suc.map transR⟩,
    (primrec_sequent_map primrec_transL primrec_transR).to_comp, fun s => ?_⟩
  exact (corollary_cllr_iff_cll s.ant s.suc).symm

end Papers.arxiv_2509_00644
