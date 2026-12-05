module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Syntax
public import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Equiv.List

/-!
# Primitive Recursive Gödel Numbering of `GSentence stdLang`

This module provides a canonical `Denumerable` / `Primcodable` encoding of first-order Gödel terms
and formulas over `stdLang` (`RawGTerm`, `RawGFormula`), a bijection between well-scoped closed
raw formulas and `GSentence stdLang`, and primitive recursive structural recursion combinators.

## Main definitions

* `RawGTerm`, `RawGFormula`: unindexed raw syntax of first-order Gödel terms and formulas over
  `stdLang`, equipped with `Denumerable` and `Primcodable` instances via Cantor pairing.
* `RawGTerm.varBound`, `RawGFormula.varBound`: bottom-up bound on free de Bruijn indices.
* `gSentenceEquivRaw`: bijection `GSentence stdLang ≃ { φ : RawGFormula // φ.varBound = 0 }`.
* `instPrimcodableGSentenceStdLang`: `Primcodable (GSentence stdLang)` instance.

## Main results

* `RawGTerm.primrec_var`, `RawGTerm.primrec_of_rec`, `RawGFormula.primrec₂_of_rec`,
  `RawGFormula.primrec_of_rec`: constructors and structural recursion on raw terms and formulas
  are primitive recursive.
* `RawGFormula.primrec_varBound`: `varBound` is primitive recursive.
* `primrec_ofGFormula_sentence`: the forgetful map `GSentence stdLang → RawGFormula` is primitive
  recursive.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

/-! ### Raw first-order terms over `stdLang` -/

/-- Unindexed raw first-order terms over `stdLang` (bound variables and function symbols are
natural numbers; the arity of `func f args` is `args.length`). -/
inductive RawGTerm : Type
  /-- Bound variable with de Bruijn index `i`. -/
  | var (i : ℕ) : RawGTerm
  /-- Function symbol `f` applied to argument list `args`. -/
  | func (f : ℕ) (args : List RawGTerm) : RawGTerm

namespace RawGTerm

mutual
/-- Recursive Gödel numbering of `RawGTerm`. -/
def toNat : RawGTerm → ℕ
  | var i => 2 * i
  | func f args => 2 * Nat.pair f (listToNat args) + 1

/-- Encode a list of raw terms using `Nat.pair` (identical to `Encodable (List ℕ)`). -/
def listToNat : List RawGTerm → ℕ
  | [] => 0
  | t :: ts => Nat.pair t.toNat (listToNat ts) + 1
end

@[simp] theorem toNat_var (i : ℕ) : (var i).toNat = 2 * i := by rfl
@[simp] theorem toNat_func (f : ℕ) (args : List RawGTerm) :
    (func f args).toNat = 2 * Nat.pair f (listToNat args) + 1 := by rfl

private theorem listToNat_eq_encode (l : List RawGTerm) :
    listToNat l = Encodable.encode (l.map toNat) := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [listToNat, List.map_cons, ih]
    rfl

private theorem unpair_left_lt_of_add_one (k : ℕ) : k.unpair.1 < k + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_left_le k)

private theorem unpair_right_lt_of_add_one (k : ℕ) : k.unpair.2 < k + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_right_le k)

mutual
/-- Decode a natural number to a `RawGTerm`. -/
def ofNat (n : ℕ) : RawGTerm :=
  if h : n % 2 = 0 then var (n / 2)
  else
    have : (n / 2).unpair.2 < n := by
      have h1 : (n / 2).unpair.2 ≤ n / 2 := Nat.unpair_right_le _
      omega
    func (n / 2).unpair.1 (listOfNat (n / 2).unpair.2)
termination_by n

/-- Decode a natural number into a list of raw terms. -/
def listOfNat : ℕ → List RawGTerm
  | 0 => []
  | k + 1 =>
    have : k.unpair.1 < k + 1 := unpair_left_lt_of_add_one k
    have : k.unpair.2 < k + 1 := unpair_right_lt_of_add_one k
    ofNat k.unpair.1 :: listOfNat k.unpair.2
termination_by k => k
end

theorem ofNat_even (i : ℕ) : ofNat (2 * i) = var i := by
  rw [ofNat]
  simp

theorem ofNat_odd (p : ℕ) :
    ofNat (2 * p + 1) = func p.unpair.1 (listOfNat p.unpair.2) := by
  rw [ofNat]
  have hdiv : (2 * p + 1) / 2 = p := by omega
  simp [hdiv]

theorem listOfNat_zero : listOfNat 0 = [] := by
  rw [listOfNat]

theorem listOfNat_succ (k : ℕ) :
    listOfNat (k + 1) = ofNat k.unpair.1 :: listOfNat k.unpair.2 := by
  rw [listOfNat]

private theorem ofNat_toNat_aux :
    (∀ t : RawGTerm, ofNat t.toNat = t) ∧
    (∀ l : List RawGTerm, listOfNat (listToNat l) = l) := by
  have hterm : ∀ n : ℕ, (∀ t : RawGTerm, t.toNat < n → ofNat t.toNat = t) ∧
      (∀ l : List RawGTerm, listToNat l < n → listOfNat (listToNat l) = l) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      constructor
      · intro t ht
        cases t with
        | var i => simp [toNat, ofNat_even]
        | func f args =>
          simp only [toNat] at ht ⊢
          rw [ofNat_odd, Nat.unpair_pair]
          congr 1
          apply ih.2
          have hle : listToNat args ≤ Nat.pair f (listToNat args) :=
            Nat.right_le_pair _ _
          omega
      · intro l hl
        cases l with
        | nil => exact listOfNat_zero
        | cons t ts =>
          simp only [listToNat] at hl ⊢
          rw [listOfNat_succ, Nat.unpair_pair]
          have h1 : t.toNat ≤ Nat.pair t.toNat (listToNat ts) := Nat.left_le_pair _ _
          have h2 : listToNat ts ≤ Nat.pair t.toNat (listToNat ts) :=
            Nat.right_le_pair _ _
          rw [ih.1 t (by omega), ih.2 ts (by omega)]
  exact ⟨fun t ↦ (hterm (t.toNat + 1)).1 t (Nat.lt_succ_self _),
    fun l ↦ (hterm (listToNat l + 1)).2 l (Nat.lt_succ_self _)⟩

theorem ofNat_toNat (t : RawGTerm) : ofNat t.toNat = t := ofNat_toNat_aux.1 t

theorem toNat_injective : Function.Injective toNat := fun t₁ t₂ h ↦ by
  simpa [ofNat_toNat] using congrArg ofNat h

instance : DecidableEq RawGTerm := Function.Injective.decidableEq toNat_injective

theorem toNat_ofNat_and_list :
    ∀ n : ℕ, (ofNat n).toNat = n ∧ listToNat (listOfNat n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · by_cases hev : n % 2 = 0
      · have hn : n = 2 * (n / 2) := by omega
        conv_lhs => rw [hn]
        rw [ofNat_even, toNat]; omega
      · have hn : n = 2 * (n / 2) + 1 := by omega
        conv_lhs => rw [hn]
        rw [ofNat_odd, toNat]
        have hq : (n / 2).unpair.2 < n := by
          have := Nat.unpair_right_le (n / 2); omega
        rw [(ih _ hq).2, Nat.pair_unpair]; omega
    · cases n with
      | zero => rw [listOfNat_zero]; rfl
      | succ k =>
        rw [listOfNat_succ, listToNat]
        have h1 : k.unpair.1 < k + 1 := unpair_left_lt_of_add_one k
        have h2 : k.unpair.2 < k + 1 := unpair_right_lt_of_add_one k
        rw [(ih _ h1).1, (ih _ h2).2, Nat.pair_unpair]

theorem toNat_ofNat (n : ℕ) : (ofNat n).toNat = n := (toNat_ofNat_and_list n).1

instance : Denumerable RawGTerm :=
  Denumerable.mk' ⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩

theorem encode_eq_toNat (t : RawGTerm) : Encodable.encode t = t.toNat := by rfl

theorem listToNat_eq_encode_list (l : List RawGTerm) :
    listToNat l = Encodable.encode l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    change Nat.pair t.toNat (listToNat ts) + 1 =
      Nat.pair (Encodable.encode t) (Encodable.encode ts) + 1
    rw [ih, encode_eq_toNat]

theorem encode_func (f : ℕ) (args : List RawGTerm) :
    Encodable.encode (func f args) = 2 * Nat.pair f (Encodable.encode args) + 1 := by
  rw [encode_eq_toNat, toNat, listToNat_eq_encode_list]

/-- Bottom-up bound on variable indices occurring in a raw term. -/
def varBound : RawGTerm → ℕ
  | var i => i + 1
  | func _ args => listVarBound args
where
  /-- Maximum `varBound` over a list of raw terms. -/
  listVarBound : List RawGTerm → ℕ
    | [] => 0
    | t :: ts => max t.varBound (listVarBound ts)

theorem varBound_func (f : ℕ) (args : List RawGTerm) :
    (func f args).varBound = args.foldr (fun t acc ↦ max t.varBound acc) 0 := by
  simp only [varBound]
  induction args with
  | nil => rfl
  | cons t ts ih => simp [varBound.listVarBound, ih]

@[simp] theorem varBound_var (i : ℕ) : (var i).varBound = i + 1 := by rfl
@[simp] theorem varBound_func_nil (f : ℕ) : (func f []).varBound = 0 := by
  rw [varBound_func]; rfl

theorem mem_le_varBound_func {f : ℕ} {args : List RawGTerm} {t : RawGTerm} (ht : t ∈ args) :
    t.varBound ≤ (func f args).varBound := by
  rw [varBound_func]
  induction args with
  | nil => cases ht
  | cons a ts ih =>
    simp only [List.mem_cons] at ht
    simp only [List.foldr_cons]
    rcases ht with rfl | ht'
    · exact le_max_left _ _
    · exact le_trans (ih ht') (le_max_right _ _)

/-- Whether a raw term is function-free (contains only variables and 0-ary constants). -/
def isFuncFree : RawGTerm → Bool
  | var _ => true
  | func _ [] => true
  | func _ (_ :: _) => false

@[simp] theorem isFuncFree_var (i : ℕ) : (var i).isFuncFree = true := by rfl
@[simp] theorem isFuncFree_func_nil (f : ℕ) : (func f []).isFuncFree = true := by rfl
@[simp] theorem isFuncFree_func_cons (f : ℕ) (t : RawGTerm) (ts : List RawGTerm) :
    (func f (t :: ts)).isFuncFree = false := by rfl

/-! Primitive recursiveness of constructors and structural recursion on `RawGTerm`. -/
section Primrec

open Primrec

theorem primrec_var : Primrec var :=
  Primrec.encode_iff.1 <| (nat_mul.comp (const 2) Primrec.id).of_eq fun _ ↦ rfl

theorem primrec_func : Primrec₂ func :=
  Primrec.encode_iff.1 <|
    (nat_add.comp (nat_mul.comp (const 2)
      (Primrec₂.natPair.comp fst (Primrec.encode.comp snd))) (const 1)).of_eq
      fun p ↦ (encode_func p.1 p.2).symm

/-- Parameterized structural recursion on `RawGTerm` is primitive recursive when the step on
`func f args` depends primitive recursively on `(a, (f, args.map (F a)))`. -/
theorem primrec₂_of_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (F : α → RawGTerm → σ)
    {v : α → ℕ → σ} (hv : Primrec₂ v)
    {g : α → ℕ × List σ → σ} (hg : Primrec₂ g)
    (Hv : ∀ a i, F a (var i) = v a i)
    (Hg : ∀ a f args, F a (func f args) = g a (f, args.map (F a))) :
    Primrec₂ F := by
  let decodeVals : List σ → List ℕ → Option (List σ) := fun IH cs ↦
    cs.foldr (fun c acc ↦ (IH[c]?).bind fun s ↦ acc.map (s :: ·)) (some [])
  have hdec : Primrec₂ decodeVals :=
    list_foldr snd (const (some []))
      (option_bind (list_getElem?.comp (fst.comp fst) (fst.comp snd))
        (option_map (snd.comp (snd.comp fst))
          (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  have hdec_spec : ∀ (a : α) (IH : List σ) (l : List RawGTerm),
      (∀ t ∈ l, IH[t.toNat]? = some (F a t)) →
      decodeVals IH (l.map toNat) = some (l.map (F a)) := by
    intro a IH l
    induction l with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro h
      have ht := h t (by simp)
      have hts := ih (fun u hu ↦ h u (by simp [hu]))
      dsimp only [decodeVals] at hts ⊢
      simp only [List.map_cons, List.foldr_cons, ht, hts]
      rfl
  let step : α → List σ → Option σ := fun a IH ↦
    let n := IH.length
    if n % 2 = 0 then some (v a (n / 2))
    else
      let q := (n / 2).unpair
      (decodeVals IH (Denumerable.ofNat (List ℕ) q.2)).map fun vs ↦ g a (q.1, vs)
  have hn : Primrec (fun p : α × List σ ↦ p.2.length) := list_length.comp snd
  have hq : Primrec (fun p : α × List σ ↦ (p.2.length / 2).unpair) :=
    Primrec.unpair.comp (nat_div.comp hn (const 2))
  have hstep : Primrec₂ step :=
    Primrec.ite (Primrec.eq.comp (nat_mod.comp hn (const 2)) (const 0))
      (option_some.comp (hv.comp fst (nat_div.comp hn (const 2))))
      (option_map (hdec.comp snd ((Primrec.ofNat (List ℕ)).comp (snd.comp hq)))
        (hg.comp (fst.comp fst) (Primrec.pair (fst.comp (hq.comp fst)) snd)).to₂)
  have hnat : Primrec₂ fun (a : α) (n : ℕ) ↦ F a (ofNat n) := by
    refine nat_strong_rec (fun a n ↦ F a (ofNat n)) hstep fun a n ↦ ?_
    simp only [step, List.length_map, List.length_range]
    by_cases hev : n % 2 = 0
    · have hn' : n = 2 * (n / 2) := by omega
      simp only [hev, ↓reduceIte]
      conv_rhs => rw [hn']
      rw [ofNat_even, Hv]
    · simp only [hev, ↓reduceIte]
      have hn' : n = 2 * (n / 2) + 1 := by omega
      set p := n / 2
      set args := listOfNat p.unpair.2
      have henc : Denumerable.ofNat (List ℕ) p.unpair.2 = args.map toNat := by
        have h1 : listToNat args = p.unpair.2 := (toNat_ofNat_and_list p.unpair.2).2
        rw [← h1, listToNat_eq_encode, Denumerable.ofNat_encode]
      rw [henc]
      have hlt_all : ∀ t ∈ args, t.toNat < n := by
        have hlt_list : ∀ (l : List RawGTerm), ∀ t ∈ l, t.toNat < listToNat l := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons b ts ih =>
            intro t ht
            simp only [List.mem_cons] at ht
            simp only [listToNat]
            rcases ht with rfl | ht'
            · have := Nat.left_le_pair t.toNat (listToNat ts); omega
            · have := ih t ht'
              have := Nat.right_le_pair b.toNat (listToNat ts); omega
        intro t ht
        have h1 := hlt_list args t ht
        have h2 : listToNat args = p.unpair.2 := (toNat_ofNat_and_list p.unpair.2).2
        have h3 : p.unpair.2 ≤ p := Nat.unpair_right_le p
        omega
      have hspec : ∀ t ∈ args,
          ((List.range n).map fun i ↦ F a (ofNat i))[t.toNat]? = some (F a t) := by
        intro t ht
        have hlt := hlt_all t ht
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_map, List.getElem_range,
          ofNat_toNat]
      rw [hdec_spec a _ args hspec]
      simp only [Option.map_some]
      conv_rhs => rw [hn']
      rw [ofNat_odd, Hg]
  exact (hnat.comp fst (Primrec.encode.comp snd)).of_eq fun p ↦ by
    simp [encode_eq_toNat, ofNat_toNat]

/-- Structural recursion on `RawGTerm` is primitive recursive when the step on `func f args`
depends primitive recursively on `(f, args.map F)`. -/
theorem primrec_of_rec {σ : Type*} [Primcodable σ] (F : RawGTerm → σ)
    {v : ℕ → σ} (hv : Primrec v)
    {g : ℕ × List σ → σ} (hg : Primrec g)
    (Hv : ∀ i, F (var i) = v i)
    (Hg : ∀ f args, F (func f args) = g (f, args.map F)) :
    Primrec F :=
  (primrec₂_of_rec (α := Unit) (fun _ ↦ F) (hv.comp snd).to₂ (hg.comp snd).to₂
    (fun _ ↦ Hv) (fun _ ↦ Hg)).comp (const ()) Primrec.id

theorem primrec_varBound : Primrec varBound :=
  primrec_of_rec varBound succ
    (list_foldr snd (const 0) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂)
    (fun _ ↦ rfl)
    (fun f args ↦ by
      rw [varBound_func]
      induction args with
      | nil => rfl
      | cons t ts ih => simp [ih])

theorem primrec_isFuncFree : Primrec isFuncFree :=
  primrec_of_rec isFuncFree (const true)
    (Primrec.eq.decide.comp (list_length.comp snd) (const 0))
    (fun _ ↦ rfl)
    (fun f args ↦ by cases args <;> rfl)

end Primrec

end RawGTerm

/-! ### Raw first-order Gödel formulas over `stdLang` -/

/-- Unindexed raw first-order Gödel formulas over `stdLang` with primitive connectives
`⊥, R(t̄), ∧, ∨, ⊃, ∀, ∃`. -/
inductive RawGFormula : Type
  /-- Falsum `⊥`. -/
  | bot : RawGFormula
  /-- Atomic relation `R(t_0, …, t_{k-1})`. -/
  | rel (r : ℕ) (args : List RawGTerm) : RawGFormula
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : RawGFormula) : RawGFormula
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : RawGFormula) : RawGFormula
  /-- Implication `φ ⊃ ψ`. -/
  | imp (φ ψ : RawGFormula) : RawGFormula
  /-- Universal quantification `∀ φ`. -/
  | all (φ : RawGFormula) : RawGFormula
  /-- Existential quantification `∃ φ`. -/
  | ex (φ : RawGFormula) : RawGFormula
  deriving DecidableEq

namespace RawGFormula

/-- Gödel numbering of `RawGFormula` modulo `6`. -/
def toNat : RawGFormula → ℕ
  | bot => 0
  | rel r args => 6 * Nat.pair r (Encodable.encode args) + 1
  | and φ ψ => 6 * Nat.pair φ.toNat ψ.toNat + 2
  | or φ ψ => 6 * Nat.pair φ.toNat ψ.toNat + 3
  | imp φ ψ => 6 * Nat.pair φ.toNat ψ.toNat + 4
  | all φ => 6 * φ.toNat + 5
  | ex φ => 6 * φ.toNat + 6

private theorem unpair_fst_div_six_lt (m : ℕ) : (m / 6).unpair.1 < m + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.div_le_self _ _))

private theorem unpair_snd_div_six_lt (m : ℕ) : (m / 6).unpair.2 < m + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.div_le_self _ _))

private theorem div_six_lt (m : ℕ) : m / 6 < m + 1 :=
  Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- Inverse decoding `ℕ → RawGFormula`. -/
def ofNat : ℕ → RawGFormula
  | 0 => bot
  | m + 1 =>
    have := unpair_fst_div_six_lt m
    have := unpair_snd_div_six_lt m
    have := div_six_lt m
    let q := m / 6
    let r := m % 6
    if r = 0 then rel q.unpair.1 (Denumerable.ofNat (List RawGTerm) q.unpair.2)
    else if r = 1 then and (ofNat q.unpair.1) (ofNat q.unpair.2)
    else if r = 2 then or (ofNat q.unpair.1) (ofNat q.unpair.2)
    else if r = 3 then imp (ofNat q.unpair.1) (ofNat q.unpair.2)
    else if r = 4 then all (ofNat q)
    else ex (ofNat q)

theorem ofNat_zero : ofNat 0 = bot := by rw [ofNat]

theorem ofNat_succ (m : ℕ) :
    ofNat (m + 1) =
      let q := m / 6
      let r := m % 6
      if r = 0 then rel q.unpair.1 (Denumerable.ofNat (List RawGTerm) q.unpair.2)
      else if r = 1 then and (ofNat q.unpair.1) (ofNat q.unpair.2)
      else if r = 2 then or (ofNat q.unpair.1) (ofNat q.unpair.2)
      else if r = 3 then imp (ofNat q.unpair.1) (ofNat q.unpair.2)
      else if r = 4 then all (ofNat q)
      else ex (ofNat q) := by
  rw [ofNat]

private theorem ofNat_six_mul_add (q j : ℕ) (hj : j < 6) :
    ofNat (6 * q + j + 1) =
      if j = 0 then rel q.unpair.1 (Denumerable.ofNat (List RawGTerm) q.unpair.2)
      else if j = 1 then and (ofNat q.unpair.1) (ofNat q.unpair.2)
      else if j = 2 then or (ofNat q.unpair.1) (ofNat q.unpair.2)
      else if j = 3 then imp (ofNat q.unpair.1) (ofNat q.unpair.2)
      else if j = 4 then all (ofNat q)
      else ex (ofNat q) := by
  rw [ofNat_succ, show (6 * q + j) % 6 = j by omega, show (6 * q + j) / 6 = q by omega]

theorem ofNat_toNat : ∀ φ : RawGFormula, ofNat φ.toNat = φ
  | bot => ofNat_zero
  | rel r args => by
    simpa [toNat] using ofNat_six_mul_add (Nat.pair r (Encodable.encode args)) 0 (by omega)
  | and φ ψ => by
    simpa [toNat, ofNat_toNat φ, ofNat_toNat ψ] using
      ofNat_six_mul_add (Nat.pair φ.toNat ψ.toNat) 1 (by omega)
  | or φ ψ => by
    simpa [toNat, ofNat_toNat φ, ofNat_toNat ψ] using
      ofNat_six_mul_add (Nat.pair φ.toNat ψ.toNat) 2 (by omega)
  | imp φ ψ => by
    simpa [toNat, ofNat_toNat φ, ofNat_toNat ψ] using
      ofNat_six_mul_add (Nat.pair φ.toNat ψ.toNat) 3 (by omega)
  | all φ => by
    simpa [toNat, ofNat_toNat φ] using ofNat_six_mul_add φ.toNat 4 (by omega)
  | ex φ => by
    simpa [toNat, ofNat_toNat φ] using ofNat_six_mul_add φ.toNat 5 (by omega)

theorem toNat_ofNat : ∀ n : ℕ, (ofNat n).toNat = n
  | 0 => by rw [ofNat_zero, toNat]
  | m + 1 => by
    have := unpair_fst_div_six_lt m
    have := unpair_snd_div_six_lt m
    have := div_six_lt m
    have := toNat_ofNat (m / 6).unpair.1
    have := toNat_ofNat (m / 6).unpair.2
    have := toNat_ofNat (m / 6)
    rw [ofNat_succ]
    grind [toNat, Denumerable.encode_ofNat, Nat.div_add_mod m 6, Nat.pair_unpair (m / 6)]

instance : Denumerable RawGFormula :=
  Denumerable.mk' ⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩

theorem encode_eq_toNat (φ : RawGFormula) : Encodable.encode φ = φ.toNat := by rfl

/-- Bottom-up bound on free de Bruijn variable indices of a raw Gödel formula.
`φ.varBound ≤ n` iff every variable occurrence under `d` quantifiers has index `< n + d`. -/
def varBound : RawGFormula → ℕ
  | bot => 0
  | rel _ args => args.foldr (fun t acc ↦ max t.varBound acc) 0
  | and φ ψ => max φ.varBound ψ.varBound
  | or φ ψ => max φ.varBound ψ.varBound
  | imp φ ψ => max φ.varBound ψ.varBound
  | all φ => φ.varBound - 1
  | ex φ => φ.varBound - 1

@[simp] theorem varBound_bot : bot.varBound = 0 := by rfl
@[simp] theorem varBound_rel (r : ℕ) (args : List RawGTerm) :
    (rel r args).varBound = args.foldr (fun t acc ↦ max t.varBound acc) 0 := by rfl
@[simp] theorem varBound_and (φ ψ : RawGFormula) :
    (and φ ψ).varBound = max φ.varBound ψ.varBound := by rfl
@[simp] theorem varBound_or (φ ψ : RawGFormula) :
    (or φ ψ).varBound = max φ.varBound ψ.varBound := by rfl
@[simp] theorem varBound_imp (φ ψ : RawGFormula) :
    (imp φ ψ).varBound = max φ.varBound ψ.varBound := by rfl
@[simp] theorem varBound_all (φ : RawGFormula) : (all φ).varBound = φ.varBound - 1 := by rfl
@[simp] theorem varBound_ex (φ : RawGFormula) : (ex φ).varBound = φ.varBound - 1 := by rfl

section Primrec

open Primrec

variable {α : Type*} [Primcodable α]

private theorem primrec_tag {f : α → ℕ} (hf : Primrec f) (k : ℕ)
    {h : α → RawGFormula} (hh : ∀ a, 6 * f a + k = Encodable.encode (h a)) :
    Primrec h :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 6) hf) (const k)).of_eq hh

theorem primrec_rel {f : α → ℕ} {g : α → List RawGTerm} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ rel (f a) (g a) :=
  primrec_tag (Primrec₂.natPair.comp hf (Primrec.encode_iff.2 hg)) 1 fun _ ↦ rfl

theorem primrec_and {f g : α → RawGFormula} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ and (f a) (g a) :=
  primrec_tag (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg)) 2
    fun _ ↦ rfl

theorem primrec_or {f g : α → RawGFormula} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ or (f a) (g a) :=
  primrec_tag (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg)) 3
    fun _ ↦ rfl

theorem primrec_imp {f g : α → RawGFormula} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ imp (f a) (g a) :=
  primrec_tag (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg)) 4
    fun _ ↦ rfl

theorem primrec_all {f : α → RawGFormula} (hf : Primrec f) : Primrec fun a ↦ all (f a) :=
  primrec_tag (Primrec.encode_iff.2 hf) 5 fun _ ↦ rfl

theorem primrec_ex {f : α → RawGFormula} (hf : Primrec f) : Primrec fun a ↦ ex (f a) :=
  primrec_tag (Primrec.encode_iff.2 hf) 6 fun _ ↦ rfl

/-- Structural recursion on `RawGFormula` is primitive recursive. -/
theorem primrec₂_of_rec {σ : Type*} [Primcodable σ] (F : α → RawGFormula → σ)
    {z : α → σ} (hz : Primrec z)
    {r : α → ℕ × List RawGTerm → σ} (hr : Primrec₂ r)
    {fa : α → (RawGFormula × RawGFormula) × (σ × σ) → σ} (hfa : Primrec₂ fa)
    {fo : α → (RawGFormula × RawGFormula) × (σ × σ) → σ} (hfo : Primrec₂ fo)
    {fi : α → (RawGFormula × RawGFormula) × (σ × σ) → σ} (hfi : Primrec₂ fi)
    {fall : α → RawGFormula × σ → σ} (hfall : Primrec₂ fall)
    {fex : α → RawGFormula × σ → σ} (hfex : Primrec₂ fex)
    (Hz : ∀ a, F a bot = z a)
    (Hr : ∀ a id args, F a (rel id args) = r a (id, args))
    (Ha : ∀ a φ ψ, F a (and φ ψ) = fa a ((φ, ψ), (F a φ, F a ψ)))
    (Ho : ∀ a φ ψ, F a (or φ ψ) = fo a ((φ, ψ), (F a φ, F a ψ)))
    (Hi : ∀ a φ ψ, F a (imp φ ψ) = fi a ((φ, ψ), (F a φ, F a ψ)))
    (Hall : ∀ a φ, F a (all φ) = fall a (φ, F a φ))
    (Hex : ∀ a φ, F a (ex φ) = fex a (φ, F a φ)) :
    Primrec₂ F := by
  let G₁ : (α × List σ) × ℕ → Option σ := fun ((a, IH), m) ↦
    let q := m / 6
    let rem := m % 6
    if rem = 0 then some (r a (q.unpair.1, Denumerable.ofNat (List RawGTerm) q.unpair.2))
    else if rem = 1 then
      IH[q.unpair.1]?.bind fun s₁ ↦ IH[q.unpair.2]?.map fun s₂ ↦
        fa a ((ofNat q.unpair.1, ofNat q.unpair.2), (s₁, s₂))
    else if rem = 2 then
      IH[q.unpair.1]?.bind fun s₁ ↦ IH[q.unpair.2]?.map fun s₂ ↦
        fo a ((ofNat q.unpair.1, ofNat q.unpair.2), (s₁, s₂))
    else if rem = 3 then
      IH[q.unpair.1]?.bind fun s₁ ↦ IH[q.unpair.2]?.map fun s₂ ↦
        fi a ((ofNat q.unpair.1, ofNat q.unpair.2), (s₁, s₂))
    else if rem = 4 then
      IH[q]?.map fun s ↦ fall a (ofNat q, s)
    else
      IH[q]?.map fun s ↦ fex a (ofNat q, s)
  have hdiv : Primrec fun p : (α × List σ) × ℕ ↦ p.2 / 6 := nat_div.comp snd (const 6)
  have hq : Primrec fun p : (α × List σ) × ℕ ↦ (p.2 / 6).unpair := Primrec.unpair.comp hdiv
  have hq1 := fst.comp hq
  have hq2 := snd.comp hq
  have hmod : Primrec fun p : (α × List σ) × ℕ ↦ p.2 % 6 := nat_mod.comp snd (const 6)
  have ha : Primrec fun p : (α × List σ) × ℕ ↦ p.1.1 := fst.comp fst
  have hIH : Primrec fun p : (α × List σ) × ℕ ↦ p.1.2 := snd.comp fst
  have hof : Primrec ofNat := Primrec.ofNat RawGFormula
  have mkBin : ∀ (fn : α → (RawGFormula × RawGFormula) × (σ × σ) → σ), Primrec₂ fn →
      Primrec fun p : (α × List σ) × ℕ ↦
        p.1.2[(p.2 / 6).unpair.1]?.bind fun s₁ ↦
          p.1.2[(p.2 / 6).unpair.2]?.map fun s₂ ↦
            fn p.1.1 ((ofNat (p.2 / 6).unpair.1, ofNat (p.2 / 6).unpair.2), (s₁, s₂)) := by
    intro fn hfn
    exact option_bind (list_getElem?.comp hIH hq1) <|
      option_map ((list_getElem?.comp hIH hq2).comp fst) <|
        hfn.comp (ha.comp (fst.comp fst)) (Primrec.pair
          (Primrec.pair (hof.comp (hq1.comp (fst.comp fst))) (hof.comp (hq2.comp (fst.comp fst))))
          (Primrec.pair (snd.comp fst) snd))
  have mkUn : ∀ (fn : α → RawGFormula × σ → σ), Primrec₂ fn →
      Primrec fun p : (α × List σ) × ℕ ↦
        p.1.2[p.2 / 6]?.map fun s ↦ fn p.1.1 (ofNat (p.2 / 6), s) := by
    intro fn hfn
    exact option_map (list_getElem?.comp hIH hdiv) <|
      hfn.comp (ha.comp fst) (Primrec.pair (hof.comp (hdiv.comp fst)) snd)
  have hG₁ : Primrec G₁ :=
    Primrec.ite (Primrec.eq.comp hmod (const 0))
      (option_some.comp (hr.comp ha (Primrec.pair hq1
        ((Primrec.ofNat (List RawGTerm)).comp hq2)))) <|
    Primrec.ite (Primrec.eq.comp hmod (const 1)) (mkBin fa hfa) <|
    Primrec.ite (Primrec.eq.comp hmod (const 2)) (mkBin fo hfo) <|
    Primrec.ite (Primrec.eq.comp hmod (const 3)) (mkBin fi hfi) <|
    Primrec.ite (Primrec.eq.comp hmod (const 4)) (mkUn fall hfall) (mkUn fex hfex)
  let G : α → List σ → Option σ := fun a IH ↦
    Nat.casesOn IH.length (some (z a)) fun m ↦ G₁ ((a, IH), m)
  have hG : Primrec₂ G :=
    nat_casesOn (list_length.comp snd) (option_some.comp (hz.comp fst))
      (hG₁.comp (Primrec.pair (Primrec.pair (fst.comp fst) (snd.comp fst)) snd)).to₂
  have h := nat_strong_rec (fun a n ↦ F a (ofNat n)) hG fun a n ↦ by
    rcases n with _ | m
    · simp [G, Hz, ofNat_zero]
    · simp only [G, List.length_map, List.length_range, G₁]
      have h1 := unpair_fst_div_six_lt m
      have h2 := unpair_snd_div_six_lt m
      have h3 := div_six_lt m
      rw [ofNat_succ]
      split_ifs with h0 h1' h2' h3' h4'
      · simp [h0, Hr]
      · simp [h1', Ha, h1, h2]
      · simp [h2', Ho, h1, h2]
      · simp [h3', Hi, h1, h2]
      · simp [h4', Hall, h3]
      · simp [h0, h1', h2', h3', h4', Hex, h3]
  exact (h.comp fst (Primrec.encode.comp snd)).of_eq fun _ ↦ by
    simp only [encode_eq_toNat, ofNat_toNat]

theorem primrec_of_rec {σ : Type*} [Primcodable σ] (F : RawGFormula → σ) (z : σ)
    {r : ℕ × List RawGTerm → σ} (hr : Primrec r)
    {fa : (RawGFormula × RawGFormula) × (σ × σ) → σ} (hfa : Primrec fa)
    {fo : (RawGFormula × RawGFormula) × (σ × σ) → σ} (hfo : Primrec fo)
    {fi : (RawGFormula × RawGFormula) × (σ × σ) → σ} (hfi : Primrec fi)
    {fall : RawGFormula × σ → σ} (hfall : Primrec fall)
    {fex : RawGFormula × σ → σ} (hfex : Primrec fex)
    (Hz : F bot = z)
    (Hr : ∀ id args, F (rel id args) = r (id, args))
    (Ha : ∀ φ ψ, F (and φ ψ) = fa ((φ, ψ), (F φ, F ψ)))
    (Ho : ∀ φ ψ, F (or φ ψ) = fo ((φ, ψ), (F φ, F ψ)))
    (Hi : ∀ φ ψ, F (imp φ ψ) = fi ((φ, ψ), (F φ, F ψ)))
    (Hall : ∀ φ, F (all φ) = fall (φ, F φ))
    (Hex : ∀ φ, F (ex φ) = fex (φ, F φ)) :
    Primrec F :=
  (primrec₂_of_rec (α := Unit) (fun _ ↦ F) (const z) (hr.comp snd).to₂ (hfa.comp snd).to₂
    (hfo.comp snd).to₂ (hfi.comp snd).to₂ (hfall.comp snd).to₂ (hfex.comp snd).to₂
    (fun _ ↦ Hz) (fun _ ↦ Hr) (fun _ ↦ Ha) (fun _ ↦ Ho) (fun _ ↦ Hi) (fun _ ↦ Hall)
    (fun _ ↦ Hex)).comp (const ()) Primrec.id

theorem primrec_varBound : Primrec varBound :=
  primrec_of_rec varBound 0
    (list_foldr (list_map snd (RawGTerm.primrec_varBound.comp snd).to₂) (const 0)
      (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂)
    (nat_max.comp (fst.comp snd) (snd.comp snd))
    (nat_max.comp (fst.comp snd) (snd.comp snd))
    (nat_max.comp (fst.comp snd) (snd.comp snd))
    (pred.comp snd)
    (pred.comp snd)
    rfl
    (fun _ args ↦ by
      simp only [varBound]
      induction args with
      | nil => rfl
      | cons t ts ih => simp [ih])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

end Primrec

end RawGFormula

/-! ### Bijection between `GSentence stdLang` and closed `RawGFormula` -/

/-- Erase dependent index bounds on a `stdLang.Term (Empty ⊕ Fin n)`. -/
def ofGTerm {n : ℕ} : stdLang.Term (Empty ⊕ Fin n) → RawGTerm
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i.1
  | .func f ts => .func f (List.ofFn fun i ↦ ofGTerm (ts i))

@[simp] theorem ofGTerm_var {n : ℕ} (i : Fin n) :
    ofGTerm (Term.var (.inr i) : stdLang.Term (Empty ⊕ Fin n)) = .var i.1 := by rfl
@[simp] theorem ofGTerm_func {n k : ℕ} (f : ℕ) (ts : Fin k → stdLang.Term (Empty ⊕ Fin n)) :
    ofGTerm (Term.func (L := stdLang) (l := k) f ts) =
      .func f (List.ofFn fun i ↦ ofGTerm (ts i)) := by rfl

theorem varBound_ofGTerm {n : ℕ} : ∀ t : stdLang.Term (Empty ⊕ Fin n), (ofGTerm t).varBound ≤ n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i.2
  | .func f ts => by
    simp only [ofGTerm, RawGTerm.varBound_func]
    have hfold : ∀ l : List RawGTerm, (∀ u ∈ l, u.varBound ≤ n) →
        l.foldr (fun t acc ↦ max t.varBound acc) 0 ≤ n := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_le n
      | cons a rest ih =>
        intro h
        simp only [List.foldr_cons]
        exact max_le (h a (by simp)) (ih (fun u hu ↦ h u (by simp [hu])))
    apply hfold
    intro u hu
    rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
    exact varBound_ofGTerm (ts i)

/-- Reconstruct a well-scoped `stdLang.Term (Empty ⊕ Fin n)` from a raw term with `varBound ≤ n`. -/
def toGTerm : ∀ (t : RawGTerm) (n : ℕ), t.varBound ≤ n → stdLang.Term (Empty ⊕ Fin n)
  | .var i, _, h => .var (.inr ⟨i, h⟩)
  | .func f args, n, h =>
    Term.func (l := args.length) f fun i ↦
      toGTerm args[i.1] n (le_trans (RawGTerm.mem_le_varBound_func (List.getElem_mem i.2)) h)
termination_by t _ _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem i.2)
  simp only [RawGTerm.func.sizeOf_spec]
  omega

private theorem term_func_eq_of_eq {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : ℕ) (ts₁ : Fin k₁ → stdLang.Term (Empty ⊕ Fin n))
    (ts₂ : Fin k₂ → stdLang.Term (Empty ⊕ Fin n))
    (h : ∀ i : Fin k₁, ts₁ i = ts₂ (i.cast hk)) :
    Term.func (L := stdLang) (l := k₁) f ts₁ = Term.func (L := stdLang) (l := k₂) f ts₂ := by
  subst hk
  congr 1
  exact funext h

theorem toGTerm_ofGTerm {n : ℕ} :
    ∀ t : stdLang.Term (Empty ⊕ Fin n), toGTerm (ofGTerm t) n (varBound_ofGTerm t) = t
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => by simp only [ofGTerm, toGTerm]
  | @Term.func _ _ k f ts => by
    simp only [ofGTerm, toGTerm]
    refine term_func_eq_of_eq List.length_ofFn f _ ts fun i ↦ ?_
    simp only [List.getElem_ofFn]
    exact toGTerm_ofGTerm (ts (i.cast List.length_ofFn))

theorem ofGTerm_toGTerm :
    ∀ (t : RawGTerm) (n : ℕ) (h : t.varBound ≤ n), ofGTerm (toGTerm t n h) = t
  | .var _, _, _ => by simp only [toGTerm, ofGTerm]
  | .func f args, n, h => by
    simp only [toGTerm, ofGTerm]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn]
      exact ofGTerm_toGTerm args[i] n _
termination_by t _ _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hi₂)
  simp only [RawGTerm.func.sizeOf_spec]
  omega

/-- Erase dependent index bounds on a `GFormula stdLang Empty n`. -/
def ofGFormula : ∀ {n : ℕ}, GFormula stdLang Empty n → RawGFormula
  | _, .bot => .bot
  | _, .rel R ts => .rel R (List.ofFn fun i ↦ ofGTerm (ts i))
  | _, .and φ ψ => .and (ofGFormula φ) (ofGFormula ψ)
  | _, .or φ ψ => .or (ofGFormula φ) (ofGFormula ψ)
  | _, .imp φ ψ => .imp (ofGFormula φ) (ofGFormula ψ)
  | _, .all φ => .all (ofGFormula φ)
  | _, .ex φ => .ex (ofGFormula φ)

@[simp] theorem ofGFormula_bot {n : ℕ} :
    ofGFormula (GFormula.bot : GFormula stdLang Empty n) = .bot := by rfl
@[simp] theorem ofGFormula_rel {n k : ℕ} (R : ℕ) (ts : Fin k → stdLang.Term (Empty ⊕ Fin n)) :
    ofGFormula (GFormula.rel (L := stdLang) (k := k) R ts) =
      .rel R (List.ofFn fun i ↦ ofGTerm (ts i)) := by rfl
@[simp] theorem ofGFormula_and {n : ℕ} (φ ψ : GFormula stdLang Empty n) :
    ofGFormula (φ.and ψ) = .and (ofGFormula φ) (ofGFormula ψ) := by rfl
@[simp] theorem ofGFormula_or {n : ℕ} (φ ψ : GFormula stdLang Empty n) :
    ofGFormula (φ.or ψ) = .or (ofGFormula φ) (ofGFormula ψ) := by rfl
@[simp] theorem ofGFormula_imp {n : ℕ} (φ ψ : GFormula stdLang Empty n) :
    ofGFormula (φ.imp ψ) = .imp (ofGFormula φ) (ofGFormula ψ) := by rfl
@[simp] theorem ofGFormula_all {n : ℕ} (φ : GFormula stdLang Empty (n + 1)) :
    ofGFormula φ.all = .all (ofGFormula φ) := by rfl
@[simp] theorem ofGFormula_ex {n : ℕ} (φ : GFormula stdLang Empty (n + 1)) :
    ofGFormula φ.ex = .ex (ofGFormula φ) := by rfl

theorem varBound_ofGFormula : ∀ {n : ℕ} (φ : GFormula stdLang Empty n), (ofGFormula φ).varBound ≤ n
  | _, .bot => Nat.zero_le _
  | n, .rel _ ts => by
    simp only [ofGFormula, RawGFormula.varBound]
    have hfold : ∀ l : List RawGTerm, (∀ u ∈ l, u.varBound ≤ n) →
        l.foldr (fun t acc ↦ max t.varBound acc) 0 ≤ n := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_le n
      | cons a rest ih =>
        intro h
        simp only [List.foldr_cons]
        exact max_le (h a (by simp)) (ih (fun u hu ↦ h u (by simp [hu])))
    apply hfold
    intro u hu
    rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
    exact varBound_ofGTerm (ts i)
  | _, .and φ ψ => max_le (varBound_ofGFormula φ) (varBound_ofGFormula ψ)
  | _, .or φ ψ => max_le (varBound_ofGFormula φ) (varBound_ofGFormula ψ)
  | _, .imp φ ψ => max_le (varBound_ofGFormula φ) (varBound_ofGFormula ψ)
  | _, .all φ => Nat.sub_le_of_le_add (varBound_ofGFormula φ)
  | _, .ex φ => Nat.sub_le_of_le_add (varBound_ofGFormula φ)

theorem mem_le_foldr_max {l : List RawGTerm} {t : RawGTerm} (ht : t ∈ l) :
    t.varBound ≤ l.foldr (fun u acc ↦ max u.varBound acc) 0 := by
  induction l with
  | nil => cases ht
  | cons a rest ih =>
    simp only [List.mem_cons] at ht
    simp only [List.foldr_cons]
    rcases ht with rfl | ht'
    · exact le_max_left _ _
    · exact le_trans (ih ht') (le_max_right _ _)

/-- Reconstruct a well-scoped `GFormula stdLang Empty n` from a raw formula with `varBound ≤ n`. -/
def toGFormula : ∀ (φ : RawGFormula) (n : ℕ), φ.varBound ≤ n → GFormula stdLang Empty n
  | .bot, _, _ => .bot
  | .rel R args, n, h =>
    GFormula.rel (k := args.length) R fun i ↦
      toGTerm args[i.1] n (le_trans (mem_le_foldr_max (List.getElem_mem i.2)) h)
  | .and φ ψ, n, h =>
    .and (toGFormula φ n (le_trans (le_max_left _ _) h))
      (toGFormula ψ n (le_trans (le_max_right _ _) h))
  | .or φ ψ, n, h =>
    .or (toGFormula φ n (le_trans (le_max_left _ _) h))
      (toGFormula ψ n (le_trans (le_max_right _ _) h))
  | .imp φ ψ, n, h =>
    .imp (toGFormula φ n (le_trans (le_max_left _ _) h))
      (toGFormula ψ n (le_trans (le_max_right _ _) h))
  | .all φ, n, h => .all (toGFormula φ (n + 1) (by simp only [RawGFormula.varBound] at h; omega))
  | .ex φ, n, h => .ex (toGFormula φ (n + 1) (by simp only [RawGFormula.varBound] at h; omega))

@[simp] theorem toGTerm_var (i n : ℕ) (h : (RawGTerm.var i).varBound ≤ n) :
    toGTerm (.var i) n h = Term.var (.inr ⟨i, by rw [RawGTerm.varBound_var] at h; exact h⟩) := by
  simp [toGTerm]
@[simp] theorem toGTerm_func (f : ℕ) (args : List RawGTerm) (n : ℕ)
    (h : (RawGTerm.func f args).varBound ≤ n) :
    toGTerm (.func f args) n h = Term.func (L := stdLang) (l := args.length) f fun i ↦
      toGTerm args[i.1] n (le_trans (RawGTerm.mem_le_varBound_func (List.getElem_mem i.2)) h) := by
  simp [toGTerm]

@[simp] theorem toGFormula_bot (n : ℕ) (h : RawGFormula.bot.varBound ≤ n) :
    toGFormula .bot n h = GFormula.bot := by rfl
@[simp] theorem toGFormula_rel (R : ℕ) (args : List RawGTerm) (n : ℕ)
    (h : (RawGFormula.rel R args).varBound ≤ n) :
    toGFormula (.rel R args) n h = GFormula.rel (L := stdLang) (k := args.length) R fun i ↦
      toGTerm args[i.1] n (by
        rw [RawGFormula.varBound_rel] at h
        exact le_trans (mem_le_foldr_max (List.getElem_mem i.2)) h) := by rfl
@[simp] theorem toGFormula_and (φ ψ : RawGFormula) (n : ℕ) (h : (φ.and ψ).varBound ≤ n) :
    toGFormula (.and φ ψ) n h =
      .and (toGFormula φ n (by
          rw [RawGFormula.varBound_and] at h; exact le_trans (le_max_left _ _) h))
        (toGFormula ψ n (by
          rw [RawGFormula.varBound_and] at h; exact le_trans (le_max_right _ _) h)) := by
  rfl
@[simp] theorem toGFormula_or (φ ψ : RawGFormula) (n : ℕ) (h : (φ.or ψ).varBound ≤ n) :
    toGFormula (.or φ ψ) n h =
      .or (toGFormula φ n (by
          rw [RawGFormula.varBound_or] at h; exact le_trans (le_max_left _ _) h))
        (toGFormula ψ n (by
          rw [RawGFormula.varBound_or] at h; exact le_trans (le_max_right _ _) h)) := by
  rfl
@[simp] theorem toGFormula_imp (φ ψ : RawGFormula) (n : ℕ) (h : (φ.imp ψ).varBound ≤ n) :
    toGFormula (.imp φ ψ) n h =
      .imp (toGFormula φ n (by
          rw [RawGFormula.varBound_imp] at h; exact le_trans (le_max_left _ _) h))
        (toGFormula ψ n (by
          rw [RawGFormula.varBound_imp] at h; exact le_trans (le_max_right _ _) h)) := by
  rfl
@[simp] theorem toGFormula_all (φ : RawGFormula) (n : ℕ) (h : φ.all.varBound ≤ n) :
    toGFormula (.all φ) n h =
      .all (toGFormula φ (n + 1) (by simp only [RawGFormula.varBound_all] at h; omega)) := by rfl
@[simp] theorem toGFormula_ex (φ : RawGFormula) (n : ℕ) (h : φ.ex.varBound ≤ n) :
    toGFormula (.ex φ) n h =
      .ex (toGFormula φ (n + 1) (by simp only [RawGFormula.varBound_ex] at h; omega)) := by rfl

private theorem gformula_rel_eq_of_eq {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (R : ℕ) (ts₁ : Fin k₁ → stdLang.Term (Empty ⊕ Fin n))
    (ts₂ : Fin k₂ → stdLang.Term (Empty ⊕ Fin n))
    (h : ∀ i : Fin k₁, ts₁ i = ts₂ (i.cast hk)) :
    GFormula.rel (L := stdLang) (k := k₁) R ts₁ = GFormula.rel (L := stdLang) (k := k₂) R ts₂ := by
  subst hk
  congr 1
  exact funext h

theorem toGFormula_ofGFormula :
    ∀ {n : ℕ} (φ : GFormula stdLang Empty n),
      toGFormula (ofGFormula φ) n (varBound_ofGFormula φ) = φ
  | _, .bot => rfl
  | _, @GFormula.rel _ _ _ k R ts => by
    simp only [ofGFormula, toGFormula]
    refine gformula_rel_eq_of_eq List.length_ofFn R _ ts fun i ↦ ?_
    simp only [List.getElem_ofFn]
    exact toGTerm_ofGTerm (ts (i.cast List.length_ofFn))
  | _, .and φ ψ => by
    simp only [ofGFormula, toGFormula, toGFormula_ofGFormula φ, toGFormula_ofGFormula ψ]
  | _, .or φ ψ => by
    simp only [ofGFormula, toGFormula, toGFormula_ofGFormula φ, toGFormula_ofGFormula ψ]
  | _, .imp φ ψ => by
    simp only [ofGFormula, toGFormula, toGFormula_ofGFormula φ, toGFormula_ofGFormula ψ]
  | _, .all φ => by simp only [ofGFormula, toGFormula, toGFormula_ofGFormula φ]
  | _, .ex φ => by simp only [ofGFormula, toGFormula, toGFormula_ofGFormula φ]

theorem ofGFormula_toGFormula :
    ∀ (φ : RawGFormula) (n : ℕ) (h : φ.varBound ≤ n), ofGFormula (toGFormula φ n h) = φ
  | .bot, _, _ => rfl
  | .rel R args, n, h => by
    simp only [toGFormula, ofGFormula]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn]
      exact ofGTerm_toGTerm args[i] n _
  | .and φ ψ, n, h => by
    simp only [toGFormula, ofGFormula, ofGFormula_toGFormula φ, ofGFormula_toGFormula ψ]
  | .or φ ψ, n, h => by
    simp only [toGFormula, ofGFormula, ofGFormula_toGFormula φ, ofGFormula_toGFormula ψ]
  | .imp φ ψ, n, h => by
    simp only [toGFormula, ofGFormula, ofGFormula_toGFormula φ, ofGFormula_toGFormula ψ]
  | .all φ, n, h => by simp only [toGFormula, ofGFormula, ofGFormula_toGFormula φ]
  | .ex φ, n, h => by simp only [toGFormula, ofGFormula, ofGFormula_toGFormula φ]

/-- Bijection between closed `GSentence stdLang` and `RawGFormula` with `varBound = 0`. -/
def gSentenceEquivRaw : GSentence stdLang ≃ { φ : RawGFormula // φ.varBound = 0 } where
  toFun φ := ⟨ofGFormula φ, Nat.le_zero.mp (varBound_ofGFormula φ)⟩
  invFun p := toGFormula p.1 0 (Nat.le_of_eq p.2)
  left_inv φ := toGFormula_ofGFormula φ
  right_inv p := Subtype.ext (ofGFormula_toGFormula p.1 0 (Nat.le_of_eq p.2))

@[simp] theorem gSentenceEquivRaw_apply (φ : GSentence stdLang) :
    (gSentenceEquivRaw φ).1 = ofGFormula φ := by rfl

@[simp] theorem gSentenceEquivRaw_symm_apply (p : { φ : RawGFormula // φ.varBound = 0 }) :
    gSentenceEquivRaw.symm p = toGFormula p.1 0 (Nat.le_of_eq p.2) := by rfl

theorem primrecPred_varBound_eq_zero : PrimrecPred fun φ : RawGFormula ↦ φ.varBound = 0 :=
  Primrec.eq.comp RawGFormula.primrec_varBound (Primrec.const 0)

/-- Canonical `Primcodable` instance for closed first-order Gödel sentences over `stdLang`. -/
instance instPrimcodableGSentenceStdLang : Primcodable (GSentence stdLang) :=
  let _ : Primcodable { φ : RawGFormula // φ.varBound = 0 } :=
    Primcodable.subtype primrecPred_varBound_eq_zero
  Primcodable.ofEquiv { φ : RawGFormula // φ.varBound = 0 } gSentenceEquivRaw

/-- The forgetful map `GSentence stdLang → RawGFormula` is primitive recursive. -/
theorem primrec_ofGFormula_sentence : Primrec (ofGFormula (n := 0)) := by
  let _ : Primcodable { φ : RawGFormula // φ.varBound = 0 } :=
    Primcodable.subtype primrecPred_varBound_eq_zero
  have heq :
      Primrec (gSentenceEquivRaw : GSentence stdLang → { φ : RawGFormula // φ.varBound = 0 }) :=
    Primrec.of_equiv
  exact Primrec.subtype_val.comp heq

end Papers.arxiv_2512_05772
