module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.SemiringFOExt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Input Encodings and Complexity Bounds for Semiring `FO(O)` Model Checking

This module defines the polynomial-time self-delimiting input encoding for Section 3 of
`arXiv:2502.12939` (`main.tex:1174-1265`), the decision problems `FOKMC` (`main.tex:1178`) and
`FOKMC_φ` (`main.tex:1180`), and the pure combinatorial/algebraic lemmas backing Algorithm 1
(`procEval`, `main.tex:1192-1212`):

* `HdrTok` (24 header tokens) encoded as fixed-width 5-bit `{0, 1} ⊆ K` codewords, followed
  literally by `encodeInterpFin τ π` (`def:enc`, `main.tex:1183`).
* `encodeMCInput` (combined model checking) and `encodeFixedMCInput` (fixed-formula data
  complexity).
* Prefix-freeness, injectivity, and exact length bounds (`m ≤ n`, `φ.size ≤ n`,
  `encLength τ m ≤ n`, `φ.quantCount + 1 ≤ φ.size`).
* Finite-assignment evaluation `evalOpt` / `envLookup` and its agreement with `FOFormula.eval` on
  total assignments.
* Exact algebraic inequality linking unary `K`-TM execution cost to the paper's bound
  `O(n² · |φ| · (max |A| 1)^{|φ|})`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Empty Built-In Vocabulary & Finite-Assignment Semantics -/

/-- Empty relational vocabulary `∅` with zero relation symbols. -/
def emptyVocab : RelVocab := ⟨0, Fin.elim0⟩

/-- Unique built-in interpretation on the empty vocabulary. -/
def emptyBuiltIn (K : Type u) : BuiltInInterp emptyVocab K :=
  fun _ l => Fin.elim0 l.rel

/-- Rightmost-wins lookup in a finite assignment list `s : List (ℕ × Fin m)`. -/
def envLookup {m : ℕ} : List (ℕ × Fin m) → ℕ → Option (Fin m)
  | [], _ => none
  | (y, a) :: rest, x =>
    match envLookup rest x with
    | some b => some b
    | none => if y = x then some a else none

@[simp]
theorem envLookup_nil {m : ℕ} (x : ℕ) : envLookup (m := m) [] x = none := by rfl

theorem envLookup_append {m : ℕ} (s₁ s₂ : List (ℕ × Fin m)) (x : ℕ) :
    envLookup (s₁ ++ s₂) x =
      match envLookup s₂ x with
      | some b => some b
      | none => envLookup s₁ x := by
  induction s₁ with
  | nil => cases h : envLookup s₂ x <;> simp [envLookup, h]
  | cons p s₁ ih =>
    rcases p with ⟨y, a⟩
    simp only [List.cons_append, envLookup, ih]
    cases envLookup s₂ x <;> rfl

theorem envLookup_snoc {m : ℕ} (s : List (ℕ × Fin m)) (y : ℕ) (a : Fin m) :
    envLookup (s ++ [(y, a)]) = Function.update (envLookup s) y (some a) := by
  funext x
  rw [envLookup_append]
  by_cases hxy : x = y
  · subst hxy; simp [envLookup]
  · have hyx : y ≠ x := fun h => hxy h.symm
    simp [envLookup, hyx, Function.update_of_ne hxy]

/-- Finite assignment list capturing a total assignment `s : ℕ → Fin m` on `FV(φ)`. -/
def assignList {τ : RelVocab} {O : Set RelOp} {m : ℕ} (φ : FOFormula τ O) (s : ℕ → Fin m) :
    List (ℕ × Fin m) :=
  (φ.freeVars.sort (· ≤ ·)).map fun x => (x, s x)

private theorem envLookup_map_self {m : ℕ} (xs : List ℕ) (s : ℕ → Fin m) {x : ℕ} (hx : x ∈ xs) :
    envLookup (xs.map fun y => (y, s y)) x = some (s x) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, envLookup]
    rcases List.mem_cons.mp hx with rfl | hmem
    · cases hrest : envLookup (ys.map fun z => (z, s z)) x with
      | none => simp
      | some b =>
        have hmem_pair : ∀ (l : List ℕ) (b : Fin m),
            envLookup (l.map fun z => (z, s z)) x = some b → b = s x := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons z zs ihz =>
            intro b h
            simp only [List.map_cons, envLookup] at h
            cases hr : envLookup (zs.map fun w => (w, s w)) x with
            | some c =>
              rw [hr] at h
              exact (Option.some.inj h).symm.trans (ihz c hr)
            | none =>
              rw [hr] at h
              by_cases hzx : z = x
              · subst hzx; simp at h; exact h.symm
              · simp [hzx] at h
        rw [hmem_pair ys b hrest]
    · rw [ih hmem]

/-- Semiring evaluation of an `FO(O)` formula under a partial finite assignment
`s : List (ℕ × Fin m)` (matching `FOFormula.eval` whenever `s` assigns all free variables of `φ`).
-/
noncomputable def evalFOPartial {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (φ : FOFormula τ O) : K :=
  (FOExtFormula.ofFOFormula (σ := emptyVocab) φ).evalOpt bo π (emptyBuiltIn K) (envLookup s)

@[simp] theorem evalFOPartial_eqVar {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (x y : ℕ) :
    evalFOPartial bo π s (FOFormula.eqVar (τ := τ) (O := O) x y) =
      match envLookup s x, envLookup s y with
      | some a, some b => if a = b then 1 else 0
      | _, _ => 0 := by
  rw [evalFOPartial, FOExtFormula.ofFOFormula_eqVar, FOExtFormula.evalOpt_eqVar]
  cases envLookup s x <;> cases envLookup s y <;> rfl

@[simp] theorem evalFOPartial_neqVar {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (x y : ℕ) :
    evalFOPartial bo π s (FOFormula.neqVar (τ := τ) (O := O) x y) =
      match envLookup s x, envLookup s y with
      | some a, some b => if a ≠ b then 1 else 0
      | _, _ => 0 := by
  rw [evalFOPartial, FOExtFormula.ofFOFormula_neqVar, FOExtFormula.evalOpt_neqVar]
  cases envLookup s x <;> cases envLookup s y <;> rfl

@[simp] theorem evalFOPartial_relAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    evalFOPartial bo π s (FOFormula.relAtom (O := O) R vs) =
      if h : ∀ i, (envLookup s (vs i)).isSome then
        π ⟨R, true, fun i => (envLookup s (vs i)).get (h i)⟩
      else 0 := by
  simp [evalFOPartial]

@[simp] theorem evalFOPartial_negRelAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    evalFOPartial bo π s (FOFormula.negRelAtom (O := O) R vs) =
      if h : ∀ i, (envLookup s (vs i)).isSome then
        π ⟨R, false, fun i => (envLookup s (vs i)).get (h i)⟩
      else 0 := by
  simp [evalFOPartial]

@[simp] theorem evalFOPartial_and {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (φ ψ : FOFormula τ O) :
    evalFOPartial bo π s (FOFormula.and φ ψ) =
      evalFOPartial bo π s φ * evalFOPartial bo π s ψ := by
  simp [evalFOPartial]

@[simp] theorem evalFOPartial_or {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (φ ψ : FOFormula τ O) :
    evalFOPartial bo π s (FOFormula.or φ ψ) =
      evalFOPartial bo π s φ + evalFOPartial bo π s ψ := by
  simp [evalFOPartial]

@[simp] theorem evalFOPartial_exists_ {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (x : ℕ) (φ : FOFormula τ O) :
    evalFOPartial bo π s (FOFormula.exists_ x φ) =
      ∑ a : Fin m, evalFOPartial bo π (s ++ [(x, a)]) φ := by
  simp only [evalFOPartial, FOExtFormula.ofFOFormula_exists_, FOExtFormula.evalOpt_exists_]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [envLookup_snoc]

@[simp] theorem evalFOPartial_forall_ {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (x : ℕ) (φ : FOFormula τ O) :
    evalFOPartial bo π s (FOFormula.forall_ x φ) =
      ∏ a : Fin m, evalFOPartial bo π (s ++ [(x, a)]) φ := by
  simp only [evalFOPartial, FOExtFormula.ofFOFormula_forall_, FOExtFormula.evalOpt_forall_]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [envLookup_snoc]

@[simp] theorem evalFOPartial_cmp {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m))
    (op : RelOp) (hop : op ∈ O) (φ ψ : FOFormula τ O) :
    evalFOPartial bo π s (FOFormula.cmp op hop φ ψ) =
      bo.relChar op (evalFOPartial bo π s φ) (evalFOPartial bo π s ψ) := by
  simp [evalFOPartial]

theorem evalFOPartial_assignList {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (s : ℕ → Fin m)
    (φ : FOFormula τ O) :
    evalFOPartial bo π (assignList φ s) φ = φ.eval bo π s := by
  unfold evalFOPartial
  rw [← FOExtFormula.eval_ofFOFormula (σ := emptyVocab) bo π (emptyBuiltIn K) s φ,
    FOExtFormula.eval_eq_evalOpt]
  refine FOExtFormula.evalOpt_congr_freeVars bo π (emptyBuiltIn K) _ fun x hx => ?_
  rw [FOExtFormula.freeVars_ofFOFormula] at hx
  have hmem : x ∈ φ.freeVars.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
  exact envLookup_map_self _ s hmem

theorem evalFOPartial_nil_of_sentence {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) {φ : FOFormula τ O} :
    evalFOPartial bo π [] φ =
      (FOExtFormula.ofFOFormula (σ := emptyVocab) φ).evalSentence bo π (emptyBuiltIn K) := by
  rw [evalFOPartial, FOExtFormula.evalSentence_eq_evalOpt_none]; rfl

/-! ### Self-Delimiting Header Tokens and `{0, 1}` Bit-Block Encoding -/

/-- The 24 header tokens encoding `(m, τ, s, φ)` before `encodeInterpFin τ π`. -/
inductive HdrTok : Type
  | domStart
  | vocabStart
  | relTok
  | envStart
  | bindTok
  | valTok
  | formStart
  | tEqVar
  | tNeqVar
  | tRelPos
  | tRelNeg
  | tAnd
  | tOr
  | tCmpEq
  | tCmpNeq
  | tCmpLe
  | tCmpNle
  | tExists
  | tForall
  | uOne
  | tSep
  | tBody
  | tEnd
  | endHdr
  deriving DecidableEq

namespace HdrTok

/-- Bijection `HdrTok → Fin 24`. -/
@[expose]
def toFin : HdrTok → Fin 24
  | .domStart => 0 | .vocabStart => 1 | .relTok => 2 | .envStart => 3
  | .bindTok => 4 | .valTok => 5 | .formStart => 6 | .tEqVar => 7
  | .tNeqVar => 8 | .tRelPos => 9 | .tRelNeg => 10 | .tAnd => 11
  | .tOr => 12 | .tCmpEq => 13 | .tCmpNeq => 14 | .tCmpLe => 15
  | .tCmpNle => 16 | .tExists => 17 | .tForall => 18 | .uOne => 19
  | .tSep => 20 | .tBody => 21 | .tEnd => 22 | .endHdr => 23

/-- Inverse bijection `Fin 24 → HdrTok`. -/
@[expose]
def ofFin (i : Fin 24) : HdrTok :=
  match i.val with
  | 0 => .domStart | 1 => .vocabStart | 2 => .relTok | 3 => .envStart
  | 4 => .bindTok | 5 => .valTok | 6 => .formStart | 7 => .tEqVar
  | 8 => .tNeqVar | 9 => .tRelPos | 10 => .tRelNeg | 11 => .tAnd
  | 12 => .tOr | 13 => .tCmpEq | 14 => .tCmpNeq | 15 => .tCmpLe
  | 16 => .tCmpNle | 17 => .tExists | 18 => .tForall | 19 => .uOne
  | 20 => .tSep | 21 => .tBody | 22 => .tEnd | _ => .endHdr

theorem ofFin_toFin (t : HdrTok) : ofFin (toFin t) = t := by cases t <;> rfl

theorem toFin_ofFin (i : Fin 24) : toFin (ofFin i) = i := by
  fin_cases i <;> rfl

theorem toFin_injective : Function.Injective toFin :=
  Function.LeftInverse.injective ofFin_toFin

/-- Fintype instance for `HdrTok`. -/
instance instFintype : Fintype HdrTok :=
  Fintype.ofEquiv (Fin 24) ⟨ofFin, toFin, toFin_ofFin, ofFin_toFin⟩

/-- Map a `RelOp` to its header token. -/
@[expose]
def ofRelOp : RelOp → HdrTok
  | .eq => .tCmpEq
  | .neq => .tCmpNeq
  | .le => .tCmpLe
  | .nle => .tCmpNle

@[simp] theorem ofRelOp_eq : ofRelOp .eq = .tCmpEq := rfl
@[simp] theorem ofRelOp_neq : ofRelOp .neq = .tCmpNeq := rfl
@[simp] theorem ofRelOp_le : ofRelOp .le = .tCmpLe := rfl
@[simp] theorem ofRelOp_nle : ofRelOp .nle = .tCmpNle := rfl

theorem ofRelOp_injective : Function.Injective ofRelOp := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Fixed-width 5-bit `{0, 1} ⊆ K` encoding of a header token `t : HdrTok` (LSB first). -/
@[expose]
def encodeBits (K : Type u) [Semiring K] (t : HdrTok) : List K :=
  let v := t.toFin.val
  [ if v % 2 = 1 then 1 else 0,
    if (v / 2) % 2 = 1 then 1 else 0,
    if (v / 4) % 2 = 1 then 1 else 0,
    if (v / 8) % 2 = 1 then 1 else 0,
    if (v / 16) % 2 = 1 then 1 else 0 ]

theorem encodeBits_eq (K : Type u) [Semiring K] (t : HdrTok) :
    t.encodeBits K =
      [ if t.toFin.val % 2 = 1 then 1 else 0,
        if (t.toFin.val / 2) % 2 = 1 then 1 else 0,
        if (t.toFin.val / 4) % 2 = 1 then 1 else 0,
        if (t.toFin.val / 8) % 2 = 1 then 1 else 0,
        if (t.toFin.val / 16) % 2 = 1 then 1 else 0 ] := rfl

@[simp]
theorem encodeBits_length (K : Type u) [Semiring K] (t : HdrTok) :
    (t.encodeBits K).length = 5 := rfl

theorem encodeBits_injective {K : Type u} [Semiring K] [Nontrivial K] :
    Function.Injective (encodeBits K) := by
  intro t₁ t₂ h
  have hbit (k : ℕ) (hk : k < 5) :
      ((t₁.toFin.val / 2 ^ k) % 2 = 1) ↔ ((t₂.toFin.val / 2 ^ k) % 2 = 1) := by
    have heq := congrArg (fun l => l[k]?) h
    interval_cases k <;> simp only [encodeBits, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at heq <;>
    · split_ifs at heq with h1 h2 h3
      · simp [h1, h2]
      · exact False.elim (one_ne_zero heq)
      · exact False.elim (zero_ne_one heq)
      · simp [h1, h3]
  have hval : t₁.toFin.val = t₂.toFin.val := by
    have h1 := t₁.toFin.isLt
    have h2 := t₂.toFin.isLt
    have hb0 := hbit 0 (by omega)
    have hb1 := hbit 1 (by omega)
    have hb2 := hbit 2 (by omega)
    have hb3 := hbit 3 (by omega)
    have hb4 := hbit 4 (by omega)
    simp only [pow_zero, Nat.div_one, pow_one] at hb0 hb1
    norm_num at hb2 hb3 hb4
    omega
  exact toFin_injective (Fin.ext hval)

end HdrTok

/-- Encode a list of header tokens into `K^*` as concatenated 5-bit `{0, 1}` blocks. -/
def encodeToks (K : Type u) [Semiring K] (ts : List HdrTok) : List K :=
  (ts.map (HdrTok.encodeBits K)).flatten

@[simp]
theorem encodeToks_nil (K : Type u) [Semiring K] : encodeToks K [] = [] := by rfl

@[simp]
theorem encodeToks_cons (K : Type u) [Semiring K] (t : HdrTok) (ts : List HdrTok) :
    encodeToks K (t :: ts) = t.encodeBits K ++ encodeToks K ts := by rfl

@[simp]
theorem encodeToks_append (K : Type u) [Semiring K] (ts₁ ts₂ : List HdrTok) :
    encodeToks K (ts₁ ++ ts₂) = encodeToks K ts₁ ++ encodeToks K ts₂ := by
  simp [encodeToks]

@[simp]
theorem encodeToks_length (K : Type u) [Semiring K] (ts : List HdrTok) :
    (encodeToks K ts).length = 5 * ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]; omega

theorem encodeToks_prefix_eq {K : Type u} [Semiring K] [Nontrivial K]
    {ts₁ ts₂ : List HdrTok} {r₁ r₂ : List K}
    (hno1 : ∀ t ∈ ts₁, t ≠ .endHdr) (hno2 : ∀ t ∈ ts₂, t ≠ .endHdr)
    (heq : encodeToks K (ts₁ ++ [.endHdr]) ++ r₁ = encodeToks K (ts₂ ++ [.endHdr]) ++ r₂) :
    ts₁ = ts₂ ∧ r₁ = r₂ := by
  induction ts₁ generalizing ts₂ with
  | nil =>
    cases ts₂ with
    | nil =>
      simp only [List.nil_append, encodeToks_cons, encodeToks_nil, List.append_nil] at heq
      exact ⟨rfl, List.append_cancel_left heq⟩
    | cons t₂ ts₂ =>
      simp only [List.nil_append, List.cons_append, encodeToks_cons, encodeToks_nil,
        List.append_nil, List.append_assoc] at heq
      have h5 : (HdrTok.endHdr.encodeBits K).length = (t₂.encodeBits K).length := by simp
      have hfst := (List.append_inj heq h5).1
      have hteq := HdrTok.encodeBits_injective hfst
      exact False.elim (hno2 t₂ (by simp) hteq.symm)
  | cons t₁ ts₁ ih =>
    cases ts₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, encodeToks_cons, encodeToks_nil,
        List.append_nil, List.append_assoc] at heq
      have h5 : (t₁.encodeBits K).length = (HdrTok.endHdr.encodeBits K).length := by simp
      have hfst := (List.append_inj heq h5).1
      have hteq := HdrTok.encodeBits_injective hfst
      exact False.elim (hno1 t₁ (by simp) hteq)
    | cons t₂ ts₂ =>
      simp only [List.cons_append, encodeToks_cons, List.append_assoc] at heq
      have h5 : (t₁.encodeBits K).length = (t₂.encodeBits K).length := by simp
      obtain ⟨hfst, hrest⟩ := List.append_inj heq h5
      have hteq := HdrTok.encodeBits_injective hfst
      subst hteq
      obtain ⟨hts, hr⟩ := ih (fun t ht => hno1 t (by simp [ht])) (fun t ht => hno2 t (by simp [ht]))
        hrest
      exact ⟨congrArg (t₁ :: ·) hts, hr⟩

/-! ### Encoding `(m, τ, s, φ)` into `List HdrTok` -/

/-- Unary tally encoding `uOne^n`. -/
@[expose] def encodeUnary (n : ℕ) : List HdrTok :=
  List.replicate n .uOne

theorem encodeUnary_eq_replicate (n : ℕ) : encodeUnary n = List.replicate n .uOne := rfl

@[simp] theorem encodeUnary_zero : encodeUnary 0 = [] := rfl

@[simp] theorem encodeUnary_succ (n : ℕ) : encodeUnary (n + 1) = .uOne :: encodeUnary n := rfl

@[simp]
theorem encodeUnary_length (n : ℕ) : (encodeUnary n).length = n := List.length_replicate

theorem encodeUnary_no_endHdr (n : ℕ) : ∀ t ∈ encodeUnary n, t ≠ .endHdr := by
  intro t ht; rw [encodeUnary, List.mem_replicate] at ht; rw [ht.2]; decide

/-- Prefix-free separation of unary tally blocks followed by a non-`uOne` terminator token. -/
theorem encodeUnary_delim_inj {n₁ n₂ : ℕ} {d₁ d₂ : HdrTok} {r₁ r₂ : List HdrTok}
    (hd₁ : d₁ ≠ .uOne) (hd₂ : d₂ ≠ .uOne)
    (h : encodeUnary n₁ ++ d₁ :: r₁ = encodeUnary n₂ ++ d₂ :: r₂) :
    n₁ = n₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero => simpa [encodeUnary] using h
    | succ n₂ =>
      simp only [encodeUnary, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₁ h.1)
  | succ n₁ ih =>
    cases n₂ with
    | zero =>
      simp only [encodeUnary, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₂ h.1.symm)
    | succ n₂ =>
      simp only [encodeUnary, List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨hn, hd, hr⟩ := ih h.2
      exact ⟨congrArg Nat.succ hn, hd, hr⟩

/-- Encode a finite relational vocabulary `τ` as `relTok, uOne^(ar R)` for each `R`. -/
@[expose] def encodeVocab (τ : RelVocab) : List HdrTok :=
  ((List.finRange τ.numRels).map fun R => .relTok :: encodeUnary (τ.arity R)).flatten

theorem encodeVocab_eq (τ : RelVocab) :
    encodeVocab τ =
      ((List.finRange τ.numRels).map fun R => .relTok :: encodeUnary (τ.arity R)).flatten := rfl

theorem encodeVocab_no_endHdr (τ : RelVocab) : ∀ t ∈ encodeVocab τ, t ≠ .endHdr := by
  intro t ht
  simp only [encodeVocab, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at ht
  rcases ht with ⟨_, ⟨R, rfl⟩, ht'⟩
  rcases List.mem_cons.mp ht' with rfl | hu
  · decide
  · exact encodeUnary_no_endHdr (τ.arity R) t hu

/-- Encode a finite assignment `s : List (ℕ × Fin m)` as `bindTok, uOne^x, valTok, uOne^a`. -/
@[expose] def encodeEnv {m : ℕ} (s : List (ℕ × Fin m)) : List HdrTok :=
  (s.map fun p => .bindTok :: (encodeUnary p.1 ++ .valTok :: encodeUnary p.2.val)).flatten

theorem encodeEnv_eq {m : ℕ} (s : List (ℕ × Fin m)) :
    encodeEnv s =
      (s.map fun p => .bindTok :: (encodeUnary p.1 ++ .valTok :: encodeUnary p.2.val)).flatten :=
  rfl

@[simp] theorem encodeEnv_nil {m : ℕ} : encodeEnv (m := m) [] = [] := rfl

@[simp] theorem encodeEnv_cons {m : ℕ} (p : ℕ × Fin m) (s : List (ℕ × Fin m)) :
    encodeEnv (p :: s) =
      (.bindTok :: (encodeUnary p.1 ++ .valTok :: encodeUnary p.2.val)) ++ encodeEnv s := rfl

theorem encodeEnv_no_endHdr {m : ℕ} (s : List (ℕ × Fin m)) : ∀ t ∈ encodeEnv s, t ≠ .endHdr := by
  intro t ht
  simp only [encodeEnv, List.mem_flatten, List.mem_map] at ht
  rcases ht with ⟨_, ⟨p, _, rfl⟩, ht'⟩
  rcases List.mem_cons.mp ht' with rfl | h1
  · decide
  · rcases List.mem_append.mp h1 with hu1 | h2
    · exact encodeUnary_no_endHdr p.1 t hu1
    · rcases List.mem_cons.mp h2 with rfl | hu2
      · decide
      · exact encodeUnary_no_endHdr p.2.val t hu2

/-- Encode a finite tuple of variable indices `vs : Fin k → ℕ` as `tSep, uOne^(vs i)` entries
terminated by `tEnd`. -/
@[expose] def encodeVarTuple {k : ℕ} (vs : Fin k → ℕ) : List HdrTok :=
  ((List.finRange k).map fun i => .tSep :: encodeUnary (vs i)).flatten ++ [.tEnd]

theorem encodeVarTuple_eq {k : ℕ} (vs : Fin k → ℕ) :
    encodeVarTuple vs =
      ((List.finRange k).map fun i => .tSep :: encodeUnary (vs i)).flatten ++ [.tEnd] := rfl

theorem encodeVarTuple_no_endHdr {k : ℕ} (vs : Fin k → ℕ) :
    ∀ t ∈ encodeVarTuple vs, t ≠ .endHdr := by
  intro t ht
  rcases List.mem_append.mp ht with h1 | h2
  · simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at h1
    rcases h1 with ⟨_, ⟨i, rfl⟩, ht'⟩
    rcases List.mem_cons.mp ht' with rfl | hu
    · decide
    · exact encodeUnary_no_endHdr (vs i) t hu
  · simp only [List.mem_singleton] at h2; rw [h2]; decide

/-- Self-delimiting prefix-order token encoding of an `FO(O)` formula `φ`. -/
@[expose] def encodeFormula {τ : RelVocab} {O : Set RelOp} : FOFormula τ O → List HdrTok
  | .eqVar x y => (.tEqVar :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++ [.tEnd]
  | .neqVar x y => (.tNeqVar :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++ [.tEnd]
  | .relAtom R vs => (.tRelPos :: encodeUnary R.val) ++ encodeVarTuple vs
  | .negRelAtom R vs => (.tRelNeg :: encodeUnary R.val) ++ encodeVarTuple vs
  | .and φ ψ => .tAnd :: (encodeFormula φ ++ encodeFormula ψ)
  | .or φ ψ => .tOr :: (encodeFormula φ ++ encodeFormula ψ)
  | .exists_ x φ => (.tExists :: encodeUnary x) ++ (.tBody :: encodeFormula φ)
  | .forall_ x φ => (.tForall :: encodeUnary x) ++ (.tBody :: encodeFormula φ)
  | .cmp op _ φ ψ => HdrTok.ofRelOp op :: (encodeFormula φ ++ encodeFormula ψ)

@[simp] theorem encodeFormula_eqVar {τ : RelVocab} {O : Set RelOp} (x y : ℕ) :
    encodeFormula (FOFormula.eqVar (τ := τ) (O := O) x y) =
      (.tEqVar :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++ [.tEnd] := rfl
@[simp] theorem encodeFormula_neqVar {τ : RelVocab} {O : Set RelOp} (x y : ℕ) :
    encodeFormula (FOFormula.neqVar (τ := τ) (O := O) x y) =
      (.tNeqVar :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++ [.tEnd] := rfl
@[simp] theorem encodeFormula_relAtom {τ : RelVocab} {O : Set RelOp}
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    encodeFormula (FOFormula.relAtom (O := O) R vs) =
      (.tRelPos :: encodeUnary R.val) ++ encodeVarTuple vs := rfl
@[simp] theorem encodeFormula_negRelAtom {τ : RelVocab} {O : Set RelOp}
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    encodeFormula (FOFormula.negRelAtom (O := O) R vs) =
      (.tRelNeg :: encodeUnary R.val) ++ encodeVarTuple vs := rfl
@[simp] theorem encodeFormula_and {τ : RelVocab} {O : Set RelOp} (φ ψ : FOFormula τ O) :
    encodeFormula (φ.and ψ) = .tAnd :: (encodeFormula φ ++ encodeFormula ψ) := rfl
@[simp] theorem encodeFormula_or {τ : RelVocab} {O : Set RelOp} (φ ψ : FOFormula τ O) :
    encodeFormula (φ.or ψ) = .tOr :: (encodeFormula φ ++ encodeFormula ψ) := rfl
@[simp] theorem encodeFormula_exists {τ : RelVocab} {O : Set RelOp} (x : ℕ) (φ : FOFormula τ O) :
    encodeFormula (φ.exists_ x) = (.tExists :: encodeUnary x) ++ (.tBody :: encodeFormula φ) := rfl
@[simp] theorem encodeFormula_forall {τ : RelVocab} {O : Set RelOp} (x : ℕ) (φ : FOFormula τ O) :
    encodeFormula (φ.forall_ x) = (.tForall :: encodeUnary x) ++ (.tBody :: encodeFormula φ) := rfl
@[simp] theorem encodeFormula_cmp {τ : RelVocab} {O : Set RelOp} (op : RelOp) (hop : op ∈ O)
    (φ ψ : FOFormula τ O) :
    encodeFormula (FOFormula.cmp op hop φ ψ) =
      HdrTok.ofRelOp op :: (encodeFormula φ ++ encodeFormula ψ) := rfl

theorem encodeFormula_no_endHdr {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    ∀ t ∈ encodeFormula φ, t ≠ .endHdr := by
  induction φ with
  | eqVar x y =>
    intro t ht
    simp only [encodeFormula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | hu1) | (rfl | hu2)) | rfl
    · decide
    · exact encodeUnary_no_endHdr x t hu1
    · decide
    · exact encodeUnary_no_endHdr y t hu2
    · decide
  | neqVar x y =>
    intro t ht
    simp only [encodeFormula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | hu1) | (rfl | hu2)) | rfl
    · decide
    · exact encodeUnary_no_endHdr x t hu1
    · decide
    · exact encodeUnary_no_endHdr y t hu2
    · decide
  | relAtom R vs =>
    intro t ht
    simp only [encodeFormula, List.mem_append, List.mem_cons] at ht
    rcases ht with (rfl | hu) | hvt
    · decide
    · exact encodeUnary_no_endHdr R.val t hu
    · exact encodeVarTuple_no_endHdr vs t hvt
  | negRelAtom R vs =>
    intro t ht
    simp only [encodeFormula, List.mem_append, List.mem_cons] at ht
    rcases ht with (rfl | hu) | hvt
    · decide
    · exact encodeUnary_no_endHdr R.val t hu
    · exact encodeVarTuple_no_endHdr vs t hvt
  | and _ _ ih1 ih2 =>
    intro t ht
    simp only [encodeFormula, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · decide
    · exact ih1 t h1
    · exact ih2 t h2
  | or _ _ ih1 ih2 =>
    intro t ht
    simp only [encodeFormula, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · decide
    · exact ih1 t h1
    · exact ih2 t h2
  | exists_ x _ ih =>
    intro t ht
    simp only [encodeFormula, List.mem_append, List.mem_cons] at ht
    rcases ht with (rfl | hu) | (rfl | hφ)
    · decide
    · exact encodeUnary_no_endHdr x t hu
    · decide
    · exact ih t hφ
  | forall_ x _ ih =>
    intro t ht
    simp only [encodeFormula, List.mem_append, List.mem_cons] at ht
    rcases ht with (rfl | hu) | (rfl | hφ)
    · decide
    · exact encodeUnary_no_endHdr x t hu
    · decide
    · exact ih t hφ
  | cmp op _ _ _ ih1 ih2 =>
    intro t ht
    simp only [encodeFormula, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · cases op <;> decide
    · exact ih1 t h1
    · exact ih2 t h2

/-- Full header token sequence (excluding the terminating `.endHdr`). -/
@[expose] def encodeHdrBody (τ : RelVocab) (m : ℕ) {O : Set RelOp} (φ : FOFormula τ O)
    (s : List (ℕ × Fin m)) : List HdrTok :=
  (.domStart :: encodeUnary m) ++
  (.vocabStart :: encodeVocab τ) ++
  (.envStart :: encodeEnv s) ++
  (.formStart :: encodeFormula φ)

theorem encodeHdrBody_eq (τ : RelVocab) (m : ℕ) {O : Set RelOp} (φ : FOFormula τ O)
    (s : List (ℕ × Fin m)) :
    encodeHdrBody τ m φ s =
      (.domStart :: encodeUnary m) ++
      (.vocabStart :: encodeVocab τ) ++
      (.envStart :: encodeEnv s) ++
      (.formStart :: encodeFormula φ) := rfl

theorem encodeHdrBody_no_endHdr (τ : RelVocab) (m : ℕ) {O : Set RelOp} (φ : FOFormula τ O)
    (s : List (ℕ × Fin m)) : ∀ t ∈ encodeHdrBody τ m φ s, t ≠ .endHdr := by
  intro t ht
  simp only [encodeHdrBody, List.mem_append, List.mem_cons] at ht
  rcases ht with (((rfl | hm) | (rfl | hv)) | (rfl | he)) | (rfl | hf)
  · decide
  · exact encodeUnary_no_endHdr m t hm
  · decide
  · exact encodeVocab_no_endHdr τ t hv
  · decide
  · exact encodeEnv_no_endHdr s t he
  · decide
  · exact encodeFormula_no_endHdr φ t hf

/-- Complete input encoding of `(τ, m, φ, s, π)` into `K^*` (`main.tex:1182-1183`): 5-bit `{0, 1}`
header for `(A, τ, s, φ)` followed literally by `encodeInterpFin τ π`. -/
@[expose] def encodeMCInput {K : Type u} [Semiring K] (τ : RelVocab) {m : ℕ} {O : Set RelOp}
    (φ : FOFormula τ O) (s : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K) : List K :=
  encodeToks K (encodeHdrBody τ m φ s ++ [.endHdr]) ++ encodeInterpFin τ π

/-- Header body for fixed-formula data complexity `FOKMC_φ` (`main.tex:1180`), encoding only
`(m, s)` before `encodeInterpFin τ π`. -/
@[expose] def encodeFixedHdrBody (m : ℕ) (s : List (ℕ × Fin m)) : List HdrTok :=
  (.domStart :: encodeUnary m) ++ (.envStart :: encodeEnv s)

theorem encodeFixedHdrBody_eq (m : ℕ) (s : List (ℕ × Fin m)) :
    encodeFixedHdrBody m s = (.domStart :: encodeUnary m) ++ (.envStart :: encodeEnv s) := rfl

theorem encodeFixedHdrBody_no_endHdr (m : ℕ) (s : List (ℕ × Fin m)) :
    ∀ t ∈ encodeFixedHdrBody m s, t ≠ .endHdr := by
  intro t ht
  simp only [encodeFixedHdrBody, List.mem_append, List.mem_cons] at ht
  rcases ht with (rfl | hm) | (rfl | he)
  · decide
  · exact encodeUnary_no_endHdr m t hm
  · decide
  · exact encodeEnv_no_endHdr s t he

/-- Input encoding for fixed-formula model checking `FOKMC_φ` (`main.tex:1180`). -/
@[expose] def encodeFixedMCInput {K : Type u} [Semiring K] (τ : RelVocab) {m : ℕ}
    (s : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K) : List K :=
  encodeToks K (encodeFixedHdrBody m s ++ [.endHdr]) ++ encodeInterpFin τ π

/-! ### Prefix-Freeness and Injectivity of `encodeMCInput` -/

private theorem encodeVarTuple_prefix_free {k : ℕ} {vs₁ vs₂ : Fin k → ℕ} {r₁ r₂ : List HdrTok}
    (h : encodeVarTuple vs₁ ++ r₁ = encodeVarTuple vs₂ ++ r₂) :
    vs₁ = vs₂ ∧ r₁ = r₂ := by
  induction k with
  | zero =>
    simp only [encodeVarTuple, List.finRange_zero, List.map_nil, List.flatten_nil,
      List.nil_append, List.singleton_append, List.cons.injEq] at h
    exact ⟨Subsingleton.elim _ _, h.2⟩
  | succ k ih =>
    have hsplit (vs : Fin (k + 1) → ℕ) :
        encodeVarTuple vs =
          (.tSep :: encodeUnary (vs 0)) ++ encodeVarTuple (fun i => vs i.succ) := by
      simp [encodeVarTuple, List.finRange_succ, List.map_map, Function.comp_def]
    rw [hsplit vs₁, hsplit vs₂, List.append_assoc, List.append_assoc] at h
    simp only [List.cons_append, List.cons.injEq] at h
    have hhead (vs : Fin k → ℕ) : ∃ d rest, d ≠ .uOne ∧ encodeVarTuple vs = d :: rest := by
      cases k with
      | zero => exact ⟨.tEnd, [], by decide, by simp [encodeVarTuple]⟩
      | succ k' =>
        exact ⟨.tSep, encodeUnary (vs 0) ++
          ((List.finRange k').map fun i => .tSep :: encodeUnary (vs i.succ)).flatten ++ [.tEnd],
          by decide, by simp [encodeVarTuple, List.finRange_succ, List.map_map, Function.comp_def]⟩
    obtain ⟨d₁, t₁, hd₁, hvt₁⟩ := hhead (fun i => vs₁ i.succ)
    obtain ⟨d₂, t₂, hd₂, hvt₂⟩ := hhead (fun i => vs₂ i.succ)
    have h' := h.2
    rw [hvt₁, hvt₂] at h'
    simp only [List.cons_append] at h'
    obtain ⟨hv0, hd, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h'
    have hrest' : encodeVarTuple (fun i => vs₁ i.succ) ++ r₁ =
        encodeVarTuple (fun i => vs₂ i.succ) ++ r₂ := by
      rw [hvt₁, hvt₂, hd]; simpa using hrest
    obtain ⟨hsucc, hr⟩ := ih hrest'
    refine ⟨funext fun i => Fin.cases hv0 (fun j => congrFun hsucc j) i, hr⟩

theorem encodeFormula_prefix_free {τ : RelVocab} {O : Set RelOp}
    {φ₁ φ₂ : FOFormula τ O} {r₁ r₂ : List HdrTok}
    (h : encodeFormula φ₁ ++ r₁ = encodeFormula φ₂ ++ r₂) :
    φ₁ = φ₂ ∧ r₁ = r₂ := by
  induction φ₁ generalizing φ₂ r₁ r₂ with
  | eqVar x₁ y₁ =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case eqVar x₂ y₂ =>
      obtain ⟨hx, _, hrest⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
      obtain ⟨hy, _, hr⟩ := encodeUnary_delim_inj (by decide) (by decide) hrest
      exact ⟨by subst hx; subst hy; rfl, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | neqVar x₁ y₁ =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case neqVar x₂ y₂ =>
      obtain ⟨hx, _, hrest⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
      obtain ⟨hy, _, hr⟩ := encodeUnary_delim_inj (by decide) (by decide) hrest
      exact ⟨by subst hx; subst hy; rfl, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | relAtom R₁ vs₁ =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case relAtom R₂ vs₂ =>
      have hhead {k : ℕ} (vs : Fin k → ℕ) :
          ∃ d rest, d ≠ .uOne ∧ encodeVarTuple vs = d :: rest := by
        cases k with
        | zero => exact ⟨.tEnd, [], by decide, by simp [encodeVarTuple]⟩
        | succ k' =>
          exact ⟨.tSep, encodeUnary (vs 0) ++
            ((List.finRange k').map fun i => .tSep :: encodeUnary (vs i.succ)).flatten ++ [.tEnd],
            by decide, by simp [encodeVarTuple, List.finRange_succ, List.map_map,
              Function.comp_def]⟩
      obtain ⟨d₁, t₁, hd₁, hvt₁⟩ := hhead vs₁
      obtain ⟨d₂, t₂, hd₂, hvt₂⟩ := hhead vs₂
      have h' := h.2
      rw [hvt₁, hvt₂] at h'
      simp only [List.cons_append] at h'
      obtain ⟨hRval, hd, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h'
      have hReq : R₁ = R₂ := Fin.ext hRval
      subst hReq
      have hrest' : encodeVarTuple vs₁ ++ r₁ = encodeVarTuple vs₂ ++ r₂ := by
        rw [hvt₁, hvt₂, hd]; simpa using hrest
      obtain ⟨hvs, hr⟩ := encodeVarTuple_prefix_free hrest'
      exact ⟨congrArg (FOFormula.relAtom R₁) hvs, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | negRelAtom R₁ vs₁ =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case negRelAtom R₂ vs₂ =>
      have hhead {k : ℕ} (vs : Fin k → ℕ) :
          ∃ d rest, d ≠ .uOne ∧ encodeVarTuple vs = d :: rest := by
        cases k with
        | zero => exact ⟨.tEnd, [], by decide, by simp [encodeVarTuple]⟩
        | succ k' =>
          exact ⟨.tSep, encodeUnary (vs 0) ++
            ((List.finRange k').map fun i => .tSep :: encodeUnary (vs i.succ)).flatten ++ [.tEnd],
            by decide, by simp [encodeVarTuple, List.finRange_succ, List.map_map,
              Function.comp_def]⟩
      obtain ⟨d₁, t₁, hd₁, hvt₁⟩ := hhead vs₁
      obtain ⟨d₂, t₂, hd₂, hvt₂⟩ := hhead vs₂
      have h' := h.2
      rw [hvt₁, hvt₂] at h'
      simp only [List.cons_append] at h'
      obtain ⟨hRval, hd, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h'
      have hReq : R₁ = R₂ := Fin.ext hRval
      subst hReq
      have hrest' : encodeVarTuple vs₁ ++ r₁ = encodeVarTuple vs₂ ++ r₂ := by
        rw [hvt₁, hvt₂, hd]; simpa using hrest
      obtain ⟨hvs, hr⟩ := encodeVarTuple_prefix_free hrest'
      exact ⟨congrArg (FOFormula.negRelAtom R₁) hvs, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | and a₁ b₁ iha ihb =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case and a₂ b₂ =>
      obtain ⟨ha, hrest⟩ := iha h.2
      obtain ⟨hb, hr⟩ := ihb hrest
      exact ⟨by subst ha; subst hb; rfl, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | or a₁ b₁ iha ihb =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case or a₂ b₂ =>
      obtain ⟨ha, hrest⟩ := iha h.2
      obtain ⟨hb, hr⟩ := ihb hrest
      exact ⟨by subst ha; subst hb; rfl, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | exists_ x₁ a₁ iha =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case exists_ x₂ a₂ =>
      obtain ⟨hx, _, hrest⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
      obtain ⟨ha, hr⟩ := iha hrest
      exact ⟨by subst hx; subst ha; rfl, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | forall_ x₁ a₁ iha =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case forall_ x₂ a₂ =>
      obtain ⟨hx, _, hrest⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
      obtain ⟨ha, hr⟩ := iha hrest
      exact ⟨by subst hx; subst ha; rfl, hr⟩
    case cmp op _ _ _ => cases op <;> cases h.1
    all_goals cases h.1
  | cmp op₁ hop₁ a₁ b₁ iha ihb =>
    cases φ₂ <;> simp only [encodeFormula, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    case cmp op₂ hop₂ a₂ b₂ =>
      have hop : op₁ = op₂ := HdrTok.ofRelOp_injective h.1
      subst hop
      obtain ⟨ha, hrest⟩ := iha h.2
      obtain ⟨hb, hr⟩ := ihb hrest
      exact ⟨by subst ha; subst hb; rfl, hr⟩
    all_goals cases op₁ <;> cases h.1

private theorem encodeVocab_prefix_free {τ₁ τ₂ : RelVocab} {d₁ d₂ : HdrTok} {r₁ r₂ : List HdrTok}
    (hd₁ : d₁ ≠ .relTok ∧ d₁ ≠ .uOne) (hd₂ : d₂ ≠ .relTok ∧ d₂ ≠ .uOne)
    (h : encodeVocab τ₁ ++ d₁ :: r₁ = encodeVocab τ₂ ++ d₂ :: r₂) :
    τ₁ = τ₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  have haux : ∀ (N₁ N₂ : ℕ) (a₁ : Fin N₁ → ℕ) (a₂ : Fin N₂ → ℕ),
      ((List.finRange N₁).map fun R => .relTok :: encodeUnary (a₁ R)).flatten ++ d₁ :: r₁ =
      ((List.finRange N₂).map fun R => .relTok :: encodeUnary (a₂ R)).flatten ++ d₂ :: r₂ →
      ∃ hN : N₁ = N₂, (∀ i : Fin N₁, a₁ i = a₂ (i.cast hN)) ∧ d₁ = d₂ ∧ r₁ = r₂ := by
    intro N₁
    induction N₁ with
    | zero =>
      intro N₂ a₁ a₂ heq
      cases N₂ with
      | zero =>
        simp only [List.finRange_zero, List.map_nil, List.flatten_nil, List.nil_append,
          List.cons.injEq] at heq
        exact ⟨rfl, fun i => Fin.elim0 i, heq.1, heq.2⟩
      | succ N₂ =>
        simp only [List.finRange_zero, List.map_nil, List.flatten_nil, List.nil_append,
          List.finRange_succ, List.map_cons, List.flatten_cons, List.cons_append,
          List.cons.injEq] at heq
        exact False.elim (hd₁.1 heq.1)
    | succ N₁ ih =>
      intro N₂ a₁ a₂ heq
      cases N₂ with
      | zero =>
        simp only [List.finRange_zero, List.map_nil, List.flatten_nil, List.nil_append,
          List.finRange_succ, List.map_cons, List.flatten_cons, List.cons_append,
          List.cons.injEq] at heq
        exact False.elim (hd₂.1 heq.1.symm)
      | succ N₂ =>
        simp only [List.finRange_succ, List.map_cons, List.flatten_cons, List.append_assoc,
          List.cons_append, List.cons.injEq, List.map_map, Function.comp_def] at heq
        have hhd (N : ℕ) (a : Fin N → ℕ) (d : HdrTok) (hd : d ≠ .uOne) (r : List HdrTok) :
            ∃ d' rest, d' ≠ .uOne ∧
              ((List.finRange N).map fun R => .relTok :: encodeUnary (a R)).flatten ++ d :: r =
                d' :: rest := by
          cases N with
          | zero => exact ⟨d, r, hd, by simp⟩
          | succ N' =>
            exact ⟨.relTok, _, by decide, by
              simp only [List.finRange_succ, List.map_cons, List.flatten_cons, List.cons_append]
              rfl⟩
        obtain ⟨d₁', t₁', hd₁', ht₁'⟩ := hhd N₁ (fun i => a₁ i.succ) d₁ hd₁.2 r₁
        obtain ⟨d₂', t₂', hd₂', ht₂'⟩ := hhd N₂ (fun i => a₂ i.succ) d₂ hd₂.2 r₂
        have h' := heq.2
        rw [ht₁', ht₂'] at h'
        obtain ⟨ha0, hdd, hrest⟩ := encodeUnary_delim_inj hd₁' hd₂' h'
        have hrest' :
            ((List.finRange N₁).map fun R => .relTok :: encodeUnary (a₁ R.succ)).flatten ++
                d₁ :: r₁ =
            ((List.finRange N₂).map fun R => .relTok :: encodeUnary (a₂ R.succ)).flatten ++
                d₂ :: r₂ := by
          rw [ht₁', ht₂', hdd, hrest]
        obtain ⟨hN, haS, hdEq, hrEq⟩ := ih N₂ (fun i => a₁ i.succ) (fun i => a₂ i.succ) hrest'
        refine ⟨congrArg Nat.succ hN, fun i => ?_, hdEq, hrEq⟩
        exact Fin.cases ha0 (fun j => haS j) i
  obtain ⟨hN, ha, hdEq, hrEq⟩ := haux τ₁.numRels τ₂.numRels τ₁.arity τ₂.arity h
  rcases τ₁ with ⟨N₁, a₁⟩
  rcases τ₂ with ⟨N₂, a₂⟩
  dsimp only at hN ha
  subst hN
  have haEq : a₁ = a₂ := funext fun i => ha i
  subst haEq
  exact ⟨rfl, hdEq, hrEq⟩

private theorem encodeEnv_prefix_free {m : ℕ} {s₁ s₂ : List (ℕ × Fin m)}
    {d₁ d₂ : HdrTok} {r₁ r₂ : List HdrTok}
    (hd₁ : d₁ ≠ .bindTok ∧ d₁ ≠ .uOne) (hd₂ : d₂ ≠ .bindTok ∧ d₂ ≠ .uOne)
    (h : encodeEnv s₁ ++ d₁ :: r₁ = encodeEnv s₂ ++ d₂ :: r₂) :
    s₁ = s₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil =>
      simp only [encodeEnv, List.map_nil, List.flatten_nil, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons p₂ s₂ =>
      simp only [encodeEnv, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, List.append_assoc, List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₁.1 h.1)
  | cons p₁ s₁ ih =>
    cases s₂ with
    | nil =>
      simp only [encodeEnv, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, List.append_assoc, List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₂.1 h.1.symm)
    | cons p₂ s₂ =>
      simp only [encodeEnv, List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
        List.cons.injEq] at h
      obtain ⟨hx, _, hrest1⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
      have hhd (s : List (ℕ × Fin m)) (d : HdrTok) (hd : d ≠ .uOne) (r : List HdrTok) :
          ∃ d' rest, d' ≠ .uOne ∧ encodeEnv s ++ d :: r = d' :: rest := by
        cases s with
        | nil => exact ⟨d, r, hd, by simp [encodeEnv]⟩
        | cons _ _ =>
          exact ⟨.bindTok, _, by decide, by
            simp only [encodeEnv, List.map_cons, List.flatten_cons, List.cons_append]; rfl⟩
      obtain ⟨d₁', t₁', hd₁', ht₁'⟩ := hhd s₁ d₁ hd₁.2 r₁
      obtain ⟨d₂', t₂', hd₂', ht₂'⟩ := hhd s₂ d₂ hd₂.2 r₂
      change encodeUnary p₁.2.val ++ (encodeEnv s₁ ++ d₁ :: r₁) =
        encodeUnary p₂.2.val ++ (encodeEnv s₂ ++ d₂ :: r₂) at hrest1
      rw [ht₁', ht₂'] at hrest1
      obtain ⟨ha, hdd, hrest2⟩ := encodeUnary_delim_inj hd₁' hd₂' hrest1
      have hrest2' : encodeEnv s₁ ++ d₁ :: r₁ = encodeEnv s₂ ++ d₂ :: r₂ := by
        rw [ht₁', ht₂', hdd, hrest2]
      obtain ⟨hs, hdEq, hrEq⟩ := ih hrest2'
      have hp : p₁ = p₂ := Prod.ext hx (Fin.ext ha)
      exact ⟨by subst hp; subst hs; rfl, hdEq, hrEq⟩

/-- `encodeMCInput` is injective in all five components `(τ, m, φ, s, π)` (modulo `HEq` across
dependent types). -/
theorem encodeMCInput_injective {K : Type u} [Semiring K] [Nontrivial K] {O : Set RelOp}
    {τ₁ τ₂ : RelVocab} {m₁ m₂ : ℕ} {φ₁ : FOFormula τ₁ O} {φ₂ : FOFormula τ₂ O}
    {s₁ : List (ℕ × Fin m₁)} {s₂ : List (ℕ × Fin m₂)}
    {π₁ : KInterp τ₁ (Fin m₁) K} {π₂ : KInterp τ₂ (Fin m₂) K}
    (h : encodeMCInput τ₁ φ₁ s₁ π₁ = encodeMCInput τ₂ φ₂ s₂ π₂) :
    τ₁ = τ₂ ∧ m₁ = m₂ ∧ HEq φ₁ φ₂ ∧ HEq s₁ s₂ ∧
      encodeInterpFin τ₁ π₁ = encodeInterpFin τ₂ π₂ := by
  obtain ⟨hhdr, hpi⟩ := encodeToks_prefix_eq
    (encodeHdrBody_no_endHdr τ₁ m₁ φ₁ s₁) (encodeHdrBody_no_endHdr τ₂ m₂ φ₂ s₂) h
  simp only [encodeHdrBody, List.append_assoc, List.cons_append, List.cons.injEq] at hhdr
  obtain ⟨hm, _, hrest1⟩ := encodeUnary_delim_inj (by decide) (by decide) hhdr.2
  subst hm
  obtain ⟨hτ, _, hrest2⟩ := encodeVocab_prefix_free ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    hrest1
  subst hτ
  obtain ⟨hs, _, hrest3⟩ := encodeEnv_prefix_free ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    hrest2
  subst hs
  have hφ : φ₁ = φ₂ := by
    have h' : encodeFormula φ₁ ++ [] = encodeFormula φ₂ ++ [] := by simpa using hrest3
    exact (encodeFormula_prefix_free h').1
  subst hφ
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, hpi⟩

/-- `encodeFixedMCInput` is injective in `(m, s, enc(π))` for fixed `τ`. -/
theorem encodeFixedMCInput_injective {K : Type u} [Semiring K] [Nontrivial K] (τ : RelVocab)
    {m₁ m₂ : ℕ} {s₁ : List (ℕ × Fin m₁)} {s₂ : List (ℕ × Fin m₂)}
    {π₁ : KInterp τ (Fin m₁) K} {π₂ : KInterp τ (Fin m₂) K}
    (h : encodeFixedMCInput τ s₁ π₁ = encodeFixedMCInput τ s₂ π₂) :
    m₁ = m₂ ∧ HEq s₁ s₂ ∧ encodeInterpFin τ π₁ = encodeInterpFin τ π₂ := by
  obtain ⟨hhdr, hpi⟩ := encodeToks_prefix_eq
    (encodeFixedHdrBody_no_endHdr m₁ s₁) (encodeFixedHdrBody_no_endHdr m₂ s₂) h
  simp only [encodeFixedHdrBody, List.cons_append, List.cons.injEq] at hhdr
  obtain ⟨hm, _, hrest1⟩ := encodeUnary_delim_inj (by decide) (by decide) hhdr.2
  subst hm
  have hs : s₁ = s₂ := by
    have h' : encodeEnv s₁ ++ [.endHdr] = encodeEnv s₂ ++ [.endHdr] := by
      simpa using congrArg (· ++ [.endHdr]) hrest1
    exact (encodeEnv_prefix_free ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ h').1
  subst hs
  exact ⟨rfl, HEq.rfl, hpi⟩

/-- `encodeInterpFin` is injective in `π` for nonempty domains (`0 < m`). -/
theorem encodeInterpFin_injective (τ : RelVocab) {m : ℕ} (hm : 0 < m) {K : Type u}
    {π₁ π₂ : KInterp τ (Fin m) K} (h : encodeInterpFin τ π₁ = encodeInterpFin τ π₂) :
    π₁ = π₂ := by
  funext l
  have h1 := getElem_encodeInterpFin_literalIndex τ hm π₁ l
  have h2 := getElem_encodeInterpFin_literalIndex τ hm π₂ l
  rw [← h1, ← h2]
  simp only [h]

/-- Reconstruct a `K`-interpretation from a raw `pi : List K` of length `encLength τ m` (`0 < m`).
-/
def decodeInterp (τ : RelVocab) {m : ℕ} (hm : 0 < m) {K : Type u} (pi : List K)
    (hlen : pi.length = encLength τ m) : KInterp τ (Fin m) K :=
  fun l => pi[literalIndex τ m l]'(by rw [hlen]; exact literalIndex_lt_encLength τ hm l)

/-- A raw `pi : List K` of length `encLength τ m` (`0 < m`) equals `encodeInterpFin τ π` whenever
every arity-0 relation's positive and negative `m`-blocks are constant. -/
theorem encodeInterpFin_decodeInterp (τ : RelVocab) {m : ℕ} (hm : 0 < m) {K : Type u}
    (pi : List K) (hlen : pi.length = encLength τ m)
    (hconst : ∀ (R : Fin τ.numRels) (h0 : τ.arity R = 0),
      have hrel : relOffset τ m R + m * 2 ≤ encLength τ m := by
        simpa [h0] using relOffset_add_block_le_encLength τ m R
      (∀ (j : ℕ) (hj : j < m),
        pi[relOffset τ m R + j]'(by omega) = pi[relOffset τ m R]'(by omega)) ∧
      (∀ (j : ℕ) (hj : j < m),
        pi[relOffset τ m R + m + j]'(by omega) = pi[relOffset τ m R + m]'(by omega))) :
    encodeInterpFin τ (decodeInterp τ hm pi hlen) = pi := by
  let π := decodeInterp τ hm pi hlen
  refine List.ext_getElem (by rw [encodeInterpFin_length, hlen]) fun idx h1 h2 => ?_
  have hidx_enc : idx < encLength τ m := by rwa [encodeInterpFin_length] at h1
  have hexR : ∃ R : Fin τ.numRels,
      relOffset τ m R ≤ idx ∧ idx < relOffset τ m R + m ^ max (τ.arity R) 1 * 2 := by
    have haux : ∀ (N : ℕ) (f : Fin N → ℕ) (k : ℕ), k < ∑ R : Fin N, f R →
        ∃ R : Fin N, (∑ S : Fin N, if S < R then f S else 0) ≤ k ∧
          k < (∑ S : Fin N, if S < R then f S else 0) + f R := by
      intro N
      induction N with
      | zero => intro _ k hk; simp at hk
      | succ N ih =>
        intro f k hk
        rw [Fin.sum_univ_succ] at hk
        by_cases hlt0 : k < f 0
        · refine ⟨0, ?_, ?_⟩
          · have h0 : (∑ S : Fin (N + 1), if S < (0 : Fin (N + 1)) then f S else 0) = 0 :=
              Finset.sum_eq_zero fun S _ => by simp
            omega
          · have h0 : (∑ S : Fin (N + 1), if S < (0 : Fin (N + 1)) then f S else 0) = 0 :=
              Finset.sum_eq_zero fun S _ => by simp
            omega
        · obtain ⟨R', hlo, hhi⟩ := ih (fun S => f S.succ) (k - f 0) (by omega)
          refine ⟨R'.succ, ?_, ?_⟩
          · have hsplit : (∑ S : Fin (N + 1), if S < R'.succ then f S else 0) =
                f 0 + ∑ S : Fin N, if S < R' then f S.succ else 0 := by
              rw [Fin.sum_univ_succ]
              simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]
            omega
          · have hsplit : (∑ S : Fin (N + 1), if S < R'.succ then f S else 0) =
                f 0 + ∑ S : Fin N, if S < R' then f S.succ else 0 := by
              rw [Fin.sum_univ_succ]
              simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]
            omega
    rw [encLength_eq_sum] at hidx_enc
    simpa only [relOffset_eq_sum] using
      haux τ.numRels (fun R => m ^ max (τ.arity R) 1 * 2) idx hidx_enc
  obtain ⟨R, hloR, hhiR⟩ := hexR
  set blk := m ^ max (τ.arity R) 1
  set off := idx - relOffset τ m R
  have hoff_lt : off < blk * 2 := by omega
  by_cases h0 : τ.arity R = 0
  · have hblk : blk = m := by simp [blk, h0]
    have hfl := encodeInterpFin_eq_flatten τ π
    have hgetRel := getElem_flatten_ofFn (fun S => encodeRel τ π S) R off (by
      rw [encodeRel_length]; exact hoff_lt)
    have hsumEq : (∑ S : Fin τ.numRels, if S < R then (encodeRel τ π S).length else 0) + off =
        idx := by
      have h1' : (∑ S : Fin τ.numRels, if S < R then (encodeRel τ π S).length else 0) =
          relOffset τ m R := by
        rw [relOffset_eq_sum]
        exact Finset.sum_congr rfl fun S _ => by simp [encodeRel_length]
      rw [h1']; omega
    have hlhs : (encodeInterpFin τ π)[idx]'h1 = (encodeRel τ π R)[off]'(by
        rw [encodeRel_length]; exact hoff_lt) := by
      simp only [hfl]
      refine Eq.trans ?_ hgetRel
      congr 1; exact hsumEq.symm
    rw [hlhs]
    have hrelEq := encodeRel_eq_of_zero τ π R h0
    have hgetEq : (encodeRel τ π R)[off]'(by rw [encodeRel_length]; exact hoff_lt) =
        (List.replicate m (π ⟨R, true, fun i => Fin.elim0 (h0 ▸ i)⟩) ++
          List.replicate m (π ⟨R, false, fun i => Fin.elim0 (h0 ▸ i)⟩))[off]'(by
            simp [hblk] at hoff_lt ⊢; omega) := by
      simp only [hrelEq]
    rw [hgetEq]
    by_cases hpos : off < m
    · rw [List.getElem_append_left (by simp [hpos]), List.getElem_replicate]
      dsimp only [π, decodeInterp]
      have hli : literalIndex τ m ⟨R, true, fun i => Fin.elim0 (h0 ▸ i)⟩ = relOffset τ m R := by
        rw [literalIndex_eq_of_zero τ m _ h0]; simp
      have hc := (hconst R h0).1 off hpos
      have hidxEq : relOffset τ m R + off = idx := by omega
      calc
        pi[literalIndex τ m ⟨R, true, fun i => Fin.elim0 (h0 ▸ i)⟩]'(by
            rw [hlen]; exact literalIndex_lt_encLength τ hm _)
          = pi[relOffset τ m R]'(by
              have := relOffset_add_block_le_encLength τ m R; simp [h0] at this; omega) := by
            congr 1
        _ = pi[relOffset τ m R + off]'(by
              have := relOffset_add_block_le_encLength τ m R; simp [h0] at this; omega) := hc.symm
        _ = pi[idx]'h2 := by congr 1
    · have hneg : off - m < m := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_replicate]
      dsimp only [π, decodeInterp]
      have hli : literalIndex τ m ⟨R, false, fun i => Fin.elim0 (h0 ▸ i)⟩ =
          relOffset τ m R + m := by
        rw [literalIndex_eq_of_zero τ m _ h0]; simp
      have hc := (hconst R h0).2 (off - m) hneg
      have hidxEq : relOffset τ m R + m + (off - m) = idx := by omega
      calc
        pi[literalIndex τ m ⟨R, false, fun i => Fin.elim0 (h0 ▸ i)⟩]'(by
            rw [hlen]; exact literalIndex_lt_encLength τ hm _)
          = pi[relOffset τ m R + m]'(by
              have := relOffset_add_block_le_encLength τ m R; simp [h0] at this; omega) := by
            congr 1
        _ = pi[relOffset τ m R + m + (off - m)]'(by
              have := relOffset_add_block_le_encLength τ m R; simp [h0] at this; omega) := hc.symm
        _ = pi[idx]'h2 := by congr 1
  · have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (by omega)
    have hblk : blk = m ^ τ.arity R := by simp [blk, hmax]
    by_cases hpos : off < blk
    · let args : Fin (τ.arity R) → Fin m := finPowEquiv m (τ.arity R) ⟨off, by omega⟩
      let l : Literal τ (Fin m) := ⟨R, true, args⟩
      have hlIdx : literalIndex τ m l = idx := by
        rw [literalIndex_eq_of_ne_zero τ m l h0]
        simp only [l, ↓reduceIte, add_zero, args, Equiv.symm_apply_apply]
        omega
      have hg := getElem_encodeInterpFin_literalIndex τ hm π l
      have hlhs : (encodeInterpFin τ π)[idx]'h1 = π l := by
        refine Eq.trans ?_ hg
        congr 1; exact hlIdx.symm
      rw [hlhs]
      dsimp only [π, decodeInterp]
      congr 1
    · let args : Fin (τ.arity R) → Fin m := finPowEquiv m (τ.arity R) ⟨off - blk, by omega⟩
      let l : Literal τ (Fin m) := ⟨R, false, args⟩
      have hlIdx : literalIndex τ m l = idx := by
        rw [literalIndex_eq_of_ne_zero τ m l h0]
        simp only [l, Bool.false_eq_true, ↓reduceIte, args, Equiv.symm_apply_apply]
        omega
      have hg := getElem_encodeInterpFin_literalIndex τ hm π l
      have hlhs : (encodeInterpFin τ π)[idx]'h1 = π l := by
        refine Eq.trans ?_ hg
        congr 1; exact hlIdx.symm
      rw [hlhs]
      dsimp only [π, decodeInterp]
      congr 1

/-! ### Decision Problems `FOKMC` and `FOKMC_φ` (`main.tex:1178-1180`) -/

/-- The combined semiring first-order model checking problem `FOKMC(O)` (`main.tex:1178`):
encoded tuples `(τ, m, φ, s, π)` (with nonempty domain `0 < m`) such that `⟦φ⟧_{π, s} ≠ 0`. -/
@[expose] def FOKMC (K : Type u) [CommSemiring K] (bo : BranchOrder K) (O : Set RelOp) :
    Set (List K) :=
  { xs | ∃ (τ : RelVocab) (m : ℕ) (_ : 0 < m) (φ : FOFormula τ O) (s : List (ℕ × Fin m))
      (π : KInterp τ (Fin m) K),
    xs = encodeMCInput τ φ s π ∧ evalFOPartial bo π s φ ≠ 0 }

/-- The fixed-formula (data-complexity) model checking problem `FOKMC_φ` (`main.tex:1180`):
encoded tuples `(m, s, π)` (with nonempty domain `0 < m`) for fixed `τ` and `φ : FOFormula τ O`
such that `⟦φ⟧_{π, s} ≠ 0`. -/
@[expose] def FOKMCFixed (K : Type u) [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) : Set (List K) :=
  { xs | ∃ (m : ℕ) (_ : 0 < m) (s : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K),
    xs = encodeFixedMCInput τ s π ∧ evalFOPartial bo π s φ ≠ 0 }

/-! ### Length and Complexity Bounds Backing Section 3 -/

/-- Every `FO(O)` formula has at least one more AST node than quantifiers (`q + 1 ≤ |φ|`). -/
theorem quantCount_add_one_le_size {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    φ.quantCount + 1 ≤ φ.size :=
  φ.quantCount_add_one_le_size

theorem size_le_encodeFormula_length {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    φ.size ≤ (encodeFormula φ).length := by
  induction φ with
  | eqVar _ _ => simp [encodeFormula]
  | neqVar _ _ => simp [encodeFormula]
  | relAtom _ _ => simp [encodeFormula]
  | negRelAtom _ _ => simp [encodeFormula]
  | and _ _ ih1 ih2 => simp [encodeFormula]; omega
  | or _ _ ih1 ih2 => simp [encodeFormula]; omega
  | exists_ _ _ ih => simp [encodeFormula]; omega
  | forall_ _ _ ih => simp [encodeFormula]; omega
  | cmp _ _ _ _ ih1 ih2 => simp [encodeFormula]; omega

theorem m_le_encodeMCInput_length {K : Type u} [Semiring K] (τ : RelVocab) {m : ℕ}
    {O : Set RelOp} (φ : FOFormula τ O) (s : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K) :
    m ≤ (encodeMCInput τ φ s π).length := by
  simp only [encodeMCInput, encodeHdrBody, List.length_append, encodeToks_length, List.length_cons,
    encodeUnary_length]
  omega

theorem size_le_encodeMCInput_length {K : Type u} [Semiring K] (τ : RelVocab) {m : ℕ}
    {O : Set RelOp} (φ : FOFormula τ O) (s : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K) :
    φ.size ≤ (encodeMCInput τ φ s π).length := by
  have h1 := size_le_encodeFormula_length φ
  simp only [encodeMCInput, encodeHdrBody, List.length_append, encodeToks_length, List.length_cons]
  omega

theorem encLength_le_encodeMCInput_length {K : Type u} [Semiring K] (τ : RelVocab) {m : ℕ}
    {O : Set RelOp} (φ : FOFormula τ O) (s : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K) :
    encLength τ m ≤ (encodeMCInput τ φ s π).length := by
  simp only [encodeMCInput, List.length_append, encodeInterpFin_length]
  omega

/-- Key algebraic estimate proving that unary-domain evaluation achieves the paper's exact
`O(n² · |φ| · (max |A| 1)^{|φ|})` bound (`main.tex:1190`). -/
theorem evalTime_le_paperBound {n m q s : ℕ} (hq1 : q + 1 ≤ s) (hqn : q ≤ n) :
    (n + 1) * (n + q * m + 1) * s * (max m 1) ^ q ≤
      2 * (n + 1) ^ 2 * s * (max m 1) ^ s := by
  set M := max m 1
  have hM1 : 1 ≤ M := le_max_right m 1
  have hmM : m ≤ M := le_max_left m 1
  have hpow1 : M ^ q ≤ M ^ s := Nat.pow_le_pow_right hM1 (by omega)
  have hpow2 : M ^ (q + 1) ≤ M ^ s := Nat.pow_le_pow_right hM1 hq1
  have hterm1 : (n + 1) * (n + 1) * s * M ^ q ≤ (n + 1) ^ 2 * s * M ^ s := by
    rw [sq]
    exact Nat.mul_le_mul_left ((n + 1) * (n + 1) * s) hpow1
  have hterm2 : (n + 1) * (q * m) * s * M ^ q ≤ (n + 1) ^ 2 * s * M ^ s := by
    calc
      (n + 1) * (q * m) * s * M ^ q
        = (n + 1) * q * s * (M ^ q * m) := by ring
      _ ≤ (n + 1) * (n + 1) * s * (M ^ q * M) := by
          gcongr
          omega
      _ = (n + 1) ^ 2 * s * M ^ (q + 1) := by rw [sq, pow_succ]
      _ ≤ (n + 1) ^ 2 * s * M ^ s := Nat.mul_le_mul_left _ hpow2
  have hsplit : (n + 1) * (n + q * m + 1) * s * M ^ q =
      (n + 1) * (n + 1) * s * M ^ q + (n + 1) * (q * m) * s * M ^ q := by ring
  rw [hsplit]
  calc
    (n + 1) * (n + 1) * s * M ^ q + (n + 1) * (q * m) * s * M ^ q
      ≤ (n + 1) ^ 2 * s * M ^ s + (n + 1) ^ 2 * s * M ^ s := Nat.add_le_add hterm1 hterm2
    _ = 2 * (n + 1) ^ 2 * s * M ^ s := by ring

/-- Exact Horner-rule recurrence for `((finPowEquiv m k).symm args).val`, matching the unary
accumulator loop used by Algorithm 1's `literalIndex` subroutine. -/
def tupleHorner (m : ℕ) : ∀ {k : ℕ}, (Fin k → Fin m) → ℕ
  | 0, _ => 0
  | _ + 1, args => tupleHorner m (Fin.init args) * m + (args (Fin.last _)).val

theorem tupleHorner_eq_finPowEquiv_symm (m : ℕ) {k : ℕ} (args : Fin k → Fin m) :
    tupleHorner m args = ((finPowEquiv m k).symm args).val := by
  induction k with
  | zero =>
    have h0 : ((finPowEquiv m 0).symm args).val < 1 := by simp
    simp only [tupleHorner]
    omega
  | succ k ih =>
    rw [tupleHorner, ih (Fin.init args), finPowEquiv_symm_succ_val]

end Papers.arxiv_2502_12939
