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

public import Papers.arxiv_2507_15733.FinTPDS
import Mathlib.Tactic.Linarith

/-!
# Computable First-Order Syntax, Semantics, and Effective `L-reduction`

This module defines the concrete computable first-order syntax (`TraceFOTerm`, `TraceFOFormula`,
`ConfFOTerm`, `ConfFOFormula`, and `ConfExtraMode`) for `𝒮(𝒫)` and `ConfGraph(𝒫)`, proves 1:1
semantic equivalence and surjectivity against Mathlib's `FirstOrder.Language.BoundedFormula`
(`traceStructLang` and `confGraphLang`), and establishes the computable `L-reduction` translation
`translateConfFOFormula` (covering both Theorem `T-main` and the Section 5 Remark).
-/

public section

namespace Papers.arxiv_2507_15733

/-! ### Computable First-Order Syntax for `𝒮(𝒫)` -/

/-- First-order term in the trace structure `𝒮(𝒫)`: a variable `xᵢ` or a constant trace given by a
word `w` of letter indices. -/
inductive TraceFOTerm where
  /-- Bound variable index `i`. -/
  | var (idx : ℕ)
  /-- Constant trace `[w]` represented by numeric letter indices `w`. -/
  | const (word : List ℕ)
  deriving DecidableEq

/-- Computable boolean well-formedness check for `TraceFOTerm`. -/
@[expose] def TraceFOTerm.isValid (S n : ℕ) : TraceFOTerm → Bool
  | .var i => decide (i < n)
  | .const w => w.all fun a => decide (a < S)

/-- Well-formedness of a `TraceFOTerm` with alphabet size `S` and `n` bound variables. -/
@[expose] def TraceFOTerm.Valid (S n : ℕ) : TraceFOTerm → Prop
  | .var i => i < n
  | .const w => ∀ a ∈ w, a < S

theorem TraceFOTerm.valid_iff_isValid (S n : ℕ) (t : TraceFOTerm) :
    t.Valid S n ↔ t.isValid S n = true := by
  cases t <;> simp [Valid, isValid]

instance TraceFOTerm.instDecidableValid (S n : ℕ) (t : TraceFOTerm) :
    Decidable (t.Valid S n) :=
  decidable_of_iff (t.isValid S n = true) (t.valid_iff_isValid S n).symm

/-- Evaluate a `TraceFOTerm` under variable assignment `xs : Fin n → 𝕄`. -/
@[expose] def TraceFOTerm.eval (P : FinTPDS) {n : ℕ}
    (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    TraceFOTerm → P.toDependenceAlphabet.TraceMonoid
  | .var i => if h : i < n then xs ⟨i, h⟩ else 1
  | .const w =>
    match FinTPDS.liftWord P.numAlpha w with
    | some w' => P.toDependenceAlphabet.toTrace w'
    | none => 1

theorem TraceFOTerm.eval_var (P : FinTPDS) {n : ℕ}
    (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) (i : ℕ) :
    (TraceFOTerm.var i).eval P xs = if h : i < n then xs ⟨i, h⟩ else 1 := rfl

theorem TraceFOTerm.eval_const (P : FinTPDS) {n : ℕ}
    (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) (w : List ℕ) :
    (TraceFOTerm.const w).eval P xs =
      match FinTPDS.liftWord P.numAlpha w with
      | some w' => P.toDependenceAlphabet.toTrace w'
      | none => 1 := rfl

/-- First-order formula over `𝒮(𝒫)`, optionally extended with indexed extra relations `extra id`. -/
inductive TraceFOFormula where
  /-- Falsum `⊥`. -/
  | falsum
  /-- Equality `t₁ = t₂`. -/
  | equal (t₁ t₂ : TraceFOTerm)
  /-- One-step relation `step_{p,q}(t₁, t₂)`. -/
  | step (p q : ℕ) (t₁ t₂ : TraceFOTerm)
  /-- Reachability relation `reach_{p,q}(t₁, t₂)`. -/
  | reach (p q : ℕ) (t₁ t₂ : TraceFOTerm)
  /-- Optional extra `k`-ary relation `ℛ_{id}(args)` (for Section 5 Remark). -/
  | extra (id : ℕ) (args : List TraceFOTerm)
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : TraceFOFormula)
  /-- Universal quantification `∀ x, φ`. -/
  | all (φ : TraceFOFormula)
  deriving DecidableEq

/-- Boolean truth `⊤ = ⊥ → ⊥`. -/
@[expose] def TraceFOFormula.top : TraceFOFormula := .imp .falsum .falsum

/-- Negation `¬ φ = φ → ⊥`. -/
@[expose] def TraceFOFormula.not (φ : TraceFOFormula) : TraceFOFormula := .imp φ .falsum

/-- Conjunction `φ ∧ ψ`. -/
@[expose] def TraceFOFormula.and (φ ψ : TraceFOFormula) : TraceFOFormula := (φ.imp ψ.not).not

/-- Computable boolean well-formedness check for `TraceFOFormula`. -/
@[expose] def TraceFOFormula.isValid (NQ S : ℕ) (extraArities : List ℕ) : ℕ → TraceFOFormula → Bool
  | _, .falsum => true
  | n, .equal t₁ t₂ => t₁.isValid S n && t₂.isValid S n
  | n, .step p q t₁ t₂ => decide (p < NQ) && decide (q < NQ) && t₁.isValid S n && t₂.isValid S n
  | n, .reach p q t₁ t₂ => decide (p < NQ) && decide (q < NQ) && t₁.isValid S n && t₂.isValid S n
  | n, .extra id args =>
    match extraArities[id]? with
    | none => false
    | some k => decide (args.length = k) && args.all (TraceFOTerm.isValid S n)
  | n, .imp φ ψ => φ.isValid NQ S extraArities n && ψ.isValid NQ S extraArities n
  | n, .all φ => φ.isValid NQ S extraArities (n + 1)

theorem TraceFOFormula.isValid_falsum (NQ S : ℕ) (ea : List ℕ) (n : ℕ) :
    TraceFOFormula.falsum.isValid NQ S ea n = true := rfl

theorem TraceFOFormula.isValid_equal (NQ S : ℕ) (ea : List ℕ) (n : ℕ) (t₁ t₂ : TraceFOTerm) :
    (TraceFOFormula.equal t₁ t₂).isValid NQ S ea n = (t₁.isValid S n && t₂.isValid S n) := rfl

theorem TraceFOFormula.isValid_step (NQ S : ℕ) (ea : List ℕ) (n p q : ℕ) (t₁ t₂ : TraceFOTerm) :
    (TraceFOFormula.step p q t₁ t₂).isValid NQ S ea n =
      (decide (p < NQ) && decide (q < NQ) && t₁.isValid S n && t₂.isValid S n) := rfl

theorem TraceFOFormula.isValid_reach (NQ S : ℕ) (ea : List ℕ) (n p q : ℕ) (t₁ t₂ : TraceFOTerm) :
    (TraceFOFormula.reach p q t₁ t₂).isValid NQ S ea n =
      (decide (p < NQ) && decide (q < NQ) && t₁.isValid S n && t₂.isValid S n) := rfl

theorem TraceFOFormula.isValid_extra (NQ S : ℕ) (ea : List ℕ) (n id : ℕ) (args : List TraceFOTerm) :
    (TraceFOFormula.extra id args).isValid NQ S ea n =
      match ea[id]? with
      | none => false
      | some k => decide (args.length = k) && args.all (TraceFOTerm.isValid S n) := rfl

theorem TraceFOFormula.isValid_imp (NQ S : ℕ) (ea : List ℕ) (n : ℕ) (φ ψ : TraceFOFormula) :
    (TraceFOFormula.imp φ ψ).isValid NQ S ea n =
      (φ.isValid NQ S ea n && ψ.isValid NQ S ea n) := rfl

theorem TraceFOFormula.isValid_all (NQ S : ℕ) (ea : List ℕ) (n : ℕ) (φ : TraceFOFormula) :
    (TraceFOFormula.all φ).isValid NQ S ea n = φ.isValid NQ S ea (n + 1) := rfl

/-- Well-formedness of a `TraceFOFormula`. When `extraArities = []`, no `.extra` atoms are allowed.
-/
@[expose] def TraceFOFormula.Valid (NQ S : ℕ) (extraArities : List ℕ) : ℕ → TraceFOFormula → Prop
  | _, .falsum => True
  | n, .equal t₁ t₂ => t₁.Valid S n ∧ t₂.Valid S n
  | n, .step p q t₁ t₂ => p < NQ ∧ q < NQ ∧ t₁.Valid S n ∧ t₂.Valid S n
  | n, .reach p q t₁ t₂ => p < NQ ∧ q < NQ ∧ t₁.Valid S n ∧ t₂.Valid S n
  | n, .extra id args =>
    ∃ hid : id < extraArities.length, args.length = extraArities[id]'hid ∧
      ∀ t ∈ args, t.Valid S n
  | n, .imp φ ψ => φ.Valid NQ S extraArities n ∧ ψ.Valid NQ S extraArities n
  | n, .all φ => φ.Valid NQ S extraArities (n + 1)

theorem TraceFOFormula.valid_iff_isValid (NQ S : ℕ) (extraArities : List ℕ) :
    ∀ n (φ : TraceFOFormula), φ.Valid NQ S extraArities n ↔ φ.isValid NQ S extraArities n = true
  | _, .falsum => by simp [Valid, isValid]
  | n, .equal t₁ t₂ => by simp [Valid, isValid, TraceFOTerm.valid_iff_isValid]
  | n, .step p q t₁ t₂ => by simp [Valid, isValid, TraceFOTerm.valid_iff_isValid, and_assoc]
  | n, .reach p q t₁ t₂ => by simp [Valid, isValid, TraceFOTerm.valid_iff_isValid, and_assoc]
  | n, .extra id args => by
    simp only [Valid, isValid]
    by_cases hid : id < extraArities.length
    · simp [hid, TraceFOTerm.valid_iff_isValid]
    · simp [hid]
  | n, .imp φ ψ => by
    simp [Valid, isValid, valid_iff_isValid NQ S extraArities n φ,
      valid_iff_isValid NQ S extraArities n ψ]
  | n, .all φ => valid_iff_isValid NQ S extraArities (n + 1) φ

instance TraceFOFormula.instDecidableValid (NQ S : ℕ) (extraArities : List ℕ) (n : ℕ)
    (φ : TraceFOFormula) : Decidable (φ.Valid NQ S extraArities n) :=
  decidable_of_iff (φ.isValid NQ S extraArities n = true)
    (φ.valid_iff_isValid NQ S extraArities n).symm

/-- Tarski semantics of `TraceFOFormula` in `𝒮(𝒫)` extended with `extraRels`. -/
@[expose] def TraceFOFormula.Realize (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) :
    ∀ {n : ℕ}, TraceFOFormula → (Fin n → P.toDependenceAlphabet.TraceMonoid) → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, xs => t₁.eval P xs = t₂.eval P xs
  | _, .step p q t₁ t₂, xs =>
    ∃ hp : p < P.numStates, ∃ hq : q < P.numStates,
      (t₁.eval P xs, t₂.eval P xs) ∈ P.toPushdownSystem.stepRel ⟨p, hp⟩ ⟨q, hq⟩
  | _, .reach p q t₁ t₂, xs =>
    ∃ hp : p < P.numStates, ∃ hq : q < P.numStates,
      (t₁.eval P xs, t₂.eval P xs) ∈ P.toPushdownSystem.reachRel ⟨p, hp⟩ ⟨q, hq⟩
  | _, .extra id args, xs => extraRels id (args.map (TraceFOTerm.eval P xs))
  | _, .imp φ ψ, xs => φ.Realize P extraRels xs → ψ.Realize P extraRels xs
  | _, .all φ, xs => ∀ t : P.toDependenceAlphabet.TraceMonoid,
      φ.Realize P extraRels (Fin.snoc xs t)

theorem TraceFOFormula.realize_falsum (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    TraceFOFormula.falsum.Realize P extraRels xs ↔ False := Iff.rfl

theorem TraceFOFormula.realize_equal (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (t₁ t₂ : TraceFOTerm) (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    (TraceFOFormula.equal t₁ t₂).Realize P extraRels xs ↔ t₁.eval P xs = t₂.eval P xs := Iff.rfl

theorem TraceFOFormula.realize_step (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (p q : ℕ) (t₁ t₂ : TraceFOTerm) (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    (TraceFOFormula.step p q t₁ t₂).Realize P extraRels xs ↔
      ∃ hp : p < P.numStates, ∃ hq : q < P.numStates,
        (t₁.eval P xs, t₂.eval P xs) ∈ P.toPushdownSystem.stepRel ⟨p, hp⟩ ⟨q, hq⟩ := Iff.rfl

theorem TraceFOFormula.realize_reach (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (p q : ℕ) (t₁ t₂ : TraceFOTerm) (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    (TraceFOFormula.reach p q t₁ t₂).Realize P extraRels xs ↔
      ∃ hp : p < P.numStates, ∃ hq : q < P.numStates,
        (t₁.eval P xs, t₂.eval P xs) ∈ P.toPushdownSystem.reachRel ⟨p, hp⟩ ⟨q, hq⟩ := Iff.rfl

theorem TraceFOFormula.realize_extra (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (id : ℕ) (args : List TraceFOTerm) (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    (TraceFOFormula.extra id args).Realize P extraRels xs ↔
      extraRels id (args.map (TraceFOTerm.eval P xs)) := Iff.rfl

theorem TraceFOFormula.realize_imp (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (φ ψ : TraceFOFormula) (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    (TraceFOFormula.imp φ ψ).Realize P extraRels xs ↔
      (φ.Realize P extraRels xs → ψ.Realize P extraRels xs) := Iff.rfl

theorem TraceFOFormula.realize_all (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (φ : TraceFOFormula) (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    (TraceFOFormula.all φ).Realize P extraRels xs ↔
      ∀ t : P.toDependenceAlphabet.TraceMonoid, φ.Realize P extraRels (Fin.snoc xs t) := Iff.rfl

/-- Convert a valid `TraceFOTerm` to a Mathlib `(traceStructLang P.toPushdownSystem).Term`. -/
def TraceFOTerm.toLanguageTerm (P : FinTPDS) {n : ℕ} (t : TraceFOTerm)
    (ht : t.Valid P.numAlpha n) :
    (PushdownSystem.traceStructLang P.toPushdownSystem).Term (Empty ⊕ Fin n) :=
  match t, ht with
  | .var i, hi => .var (.inr ⟨i, hi⟩)
  | .const w, hw =>
    .func (l := 0) (P.toDependenceAlphabet.toTrace (w.attach.map fun ⟨a, ha⟩ => ⟨a, hw a ha⟩))
      Fin.elim0

theorem TraceFOTerm.realize_toLanguageTerm (P : FinTPDS) {n : ℕ} (t : TraceFOTerm)
    (ht : t.Valid P.numAlpha n) (xs : Fin n → P.toPushdownSystem.D.TraceMonoid) :
    (t.toLanguageTerm P ht).realize (Sum.elim Empty.elim xs) = t.eval P xs := by
  cases t with
  | var i =>
    have hi : i < n := ht
    simp [toLanguageTerm, eval, hi]
  | const w =>
    have hw : ∀ a ∈ w, a < P.numAlpha := ht
    have hmap : (w.attach.map fun ⟨a, ha⟩ => (⟨a, hw a ha⟩ : Fin P.numAlpha)).map Fin.val = w := by
      simp [List.map_map, Function.comp_def]
    have hlift : FinTPDS.liftWord P.numAlpha w =
        some (w.attach.map fun ⟨a, ha⟩ => ⟨a, hw a ha⟩) :=
      FinTPDS.liftWord_eq_some_iff.mpr hmap
    simp only [toLanguageTerm, eval, hlift, FirstOrder.Language.Term.realize,
      FirstOrder.Language.Structure.funMap]
    rfl

/-- Convert a valid plain `TraceFOFormula` (`extraArities = []`) to a Mathlib
`(traceStructLang P.toPushdownSystem).BoundedFormula Empty n`. -/
def TraceFOFormula.toBoundedFormula (P : FinTPDS) :
    ∀ {n : ℕ} (φ : TraceFOFormula), φ.Valid P.numStates P.numAlpha [] n →
      (PushdownSystem.traceStructLang P.toPushdownSystem).BoundedFormula Empty n
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, h =>
    .equal (t₁.toLanguageTerm P h.1) (t₂.toLanguageTerm P h.2)
  | _, .step p q t₁ t₂, h =>
    .rel (l := 2) (.step ⟨p, h.1⟩ ⟨q, h.2.1⟩)
      ![t₁.toLanguageTerm P h.2.2.1, t₂.toLanguageTerm P h.2.2.2]
  | _, .reach p q t₁ t₂, h =>
    .rel (l := 2) (.reach ⟨p, h.1⟩ ⟨q, h.2.1⟩)
      ![t₁.toLanguageTerm P h.2.2.1, t₂.toLanguageTerm P h.2.2.2]
  | _, .extra _ _, h => False.elim (Nat.not_lt_zero _ h.1)
  | _, .imp φ ψ, h => .imp (φ.toBoundedFormula P h.1) (ψ.toBoundedFormula P h.2)
  | _, .all φ, h => .all (φ.toBoundedFormula P h)

/-- 1:1 semantic faithfulness between `TraceFOFormula.toBoundedFormula` and
`TraceFOFormula.Realize`. -/
theorem TraceFOFormula.realize_toBoundedFormula (P : FinTPDS) {n : ℕ} (φ : TraceFOFormula)
    (hφ : φ.Valid P.numStates P.numAlpha [] n)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid) :
    (φ.toBoundedFormula P hφ).Realize Empty.elim xs ↔
      φ.Realize P (fun _ _ => False) xs := by
  induction φ generalizing n with
  | falsum => simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
    rcases hφ with ⟨h1, h2⟩
    simp only [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize,
      TraceFOTerm.realize_toLanguageTerm]
    exact Iff.rfl
  | step p q t₁ t₂ =>
    rcases hφ with ⟨hp, hq, h1, h2⟩
    simp only [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize,
      FirstOrder.Language.Structure.RelMap, TraceFOTerm.realize_toLanguageTerm, hp, hq,
      exists_true_left, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Iff.rfl
  | reach p q t₁ t₂ =>
    rcases hφ with ⟨hp, hq, h1, h2⟩
    simp only [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize,
      FirstOrder.Language.Structure.RelMap, TraceFOTerm.realize_toLanguageTerm, hp, hq,
      exists_true_left, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Iff.rfl
  | extra id args =>
    exact absurd hφ.1 (Nat.not_lt_zero _)
  | imp φ ψ ihφ ihψ =>
    rcases hφ with ⟨h1, h2⟩
    simp only [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.realize_imp,
      ihφ h1, ihψ h2]
  | all φ ih =>
    simp only [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.realize_all, ih hφ]
    exact Iff.rfl

/-- Every Mathlib `(traceStructLang P.toPushdownSystem).BoundedFormula Empty n` is represented by
a valid plain `TraceFOFormula`. -/
theorem exists_traceFOFormula_of_boundedFormula (P : FinTPDS) {n : ℕ}
    (ψ : (PushdownSystem.traceStructLang P.toPushdownSystem).BoundedFormula Empty n) :
    ∃ (φ : TraceFOFormula) (hφ : φ.Valid P.numStates P.numAlpha [] n),
      ∀ xs : Fin n → P.toPushdownSystem.D.TraceMonoid,
        ψ.Realize Empty.elim xs ↔
          (φ.toBoundedFormula P hφ).Realize Empty.elim xs := by
  have hterm : ∀ {m : ℕ}
      (t : (PushdownSystem.traceStructLang P.toPushdownSystem).Term (Empty ⊕ Fin m)),
      ∃ (t' : TraceFOTerm) (ht' : t'.Valid P.numAlpha m),
        ∀ xs : Fin m → P.toPushdownSystem.D.TraceMonoid,
          t.realize (Sum.elim Empty.elim xs) =
            (t'.toLanguageTerm P ht').realize (Sum.elim Empty.elim xs) := by
    intro m t
    cases t with
    | var x =>
      rcases x with e | i
      · exact Empty.elim e
      · exact ⟨.var i.val, i.isLt, fun _ => rfl⟩
    | @func l f ts =>
      cases l with
      | zero =>
        obtain ⟨w, hw⟩ := P.toDependenceAlphabet.exists_toTrace f
        refine ⟨.const (w.map Fin.val), fun a ha => ?_, fun xs => ?_⟩
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact b.isLt
        · have hmap : ((w.map Fin.val).attach.map fun ⟨a, ha⟩ =>
              (⟨a, by obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact b.isLt⟩ : Fin P.numAlpha)) =
              w := by
            apply List.ext_getElem
            · simp
            · intro i hi1 _
              simp
          simp only [TraceFOTerm.toLanguageTerm, FirstOrder.Language.Term.realize,
            FirstOrder.Language.Structure.funMap, hmap]
          exact hw.symm
      | succ _ => exact PEmpty.elim f
  induction ψ with
  | falsum => exact ⟨.falsum, trivial, fun _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨t₁', h1, he1⟩ := hterm t₁
    obtain ⟨t₂', h2, he2⟩ := hterm t₂
    exact ⟨.equal t₁' t₂', ⟨h1, h2⟩, fun xs => by
      simp [TraceFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
        he1 xs, he2 xs]⟩
  | @rel m l r ts =>
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | 2, .step p q =>
      obtain ⟨t₁', h1, he1⟩ := hterm (ts 0)
      obtain ⟨t₂', h2, he2⟩ := hterm (ts 1)
      exact ⟨.step p.val q.val t₁' t₂', ⟨p.isLt, q.isLt, h1, h2⟩, fun xs => by
        simp [TraceFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, he1 xs, he2 xs]⟩
    | 2, .reach p q =>
      obtain ⟨t₁', h1, he1⟩ := hterm (ts 0)
      obtain ⟨t₂', h2, he2⟩ := hterm (ts 1)
      exact ⟨.reach p.val q.val t₁' t₂', ⟨p.isLt, q.isLt, h1, h2⟩, fun xs => by
        simp [TraceFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, he1 xs, he2 xs]⟩
    | _ + 3, r => exact PEmpty.elim r
  | imp φ₁ φ₂ ih1 ih2 =>
    obtain ⟨f1, hf1, h1⟩ := ih1
    obtain ⟨f2, hf2, h2⟩ := ih2
    exact ⟨.imp f1 f2, ⟨hf1, hf2⟩, fun xs => by
      simp [TraceFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.realize_imp,
        h1 xs, h2 xs]⟩
  | all φ ih =>
    obtain ⟨f, hf, h⟩ := ih
    exact ⟨.all f, hf, fun xs => by
      simp [TraceFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.realize_all, h]⟩

/-! ### Computable First-Order Syntax for `ConfGraph(𝒫)` and Effective `L-reduction` -/

/-- First-order term in `ConfGraph(𝒫)`: a variable `xᵢ` or a constant configuration `(p, [w])`. -/
inductive ConfFOTerm where
  /-- Bound variable index `i`. -/
  | var (idx : ℕ)
  /-- Constant configuration `(state, [word])`. -/
  | const (state : ℕ) (word : List ℕ)
  deriving DecidableEq

/-- Computable boolean well-formedness check for `ConfFOTerm`. -/
@[expose] def ConfFOTerm.isValid (NQ S n : ℕ) : ConfFOTerm → Bool
  | .var i => decide (i < n)
  | .const p w => decide (p < NQ) && w.all fun a => decide (a < S)

/-- Well-formedness of a `ConfFOTerm` with `NQ` states, `S` letters, and `n` bound variables. -/
@[expose] def ConfFOTerm.Valid (NQ S n : ℕ) : ConfFOTerm → Prop
  | .var i => i < n
  | .const p w => p < NQ ∧ ∀ a ∈ w, a < S

theorem ConfFOTerm.valid_var (NQ S n i : ℕ) :
    (ConfFOTerm.var i).Valid NQ S n ↔ i < n := Iff.rfl

theorem ConfFOTerm.valid_const (NQ S n p : ℕ) (w : List ℕ) :
    (ConfFOTerm.const p w).Valid NQ S n ↔ p < NQ ∧ ∀ a ∈ w, a < S := Iff.rfl

theorem ConfFOTerm.valid_iff_isValid (NQ S n : ℕ) (t : ConfFOTerm) :
    t.Valid NQ S n ↔ t.isValid NQ S n = true := by
  cases t <;> simp [Valid, isValid]

instance ConfFOTerm.instDecidableValid (NQ S n : ℕ) (t : ConfFOTerm) :
    Decidable (t.Valid NQ S n) :=
  decidable_of_iff (t.isValid NQ S n = true) (t.valid_iff_isValid NQ S n).symm

/-- First-order formula over `ConfGraph(𝒫)`, optionally extended with one extra relation `extra`. -/
inductive ConfFOFormula where
  /-- Falsum `⊥`. -/
  | falsum
  /-- Equality `t₁ = t₂`. -/
  | equal (t₁ t₂ : ConfFOTerm)
  /-- Unary control-state predicate `state_p(t)`. -/
  | state (p : ℕ) (t : ConfFOTerm)
  /-- One-step transition `t₁ ⊢ t₂`. -/
  | step (t₁ t₂ : ConfFOTerm)
  /-- Reachability `t₁ ⊢* t₂`. -/
  | reach (t₁ t₂ : ConfFOTerm)
  /-- Optional extra relation (Section 5 Remark). -/
  | extra (args : List ConfFOTerm)
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : ConfFOFormula)
  /-- Universal quantification `∀ x, φ`. -/
  | all (φ : ConfFOFormula)
  deriving DecidableEq

/-- Computable boolean well-formedness check for `ConfFOFormula`. -/
@[expose] def ConfFOFormula.isValid (NQ S : ℕ) (extraArity : Option ℕ) : ℕ → ConfFOFormula → Bool
  | _, .falsum => true
  | n, .equal t₁ t₂ => t₁.isValid NQ S n && t₂.isValid NQ S n
  | n, .state p t => decide (p < NQ) && t.isValid NQ S n
  | n, .step t₁ t₂ => t₁.isValid NQ S n && t₂.isValid NQ S n
  | n, .reach t₁ t₂ => t₁.isValid NQ S n && t₂.isValid NQ S n
  | n, .extra args =>
    match extraArity with
    | none => false
    | some k => decide (args.length = k) && args.all (ConfFOTerm.isValid NQ S n)
  | n, .imp φ ψ => φ.isValid NQ S extraArity n && ψ.isValid NQ S extraArity n
  | n, .all φ => φ.isValid NQ S extraArity (n + 1)

theorem ConfFOFormula.isValid_falsum (NQ S : ℕ) (ea : Option ℕ) (n : ℕ) :
    ConfFOFormula.falsum.isValid NQ S ea n = true := rfl

theorem ConfFOFormula.isValid_equal (NQ S : ℕ) (ea : Option ℕ) (n : ℕ) (t₁ t₂ : ConfFOTerm) :
    (ConfFOFormula.equal t₁ t₂).isValid NQ S ea n = (t₁.isValid NQ S n && t₂.isValid NQ S n) :=
  rfl

theorem ConfFOFormula.isValid_state (NQ S : ℕ) (ea : Option ℕ) (n p : ℕ) (t : ConfFOTerm) :
    (ConfFOFormula.state p t).isValid NQ S ea n = (decide (p < NQ) && t.isValid NQ S n) := rfl

theorem ConfFOFormula.isValid_step (NQ S : ℕ) (ea : Option ℕ) (n : ℕ) (t₁ t₂ : ConfFOTerm) :
    (ConfFOFormula.step t₁ t₂).isValid NQ S ea n = (t₁.isValid NQ S n && t₂.isValid NQ S n) := rfl

theorem ConfFOFormula.isValid_reach (NQ S : ℕ) (ea : Option ℕ) (n : ℕ) (t₁ t₂ : ConfFOTerm) :
    (ConfFOFormula.reach t₁ t₂).isValid NQ S ea n = (t₁.isValid NQ S n && t₂.isValid NQ S n) :=
  rfl

theorem ConfFOFormula.isValid_extra (NQ S : ℕ) (ea : Option ℕ) (n : ℕ) (args : List ConfFOTerm) :
    (ConfFOFormula.extra args).isValid NQ S ea n =
      match ea with
      | none => false
      | some k => decide (args.length = k) && args.all (ConfFOTerm.isValid NQ S n) := rfl

theorem ConfFOFormula.isValid_imp (NQ S : ℕ) (ea : Option ℕ) (n : ℕ) (φ ψ : ConfFOFormula) :
    (ConfFOFormula.imp φ ψ).isValid NQ S ea n =
      (φ.isValid NQ S ea n && ψ.isValid NQ S ea n) := rfl

theorem ConfFOFormula.isValid_all (NQ S : ℕ) (ea : Option ℕ) (n : ℕ) (φ : ConfFOFormula) :
    (ConfFOFormula.all φ).isValid NQ S ea n = φ.isValid NQ S ea (n + 1) := rfl

/-- Well-formedness of a `ConfFOFormula`. When `extraArity = none`, no `.extra` atoms are allowed.
-/
@[expose] def ConfFOFormula.Valid (NQ S : ℕ) (extraArity : Option ℕ) : ℕ → ConfFOFormula → Prop
  | _, .falsum => True
  | n, .equal t₁ t₂ => t₁.Valid NQ S n ∧ t₂.Valid NQ S n
  | n, .state p t => p < NQ ∧ t.Valid NQ S n
  | n, .step t₁ t₂ => t₁.Valid NQ S n ∧ t₂.Valid NQ S n
  | n, .reach t₁ t₂ => t₁.Valid NQ S n ∧ t₂.Valid NQ S n
  | n, .extra args =>
    match extraArity with
    | none => False
    | some k => args.length = k ∧ ∀ t ∈ args, t.Valid NQ S n
  | n, .imp φ ψ => φ.Valid NQ S extraArity n ∧ ψ.Valid NQ S extraArity n
  | n, .all φ => φ.Valid NQ S extraArity (n + 1)

theorem ConfFOFormula.valid_iff_isValid (NQ S : ℕ) (extraArity : Option ℕ) :
    ∀ n (φ : ConfFOFormula), φ.Valid NQ S extraArity n ↔ φ.isValid NQ S extraArity n = true
  | _, .falsum => by simp [Valid, isValid]
  | n, .equal t₁ t₂ => by simp [Valid, isValid, ConfFOTerm.valid_iff_isValid]
  | n, .state p t => by simp [Valid, isValid, ConfFOTerm.valid_iff_isValid]
  | n, .step t₁ t₂ => by simp [Valid, isValid, ConfFOTerm.valid_iff_isValid]
  | n, .reach t₁ t₂ => by simp [Valid, isValid, ConfFOTerm.valid_iff_isValid]
  | n, .extra args => by
    cases extraArity <;> simp [Valid, isValid, ConfFOTerm.valid_iff_isValid]
  | n, .imp φ ψ => by
    simp [Valid, isValid, valid_iff_isValid NQ S extraArity n φ,
      valid_iff_isValid NQ S extraArity n ψ]
  | n, .all φ => valid_iff_isValid NQ S extraArity (n + 1) φ

instance ConfFOFormula.instDecidableValid (NQ S : ℕ) (extraArity : Option ℕ) (n : ℕ)
    (φ : ConfFOFormula) : Decidable (φ.Valid NQ S extraArity n) :=
  decidable_of_iff (φ.isValid NQ S extraArity n = true)
    (φ.valid_iff_isValid NQ S extraArity n).symm

/-- Convert a valid `ConfFOTerm` to a Mathlib `(confGraphLang P.toPushdownSystem).Term`. -/
@[expose] def ConfFOTerm.toLanguageTerm (P : FinTPDS) {n : ℕ} (t : ConfFOTerm)
    (ht : t.Valid P.numStates P.numAlpha n) :
    (PushdownSystem.confGraphLang P.toPushdownSystem).Term (Empty ⊕ Fin n) :=
  match t, ht with
  | .var i, hi => .var (.inr ⟨i, hi⟩)
  | .const p w, h =>
    .func (l := 0)
      (⟨p, h.1⟩, P.toDependenceAlphabet.toTrace (w.attach.map fun ⟨a, ha⟩ => ⟨a, h.2 a ha⟩))
      Fin.elim0

/-- Tarski semantics of a valid `ConfFOFormula` in `ConfGraph(𝒫)` extended with `extraRel`. -/
@[expose] def ConfFOFormula.Realize (P : FinTPDS) (extraArity : Option ℕ)
    (extraRel : List P.toPushdownSystem.Conf → Prop) :
    ∀ {n : ℕ} (φ : ConfFOFormula), φ.Valid P.numStates P.numAlpha extraArity n →
      (Fin n → P.toPushdownSystem.Conf) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, h, xs =>
    (t₁.toLanguageTerm P h.1).realize (Sum.elim Empty.elim xs) =
      (t₂.toLanguageTerm P h.2).realize (Sum.elim Empty.elim xs)
  | _, .state p t, h, xs =>
    ((t.toLanguageTerm P h.2).realize (Sum.elim Empty.elim xs)).1 = ⟨p, h.1⟩
  | _, .step t₁ t₂, h, xs =>
    P.toPushdownSystem.Step
      ((t₁.toLanguageTerm P h.1).realize (Sum.elim Empty.elim xs))
      ((t₂.toLanguageTerm P h.2).realize (Sum.elim Empty.elim xs))
  | _, .reach t₁ t₂, h, xs =>
    P.toPushdownSystem.Reach
      ((t₁.toLanguageTerm P h.1).realize (Sum.elim Empty.elim xs))
      ((t₂.toLanguageTerm P h.2).realize (Sum.elim Empty.elim xs))
  | _, .extra args, h, xs =>
    match extraArity, h with
    | none, h => False.elim h
    | some _, h =>
      extraRel (args.attach.map fun ⟨t, ht⟩ =>
        (t.toLanguageTerm P (h.2 t ht)).realize (Sum.elim Empty.elim xs))
  | _, .imp φ ψ, h, xs =>
    φ.Realize P extraArity extraRel h.1 xs → ψ.Realize P extraArity extraRel h.2 xs
  | _, .all φ, hφ, xs =>
    ∀ c : P.toPushdownSystem.Conf, φ.Realize P extraArity extraRel hφ (Fin.snoc xs c)

theorem ConfFOTerm.realize_toLanguageTerm_var (P : FinTPDS) {n : ℕ} (i : ℕ)
    (hi : (ConfFOTerm.var i).Valid P.numStates P.numAlpha n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    ((ConfFOTerm.var i).toLanguageTerm P hi).realize (Sum.elim Empty.elim xs) = xs ⟨i, hi⟩ := rfl

theorem ConfFOTerm.realize_toLanguageTerm_const (P : FinTPDS) {n : ℕ} (p : ℕ) (w : List ℕ)
    (h : (ConfFOTerm.const p w).Valid P.numStates P.numAlpha n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    ((ConfFOTerm.const p w).toLanguageTerm P h).realize (Sum.elim Empty.elim xs) =
      (⟨p, h.1⟩, P.toDependenceAlphabet.toTrace (w.attach.map fun ⟨a, ha⟩ => ⟨a, h.2 a ha⟩)) :=
  rfl

theorem ConfFOFormula.realize_falsum (P : FinTPDS) (ea : Option ℕ)
    (er : List P.toPushdownSystem.Conf → Prop) {n : ℕ}
    (h : ConfFOFormula.falsum.Valid P.numStates P.numAlpha ea n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    ConfFOFormula.falsum.Realize P ea er h xs ↔ False := Iff.rfl

theorem ConfFOFormula.realize_state (P : FinTPDS) (ea : Option ℕ)
    (er : List P.toPushdownSystem.Conf → Prop) {n : ℕ} (p : ℕ) (t : ConfFOTerm)
    (h : (ConfFOFormula.state p t).Valid P.numStates P.numAlpha ea n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    (ConfFOFormula.state p t).Realize P ea er h xs ↔
      ((t.toLanguageTerm P h.2).realize (Sum.elim Empty.elim xs)).1 = ⟨p, h.1⟩ := Iff.rfl

theorem ConfFOFormula.realize_reach (P : FinTPDS) (ea : Option ℕ)
    (er : List P.toPushdownSystem.Conf → Prop) {n : ℕ} (t₁ t₂ : ConfFOTerm)
    (h : (ConfFOFormula.reach t₁ t₂).Valid P.numStates P.numAlpha ea n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    (ConfFOFormula.reach t₁ t₂).Realize P ea er h xs ↔
      P.toPushdownSystem.Reach
        ((t₁.toLanguageTerm P h.1).realize (Sum.elim Empty.elim xs))
        ((t₂.toLanguageTerm P h.2).realize (Sum.elim Empty.elim xs)) := Iff.rfl

theorem ConfFOFormula.realize_imp (P : FinTPDS) (ea : Option ℕ)
    (er : List P.toPushdownSystem.Conf → Prop) {n : ℕ} (φ ψ : ConfFOFormula)
    (h : (ConfFOFormula.imp φ ψ).Valid P.numStates P.numAlpha ea n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    (ConfFOFormula.imp φ ψ).Realize P ea er h xs ↔
      (φ.Realize P ea er h.1 xs → ψ.Realize P ea er h.2 xs) := Iff.rfl

theorem ConfFOFormula.realize_all (P : FinTPDS) (ea : Option ℕ)
    (er : List P.toPushdownSystem.Conf → Prop) {n : ℕ} (φ : ConfFOFormula)
    (h : (ConfFOFormula.all φ).Valid P.numStates P.numAlpha ea n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    (ConfFOFormula.all φ).Realize P ea er h xs ↔
      ∀ c : P.toPushdownSystem.Conf, φ.Realize P ea er h (Fin.snoc xs c) := Iff.rfl

/-- Convert a valid plain `ConfFOFormula` (`extraArity = none`) to a Mathlib
`(confGraphLang P.toPushdownSystem).BoundedFormula Empty n`. -/
def ConfFOFormula.toBoundedFormula (P : FinTPDS) :
    ∀ {n : ℕ} (φ : ConfFOFormula), φ.Valid P.numStates P.numAlpha none n →
      (PushdownSystem.confGraphLang P.toPushdownSystem).BoundedFormula Empty n
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, h => .equal (t₁.toLanguageTerm P h.1) (t₂.toLanguageTerm P h.2)
  | _, .state p t, h => .rel (l := 1) ⟨p, h.1⟩ ![t.toLanguageTerm P h.2]
  | _, .step t₁ t₂, h =>
    .rel (l := 2) ⟨.step⟩ ![t₁.toLanguageTerm P h.1, t₂.toLanguageTerm P h.2]
  | _, .reach t₁ t₂, h =>
    .rel (l := 2) ⟨.reach⟩ ![t₁.toLanguageTerm P h.1, t₂.toLanguageTerm P h.2]
  | _, .extra _, h => False.elim h
  | _, .imp φ ψ, h => .imp (φ.toBoundedFormula P h.1) (ψ.toBoundedFormula P h.2)
  | _, .all φ, hφ => .all (φ.toBoundedFormula P hφ)

theorem ConfFOFormula.realize_toBoundedFormula (P : FinTPDS) {n : ℕ} (φ : ConfFOFormula)
    (hφ : φ.Valid P.numStates P.numAlpha none n) (xs : Fin n → P.toPushdownSystem.Conf) :
    (φ.toBoundedFormula P hφ).Realize Empty.elim xs ↔
      φ.Realize P none (fun _ => False) hφ xs := by
  induction φ generalizing n with
  | falsum => simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
    rcases hφ with ⟨h1, h2⟩
    simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize]
  | state p t =>
    rcases hφ with ⟨hp, ht⟩
    simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize,
      FirstOrder.Language.Structure.RelMap]
  | step t₁ t₂ =>
    rcases hφ with ⟨h1, h2⟩
    simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize,
      FirstOrder.Language.Structure.RelMap]
  | reach t₁ t₂ =>
    rcases hφ with ⟨h1, h2⟩
    simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.Realize,
      FirstOrder.Language.Structure.RelMap]
  | extra _ => exact False.elim hφ
  | imp φ ψ ihφ ihψ =>
    rcases hφ with ⟨h1, h2⟩
    simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.realize_imp,
      ihφ h1, ihψ h2]
  | all φ ih =>
    simp [toBoundedFormula, Realize, FirstOrder.Language.BoundedFormula.realize_all, ih hφ]

/-- Every Mathlib `(confGraphLang P.toPushdownSystem).BoundedFormula Empty n` is represented by
a valid plain `ConfFOFormula`. -/
theorem exists_confFOFormula_of_boundedFormula (P : FinTPDS) {n : ℕ}
    (ψ : (PushdownSystem.confGraphLang P.toPushdownSystem).BoundedFormula Empty n) :
    ∃ (φ : ConfFOFormula) (hφ : φ.Valid P.numStates P.numAlpha none n),
      ∀ xs : Fin n → P.toPushdownSystem.Conf,
        ψ.Realize Empty.elim xs ↔
          (φ.toBoundedFormula P hφ).Realize Empty.elim xs := by
  have hterm : ∀ {m : ℕ}
      (t : (PushdownSystem.confGraphLang P.toPushdownSystem).Term (Empty ⊕ Fin m)),
      ∃ (t' : ConfFOTerm) (ht' : t'.Valid P.numStates P.numAlpha m),
        ∀ xs : Fin m → P.toPushdownSystem.Conf,
          t.realize (Sum.elim Empty.elim xs) =
            (t'.toLanguageTerm P ht').realize (Sum.elim Empty.elim xs) := by
    intro m t
    cases t with
    | var x =>
      rcases x with e | i
      · exact Empty.elim e
      · exact ⟨.var i.val, i.isLt, fun _ => rfl⟩
    | @func l f ts =>
      cases l with
      | zero =>
        rcases f with ⟨p, tr⟩
        obtain ⟨w, rfl⟩ := P.toDependenceAlphabet.exists_toTrace tr
        refine ⟨.const p.val (w.map Fin.val), ⟨p.isLt, fun a ha => ?_⟩, fun xs => ?_⟩
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact b.isLt
        · have hmap : ((w.map Fin.val).attach.map fun ⟨a, ha⟩ =>
              (⟨a, by obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact b.isLt⟩ : Fin P.numAlpha)) =
              w := by
            apply List.ext_getElem
            · simp
            · intro i hi1 _
              simp
          simp [ConfFOTerm.toLanguageTerm, FirstOrder.Language.Term.realize,
            FirstOrder.Language.Structure.funMap, hmap]
      | succ _ => exact PEmpty.elim f
  induction ψ with
  | falsum => exact ⟨.falsum, trivial, fun _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨t₁', h1, he1⟩ := hterm t₁
    obtain ⟨t₂', h2, he2⟩ := hterm t₂
    exact ⟨.equal t₁' t₂', ⟨h1, h2⟩, fun xs => by
      simp [ConfFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
        he1 xs, he2 xs]⟩
  | @rel m l r ts =>
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, p =>
      obtain ⟨t', h1, he1⟩ := hterm (ts 0)
      exact ⟨.state p.val t', ⟨p.isLt, h1⟩, fun xs => by
        simp only [ConfFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, Matrix.cons_val_zero, he1 xs]
        rfl⟩
    | 2, ⟨.step⟩ =>
      obtain ⟨t₁', h1, he1⟩ := hterm (ts 0)
      obtain ⟨t₂', h2, he2⟩ := hterm (ts 1)
      exact ⟨.step t₁' t₂', ⟨h1, h2⟩, fun xs => by
        simp [ConfFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, he1 xs, he2 xs]⟩
    | 2, ⟨.reach⟩ =>
      obtain ⟨t₁', h1, he1⟩ := hterm (ts 0)
      obtain ⟨t₂', h2, he2⟩ := hterm (ts 1)
      exact ⟨.reach t₁' t₂', ⟨h1, h2⟩, fun xs => by
        simp [ConfFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, he1 xs, he2 xs]⟩
    | _ + 3, r => exact PEmpty.elim r
  | imp φ₁ φ₂ ih1 ih2 =>
    obtain ⟨f1, hf1, h1⟩ := ih1
    obtain ⟨f2, hf2, h2⟩ := ih2
    exact ⟨.imp f1 f2, ⟨hf1, hf2⟩, fun xs => by
      simp [ConfFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.realize_imp,
        h1 xs, h2 xs]⟩
  | all φ ih =>
    obtain ⟨f, hf, h⟩ := ih
    exact ⟨.all f, hf, fun xs => by
      simp [ConfFOFormula.toBoundedFormula, FirstOrder.Language.BoundedFormula.realize_all, h]⟩

/-- How an optional `.extra` relation on `ConfGraph(𝒫)` translates into `TraceFOFormula`
(covering `T-main` and all cases of the Section 5 Remark). -/
inductive ConfExtraMode where
  /-- No extra relation (plain `ConfGraph(𝒫)`). -/
  | none
  /-- Fixed state tuple `ps = [p₁, ..., p_k]`: `{(p_i, t_i) | (t₁, ..., t_k) ∈ ℛ}` (`id = 0`). -/
  | fixedTuple (ps : List ℕ)
  /-- Unary pushdown property `Q × 𝔏` (independent of control state, `id = 0`). -/
  | anyStateUnary
  /-- Binary relation indexed by control-state pair `(p, q)` (`id = p * NQ + q`). -/
  | statePairRel
  deriving DecidableEq

/-- Control state of a `ConfFOTerm` under state assignment list `qs` for bound variables. -/
@[expose] def ConfFOTerm.stateOf (qs : List ℕ) : ConfFOTerm → ℕ
  | .var i => qs.getD i 0
  | .const p _ => p

/-- Trace projection of a `ConfFOTerm`. -/
@[expose] def ConfFOTerm.toTraceTerm : ConfFOTerm → TraceFOTerm
  | .var i => .var i
  | .const _ w => .const w

theorem ConfFOTerm.toTraceTerm_var (i : ℕ) :
    (ConfFOTerm.var i).toTraceTerm = .var i := rfl

theorem ConfFOTerm.toTraceTerm_const (p : ℕ) (w : List ℕ) :
    (ConfFOTerm.const p w).toTraceTerm = .const w := rfl

/-- Computable translation from `ConfFOFormula` to `TraceFOFormula` (`L-reduction`, extended for
the Section 5 Remark). -/
@[expose] def translateConfFOFormula (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ) :
    ConfFOFormula → TraceFOFormula
  | .falsum => .falsum
  | .equal t₁ t₂ =>
    if t₁.stateOf qs == t₂.stateOf qs then .equal t₁.toTraceTerm t₂.toTraceTerm else .falsum
  | .state p t => if t.stateOf qs == p then .top else .falsum
  | .step t₁ t₂ => .step (t₁.stateOf qs) (t₂.stateOf qs) t₁.toTraceTerm t₂.toTraceTerm
  | .reach t₁ t₂ => .reach (t₁.stateOf qs) (t₂.stateOf qs) t₁.toTraceTerm t₂.toTraceTerm
  | .extra args =>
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
  | .imp φ ψ => .imp (translateConfFOFormula NQ mode qs φ) (translateConfFOFormula NQ mode qs ψ)
  | .all φ =>
    ((List.range NQ).map fun q =>
      TraceFOFormula.all (translateConfFOFormula NQ mode (qs ++ [q]) φ)).foldr
      TraceFOFormula.and TraceFOFormula.top

theorem translateConfFOFormula_falsum (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ) :
    translateConfFOFormula NQ mode qs .falsum = .falsum := rfl

theorem translateConfFOFormula_equal (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ)
    (t₁ t₂ : ConfFOTerm) :
    translateConfFOFormula NQ mode qs (.equal t₁ t₂) =
      if t₁.stateOf qs == t₂.stateOf qs then .equal t₁.toTraceTerm t₂.toTraceTerm else .falsum :=
  rfl

theorem translateConfFOFormula_state (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ)
    (p : ℕ) (t : ConfFOTerm) :
    translateConfFOFormula NQ mode qs (.state p t) =
      if t.stateOf qs == p then .top else .falsum := rfl

theorem translateConfFOFormula_step (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ)
    (t₁ t₂ : ConfFOTerm) :
    translateConfFOFormula NQ mode qs (.step t₁ t₂) =
      .step (t₁.stateOf qs) (t₂.stateOf qs) t₁.toTraceTerm t₂.toTraceTerm := rfl

theorem translateConfFOFormula_reach (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ)
    (t₁ t₂ : ConfFOTerm) :
    translateConfFOFormula NQ mode qs (.reach t₁ t₂) =
      .reach (t₁.stateOf qs) (t₂.stateOf qs) t₁.toTraceTerm t₂.toTraceTerm := rfl

theorem translateConfFOFormula_extra_none (NQ : ℕ) (qs : List ℕ) (args : List ConfFOTerm) :
    translateConfFOFormula NQ .none qs (.extra args) = .falsum := rfl

theorem translateConfFOFormula_extra_fixedTuple (NQ : ℕ) (ps qs : List ℕ) (args : List ConfFOTerm) :
    translateConfFOFormula NQ (.fixedTuple ps) qs (.extra args) =
      if args.map (ConfFOTerm.stateOf qs) == ps then
        .extra 0 (args.map ConfFOTerm.toTraceTerm)
      else .falsum := rfl

theorem translateConfFOFormula_extra_anyStateUnary (NQ : ℕ) (qs : List ℕ) (args : List ConfFOTerm) :
    translateConfFOFormula NQ .anyStateUnary qs (.extra args) =
      .extra 0 (args.map ConfFOTerm.toTraceTerm) := rfl

theorem translateConfFOFormula_extra_statePairRel_nil (NQ : ℕ) (qs : List ℕ) :
    translateConfFOFormula NQ .statePairRel qs (.extra []) = .falsum := rfl

theorem translateConfFOFormula_extra_statePairRel_singleton (NQ : ℕ) (qs : List ℕ)
    (t₁ : ConfFOTerm) :
    translateConfFOFormula NQ .statePairRel qs (.extra [t₁]) = .falsum := rfl

theorem translateConfFOFormula_extra_statePairRel_pair (NQ : ℕ) (qs : List ℕ)
    (t₁ t₂ : ConfFOTerm) :
    translateConfFOFormula NQ .statePairRel qs (.extra [t₁, t₂]) =
      .extra (t₁.stateOf qs * NQ + t₂.stateOf qs) [t₁.toTraceTerm, t₂.toTraceTerm] := rfl

theorem translateConfFOFormula_extra_statePairRel_cons3 (NQ : ℕ) (qs : List ℕ)
    (t₁ t₂ t₃ : ConfFOTerm) (rest : List ConfFOTerm) :
    translateConfFOFormula NQ .statePairRel qs (.extra (t₁ :: t₂ :: t₃ :: rest)) = .falsum := rfl

theorem translateConfFOFormula_imp (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ)
    (φ ψ : ConfFOFormula) :
    translateConfFOFormula NQ mode qs (.imp φ ψ) =
      .imp (translateConfFOFormula NQ mode qs φ) (translateConfFOFormula NQ mode qs ψ) := rfl

theorem translateConfFOFormula_all (NQ : ℕ) (mode : ConfExtraMode) (qs : List ℕ)
    (φ : ConfFOFormula) :
    translateConfFOFormula NQ mode qs (.all φ) =
      ((List.range NQ).map fun q =>
        TraceFOFormula.all (translateConfFOFormula NQ mode (qs ++ [q]) φ)).foldr
        TraceFOFormula.and TraceFOFormula.top := rfl

/-- Extra-arity spec of `ConfExtraMode` on `ConfGraph(𝒫)`. -/
@[expose] def ConfExtraMode.confArity : ConfExtraMode → Option ℕ
  | .none => Option.none
  | .fixedTuple ps => some ps.length
  | .anyStateUnary => some 1
  | .statePairRel => some 2

/-- Extra-arity list of `ConfExtraMode` on `𝒮(𝒫)`. -/
@[expose] def ConfExtraMode.traceArities (NQ : ℕ) : ConfExtraMode → List ℕ
  | .none => []
  | .fixedTuple ps => [ps.length]
  | .anyStateUnary => [1]
  | .statePairRel => List.replicate (NQ * NQ) 2

theorem ConfExtraMode.traceArities_statePairRel (NQ : ℕ) :
    ConfExtraMode.statePairRel.traceArities NQ = List.replicate (NQ * NQ) 2 := rfl

theorem ConfFOTerm.valid_toTraceTerm {NQ S n : ℕ} {t : ConfFOTerm} (ht : t.Valid NQ S n) :
    t.toTraceTerm.Valid S n := by
  cases t with
  | var i => exact ht
  | const p w => exact ht.2

theorem ConfFOTerm.stateOf_lt {NQ S : ℕ} {qs : List ℕ} (hqs : ∀ q ∈ qs, q < NQ)
    {t : ConfFOTerm} (ht : t.Valid NQ S qs.length) :
    t.stateOf qs < NQ := by
  cases t with
  | var i =>
    have hi : i < qs.length := ht
    simp only [stateOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hqs _ (List.getElem_mem hi)
  | const p w => exact ht.1

theorem valid_translateConfFOFormula {NQ S : ℕ} (mode : ConfExtraMode) :
    ∀ {φ : ConfFOFormula} {qs : List ℕ},
      (∀ q ∈ qs, q < NQ) → φ.Valid NQ S mode.confArity qs.length →
      (translateConfFOFormula NQ mode qs φ).Valid NQ S (mode.traceArities NQ) qs.length
  | .falsum, _, _, _ => trivial
  | .equal t₁ t₂, qs, _, ⟨h1, h2⟩ => by
    simp only [translateConfFOFormula]
    split_ifs
    · exact ⟨t₁.valid_toTraceTerm h1, t₂.valid_toTraceTerm h2⟩
    · trivial
  | .state p t, qs, _, _ => by
    simp only [translateConfFOFormula]
    split_ifs <;> trivial
  | .step t₁ t₂, qs, hqs, ⟨h1, h2⟩ =>
    ⟨t₁.stateOf_lt hqs h1, t₂.stateOf_lt hqs h2,
      t₁.valid_toTraceTerm h1, t₂.valid_toTraceTerm h2⟩
  | .reach t₁ t₂, qs, hqs, ⟨h1, h2⟩ =>
    ⟨t₁.stateOf_lt hqs h1, t₂.stateOf_lt hqs h2,
      t₁.valid_toTraceTerm h1, t₂.valid_toTraceTerm h2⟩
  | .extra args, qs, hqs, h => by
    cases mode with
    | none => exact False.elim (by simp [ConfExtraMode.confArity, ConfFOFormula.Valid] at h)
    | fixedTuple ps =>
      rcases h with ⟨hlen, hargs⟩
      simp only [translateConfFOFormula]
      split_ifs
      · refine ⟨by simp [ConfExtraMode.traceArities],
          by simp [ConfExtraMode.traceArities, hlen], ?_⟩
        intro u hu
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        exact t.valid_toTraceTerm (hargs t ht)
      · trivial
    | anyStateUnary =>
      rcases h with ⟨hlen, hargs⟩
      refine ⟨by simp [ConfExtraMode.traceArities], by simp [ConfExtraMode.traceArities, hlen], ?_⟩
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact t.valid_toTraceTerm (hargs t ht)
    | statePairRel =>
      rcases h with ⟨hlen, hargs⟩
      match args, hlen, hargs with
      | [t₁, t₂], _, hargs =>
        have h1 : t₁.Valid NQ S qs.length := hargs t₁ (by simp)
        have h2 : t₂.Valid NQ S qs.length := hargs t₂ (by simp)
        have hs1 : t₁.stateOf qs < NQ := t₁.stateOf_lt hqs h1
        have hs2 : t₂.stateOf qs < NQ := t₂.stateOf_lt hqs h2
        have hlt : t₁.stateOf qs * NQ + t₂.stateOf qs < NQ * NQ := by
          calc t₁.stateOf qs * NQ + t₂.stateOf qs
              < t₁.stateOf qs * NQ + NQ := Nat.add_lt_add_left hs2 _
            _ = (t₁.stateOf qs + 1) * NQ := by rw [Nat.succ_mul]
            _ ≤ NQ * NQ := Nat.mul_le_mul_right NQ hs1
        refine ⟨by simpa [ConfExtraMode.traceArities] using hlt,
          by simp [ConfExtraMode.traceArities], ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact t₁.valid_toTraceTerm h1
        · exact t₂.valid_toTraceTerm h2
  | .imp φ ψ, qs, hqs, ⟨hφ, hψ⟩ =>
    ⟨valid_translateConfFOFormula mode hqs hφ, valid_translateConfFOFormula mode hqs hψ⟩
  | .all φ, qs, hqs, hφ => by
    have hfold : ∀ (l : List TraceFOFormula),
        (∀ ψ ∈ l, ψ.Valid NQ S (mode.traceArities NQ) qs.length) →
        (l.foldr TraceFOFormula.and TraceFOFormula.top).Valid NQ S
          (mode.traceArities NQ) qs.length := by
      intro l hl
      induction l with
      | nil => exact ⟨trivial, trivial⟩
      | cons ψ rest ih =>
        exact ⟨⟨hl ψ List.mem_cons_self, ⟨ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
          trivial⟩⟩, trivial⟩
    apply hfold
    intro ψ hψ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
    have hqlt : q < NQ := List.mem_range.mp hq
    have hqs' : ∀ r ∈ qs ++ [q], r < NQ := by
      intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hqs r hr
      · exact hqlt
    have hlen : (qs ++ [q]).length = qs.length + 1 := by simp
    change (translateConfFOFormula NQ mode (qs ++ [q]) φ).Valid NQ S (mode.traceArities NQ)
      (qs.length + 1)
    exact hlen ▸ valid_translateConfFOFormula mode hqs' (hlen.symm ▸ hφ)

/-- Semantic compatibility between `confExtra` on `ConfGraph(𝒫)` and `traceExtra` on `𝒮(𝒫)` under
`mode : ConfExtraMode`. -/
@[expose] def ConfExtraCompatible (P : FinTPDS) (mode : ConfExtraMode)
    (confExtra : List P.toPushdownSystem.Conf → Prop)
    (traceExtra : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) : Prop :=
  match mode with
  | .none => True
  | .fixedTuple ps =>
    ∀ cs : List P.toPushdownSystem.Conf, cs.length = ps.length →
      (confExtra cs ↔ cs.map (fun c => c.1.val) = ps ∧ traceExtra 0 (cs.map Prod.snd))
  | .anyStateUnary =>
    ∀ c : P.toPushdownSystem.Conf, confExtra [c] ↔ traceExtra 0 [c.2]
  | .statePairRel =>
    ∀ c₁ c₂ : P.toPushdownSystem.Conf,
      confExtra [c₁, c₂] ↔ traceExtra (c₁.1.val * P.numStates + c₂.1.val) [c₁.2, c₂.2]

private theorem realize_foldr_and_trace (P : FinTPDS)
    (extraRels : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop) {n : ℕ}
    (l : List TraceFOFormula) (xs : Fin n → P.toDependenceAlphabet.TraceMonoid) :
    (l.foldr TraceFOFormula.and TraceFOFormula.top).Realize P extraRels xs ↔
      ∀ φ ∈ l, φ.Realize P extraRels xs := by
  induction l with
  | nil => simp [TraceFOFormula.top, TraceFOFormula.Realize]
  | cons φ rest ih =>
    simp only [List.foldr_cons, TraceFOFormula.and, TraceFOFormula.not, TraceFOFormula.Realize,
      List.mem_cons, forall_eq_or_imp, ih]
    tauto

private theorem confTerm_realize_pair (P : FinTPDS) {n : ℕ}
    (qs : List ℕ) (hqs_len : qs.length = n) (hqs : ∀ q ∈ qs, q < P.numStates)
    (xs : Fin n → P.toDependenceAlphabet.TraceMonoid)
    (t : ConfFOTerm) (ht : t.Valid P.numStates P.numAlpha n) :
    (t.toLanguageTerm P ht).realize
        (Sum.elim Empty.elim fun i : Fin n =>
          ((⟨qs[i.val]'(hqs_len.symm ▸ i.isLt), hqs _ (List.getElem_mem _)⟩, xs i) :
            P.toPushdownSystem.Conf)) =
      ((⟨t.stateOf qs, t.stateOf_lt hqs (hqs_len.symm ▸ ht)⟩, t.toTraceTerm.eval P xs) :
        P.toPushdownSystem.Conf) := by
  cases t with
  | var i =>
    have hi : i < n := ht
    have hi' : i < qs.length := hqs_len.symm ▸ hi
    simp [ConfFOTerm.toLanguageTerm, ConfFOTerm.stateOf, ConfFOTerm.toTraceTerm,
      TraceFOTerm.eval, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  | const p w =>
    rcases ht with ⟨hp, hw⟩
    have hmap : (w.attach.map fun ⟨a, ha⟩ => (⟨a, hw a ha⟩ : Fin P.numAlpha)).map Fin.val = w := by
      simp [List.map_map, Function.comp_def]
    have hlift : FinTPDS.liftWord P.numAlpha w =
        some (w.attach.map fun ⟨a, ha⟩ => ⟨a, hw a ha⟩) :=
      FinTPDS.liftWord_eq_some_iff.mpr hmap
    simp [ConfFOTerm.toLanguageTerm, ConfFOTerm.stateOf, ConfFOTerm.toTraceTerm,
      TraceFOTerm.eval, hlift, FirstOrder.Language.Term.realize,
      FirstOrder.Language.Structure.funMap]

private theorem traceFOFormula_realize_reindex (P : FinTPDS)
    (traceExtra : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop)
    (φ : TraceFOFormula) {n m : ℕ} (h : n = m)
    (xs : Fin m → P.toDependenceAlphabet.TraceMonoid) :
    φ.Realize P traceExtra (fun i : Fin n => xs ⟨i.val, h ▸ i.isLt⟩) ↔
      φ.Realize P traceExtra xs := by
  subst h; rfl

private theorem confFOFormula_realize_reindex (P : FinTPDS) (k : Option ℕ)
    (confExtra : List P.toPushdownSystem.Conf → Prop)
    (φ : ConfFOFormula) {n m : ℕ} (h : n = m)
    (hφ : φ.Valid P.numStates P.numAlpha k m)
    (cs : Fin m → P.toPushdownSystem.Conf) :
    φ.Realize P k confExtra hφ cs ↔
      φ.Realize P k confExtra (h.symm ▸ hφ) (fun i : Fin n => cs ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Faithfulness of the computable translation `translateConfFOFormula` (covering `L-reduction` and
all cases of the Section 5 Remark). -/
theorem realize_translateConfFOFormula (P : FinTPDS) (mode : ConfExtraMode)
    (confExtra : List P.toPushdownSystem.Conf → Prop)
    (traceExtra : ℕ → List P.toDependenceAlphabet.TraceMonoid → Prop)
    (hcompat : ConfExtraCompatible P mode confExtra traceExtra) :
    ∀ {φ : ConfFOFormula} {qs : List ℕ} (hqs : ∀ q ∈ qs, q < P.numStates)
      (hφ : φ.Valid P.numStates P.numAlpha mode.confArity qs.length)
      (xs : Fin qs.length → P.toDependenceAlphabet.TraceMonoid),
      φ.Realize P mode.confArity confExtra hφ
          (fun i => (⟨qs[i.val]'i.isLt, hqs _ (List.getElem_mem i.isLt)⟩, xs i)) ↔
        (translateConfFOFormula P.numStates mode qs φ).Realize P traceExtra xs
  | .falsum, _, _, _, _ => by
    simp [ConfFOFormula.Realize, translateConfFOFormula, TraceFOFormula.Realize]
  | .equal t₁ t₂, qs, hqs, ⟨h1, h2⟩, xs => by
    simp only [ConfFOFormula.Realize, translateConfFOFormula, beq_iff_eq]
    rw [confTerm_realize_pair P qs rfl hqs xs t₁ h1, confTerm_realize_pair P qs rfl hqs xs t₂ h2]
    by_cases h : t₁.stateOf qs = t₂.stateOf qs
    · simp only [h, ↓reduceIte, TraceFOFormula.Realize]
      exact ⟨fun heq => congrArg Prod.snd heq, fun ht => Prod.ext (Fin.ext rfl) ht⟩
    · simp only [h, ↓reduceIte, TraceFOFormula.Realize, iff_false]
      intro heq
      exact h (congrArg (fun c : P.toPushdownSystem.Conf => c.1.val) heq)
  | .state p t, qs, hqs, ⟨hp, ht⟩, xs => by
    simp only [ConfFOFormula.Realize, translateConfFOFormula, beq_iff_eq]
    rw [confTerm_realize_pair P qs rfl hqs xs t ht]
    dsimp only
    simp only [Fin.ext_iff]
    by_cases h : t.stateOf qs = p
    · simp [h, TraceFOFormula.top, TraceFOFormula.Realize]
    · simp [h, TraceFOFormula.Realize]
  | .step t₁ t₂, qs, hqs, ⟨h1, h2⟩, xs => by
    simp only [ConfFOFormula.Realize, translateConfFOFormula, TraceFOFormula.Realize]
    rw [confTerm_realize_pair P qs rfl hqs xs t₁ h1, confTerm_realize_pair P qs rfl hqs xs t₂ h2]
    have hs1 := t₁.stateOf_lt hqs h1
    have hs2 := t₂.stateOf_lt hqs h2
    exact ⟨fun h => ⟨hs1, hs2, (PushdownSystem.mem_stepRel _).mpr h⟩,
      fun ⟨_, _, h⟩ => (PushdownSystem.mem_stepRel _).mp h⟩
  | .reach t₁ t₂, qs, hqs, ⟨h1, h2⟩, xs => by
    simp only [ConfFOFormula.Realize, translateConfFOFormula, TraceFOFormula.Realize]
    rw [confTerm_realize_pair P qs rfl hqs xs t₁ h1, confTerm_realize_pair P qs rfl hqs xs t₂ h2]
    have hs1 := t₁.stateOf_lt hqs h1
    have hs2 := t₂.stateOf_lt hqs h2
    exact ⟨fun h => ⟨hs1, hs2, (PushdownSystem.mem_reachRel _).mpr h⟩,
      fun ⟨_, _, h⟩ => (PushdownSystem.mem_reachRel _).mp h⟩
  | .extra args, qs, hqs, h, xs => by
    cases mode with
    | none => exact False.elim (by simp [ConfExtraMode.confArity, ConfFOFormula.Valid] at h)
    | fixedTuple ps =>
      rcases h with ⟨hlen, hargs⟩
      simp only [ConfFOFormula.Realize, translateConfFOFormula, beq_iff_eq]
      let cs : List P.toPushdownSystem.Conf := args.attach.map fun ⟨t, ht⟩ =>
        (t.toLanguageTerm P (hargs t ht)).realize
          (Sum.elim Empty.elim fun i =>
            ((⟨qs[i.val]'i.isLt, hqs _ (List.getElem_mem _)⟩, xs i) : P.toPushdownSystem.Conf))
      have hcs_len : cs.length = ps.length := by simp [cs, hlen]
      have hcs_st : cs.map (fun c => c.1.val) = args.map (ConfFOTerm.stateOf qs) := by
        simp only [cs, List.map_map, Function.comp_def]
        have h1 : (args.attach.map fun x =>
            ((x.1.toLanguageTerm P (hargs x.1 x.2)).realize
              (Sum.elim Empty.elim fun i =>
                ((⟨qs[i.val]'i.isLt, hqs _ (List.getElem_mem _)⟩, xs i) :
                  P.toPushdownSystem.Conf))).1.val) =
            args.attach.map fun x => x.1.stateOf qs := by
          apply List.map_congr_left
          rintro ⟨t, ht⟩ _
          rw [confTerm_realize_pair P qs rfl hqs xs t (hargs t ht)]
        rw [h1, List.map_attach_eq_pmap]
        simp
      let proj : P.toPushdownSystem.Conf → P.toDependenceAlphabet.TraceMonoid := fun c => c.2
      have hcs_tr : cs.map proj = args.map (fun t => t.toTraceTerm.eval P xs) := by
        have h1 : cs.map proj = args.attach.map fun x => x.1.toTraceTerm.eval P xs := by
          dsimp only [cs]
          rw [List.map_map]
          apply List.map_congr_left
          rintro ⟨t, ht⟩ _
          exact congrArg Prod.snd (confTerm_realize_pair P qs rfl hqs xs t (hargs t ht))
        exact h1.trans (by rw [List.map_attach_eq_pmap]; simp)
      change confExtra cs ↔ _
      rw [hcompat cs hcs_len, hcs_st]
      have htr_iff : traceExtra 0 (cs.map proj) ↔
          traceExtra 0 (args.map fun t => t.toTraceTerm.eval P xs) :=
        iff_of_eq (congrArg (traceExtra 0) hcs_tr)
      refine (and_congr_right fun _ => htr_iff).trans ?_
      by_cases hst : args.map (ConfFOTerm.stateOf qs) = ps
      · simp [hst, TraceFOFormula.Realize, List.map_map, Function.comp_def]
      · simp [hst, TraceFOFormula.Realize]
    | anyStateUnary =>
      rcases h with ⟨hlen, hargs⟩
      match args, hlen, hargs with
      | [t], _, hargs =>
        have ht : t.Valid P.numStates P.numAlpha qs.length := hargs t (by simp)
        simp only [ConfFOFormula.Realize, ConfExtraMode.confArity, translateConfFOFormula,
          TraceFOFormula.Realize, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
        rw [confTerm_realize_pair P qs rfl hqs xs t ht, hcompat]
    | statePairRel =>
      rcases h with ⟨hlen, hargs⟩
      match args, hlen, hargs with
      | [t₁, t₂], _, hargs =>
        have h1 : t₁.Valid P.numStates P.numAlpha qs.length := hargs t₁ (by simp)
        have h2 : t₂.Valid P.numStates P.numAlpha qs.length := hargs t₂ (by simp)
        simp only [ConfFOFormula.Realize, ConfExtraMode.confArity, translateConfFOFormula,
          TraceFOFormula.Realize, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
        rw [confTerm_realize_pair P qs rfl hqs xs t₁ h1,
          confTerm_realize_pair P qs rfl hqs xs t₂ h2, hcompat]
  | .imp φ ψ, qs, hqs, ⟨hφ, hψ⟩, xs => by
    simp only [ConfFOFormula.Realize, translateConfFOFormula, TraceFOFormula.Realize]
    rw [realize_translateConfFOFormula P mode confExtra traceExtra hcompat hqs hφ xs,
      realize_translateConfFOFormula P mode confExtra traceExtra hcompat hqs hψ xs]
  | .all φ, qs, hqs, hφ, xs => by
    simp only [ConfFOFormula.Realize, translateConfFOFormula, realize_foldr_and_trace,
      List.mem_map, List.mem_range]
    have hsnoc : ∀ (q : Fin P.numStates) (t : P.toDependenceAlphabet.TraceMonoid),
        Fin.snoc (α := fun _ => P.toPushdownSystem.Conf)
          (fun i : Fin qs.length =>
            (⟨qs[i.val]'i.isLt, hqs _ (List.getElem_mem i.isLt)⟩, xs i)) (q, t) =
          fun i : Fin (qs.length + 1) =>
            ((⟨(qs ++ [q.val])[i.val]'(by simp; omega), by
              have hm := List.getElem_mem (l := qs ++ [q.val]) (n := i.val) (by simp; omega)
              simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with hm | hm
              · exact hqs _ hm
              · rw [hm]; exact q.isLt⟩,
              Fin.snoc (α := fun _ => P.toDependenceAlphabet.TraceMonoid) xs t i) :
                P.toPushdownSystem.Conf) := by
      intro q t
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp [List.getElem_append_left j.isLt]
    have hcast_eq : ∀ (q : Fin P.numStates) (t : P.toDependenceAlphabet.TraceMonoid),
        let qs' := qs ++ [q.val]
        φ.Realize P mode.confArity confExtra hφ
          (Fin.snoc (fun i => (⟨qs[i.val]'i.isLt, hqs _ (List.getElem_mem _)⟩, xs i)) (q, t)) ↔
          (translateConfFOFormula P.numStates mode qs' φ).Realize P traceExtra
            (Fin.snoc xs t) := by
      intro q t
      dsimp only
      have hlen : (qs ++ [q.val]).length = qs.length + 1 := by simp
      have hqs' : ∀ r ∈ qs ++ [q.val], r < P.numStates := by
        intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hqs r hr
        · exact q.isLt
      have hφ' : φ.Valid P.numStates P.numAlpha mode.confArity (qs.length + 1) := hφ
      have hih := realize_translateConfFOFormula P mode confExtra traceExtra hcompat hqs'
        (hlen.symm ▸ hφ')
        (fun i : Fin (qs ++ [q.val]).length =>
          Fin.snoc (n := qs.length) (α := fun _ => P.toDependenceAlphabet.TraceMonoid)
            xs t ⟨i.val, hlen ▸ i.isLt⟩)
      rw [hsnoc q t]
      have hleft :
          φ.Realize P mode.confArity confExtra hφ'
            (fun i => (⟨(qs ++ [q.val])[i.val]'(by have := i.isLt; simp; omega),
              hqs' _ (List.getElem_mem _)⟩,
              Fin.snoc (α := fun _ => P.toDependenceAlphabet.TraceMonoid) xs t i)) ↔
          φ.Realize P mode.confArity confExtra (hlen.symm ▸ hφ')
            (fun i : Fin (qs ++ [q.val]).length =>
              (⟨(qs ++ [q.val])[i.val]'i.isLt, hqs' _ (List.getElem_mem i.isLt)⟩,
                Fin.snoc (n := qs.length) (α := fun _ => P.toDependenceAlphabet.TraceMonoid) xs t
                  ⟨i.val, hlen ▸ i.isLt⟩)) :=
        confFOFormula_realize_reindex P mode.confArity confExtra φ hlen hφ' _
      have hright :
          (translateConfFOFormula P.numStates mode (qs ++ [q.val]) φ).Realize P traceExtra
              (fun i : Fin (qs ++ [q.val]).length =>
                Fin.snoc (n := qs.length) (α := fun _ => P.toDependenceAlphabet.TraceMonoid)
                  xs t ⟨i.val, hlen ▸ i.isLt⟩) ↔
            (translateConfFOFormula P.numStates mode (qs ++ [q.val]) φ).Realize P traceExtra
              (Fin.snoc xs t) :=
        traceFOFormula_realize_reindex P traceExtra _ hlen _
      exact hleft.trans (hih.trans hright)
    constructor
    · rintro h ψ ⟨q, hq, rfl⟩ t
      exact (hcast_eq ⟨q, hq⟩ t).mp (h (⟨q, hq⟩, t))
    · rintro h ⟨q, t⟩
      exact (hcast_eq q t).mpr (h _ ⟨q.val, q.isLt, rfl⟩ t)

end Papers.arxiv_2507_15733
