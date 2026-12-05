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

public import Papers.arxiv_2507_15733.FOSyntaxPrimrec
import Mathlib.Tactic.Linarith

/-!
# Computable `Primcodable` MSO Syntax Bridged to `PushdownSystem.{Conf,Trace}MSOFormula`

This module defines unindexed computable MSO formula syntax (`FinConfMSOFormula` and
`FinTraceMSOFormula`), proves 1:1 semantic equivalence and surjectivity against
`PushdownSystem.ConfMSOFormula` and `PushdownSystem.TraceMSOFormula`, and equips both types with
`Primcodable` instances and primitive-recursive constructor lemmas.
-/

public section

namespace Papers.arxiv_2507_15733

/-! ### Computable `Primcodable` MSO Syntax Bridged to `PushdownSystem.{Conf,Trace}MSOFormula` -/

/-- Unindexed computable MSO formula syntax for `ConfGraph(𝒫)`, bridged 1:1 to
`PushdownSystem.ConfMSOFormula`. -/
inductive FinConfMSOFormula where
  /-- Falsum `⊥`. -/
  | falsum
  /-- Equality `t₁ = t₂`. -/
  | equal (t₁ t₂ : ConfFOTerm)
  /-- Monadic set membership `t ∈ X`. -/
  | mem (t : ConfFOTerm) (X : ℕ)
  /-- State predicate `state_p(t)`. -/
  | state (p : ℕ) (t : ConfFOTerm)
  /-- One-step relation `t₁ ⊢ t₂`. -/
  | step (t₁ t₂ : ConfFOTerm)
  /-- Reachability relation `t₁ ⊢* t₂`. -/
  | reach (t₁ t₂ : ConfFOTerm)
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : FinConfMSOFormula)
  /-- First-order universal quantification `∀ x, φ`. -/
  | allFO (φ : FinConfMSOFormula)
  /-- Monadic second-order universal quantification `∀ X, φ`. -/
  | allSO (φ : FinConfMSOFormula)
  deriving DecidableEq

/-- Unindexed computable MSO formula syntax for `𝒮(𝒫)`, bridged 1:1 to
`PushdownSystem.TraceMSOFormula`. -/
inductive FinTraceMSOFormula where
  /-- Falsum `⊥`. -/
  | falsum
  /-- Equality `t₁ = t₂`. -/
  | equal (t₁ t₂ : TraceFOTerm)
  /-- Monadic set membership `t ∈ X`. -/
  | mem (t : TraceFOTerm) (X : ℕ)
  /-- One-step relation `step_{p,q}(t₁, t₂)`. -/
  | step (p q : ℕ) (t₁ t₂ : TraceFOTerm)
  /-- Reachability relation `reach_{p,q}(t₁, t₂)`. -/
  | reach (p q : ℕ) (t₁ t₂ : TraceFOTerm)
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : FinTraceMSOFormula)
  /-- First-order universal quantification `∀ x, φ`. -/
  | allFO (φ : FinTraceMSOFormula)
  /-- Monadic second-order universal quantification `∀ X, φ`. -/
  | allSO (φ : FinTraceMSOFormula)
  deriving DecidableEq

/-- Well-formedness of a `FinConfMSOFormula` for `NQ` states, alphabet size `S`, `n` first-order
variables, and `m` monadic second-order set variables. -/
@[expose] def FinConfMSOFormula.Valid (NQ S : ℕ) : ℕ → ℕ → FinConfMSOFormula → Prop
  | _, _, .falsum => True
  | n, _, .equal t₁ t₂ => t₁.Valid NQ S n ∧ t₂.Valid NQ S n
  | n, m, .mem t X => t.Valid NQ S n ∧ X < m
  | n, _, .state p t => p < NQ ∧ t.Valid NQ S n
  | n, _, .step t₁ t₂ => t₁.Valid NQ S n ∧ t₂.Valid NQ S n
  | n, _, .reach t₁ t₂ => t₁.Valid NQ S n ∧ t₂.Valid NQ S n
  | n, m, .imp φ ψ => φ.Valid NQ S n m ∧ ψ.Valid NQ S n m
  | n, m, .allFO φ => φ.Valid NQ S (n + 1) m
  | n, m, .allSO φ => φ.Valid NQ S n (m + 1)

theorem FinConfMSOFormula.valid_falsum (NQ S n m : ℕ) :
    FinConfMSOFormula.falsum.Valid NQ S n m ↔ True := Iff.rfl

theorem FinConfMSOFormula.valid_reach (NQ S n m : ℕ) (t₁ t₂ : ConfFOTerm) :
    (FinConfMSOFormula.reach t₁ t₂).Valid NQ S n m ↔ t₁.Valid NQ S n ∧ t₂.Valid NQ S n := Iff.rfl

theorem FinConfMSOFormula.valid_imp (NQ S n m : ℕ) (φ ψ : FinConfMSOFormula) :
    (FinConfMSOFormula.imp φ ψ).Valid NQ S n m ↔ φ.Valid NQ S n m ∧ ψ.Valid NQ S n m := Iff.rfl

/-- Well-formedness of a `FinTraceMSOFormula` for `NQ` states, alphabet size `S`, `n` first-order
variables, and `m` monadic second-order set variables. -/
@[expose] def FinTraceMSOFormula.Valid (NQ S : ℕ) : ℕ → ℕ → FinTraceMSOFormula → Prop
  | _, _, .falsum => True
  | n, _, .equal t₁ t₂ => t₁.Valid S n ∧ t₂.Valid S n
  | n, m, .mem t X => t.Valid S n ∧ X < m
  | n, _, .step p q t₁ t₂ => p < NQ ∧ q < NQ ∧ t₁.Valid S n ∧ t₂.Valid S n
  | n, _, .reach p q t₁ t₂ => p < NQ ∧ q < NQ ∧ t₁.Valid S n ∧ t₂.Valid S n
  | n, m, .imp φ ψ => φ.Valid NQ S n m ∧ ψ.Valid NQ S n m
  | n, m, .allFO φ => φ.Valid NQ S (n + 1) m
  | n, m, .allSO φ => φ.Valid NQ S n (m + 1)

/-- Convert a valid `ConfFOTerm` to a `PushdownSystem.ConfMSOTerm`. -/
@[expose] def ConfFOTerm.toConfMSOTerm (P : FinTPDS) {n : ℕ} (t : ConfFOTerm)
    (ht : t.Valid P.numStates P.numAlpha n) :
    PushdownSystem.ConfMSOTerm P.toPushdownSystem n :=
  match t, ht with
  | .var i, hi => .var ⟨i, hi⟩
  | .const p w, h =>
    .const (⟨p, h.1⟩, P.toDependenceAlphabet.toTrace (w.attach.map fun ⟨a, ha⟩ => ⟨a, h.2 a ha⟩))

/-- Convert a valid `TraceFOTerm` to a `PushdownSystem.TraceMSOTerm`. -/
@[expose] def TraceFOTerm.toTraceMSOTerm (P : FinTPDS) {n : ℕ} (t : TraceFOTerm)
    (ht : t.Valid P.numAlpha n) :
    PushdownSystem.TraceMSOTerm P.toPushdownSystem n :=
  match t, ht with
  | .var i, hi => .var ⟨i, hi⟩
  | .const w, h =>
    .const (P.toDependenceAlphabet.toTrace (w.attach.map fun ⟨a, ha⟩ => ⟨a, h a ha⟩))

/-- Convert a valid `FinConfMSOFormula` to a `PushdownSystem.ConfMSOFormula`. -/
@[expose] def FinConfMSOFormula.toConfMSOFormula (P : FinTPDS) :
    ∀ {n m : ℕ} (φ : FinConfMSOFormula), φ.Valid P.numStates P.numAlpha n m →
      PushdownSystem.ConfMSOFormula P.toPushdownSystem n m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal t₁ t₂, h => .equal (t₁.toConfMSOTerm P h.1) (t₂.toConfMSOTerm P h.2)
  | _, _, .mem t X, h => .mem (t.toConfMSOTerm P h.1) ⟨X, h.2⟩
  | _, _, .state p t, h => .state ⟨p, h.1⟩ (t.toConfMSOTerm P h.2)
  | _, _, .step t₁ t₂, h => .step (t₁.toConfMSOTerm P h.1) (t₂.toConfMSOTerm P h.2)
  | _, _, .reach t₁ t₂, h => .reach (t₁.toConfMSOTerm P h.1) (t₂.toConfMSOTerm P h.2)
  | _, _, .imp φ ψ, h => .imp (φ.toConfMSOFormula P h.1) (ψ.toConfMSOFormula P h.2)
  | _, _, .allFO φ, h => .allFO (φ.toConfMSOFormula P h)
  | _, _, .allSO φ, h => .allSO (φ.toConfMSOFormula P h)

/-- Convert a valid `FinTraceMSOFormula` to a `PushdownSystem.TraceMSOFormula`. -/
@[expose] def FinTraceMSOFormula.toTraceMSOFormula (P : FinTPDS) :
    ∀ {n m : ℕ} (φ : FinTraceMSOFormula), φ.Valid P.numStates P.numAlpha n m →
      PushdownSystem.TraceMSOFormula P.toPushdownSystem n m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal t₁ t₂, h => .equal (t₁.toTraceMSOTerm P h.1) (t₂.toTraceMSOTerm P h.2)
  | _, _, .mem t X, h => .mem (t.toTraceMSOTerm P h.1) ⟨X, h.2⟩
  | _, _, .step p q t₁ t₂, h =>
    .step ⟨p, h.1⟩ ⟨q, h.2.1⟩ (t₁.toTraceMSOTerm P h.2.2.1) (t₂.toTraceMSOTerm P h.2.2.2)
  | _, _, .reach p q t₁ t₂, h =>
    .reach ⟨p, h.1⟩ ⟨q, h.2.1⟩ (t₁.toTraceMSOTerm P h.2.2.1) (t₂.toTraceMSOTerm P h.2.2.2)
  | _, _, .imp φ ψ, h => .imp (φ.toTraceMSOFormula P h.1) (ψ.toTraceMSOFormula P h.2)
  | _, _, .allFO φ, h => .allFO (φ.toTraceMSOFormula P h)
  | _, _, .allSO φ, h => .allSO (φ.toTraceMSOFormula P h)

theorem ConfFOTerm.eval_toConfMSOTerm_const (P : FinTPDS) {n : ℕ} (p : ℕ) (w : List ℕ)
    (h : (ConfFOTerm.const p w).Valid P.numStates P.numAlpha n)
    (xs : Fin n → P.toPushdownSystem.Conf) :
    ((ConfFOTerm.const p w).toConfMSOTerm P h).eval xs =
      (⟨p, h.1⟩, P.toDependenceAlphabet.toTrace (w.attach.map fun ⟨a, ha⟩ => ⟨a, h.2 a ha⟩)) :=
  rfl

theorem TraceFOTerm.eval_toTraceMSOTerm_const (P : FinTPDS) {n : ℕ} (w : List ℕ)
    (h : (TraceFOTerm.const w).Valid P.numAlpha n)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid) :
    ((TraceFOTerm.const w).toTraceMSOTerm P h).eval xs =
      P.toDependenceAlphabet.toTrace (w.attach.map fun ⟨a, ha⟩ => ⟨a, h a ha⟩) := rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_falsum (P : FinTPDS) {n m : ℕ}
    (h : FinConfMSOFormula.falsum.Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    (FinConfMSOFormula.falsum.toConfMSOFormula P h).Realize xs Xs ↔ False := Iff.rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_equal (P : FinTPDS) {n m : ℕ}
    (t₁ t₂ : ConfFOTerm) (h : (FinConfMSOFormula.equal t₁ t₂).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.equal t₁ t₂).toConfMSOFormula P h).Realize xs Xs ↔
      (t₁.toConfMSOTerm P h.1).eval xs = (t₂.toConfMSOTerm P h.2).eval xs := Iff.rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_mem (P : FinTPDS) {n m : ℕ}
    (t : ConfFOTerm) (X : ℕ) (h : (FinConfMSOFormula.mem t X).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.mem t X).toConfMSOFormula P h).Realize xs Xs ↔
      (t.toConfMSOTerm P h.1).eval xs ∈ Xs ⟨X, h.2⟩ := Iff.rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_state (P : FinTPDS) {n m : ℕ}
    (p : ℕ) (t : ConfFOTerm) (h : (FinConfMSOFormula.state p t).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.state p t).toConfMSOFormula P h).Realize xs Xs ↔
      ((t.toConfMSOTerm P h.2).eval xs).1 = ⟨p, h.1⟩ := Iff.rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_step (P : FinTPDS) {n m : ℕ}
    (t₁ t₂ : ConfFOTerm) (h : (FinConfMSOFormula.step t₁ t₂).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.step t₁ t₂).toConfMSOFormula P h).Realize xs Xs ↔
      P.toPushdownSystem.Step ((t₁.toConfMSOTerm P h.1).eval xs)
        ((t₂.toConfMSOTerm P h.2).eval xs) := Iff.rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_reach (P : FinTPDS) {n m : ℕ}
    (t₁ t₂ : ConfFOTerm) (h : (FinConfMSOFormula.reach t₁ t₂).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.reach t₁ t₂).toConfMSOFormula P h).Realize xs Xs ↔
      P.toPushdownSystem.Reach ((t₁.toConfMSOTerm P h.1).eval xs)
        ((t₂.toConfMSOTerm P h.2).eval xs) := Iff.rfl

theorem FinConfMSOFormula.valid_imp_left {NQ S n m : ℕ} {φ ψ : FinConfMSOFormula}
    (h : (FinConfMSOFormula.imp φ ψ).Valid NQ S n m) : φ.Valid NQ S n m := h.1

theorem FinConfMSOFormula.valid_imp_right {NQ S n m : ℕ} {φ ψ : FinConfMSOFormula}
    (h : (FinConfMSOFormula.imp φ ψ).Valid NQ S n m) : ψ.Valid NQ S n m := h.2

theorem FinConfMSOFormula.valid_allFO_body {NQ S n m : ℕ} {φ : FinConfMSOFormula}
    (h : (FinConfMSOFormula.allFO φ).Valid NQ S n m) : φ.Valid NQ S (n + 1) m := h

theorem FinConfMSOFormula.valid_allSO_body {NQ S n m : ℕ} {φ : FinConfMSOFormula}
    (h : (FinConfMSOFormula.allSO φ).Valid NQ S n m) : φ.Valid NQ S n (m + 1) := h

theorem FinTraceMSOFormula.valid_imp_left {NQ S n m : ℕ} {φ ψ : FinTraceMSOFormula}
    (h : (FinTraceMSOFormula.imp φ ψ).Valid NQ S n m) : φ.Valid NQ S n m := h.1

theorem FinTraceMSOFormula.valid_imp_right {NQ S n m : ℕ} {φ ψ : FinTraceMSOFormula}
    (h : (FinTraceMSOFormula.imp φ ψ).Valid NQ S n m) : ψ.Valid NQ S n m := h.2

theorem FinTraceMSOFormula.valid_allFO_body {NQ S n m : ℕ} {φ : FinTraceMSOFormula}
    (h : (FinTraceMSOFormula.allFO φ).Valid NQ S n m) : φ.Valid NQ S (n + 1) m := h

theorem FinTraceMSOFormula.valid_allSO_body {NQ S n m : ℕ} {φ : FinTraceMSOFormula}
    (h : (FinTraceMSOFormula.allSO φ).Valid NQ S n m) : φ.Valid NQ S n (m + 1) := h

theorem FinConfMSOFormula.realize_toConfMSOFormula_imp (P : FinTPDS) {n m : ℕ}
    (φ ψ : FinConfMSOFormula) (h : (FinConfMSOFormula.imp φ ψ).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.imp φ ψ).toConfMSOFormula P h).Realize xs Xs ↔
      ((φ.toConfMSOFormula P (FinConfMSOFormula.valid_imp_left h)).Realize xs Xs →
        (ψ.toConfMSOFormula P (FinConfMSOFormula.valid_imp_right h)).Realize xs Xs) :=
  Iff.rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_allFO (P : FinTPDS) {n m : ℕ}
    (φ : FinConfMSOFormula) (h : (FinConfMSOFormula.allFO φ).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.allFO φ).toConfMSOFormula P h).Realize xs Xs ↔
      ∀ c : P.toPushdownSystem.Conf,
        (φ.toConfMSOFormula P (FinConfMSOFormula.valid_allFO_body h)).Realize (Fin.snoc xs c) Xs :=
  Iff.rfl

theorem FinConfMSOFormula.realize_toConfMSOFormula_allSO (P : FinTPDS) {n m : ℕ}
    (φ : FinConfMSOFormula) (h : (FinConfMSOFormula.allSO φ).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.allSO φ).toConfMSOFormula P h).Realize xs Xs ↔
      ∀ S : Set P.toPushdownSystem.Conf,
        (φ.toConfMSOFormula P (FinConfMSOFormula.valid_allSO_body h)).Realize xs (Fin.snoc Xs S) :=
  Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_falsum (P : FinTPDS) {n m : ℕ}
    (h : FinTraceMSOFormula.falsum.Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    (FinTraceMSOFormula.falsum.toTraceMSOFormula P h).Realize xs Xs ↔ False := Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_equal (P : FinTPDS) {n m : ℕ}
    (t₁ t₂ : TraceFOTerm) (h : (FinTraceMSOFormula.equal t₁ t₂).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    ((FinTraceMSOFormula.equal t₁ t₂).toTraceMSOFormula P h).Realize xs Xs ↔
      (t₁.toTraceMSOTerm P h.1).eval xs = (t₂.toTraceMSOTerm P h.2).eval xs := Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_mem (P : FinTPDS) {n m : ℕ}
    (t : TraceFOTerm) (X : ℕ) (h : (FinTraceMSOFormula.mem t X).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    ((FinTraceMSOFormula.mem t X).toTraceMSOFormula P h).Realize xs Xs ↔
      (t.toTraceMSOTerm P h.1).eval xs ∈ Xs ⟨X, h.2⟩ := Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_step (P : FinTPDS) {n m : ℕ}
    (p q : ℕ) (t₁ t₂ : TraceFOTerm)
    (h : (FinTraceMSOFormula.step p q t₁ t₂).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    ((FinTraceMSOFormula.step p q t₁ t₂).toTraceMSOFormula P h).Realize xs Xs ↔
      ((t₁.toTraceMSOTerm P h.2.2.1).eval xs, (t₂.toTraceMSOTerm P h.2.2.2).eval xs) ∈
        P.toPushdownSystem.stepRel ⟨p, h.1⟩ ⟨q, h.2.1⟩ := Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_reach (P : FinTPDS) {n m : ℕ}
    (p q : ℕ) (t₁ t₂ : TraceFOTerm)
    (h : (FinTraceMSOFormula.reach p q t₁ t₂).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    ((FinTraceMSOFormula.reach p q t₁ t₂).toTraceMSOFormula P h).Realize xs Xs ↔
      ((t₁.toTraceMSOTerm P h.2.2.1).eval xs, (t₂.toTraceMSOTerm P h.2.2.2).eval xs) ∈
        P.toPushdownSystem.reachRel ⟨p, h.1⟩ ⟨q, h.2.1⟩ := Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_imp (P : FinTPDS) {n m : ℕ}
    (φ ψ : FinTraceMSOFormula)
    (h : (FinTraceMSOFormula.imp φ ψ).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    ((FinTraceMSOFormula.imp φ ψ).toTraceMSOFormula P h).Realize xs Xs ↔
      ((φ.toTraceMSOFormula P (FinTraceMSOFormula.valid_imp_left h)).Realize xs Xs →
        (ψ.toTraceMSOFormula P (FinTraceMSOFormula.valid_imp_right h)).Realize xs Xs) :=
  Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_allFO (P : FinTPDS) {n m : ℕ}
    (φ : FinTraceMSOFormula) (h : (FinTraceMSOFormula.allFO φ).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    ((FinTraceMSOFormula.allFO φ).toTraceMSOFormula P h).Realize xs Xs ↔
      ∀ t : P.toPushdownSystem.D.TraceMonoid,
        (φ.toTraceMSOFormula P (FinTraceMSOFormula.valid_allFO_body h)).Realize
          (Fin.snoc xs t) Xs := Iff.rfl

theorem FinTraceMSOFormula.realize_toTraceMSOFormula_allSO (P : FinTPDS) {n m : ℕ}
    (φ : FinTraceMSOFormula) (h : (FinTraceMSOFormula.allSO φ).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.D.TraceMonoid)
    (Xs : Fin m → Set P.toPushdownSystem.D.TraceMonoid) :
    ((FinTraceMSOFormula.allSO φ).toTraceMSOFormula P h).Realize xs Xs ↔
      ∀ S : Set P.toPushdownSystem.D.TraceMonoid,
        (φ.toTraceMSOFormula P (FinTraceMSOFormula.valid_allSO_body h)).Realize
          xs (Fin.snoc Xs S) := Iff.rfl

/-- Surjectivity: every `PushdownSystem.ConfMSOFormula P.toPushdownSystem n m` is represented
with identical semantics by a valid `FinConfMSOFormula`. -/
theorem exists_finConfMSOFormula_of_confMSOFormula (P : FinTPDS) :
    ∀ {n m : ℕ} (ψ : PushdownSystem.ConfMSOFormula P.toPushdownSystem n m),
      ∃ (φ : FinConfMSOFormula) (hφ : φ.Valid P.numStates P.numAlpha n m),
        ∀ xs Xs, ψ.Realize xs Xs ↔ (φ.toConfMSOFormula P hφ).Realize xs Xs := by
  have hterm : ∀ {n : ℕ} (t : PushdownSystem.ConfMSOTerm P.toPushdownSystem n),
      ∃ (t' : ConfFOTerm) (ht' : t'.Valid P.numStates P.numAlpha n),
        t'.toConfMSOTerm P ht' = t := by
    intro n t
    cases t with
    | var i => exact ⟨.var i.val, i.isLt, rfl⟩
    | const c =>
      rcases c with ⟨p, tr⟩
      obtain ⟨w, rfl⟩ := P.toDependenceAlphabet.exists_toTrace tr
      refine ⟨.const p.val (w.map Fin.val),
        ⟨p.isLt, fun a ha => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha; exact c.isLt⟩, ?_⟩
      simp only [ConfFOTerm.toConfMSOTerm]
      congr 2
      have hmap : (w.map Fin.val).attach.map
          (fun x : {a // a ∈ w.map Fin.val} =>
            (⟨x.1, by obtain ⟨c, _, hc⟩ := List.mem_map.mp x.2; rw [← hc]; exact c.isLt⟩ :
              Fin P.numAlpha)) =
          w := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp
      rw [hmap]
  intro n m ψ
  induction ψ with
  | falsum => exact ⟨.falsum, trivial, fun _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨u₁, h1, rfl⟩ := hterm t₁
    obtain ⟨u₂, h2, rfl⟩ := hterm t₂
    exact ⟨.equal u₁ u₂, ⟨h1, h2⟩, fun _ _ => Iff.rfl⟩
  | mem t X =>
    obtain ⟨u, hu, rfl⟩ := hterm t
    exact ⟨.mem u X.val, ⟨hu, X.isLt⟩, fun _ _ => Iff.rfl⟩
  | state p t =>
    obtain ⟨u, hu, rfl⟩ := hterm t
    exact ⟨.state p.val u, ⟨p.isLt, hu⟩, fun _ _ => Iff.rfl⟩
  | step t₁ t₂ =>
    obtain ⟨u₁, h1, rfl⟩ := hterm t₁
    obtain ⟨u₂, h2, rfl⟩ := hterm t₂
    exact ⟨.step u₁ u₂, ⟨h1, h2⟩, fun _ _ => Iff.rfl⟩
  | reach t₁ t₂ =>
    obtain ⟨u₁, h1, rfl⟩ := hterm t₁
    obtain ⟨u₂, h2, rfl⟩ := hterm t₂
    exact ⟨.reach u₁ u₂, ⟨h1, h2⟩, fun _ _ => Iff.rfl⟩
  | imp φ₁ φ₂ ih1 ih2 =>
    obtain ⟨ψ₁, h1, heq1⟩ := ih1
    obtain ⟨ψ₂, h2, heq2⟩ := ih2
    exact ⟨.imp ψ₁ ψ₂, ⟨h1, h2⟩, fun xs Xs => by
      simp [FinConfMSOFormula.toConfMSOFormula,
        PushdownSystem.ConfMSOFormula.realize_imp, heq1 xs Xs, heq2 xs Xs]⟩
  | allFO φ ih =>
    obtain ⟨ψ, h, heq⟩ := ih
    exact ⟨.allFO ψ, h, fun xs Xs => by
      simp [FinConfMSOFormula.toConfMSOFormula,
        PushdownSystem.ConfMSOFormula.realize_allFO, heq]⟩
  | allSO φ ih =>
    obtain ⟨ψ, h, heq⟩ := ih
    exact ⟨.allSO ψ, h, fun xs Xs => by
      simp [FinConfMSOFormula.toConfMSOFormula,
        PushdownSystem.ConfMSOFormula.realize_allSO, heq]⟩

/-- Surjectivity: every `PushdownSystem.TraceMSOFormula P.toPushdownSystem n m` is represented
with identical semantics by a valid `FinTraceMSOFormula`. -/
theorem exists_finTraceMSOFormula_of_traceMSOFormula (P : FinTPDS) :
    ∀ {n m : ℕ} (ψ : PushdownSystem.TraceMSOFormula P.toPushdownSystem n m),
      ∃ (φ : FinTraceMSOFormula) (hφ : φ.Valid P.numStates P.numAlpha n m),
        ∀ xs Xs, ψ.Realize xs Xs ↔ (φ.toTraceMSOFormula P hφ).Realize xs Xs := by
  have hterm : ∀ {n : ℕ} (t : PushdownSystem.TraceMSOTerm P.toPushdownSystem n),
      ∃ (t' : TraceFOTerm) (ht' : t'.Valid P.numAlpha n),
        t'.toTraceMSOTerm P ht' = t := by
    intro n t
    cases t with
    | var i => exact ⟨.var i.val, i.isLt, rfl⟩
    | const tr =>
      obtain ⟨w, rfl⟩ := P.toDependenceAlphabet.exists_toTrace tr
      refine ⟨.const (w.map Fin.val),
        fun a ha => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha; exact c.isLt, ?_⟩
      simp only [TraceFOTerm.toTraceMSOTerm]
      congr 2
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
  intro n m ψ
  induction ψ with
  | falsum => exact ⟨.falsum, trivial, fun _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨u₁, h1, rfl⟩ := hterm t₁
    obtain ⟨u₂, h2, rfl⟩ := hterm t₂
    exact ⟨.equal u₁ u₂, ⟨h1, h2⟩, fun _ _ => Iff.rfl⟩
  | mem t X =>
    obtain ⟨u, hu, rfl⟩ := hterm t
    exact ⟨.mem u X.val, ⟨hu, X.isLt⟩, fun _ _ => Iff.rfl⟩
  | step p q t₁ t₂ =>
    obtain ⟨u₁, h1, rfl⟩ := hterm t₁
    obtain ⟨u₂, h2, rfl⟩ := hterm t₂
    exact ⟨.step p.val q.val u₁ u₂, ⟨p.isLt, q.isLt, h1, h2⟩, fun _ _ => Iff.rfl⟩
  | reach p q t₁ t₂ =>
    obtain ⟨u₁, h1, rfl⟩ := hterm t₁
    obtain ⟨u₂, h2, rfl⟩ := hterm t₂
    exact ⟨.reach p.val q.val u₁ u₂, ⟨p.isLt, q.isLt, h1, h2⟩, fun _ _ => Iff.rfl⟩
  | imp φ₁ φ₂ ih1 ih2 =>
    obtain ⟨ψ₁, h1, heq1⟩ := ih1
    obtain ⟨ψ₂, h2, heq2⟩ := ih2
    exact ⟨.imp ψ₁ ψ₂, ⟨h1, h2⟩, fun xs Xs => by
      simp [FinTraceMSOFormula.toTraceMSOFormula,
        PushdownSystem.TraceMSOFormula.realize_imp, heq1 xs Xs, heq2 xs Xs]⟩
  | allFO φ ih =>
    obtain ⟨ψ, h, heq⟩ := ih
    exact ⟨.allFO ψ, h, fun xs Xs => by
      simp [FinTraceMSOFormula.toTraceMSOFormula,
        PushdownSystem.TraceMSOFormula.realize_allFO, heq]⟩
  | allSO φ ih =>
    obtain ⟨ψ, h, heq⟩ := ih
    exact ⟨.allSO ψ, h, fun xs Xs => by
      simp [FinTraceMSOFormula.toTraceMSOFormula,
        PushdownSystem.TraceMSOFormula.realize_allSO, heq]⟩

/-! ### `Primcodable` Instances for `FinConfMSOFormula` and `FinTraceMSOFormula` -/

/-- Canonical pairing code for `FinConfMSOFormula`. -/
@[expose] def FinConfMSOFormula.encodeNat : FinConfMSOFormula → ℕ
  | .falsum => 0
  | .equal t₁ t₂ => Nat.pair 0 (Encodable.encode (t₁, t₂)) + 1
  | .mem t X => Nat.pair 1 (Encodable.encode (t, X)) + 1
  | .state p t => Nat.pair 2 (Encodable.encode (p, t)) + 1
  | .step t₁ t₂ => Nat.pair 3 (Encodable.encode (t₁, t₂)) + 1
  | .reach t₁ t₂ => Nat.pair 4 (Encodable.encode (t₁, t₂)) + 1
  | .imp φ ψ => Nat.pair 5 (Nat.pair φ.encodeNat ψ.encodeNat) + 1
  | .allFO φ => Nat.pair 6 φ.encodeNat + 1
  | .allSO φ => Nat.pair 7 φ.encodeNat + 1

/-- Partial decoder inverting `FinConfMSOFormula.encodeNat`. -/
@[expose] def FinConfMSOFormula.decodeNat : ℕ → Option FinConfMSOFormula
  | 0 => some .falsum
  | n + 1 =>
    let p := Nat.unpair n
    match p.1 with
    | 0 => (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2).map fun x => .equal x.1 x.2
    | 1 => (Encodable.decode (α := ConfFOTerm × ℕ) p.2).map fun x => .mem x.1 x.2
    | 2 => (Encodable.decode (α := ℕ × ConfFOTerm) p.2).map fun x => .state x.1 x.2
    | 3 => (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2).map fun x => .step x.1 x.2
    | 4 => (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2).map fun x => .reach x.1 x.2
    | 5 =>
      let q := Nat.unpair p.2
      match decodeNat q.1, decodeNat q.2 with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
    | 6 => (decodeNat p.2).map .allFO
    | 7 => (decodeNat p.2).map .allSO
    | _ => none
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

theorem FinConfMSOFormula.decodeNat_encodeNat (φ : FinConfMSOFormula) :
    FinConfMSOFormula.decodeNat φ.encodeNat = some φ := by
  induction φ with
  | falsum => simp [encodeNat, decodeNat]
  | equal t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | mem t X => simp [encodeNat, decodeNat, Encodable.encodek]
  | state p t => simp [encodeNat, decodeNat, Encodable.encodek]
  | step t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | reach t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | imp φ ψ ih1 ih2 => simp [encodeNat, decodeNat, ih1, ih2]
  | allFO φ ih => simp [encodeNat, decodeNat, ih]
  | allSO φ ih => simp [encodeNat, decodeNat, ih]

instance FinConfMSOFormula.instEncodable : Encodable FinConfMSOFormula where
  encode := FinConfMSOFormula.encodeNat
  decode := FinConfMSOFormula.decodeNat
  encodek := FinConfMSOFormula.decodeNat_encodeNat

theorem FinConfMSOFormula.primrec_decode_encode :
    Primrec fun n : ℕ => Encodable.encode (FinConfMSOFormula.decodeNat n) := by
  let l : ℕ → List ℕ := fun n =>
    if n = 0 then []
    else
      let p := Nat.unpair (n - 1)
      if p.1 = 5 then [(Nat.unpair p.2).1, (Nat.unpair p.2).2]
      else if p.1 = 6 ∨ p.1 = 7 then [p.2]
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
          Option.casesOn (Encodable.decode (α := ConfFOTerm × ℕ) p.2) 0
            fun x => Nat.pair 1 (Encodable.encode x) + 2
        else if p.1 = 2 then
          Option.casesOn (Encodable.decode (α := ℕ × ConfFOTerm) p.2) 0
            fun x => Nat.pair 2 (Encodable.encode x) + 2
        else if p.1 = 3 then
          Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) 0
            fun x => Nat.pair 3 (Encodable.encode x) + 2
        else if p.1 = 4 then
          Option.casesOn (Encodable.decode (α := ConfFOTerm × ConfFOTerm) p.2) 0
            fun x => Nat.pair 4 (Encodable.encode x) + 2
        else if p.1 = 5 then
          let r₁ := rs.getD 0 0
          let r₂ := rs.getD 1 0
          if r₁ = 0 ∨ r₂ = 0 then 0 else Nat.pair 5 (Nat.pair (r₁ - 1) (r₂ - 1)) + 2
        else if p.1 = 6 then
          let r := rs.getD 0 0
          if r = 0 then 0 else Nat.pair 6 (r - 1) + 2
        else if p.1 = 7 then
          let r := rs.getD 0 0
          if r = 0 then 0 else Nat.pair 7 (r - 1) + 2
        else 0
  have hp_unp : Primrec fun n : ℕ => Nat.unpair (n - 1) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have hl : Primrec l := by
    refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 5)) ?_ ?_
    · have hq := Primrec.unpair.comp (Primrec.snd.comp hp_unp)
      exact Primrec.list_cons.comp (Primrec.fst.comp hq)
        (Primrec.list_cons.comp (Primrec.snd.comp hq) (Primrec.const []))
    · refine Primrec.ite
        ((Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 6)).or
          (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 7)))
        (Primrec.list_cons.comp (Primrec.snd.comp hp_unp) (Primrec.const []))
        (Primrec.const [])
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
        ((Primrec.decode (α := ConfFOTerm × ℕ)).comp hpay)
        (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 1) (Primrec.encode.comp Primrec.snd))
          (Primrec.const 2)).to₂) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.option_casesOn
        ((Primrec.decode (α := ℕ × ConfFOTerm)).comp hpay)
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
        ((Primrec.decode (α := ConfFOTerm × ConfFOTerm)).comp hpay)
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
          (Primrec.const 2))) ?_
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 7))
      (Primrec.ite (Primrec.eq.comp hr0 (Primrec.const 0)) (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 7) (Primrec.nat_sub.comp hr0 (Primrec.const 1)))
          (Primrec.const 2)))
      (Primrec.const 0)
  refine Primrec.nat_omega_rec' _ (m := id) (l := l) (g := g) Primrec.id hl hg ?_ ?_
  · intro n c hc
    cases n with
    | zero => simp [l] at hc
    | succ m =>
      simp only [l, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hc
      split_ifs at hc with h5 h67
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
      simp [g, FinConfMSOFormula.decodeNat, Encodable.encode, FinConfMSOFormula.encodeNat]
    | succ m =>
      simp only [l, g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        FinConfMSOFormula.decodeNat]
      generalize hp : Nat.unpair m = p
      rcases p with ⟨tag, pay⟩
      match tag with
      | 0 =>
        cases hdec : Encodable.decode (α := ConfFOTerm × ConfFOTerm) pay <;>
          simp [Encodable.encode, FinConfMSOFormula.encodeNat]
      | 1 =>
        cases hdec : Encodable.decode (α := ConfFOTerm × ℕ) pay <;>
          simp [Encodable.encode, FinConfMSOFormula.encodeNat]
      | 2 =>
        cases hdec : Encodable.decode (α := ℕ × ConfFOTerm) pay <;>
          simp [Encodable.encode, FinConfMSOFormula.encodeNat]
      | 3 =>
        cases hdec : Encodable.decode (α := ConfFOTerm × ConfFOTerm) pay <;>
          simp [Encodable.encode, FinConfMSOFormula.encodeNat]
      | 4 =>
        cases hdec : Encodable.decode (α := ConfFOTerm × ConfFOTerm) pay <;>
          simp [Encodable.encode, FinConfMSOFormula.encodeNat]
      | 5 =>
        cases h1 : FinConfMSOFormula.decodeNat (Nat.unpair pay).1 <;>
          cases h2 : FinConfMSOFormula.decodeNat (Nat.unpair pay).2 <;>
          simp [h1, h2, Encodable.encode, FinConfMSOFormula.encodeNat]
      | 6 =>
        cases h1 : FinConfMSOFormula.decodeNat pay <;>
          simp [h1, Encodable.encode, FinConfMSOFormula.encodeNat]
      | 7 =>
        cases h1 : FinConfMSOFormula.decodeNat pay <;>
          simp [h1, Encodable.encode, FinConfMSOFormula.encodeNat]
      | tag + 8 =>
        simp [Encodable.encode]

instance FinConfMSOFormula.instPrimcodable : Primcodable FinConfMSOFormula where
  prim := Primrec.nat_iff.mp FinConfMSOFormula.primrec_decode_encode

theorem FinConfMSOFormula.primrec_mem : Primrec₂ FinConfMSOFormula.mem := by
  have h : Primrec₂ fun t : ConfFOTerm => fun X : ℕ =>
      (Encodable.decode (α := FinConfMSOFormula)
        (Nat.pair 1 (Encodable.encode (t, X)) + 1)).getD .falsum := by
    unfold Primrec₂
    exact Primrec.option_getD.comp
      ((Primrec.decode (α := FinConfMSOFormula)).comp
        (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const FinConfMSOFormula.falsum)
  refine h.of_eq fun t X => ?_
  change (FinConfMSOFormula.decodeNat (FinConfMSOFormula.mem t X).encodeNat).getD .falsum = _
  rw [FinConfMSOFormula.decodeNat_encodeNat]
  rfl

theorem FinConfMSOFormula.primrec_imp : Primrec₂ FinConfMSOFormula.imp := by
  have h : Primrec₂ fun φ ψ : FinConfMSOFormula =>
      (Encodable.decode (α := FinConfMSOFormula)
        (Nat.pair 5 (Nat.pair (Encodable.encode φ) (Encodable.encode ψ)) + 1)).getD .falsum := by
    unfold Primrec₂
    exact Primrec.option_getD.comp
      ((Primrec.decode (α := FinConfMSOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 5)
            (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
              (Primrec.encode.comp Primrec.snd)))
          (Primrec.const 1)))
      (Primrec.const FinConfMSOFormula.falsum)
  refine h.of_eq fun φ ψ => ?_
  change (FinConfMSOFormula.decodeNat (FinConfMSOFormula.imp φ ψ).encodeNat).getD .falsum = _
  rw [FinConfMSOFormula.decodeNat_encodeNat]
  rfl

theorem FinConfMSOFormula.primrec_allFO : Primrec FinConfMSOFormula.allFO := by
  have h : Primrec fun φ : FinConfMSOFormula =>
      (Encodable.decode (α := FinConfMSOFormula)
        (Nat.pair 6 (Encodable.encode φ) + 1)).getD .falsum :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := FinConfMSOFormula)).comp
        (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 6) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const FinConfMSOFormula.falsum)
  refine h.of_eq fun φ => ?_
  change (FinConfMSOFormula.decodeNat φ.allFO.encodeNat).getD .falsum = _
  rw [FinConfMSOFormula.decodeNat_encodeNat]
  rfl

theorem FinConfMSOFormula.primrec_allSO : Primrec FinConfMSOFormula.allSO := by
  have h : Primrec fun φ : FinConfMSOFormula =>
      (Encodable.decode (α := FinConfMSOFormula)
        (Nat.pair 7 (Encodable.encode φ) + 1)).getD .falsum :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := FinConfMSOFormula)).comp
        (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 7) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const FinConfMSOFormula.falsum)
  refine h.of_eq fun φ => ?_
  change (FinConfMSOFormula.decodeNat φ.allSO.encodeNat).getD .falsum = _
  rw [FinConfMSOFormula.decodeNat_encodeNat]
  rfl

/-- Canonical pairing code for `FinTraceMSOFormula`. -/
@[expose] def FinTraceMSOFormula.encodeNat : FinTraceMSOFormula → ℕ
  | .falsum => 0
  | .equal t₁ t₂ => Nat.pair 0 (Encodable.encode (t₁, t₂)) + 1
  | .mem t X => Nat.pair 1 (Encodable.encode (t, X)) + 1
  | .step p q t₁ t₂ => Nat.pair 2 (Encodable.encode ((p, q), (t₁, t₂))) + 1
  | .reach p q t₁ t₂ => Nat.pair 3 (Encodable.encode ((p, q), (t₁, t₂))) + 1
  | .imp φ ψ => Nat.pair 4 (Nat.pair φ.encodeNat ψ.encodeNat) + 1
  | .allFO φ => Nat.pair 5 φ.encodeNat + 1
  | .allSO φ => Nat.pair 6 φ.encodeNat + 1

/-- Partial decoder inverting `FinTraceMSOFormula.encodeNat`. -/
@[expose] def FinTraceMSOFormula.decodeNat : ℕ → Option FinTraceMSOFormula
  | 0 => some .falsum
  | n + 1 =>
    let p := Nat.unpair n
    match p.1 with
    | 0 => (Encodable.decode (α := TraceFOTerm × TraceFOTerm) p.2).map fun x => .equal x.1 x.2
    | 1 => (Encodable.decode (α := TraceFOTerm × ℕ) p.2).map fun x => .mem x.1 x.2
    | 2 =>
      (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2).map fun x =>
        .step x.1.1 x.1.2 x.2.1 x.2.2
    | 3 =>
      (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2).map fun x =>
        .reach x.1.1 x.1.2 x.2.1 x.2.2
    | 4 =>
      let q := Nat.unpair p.2
      match decodeNat q.1, decodeNat q.2 with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
    | 5 => (decodeNat p.2).map .allFO
    | 6 => (decodeNat p.2).map .allSO
    | _ => none
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

theorem FinTraceMSOFormula.decodeNat_encodeNat (φ : FinTraceMSOFormula) :
    FinTraceMSOFormula.decodeNat φ.encodeNat = some φ := by
  induction φ with
  | falsum => simp [encodeNat, decodeNat]
  | equal t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | mem t X => simp [encodeNat, decodeNat, Encodable.encodek]
  | step p q t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | reach p q t₁ t₂ => simp [encodeNat, decodeNat, Encodable.encodek]
  | imp φ ψ ih1 ih2 => simp [encodeNat, decodeNat, ih1, ih2]
  | allFO φ ih => simp [encodeNat, decodeNat, ih]
  | allSO φ ih => simp [encodeNat, decodeNat, ih]

instance FinTraceMSOFormula.instEncodable : Encodable FinTraceMSOFormula where
  encode := FinTraceMSOFormula.encodeNat
  decode := FinTraceMSOFormula.decodeNat
  encodek := FinTraceMSOFormula.decodeNat_encodeNat

theorem FinTraceMSOFormula.primrec_decode_encode :
    Primrec fun n : ℕ => Encodable.encode (FinTraceMSOFormula.decodeNat n) := by
  let l : ℕ → List ℕ := fun n =>
    if n = 0 then []
    else
      let p := Nat.unpair (n - 1)
      if p.1 = 4 then [(Nat.unpair p.2).1, (Nat.unpair p.2).2]
      else if p.1 = 5 ∨ p.1 = 6 then [p.2]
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
          Option.casesOn (Encodable.decode (α := TraceFOTerm × ℕ) p.2) 0
            fun x => Nat.pair 1 (Encodable.encode x) + 2
        else if p.1 = 2 then
          Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2) 0
            fun x => Nat.pair 2 (Encodable.encode x) + 2
        else if p.1 = 3 then
          Option.casesOn (Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) p.2) 0
            fun x => Nat.pair 3 (Encodable.encode x) + 2
        else if p.1 = 4 then
          let r₁ := rs.getD 0 0
          let r₂ := rs.getD 1 0
          if r₁ = 0 ∨ r₂ = 0 then 0 else Nat.pair 4 (Nat.pair (r₁ - 1) (r₂ - 1)) + 2
        else if p.1 = 5 then
          let r := rs.getD 0 0
          if r = 0 then 0 else Nat.pair 5 (r - 1) + 2
        else if p.1 = 6 then
          let r := rs.getD 0 0
          if r = 0 then 0 else Nat.pair 6 (r - 1) + 2
        else 0
  have hp_unp : Primrec fun n : ℕ => Nat.unpair (n - 1) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have hl : Primrec l := by
    refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 4)) ?_ ?_
    · have hq := Primrec.unpair.comp (Primrec.snd.comp hp_unp)
      exact Primrec.list_cons.comp (Primrec.fst.comp hq)
        (Primrec.list_cons.comp (Primrec.snd.comp hq) (Primrec.const []))
    · refine Primrec.ite
        ((Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 5)).or
          (Primrec.eq.comp (Primrec.fst.comp hp_unp) (Primrec.const 6)))
        (Primrec.list_cons.comp (Primrec.snd.comp hp_unp) (Primrec.const []))
        (Primrec.const [])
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
        ((Primrec.decode (α := TraceFOTerm × ℕ)).comp hpay)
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
        ((Primrec.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm))).comp hpay)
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
          (Primrec.const 2))) ?_
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 6))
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
      split_ifs at hc with h4 h56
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
      simp [g, FinTraceMSOFormula.decodeNat, Encodable.encode, FinTraceMSOFormula.encodeNat]
    | succ m =>
      simp only [l, g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        FinTraceMSOFormula.decodeNat]
      generalize hp : Nat.unpair m = p
      rcases p with ⟨tag, pay⟩
      match tag with
      | 0 =>
        cases hdec : Encodable.decode (α := TraceFOTerm × TraceFOTerm) pay <;>
          simp [Encodable.encode, FinTraceMSOFormula.encodeNat]
      | 1 =>
        cases hdec : Encodable.decode (α := TraceFOTerm × ℕ) pay <;>
          simp [Encodable.encode, FinTraceMSOFormula.encodeNat]
      | 2 =>
        cases hdec : Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) pay <;>
          simp [Encodable.encode, FinTraceMSOFormula.encodeNat]
      | 3 =>
        cases hdec : Encodable.decode (α := (ℕ × ℕ) × (TraceFOTerm × TraceFOTerm)) pay <;>
          simp [Encodable.encode, FinTraceMSOFormula.encodeNat]
      | 4 =>
        cases h1 : FinTraceMSOFormula.decodeNat (Nat.unpair pay).1 <;>
          cases h2 : FinTraceMSOFormula.decodeNat (Nat.unpair pay).2 <;>
          simp [h1, h2, Encodable.encode, FinTraceMSOFormula.encodeNat]
      | 5 =>
        cases h1 : FinTraceMSOFormula.decodeNat pay <;>
          simp [h1, Encodable.encode, FinTraceMSOFormula.encodeNat]
      | 6 =>
        cases h1 : FinTraceMSOFormula.decodeNat pay <;>
          simp [h1, Encodable.encode, FinTraceMSOFormula.encodeNat]
      | tag + 7 =>
        simp [Encodable.encode]

instance FinTraceMSOFormula.instPrimcodable : Primcodable FinTraceMSOFormula where
  prim := Primrec.nat_iff.mp FinTraceMSOFormula.primrec_decode_encode

theorem FinTraceMSOFormula.primrec_mem : Primrec₂ FinTraceMSOFormula.mem := by
  have h : Primrec₂ fun t : TraceFOTerm => fun X : ℕ =>
      (Encodable.decode (α := FinTraceMSOFormula)
        (Nat.pair 1 (Encodable.encode (t, X)) + 1)).getD .falsum := by
    unfold Primrec₂
    exact Primrec.option_getD.comp
      ((Primrec.decode (α := FinTraceMSOFormula)).comp
        (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const FinTraceMSOFormula.falsum)
  refine h.of_eq fun t X => ?_
  change (FinTraceMSOFormula.decodeNat (FinTraceMSOFormula.mem t X).encodeNat).getD .falsum = _
  rw [FinTraceMSOFormula.decodeNat_encodeNat]
  rfl

theorem FinTraceMSOFormula.primrec_imp : Primrec₂ FinTraceMSOFormula.imp := by
  have h : Primrec₂ fun φ ψ : FinTraceMSOFormula =>
      (Encodable.decode (α := FinTraceMSOFormula)
        (Nat.pair 4 (Nat.pair (Encodable.encode φ) (Encodable.encode ψ)) + 1)).getD .falsum := by
    unfold Primrec₂
    exact Primrec.option_getD.comp
      ((Primrec.decode (α := FinTraceMSOFormula)).comp
        (Primrec.nat_add.comp
          (Primrec₂.natPair.comp (Primrec.const 4)
            (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
              (Primrec.encode.comp Primrec.snd)))
          (Primrec.const 1)))
      (Primrec.const FinTraceMSOFormula.falsum)
  refine h.of_eq fun φ ψ => ?_
  change (FinTraceMSOFormula.decodeNat (FinTraceMSOFormula.imp φ ψ).encodeNat).getD .falsum = _
  rw [FinTraceMSOFormula.decodeNat_encodeNat]
  rfl

theorem FinTraceMSOFormula.primrec_allFO : Primrec FinTraceMSOFormula.allFO := by
  have h : Primrec fun φ : FinTraceMSOFormula =>
      (Encodable.decode (α := FinTraceMSOFormula)
        (Nat.pair 5 (Encodable.encode φ) + 1)).getD .falsum :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := FinTraceMSOFormula)).comp
        (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 5) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const FinTraceMSOFormula.falsum)
  refine h.of_eq fun φ => ?_
  change (FinTraceMSOFormula.decodeNat φ.allFO.encodeNat).getD .falsum = _
  rw [FinTraceMSOFormula.decodeNat_encodeNat]
  rfl

theorem FinTraceMSOFormula.primrec_allSO : Primrec FinTraceMSOFormula.allSO := by
  have h : Primrec fun φ : FinTraceMSOFormula =>
      (Encodable.decode (α := FinTraceMSOFormula)
        (Nat.pair 6 (Encodable.encode φ) + 1)).getD .falsum :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := FinTraceMSOFormula)).comp
        (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 6) Primrec.encode)
          (Primrec.const 1)))
      (Primrec.const FinTraceMSOFormula.falsum)
  refine h.of_eq fun φ => ?_
  change (FinTraceMSOFormula.decodeNat φ.allSO.encodeNat).getD .falsum = _
  rw [FinTraceMSOFormula.decodeNat_encodeNat]
  rfl


end Papers.arxiv_2507_15733
