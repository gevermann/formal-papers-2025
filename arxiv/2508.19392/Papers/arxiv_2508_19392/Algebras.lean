module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.DiscreteODE
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Function Algebras and the `ACDL` Core Toolkit

Formalizes all function algebras of `arXiv:2508.19392` (`ArXiv_TCS.tex`):
- Clote's `𝒜₀` (`CloteA0`, Definition 2.19, `ArXiv_TCS.tex:1085-1091`) and Clote–Takeuti's
  `𝒯𝒞₀` (`CloteTC0`, `ArXiv_TCS.tex:1108-1110`);
- `𝔸ℂ𝔻𝕃` (`ACDL`, `ArXiv_TCS.tex:1792`), `ACDLSmash` (`cor:FAC`, `ArXiv_TCS.tex:2027`),
  `ACDLWk` (`ArXiv_TCS.tex:2044`), and `ACDL4` (`ArXiv_TCS.tex:2080`);
- `𝕋ℂ𝔻𝕃` (`TCDL`, `ArXiv_TCS.tex:2130`), `𝕋ℂ𝔻𝕃*` (`TCDLStar`, `ArXiv_TCS.tex:2239`), and
  `TCDL1Star` (`ArXiv_TCS.tex:2269`);
- Relativized algebras `𝔸ℂ𝔻𝕃_𝒞` (`ACDLRel`, `ArXiv_TCS.tex:2358`) and `𝕋ℂ𝔻𝕃_𝒞` (`TCDLRel`,
  `ArXiv_TCS.tex:2474`).

Proves the complete Section 3.2 construction toolkit (`s₀`, `s₁`, `mod 2`, `#`, `2^(ℓ(x))`,
`msp`, `if`, `cond`, `bit`, `bexp`, `BIT`, `CRN` simulation, bounded quantifiers, polynomial-length
clocks, small-number multiplication, and bounded minimum `lemma:min`) uniformly for every algebra
satisfying `HasACDLCore`, yielding `CloteA0 ⊆ ACDL` (and all variants) and `CloteTC0 ⊆ TCDL`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset

/-- A class of multi-ary functions `ℕ^p → ℕ` indexed by arity `p`. -/
abbrev FuncClass : Type :=
  ∀ p : ℕ, Set ((Fin p → ℕ) → ℕ)

/-- Pointwise inclusion of function classes across all arities. -/
@[expose] def FuncClassSub (A B : FuncClass) : Prop :=
  ∀ p, A p ⊆ B p

theorem funcClass_ext {A B : FuncClass} (h₁ : FuncClassSub A B) (h₂ : FuncClassSub B A) :
    A = B := by
  funext p
  exact Set.Subset.antisymm (h₁ p) (h₂ p)

/-- Union of two function classes at each arity. -/
@[expose] def unionBase (A B : FuncClass) : FuncClass :=
  fun p => A p ∪ B p

/-- Schema flags specifying which recursion / ODE schemas generate a function algebra. -/
@[ext] structure SchemaFlags where
  /-- Concatenation recursion on notation (`CRN`). -/
  hasCRN : Bool := false
  /-- Schema `ℓ-ODE₁`. -/
  hasODE1 : Bool := false
  /-- Schema `ℓ-ODE₂`. -/
  hasODE2 : Bool := false
  /-- Schema `wk-ODE₂`. -/
  hasWkODE2 : Bool := false
  /-- Schema `ℓ-ODE₃`. -/
  hasODE3 : Bool := false
  /-- Schema `ℓ-ODE₄`. -/
  hasODE4 : Bool := false
  /-- Schema `ℓ-ODE₂*`. -/
  hasODE2Star : Bool := false
  /-- Schema `ℓ-ODE₁*`. -/
  hasODE1Star : Bool := false
  deriving DecidableEq

/-- Coordinatewise implication order on `SchemaFlags`. -/
def SchemaFlags.Le (S₁ S₂ : SchemaFlags) : Prop :=
  (S₁.hasCRN = true → S₂.hasCRN = true) ∧
  (S₁.hasODE1 = true → S₂.hasODE1 = true) ∧
  (S₁.hasODE2 = true → S₂.hasODE2 = true) ∧
  (S₁.hasWkODE2 = true → S₂.hasWkODE2 = true) ∧
  (S₁.hasODE3 = true → S₂.hasODE3 = true) ∧
  (S₁.hasODE4 = true → S₂.hasODE4 = true) ∧
  (S₁.hasODE2Star = true → S₂.hasODE2Star = true) ∧
  (S₁.hasODE1Star = true → S₂.hasODE1Star = true)

/-- Function algebra generated from basic functions `base` by projections, composition, and the
active schemas in `S`. -/
inductive Generated (base : FuncClass) (S : SchemaFlags) :
    ∀ {p : ℕ}, ((Fin p → ℕ) → ℕ) → Prop
  | basic {p : ℕ} {f : (Fin p → ℕ) → ℕ} : f ∈ base p → Generated base S f
  | proj {p : ℕ} (i : Fin p) : Generated base S (fun x => x i)
  | comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ} :
      Generated base S f → (∀ j, Generated base S (gs j)) →
      Generated base S (fun x => f (fun j => gs j x))
  | crn {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
      {f : ℕ → (Fin p → ℕ) → ℕ} :
      S.hasCRN = true → Generated base S g → Generated base S h₀ → Generated base S h₁ →
      IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f →
      Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v))
  | ode1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
      {f : ℕ → (Fin p → ℕ) → ℕ} :
      S.hasODE1 = true → Generated base S g → Generated base S h →
      IsLenODE1 g (fun x y => h (Fin.cons x y)) f →
      Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v))
  | ode2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
      {f : ℕ → (Fin p → ℕ) → ℕ} :
      S.hasODE2 = true → Generated base S g → Generated base S k → Generated base S h →
      IsLenODE2 g k (fun x y => h (Fin.cons x y)) f →
      Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v))
  | wkOde2 {p : ℕ} {g : (Fin (p + 1) → ℕ) → ℕ} {f : ℕ → (Fin (p + 1) → ℕ) → ℕ} :
      S.hasWkODE2 = true → Generated base S g → IsWkODE2 g f →
      Generated base S (fun v : Fin (p + 2) → ℕ => f (v 0) (Fin.tail v))
  | ode3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ} :
      S.hasODE3 = true → Generated base S g → IsLenODE3 g f →
      Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v))
  | ode4 {p : ℕ} {dir : Bool} {g k : (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ} :
      S.hasODE4 = true → Generated base S g → Generated base S k → IsLenODE4 dir g k f →
      Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v))
  | ode2Star {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
      {f : ℕ → (Fin p → ℕ) → ℕ} :
      S.hasODE2Star = true → Generated base S g → Generated base S k → Generated base S h →
      IsLenODE2Star g k (fun x y => h (Fin.cons x y)) f →
      Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v))
  | ode1Star {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h k : (Fin (p + 1) → ℕ) → ℕ}
      {f : ℕ → (Fin p → ℕ) → ℕ} :
      S.hasODE1Star = true → Generated base S g → Generated base S h → Generated base S k →
      IsLenODE1Star g (fun x y => h (Fin.cons x y)) (fun x y => k (Fin.cons x y)) f →
      Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v))

/-- The `FuncClass` associated to `Generated base S`. -/
@[expose] def genClass (base : FuncClass) (S : SchemaFlags) : FuncClass :=
  fun p => {f : (Fin p → ℕ) → ℕ | Generated base S f}

/-- Basic functions of Clote's `𝒜₀`: `0, s₀, s₁, ℓ, BIT, #` (`ArXiv_TCS.tex:1088`). -/
@[expose] def cloteA0Base : FuncClass
  | 0 => {fun _ => 0}
  | 1 => {fun v => binSucc0 (v 0), fun v => binSucc1 (v 0), fun v => ell (v 0)}
  | 2 => {fun v => bitFun (v 0) (v 1), fun v => smash (v 0) (v 1)}
  | _ => ∅

/-- Basic functions of Clote–Takeuti's `𝒯𝒞₀`: `𝒜₀` base plus `×` (`ArXiv_TCS.tex:1109`). -/
@[expose] def cloteTC0Base : FuncClass
  | 2 => cloteA0Base 2 ∪ {fun v => v 0 * v 1}
  | p => cloteA0Base p

/-- Basic functions of `𝔸ℂ𝔻𝕃`: `0, 1, ℓ, sg, +, -, ÷ 2` (`ArXiv_TCS.tex:1792`). -/
@[expose] def acdlBase : FuncClass
  | 0 => {fun _ => 0, fun _ => 1}
  | 1 => {fun v => ell (v 0), fun v => sgNat (v 0), fun v => v 0 / 2}
  | 2 => {fun v => v 0 + v 1, fun v => v 0 - v 1}
  | _ => ∅

/-- Basic functions of `ACDLSmash` and `TCDL1Star`: `acdlBase` plus `#`
(`ArXiv_TCS.tex:2027, 2269`). -/
@[expose] def acdlSmashBase : FuncClass
  | 2 => acdlBase 2 ∪ {fun v => smash (v 0) (v 1)}
  | p => acdlBase p

/-- Basic functions of `𝕋ℂ𝔻𝕃`: `acdlBase` plus `×` (`ArXiv_TCS.tex:2130`). -/
@[expose] def tcdlBase : FuncClass
  | 2 => acdlBase 2 ∪ {fun v => v 0 * v 1}
  | p => acdlBase p

/-- Clote's class `𝒜₀ = [0, s₀, s₁, ℓ, BIT, #, π; ∘, CRN]` (`ArXiv_TCS.tex:1085-1091`). -/
@[expose] def CloteA0 : FuncClass :=
  genClass cloteA0Base { hasCRN := true }

/-- Clote–Takeuti's class `𝒯𝒞₀ = [0, s₀, s₁, ℓ, BIT, ×, #, π; ∘, CRN]`
(`ArXiv_TCS.tex:1108-1110`). -/
@[expose] def CloteTC0 : FuncClass :=
  genClass cloteTC0Base { hasCRN := true }

/-- `𝔸ℂ𝔻𝕃 = [0, 1, ℓ, sg, +, -, ÷ 2, π; ∘, ℓ-ODE₂, ℓ-ODE₃]` (`ArXiv_TCS.tex:1792`). -/
@[expose] def ACDL : FuncClass :=
  genClass acdlBase { hasODE2 := true, hasODE3 := true }

/-- `[0, 1, ℓ, sg, +, -, ÷ 2, #, π; ∘, ℓ-ODE₁, ℓ-ODE₃]`
(`ArXiv_TCS.tex:2027`). -/
@[expose] def ACDLSmash : FuncClass :=
  genClass acdlSmashBase { hasODE1 := true, hasODE3 := true }

/-- `[0, 1, ℓ, sg, +, -, ÷ 2, π; ∘, ℓ-ODE₁, wk-ODE₂, ℓ-ODE₃]` (`ArXiv_TCS.tex:2044`). -/
@[expose] def ACDLWk : FuncClass :=
  genClass acdlBase { hasODE1 := true, hasWkODE2 := true, hasODE3 := true }

/-- `[0, 1, ℓ, sg, +, -, ÷ 2, π; ∘, ℓ-ODE₁, ℓ-ODE₄]` (`ArXiv_TCS.tex:2080`). -/
@[expose] def ACDL4 : FuncClass :=
  genClass acdlBase { hasODE1 := true, hasODE4 := true }

/-- `𝕋ℂ𝔻𝕃 = [0, 1, ℓ, sg, +, -, ÷ 2, ×, π; ∘, ℓ-ODE₂, ℓ-ODE₃]` (`ArXiv_TCS.tex:2130`). -/
@[expose] def TCDL : FuncClass :=
  genClass tcdlBase { hasODE2 := true, hasODE3 := true }

/-- `𝕋ℂ𝔻𝕃* = [0, 1, ℓ, sg, +, -, ÷ 2, π; ∘, ℓ-ODE₂*, ℓ-ODE₃]` (`ArXiv_TCS.tex:2239`). -/
@[expose] def TCDLStar : FuncClass :=
  genClass acdlBase { hasODE2Star := true, hasODE3 := true }

/-- `[0, 1, ℓ, sg, +, -, ÷ 2, #, π; ∘, ℓ-ODE₁*, ℓ-ODE₃]` (`ArXiv_TCS.tex:2269`). -/
@[expose] def TCDL1Star : FuncClass :=
  genClass acdlSmashBase { hasODE1Star := true, hasODE3 := true }

/-- Relativized `𝔸ℂ𝔻𝕃_𝒪` with extra oracle basic functions `O` (`ArXiv_TCS.tex:2358`). -/
@[expose] def ACDLRel (O : FuncClass) : FuncClass :=
  genClass (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }

/-- Relativized `𝕋ℂ𝔻𝕃_𝒪` with extra oracle basic functions `O` (`ArXiv_TCS.tex:2474`). -/
@[expose] def TCDLRel (O : FuncClass) : FuncClass :=
  genClass (unionBase acdlBase O) { hasODE2Star := true, hasODE3 := true }

/-! ### Generic closure combinators for `Generated` -/

namespace Generated

variable {base base₁ base₂ : FuncClass} {S S₁ S₂ : SchemaFlags}

/-- Monotonicity of `Generated` in base functions and schema flags. -/
theorem mono (hb : FuncClassSub base₁ base₂) (hS : S₁.Le S₂) {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : Generated base₁ S₁ f) : Generated base₂ S₂ f := by
  induction hf with
  | basic h => exact .basic (hb _ h)
  | proj i => exact .proj i
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn h _ _ _ his ihg ih0 ih1 => exact .crn (hS.1 h) ihg ih0 ih1 his
  | ode1 h _ _ his ihg ihh => exact .ode1 (hS.2.1 h) ihg ihh his
  | ode2 h _ _ _ his ihg ihk ihh => exact .ode2 (hS.2.2.1 h) ihg ihk ihh his
  | wkOde2 h _ his ihg => exact .wkOde2 (hS.2.2.2.1 h) ihg his
  | ode3 h _ his ihg => exact .ode3 (hS.2.2.2.2.1 h) ihg his
  | ode4 h _ _ his ihg ihk => exact .ode4 (hS.2.2.2.2.2.1 h) ihg ihk his
  | ode2Star h _ _ _ his ihg ihk ihh => exact .ode2Star (hS.2.2.2.2.2.2.1 h) ihg ihk ihh his
  | ode1Star h _ _ _ his ihg ihh ihk => exact .ode1Star (hS.2.2.2.2.2.2.2 h) ihg ihh ihk his

/-- Extensional equality replacement for `Generated`. -/
theorem of_eq {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (h : ∀ x, f x = g x) : Generated base S g := by
  have : f = g := funext h
  rwa [← this]

/-- Composition with a 0-ary function (constant). -/
theorem comp0 {p : ℕ} {c : (Fin 0 → ℕ) → ℕ} (hc : Generated base S c) :
    Generated base S (fun _ : Fin p → ℕ => c Fin.elim0) :=
  (Generated.comp hc (fun j => j.elim0)).of_eq fun _ => by congr 1

/-- Composition with a unary function. -/
theorem comp1 {p : ℕ} {f : (Fin 1 → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (hg : Generated base S g) :
    Generated base S (fun x => f ![g x]) :=
  (Generated.comp hf (fun _ => hg)).of_eq fun x => by
    congr 1; ext i; fin_cases i; rfl

/-- Composition with a binary function. -/
theorem comp2 {p : ℕ} {f : (Fin 2 → ℕ) → ℕ} {g₁ g₂ : (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (hg₁ : Generated base S g₁) (hg₂ : Generated base S g₂) :
    Generated base S (fun x => f ![g₁ x, g₂ x]) :=
  (Generated.comp (gs := ![g₁, g₂]) hf (fun j => by fin_cases j <;> assumption)).of_eq fun x => by
    congr 1; ext i; fin_cases i <;> rfl

/-- Composition with a ternary function. -/
theorem comp3 {p : ℕ} {f : (Fin 3 → ℕ) → ℕ} {g₁ g₂ g₃ : (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (hg₁ : Generated base S g₁) (hg₂ : Generated base S g₂)
    (hg₃ : Generated base S g₃) :
    Generated base S (fun x => f ![g₁ x, g₂ x, g₃ x]) :=
  (Generated.comp (gs := ![g₁, g₂, g₃]) hf
    (fun j => by fin_cases j <;> assumption)).of_eq fun x => by
      congr 1; ext i; fin_cases i <;> rfl

/-- Composition with a 4-ary function. -/
theorem comp4 {p : ℕ} {f : (Fin 4 → ℕ) → ℕ} {g₁ g₂ g₃ g₄ : (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (hg₁ : Generated base S g₁) (hg₂ : Generated base S g₂)
    (hg₃ : Generated base S g₃) (hg₄ : Generated base S g₄) :
    Generated base S (fun x => f ![g₁ x, g₂ x, g₃ x, g₄ x]) :=
  (Generated.comp (gs := ![g₁, g₂, g₃, g₄]) hf
    (fun j => by fin_cases j <;> assumption)).of_eq fun x => by
      congr 1; ext i; fin_cases i <;> rfl

/-- Re-indexing arguments of a `Generated` function along any map `Fin q → Fin p`. -/
theorem reindex {p q : ℕ} {f : (Fin q → ℕ) → ℕ} (hf : Generated base S f)
    (σ : Fin q → Fin p) : Generated base S (fun x : Fin p → ℕ => f (fun j => x (σ j))) :=
  Generated.comp hf (fun j => .proj (σ j))

/-- Applying a `(p + 1)`-ary `Generated` function via `Fin.cons` to a clock and the remaining
parameters. -/
theorem apply_cons {p q : ℕ} {f : (Fin (q + 1) → ℕ) → ℕ} {t : (Fin p → ℕ) → ℕ}
    {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (ht : Generated base S t) (hgs : ∀ j, Generated base S (gs j)) :
    Generated base S (fun x => f (Fin.cons (t x) (fun j => gs j x))) :=
  (Generated.comp hf (fun j => Fin.cases ht hgs j)).of_eq fun _ => by congr 1

end Generated

/-! ### Unified `ACDL` core toolkit (Section 3.2) -/

/-- Minimal requirements for an algebra `Generated base S` to support the full `𝔸ℂ𝔻𝕃` toolkit
(Section 3.2 of `ArXiv_TCS.tex`). Satisfied by all 9 ODE algebras in the paper. -/
structure HasACDLCore (base : FuncClass) (S : SchemaFlags) : Prop where
  /-- Contains `0, 1, ℓ, sg, +, -, ÷ 2`. -/
  hasBase : FuncClassSub acdlBase base
  /-- Closed under `ℓ-ODE₁` (directly or via `ℓ-ODE₂`, `ℓ-ODE₂*`, or `ℓ-ODE₁*`). -/
  hasODE1 : S.hasODE1 = true ∨ S.hasODE2 = true ∨ S.hasODE2Star = true ∨ S.hasODE1Star = true
  /-- Closed under `ℓ-ODE₃` (directly or via `ℓ-ODE₄`). -/
  hasODE3 : S.hasODE3 = true ∨ S.hasODE4 = true
  /-- Contains or derives `smash` (directly or via `ℓ-ODE₂`, `wk-ODE₂`, `ℓ-ODE₄`, or `ℓ-ODE₂*`). -/
  hasSmash : (fun v : Fin 2 → ℕ => smash (v 0) (v 1)) ∈ base 2 ∨
    S.hasODE2 = true ∨ S.hasWkODE2 = true ∨ S.hasODE4 = true ∨ S.hasODE2Star = true

theorem hasACDLCore_ACDL : HasACDLCore acdlBase { hasODE2 := true, hasODE3 := true } :=
  ⟨fun _ => Set.Subset.rfl, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩

theorem hasACDLCore_ACDLSmash : HasACDLCore acdlSmashBase { hasODE1 := true, hasODE3 := true } :=
  ⟨fun p => match p with
    | 2 => Set.subset_union_left
    | 0 | 1 | _ + 3 => Set.Subset.rfl,
   Or.inl rfl, Or.inl rfl, Or.inl (Or.inr rfl)⟩

theorem hasACDLCore_ACDLWk :
    HasACDLCore acdlBase { hasODE1 := true, hasWkODE2 := true, hasODE3 := true } :=
  ⟨fun _ => Set.Subset.rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩

theorem hasACDLCore_ACDL4 : HasACDLCore acdlBase { hasODE1 := true, hasODE4 := true } :=
  ⟨fun _ => Set.Subset.rfl, Or.inl rfl, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

theorem hasACDLCore_TCDL : HasACDLCore tcdlBase { hasODE2 := true, hasODE3 := true } :=
  ⟨fun p => match p with
    | 2 => Set.subset_union_left
    | 0 | 1 | _ + 3 => Set.Subset.rfl,
   Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩

theorem hasACDLCore_TCDLStar : HasACDLCore acdlBase { hasODE2Star := true, hasODE3 := true } :=
  ⟨fun _ => Set.Subset.rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl,
   Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem hasACDLCore_TCDL1Star :
    HasACDLCore acdlSmashBase { hasODE1Star := true, hasODE3 := true } :=
  ⟨hasACDLCore_ACDLSmash.hasBase, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl,
   Or.inl (Or.inr rfl)⟩

theorem hasACDLCore_ACDLRel (O : FuncClass) :
    HasACDLCore (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true } :=
  ⟨fun _ => Set.subset_union_left, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩

theorem hasACDLCore_TCDLRel (O : FuncClass) :
    HasACDLCore (unionBase acdlBase O) { hasODE2Star := true, hasODE3 := true } :=
  ⟨fun _ => Set.subset_union_left, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl,
   Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- Auxiliary exponentiation function `f_aux(t, i)` (repaired from `ArXiv_TCS.tex:1945-1956` using
`ℓ(t + 1) = i`): equals `2^(ℓ(t) - i)` for `i ≤ ℓ(t)` and `0` for `i > ℓ(t)`. -/
def fAux (t i : ℕ) : ℕ :=
  lenODE1 (p := 1) (fun y => ifNat (y 0) 1 0)
    (fun s y => if ell (s + 1) = y 0 then 1 else 0) t ![i]

theorem fAux_eq_of_le {t i : ℕ} (hi : i ≤ ell t) :
    fAux t i = 2 ^ (ell t - i) := by
  have heq : fAux t i = 2 ^ ell t * ifNat i 1 0 +
      ∑ u ∈ range (ell t), 2 ^ (ell t - u - 1) * (if ell (alpha u + 1) = i then 1 else 0) := rfl
  rw [heq]
  cases i with
  | zero =>
    have hsum : ∑ u ∈ range (ell t),
        2 ^ (ell t - u - 1) * (if ell (alpha u + 1) = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      have hα : alpha u + 1 = 2 ^ u := by simp [alpha_eq_two_pow_sub_one]; omega
      rw [hα, ell_two_pow, ite_eq_right (Nat.succ_ne_zero u), mul_zero]
    rw [hsum, add_zero]
    simp [ifNat]
  | succ j =>
    have hif : ifNat (j + 1) 1 0 = 0 := ite_eq_right (Nat.succ_ne_zero j)
    rw [hif, mul_zero, zero_add]
    have hj : j ∈ range (ell t) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j]
    · have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hα : alpha j + 1 = 2 ^ j := by simp [alpha_eq_two_pow_sub_one]; omega
      rw [hα, ell_two_pow, ite_eq_left rfl, mul_one]
      have hexp : ell t - j - 1 = ell t - (j + 1) := by omega
      rw [hexp]
    · intro u _ hne
      have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      have hα : alpha u + 1 = 2 ^ u := by simp [alpha_eq_two_pow_sub_one]; omega
      rw [hα, ell_two_pow, ite_eq_right (by omega), mul_zero]
    · intro hnot; exact absurd hj hnot

theorem fAux_eq_zero_of_lt {t i : ℕ} (hi : ell t < i) :
    fAux t i = 0 := by
  have heq : fAux t i = 2 ^ ell t * ifNat i 1 0 +
      ∑ u ∈ range (ell t), 2 ^ (ell t - u - 1) * (if ell (alpha u + 1) = i then 1 else 0) := rfl
  rw [heq]
  have hne : i ≠ 0 := by omega
  have hif : ifNat i 1 0 = 0 := ite_eq_right hne
  rw [hif, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hult : u < ell t := Finset.mem_range.mp hu
  have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have hα : alpha u + 1 = 2 ^ u := by simp [alpha_eq_two_pow_sub_one]; omega
  rw [hα, ell_two_pow, ite_eq_right (by omega), mul_zero]

/-- Bounded exponentiation `bexp(x, i) = msp(f_aux(x, i) - 1, 2^(ℓ(x)))`
(`ArXiv_TCS.tex:1958-1964`): returns `2^i` for `i ≤ ℓ(x)` and `2^(ℓ(x))` for `i > ℓ(x)`. -/
def bexp (x i : ℕ) : ℕ :=
  msp (fAux x i - 1) (2 ^ ell x)

theorem bexp_eq_of_le {x i : ℕ} (hi : i ≤ ell x) :
    bexp x i = 2 ^ i := by
  unfold bexp msp
  rw [fAux_eq_of_le hi]
  have hlen : ell (2 ^ (ell x - i) - 1) = ell x - i := ell_alpha _
  rw [hlen]
  have hexp : 2 ^ ell x = 2 ^ i * 2 ^ (ell x - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hexp, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem bexp_eq_of_lt {x i : ℕ} (hi : ell x < i) :
    bexp x i = 2 ^ ell x := by
  unfold bexp msp
  rw [fAux_eq_zero_of_lt hi]
  simp

/-- Iterated smash clock `polyClock k x` whose length satisfies `ℓ(polyClock k x) ≥ (ℓ(x) + 1)^k`
(and `≥ ℓ(x)^k`). -/
def polyClock : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => smash (polyClock k x) (2 * x + 1)

theorem ell_polyClock_ge (k x : ℕ) :
    (ell x + 1) ^ k ≤ ell (polyClock k x) := by
  induction k with
  | zero => simp [polyClock]
  | succ k ih =>
    simp only [polyClock, smash, ell_two_pow, ell_two_mul_add_one]
    rw [pow_succ]
    have hmul := Nat.mul_le_mul_right (ell x + 1) ih
    omega

/-- Bounded minimum of a function `g(i)` over `i ≤ B` with filter `P(i) = 1`
(generalizing Lemma 3.35, `ArXiv_TCS.tex:2378-2381`).
When no index satisfies `P(i) = 1`, returns `defaultVal`. -/
noncomputable def boundedMinVal (B : ℕ) (g P : ℕ → ℕ) (defaultVal : ℕ) : ℕ := by
  classical
  exact if h : ∃ i ≤ B, P i = 1 then
    Nat.find (⟨g (Classical.choose h), Classical.choose h, (Classical.choose_spec h).1,
      (Classical.choose_spec h).2, rfl⟩ : ∃ v, ∃ i ≤ B, P i = 1 ∧ g i = v)
  else defaultVal

theorem boundedMinVal_spec {B : ℕ} {g P : ℕ → ℕ} {d : ℕ}
    (h : ∃ i ≤ B, P i = 1) :
    (∃ i ≤ B, P i = 1 ∧ g i = boundedMinVal B g P d) ∧
    (∀ i ≤ B, P i = 1 → boundedMinVal B g P d ≤ g i) := by
  classical
  have ex : ∃ v, ∃ i ≤ B, P i = 1 ∧ g i = v :=
    ⟨g (Classical.choose h), Classical.choose h, (Classical.choose_spec h).1,
      (Classical.choose_spec h).2, rfl⟩
  have heq : boundedMinVal B g P d = Nat.find ex := by
    simp [boundedMinVal, h]
  rw [heq]
  exact ⟨Nat.find_spec ex, fun i hi hpi => Nat.find_min' ex ⟨i, hi, hpi, rfl⟩⟩

theorem boundedMinVal_eq_default {B : ℕ} {g P : ℕ → ℕ} {d : ℕ}
    (h : ¬∃ i ≤ B, P i = 1) : boundedMinVal B g P d = d := by
  classical
  simp [boundedMinVal, h]

namespace HasACDLCore

variable {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
include H

theorem zero (p : ℕ) : Generated base S (fun _ : Fin p → ℕ => 0) :=
  Generated.comp0 (.basic (f := fun _ => 0) (H.hasBase 0 (by simp [acdlBase])))

theorem one (p : ℕ) : Generated base S (fun _ : Fin p → ℕ => 1) :=
  Generated.comp0 (.basic (f := fun _ => 1) (H.hasBase 0 (by simp [acdlBase])))

theorem add {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) : Generated base S (fun x => f x + g x) :=
  (Generated.comp2 (.basic (f := fun v => v 0 + v 1)
    (H.hasBase 2 (by simp [acdlBase]))) hf hg).of_eq fun _ => rfl

theorem sub {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) : Generated base S (fun x => f x - g x) :=
  (Generated.comp2 (.basic (f := fun v => v 0 - v 1)
    (H.hasBase 2 (by simp [acdlBase]))) hf hg).of_eq fun _ => rfl

theorem ell {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => Papers.arxiv_2508_19392.ell (f x)) :=
  (Generated.comp1 (.basic (f := fun v => Papers.arxiv_2508_19392.ell (v 0))
    (H.hasBase 1 (by simp [acdlBase]))) hf).of_eq fun _ => rfl

theorem sg {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => sgNat (f x)) :=
  (Generated.comp1 (.basic (f := fun v => sgNat (v 0))
    (H.hasBase 1 (by simp [acdlBase]))) hf).of_eq fun _ => rfl

theorem div2 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => f x / 2) :=
  (Generated.comp1 (.basic (f := fun v => v 0 / 2)
    (H.hasBase 1 (by simp [acdlBase]))) hf).of_eq fun _ => rfl

theorem const (p c : ℕ) : Generated base S (fun _ : Fin p → ℕ => c) := by
  induction c with
  | zero => exact H.zero p
  | succ c ih => exact H.add ih (H.one p)

theorem cosg {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => cosgNat (f x)) :=
  H.sub (H.one p) (H.sg hf)

theorem twoMul {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => 2 * f x) :=
  (H.add hf hf).of_eq fun x => by ring

theorem constMul (c : ℕ) {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => c * f x) := by
  induction c with
  | zero => exact (H.zero p).of_eq fun _ => by simp
  | succ c ih => exact (H.add ih hf).of_eq fun x => by ring

theorem binSucc0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => Papers.arxiv_2508_19392.binSucc0 (f x)) :=
  H.twoMul hf

theorem binSucc1 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => Papers.arxiv_2508_19392.binSucc1 (f x)) :=
  H.add (H.twoMul hf) (H.one p)

/-- Modulo 2 via `x - ⌊x / 2⌋ - ⌊x / 2⌋` (`ArXiv_TCS.tex:1807`). -/
theorem mod2 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => f x % 2) :=
  (H.sub (H.sub hf (H.div2 hf)) (H.div2 hf)).of_eq fun x => by omega

/-- Closure under `ℓ-ODE₁` derived from any active `hasODE1` flag. -/
theorem of_lenODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : Generated base S g) (hh : Generated base S h)
    (h01 : ∀ x y, h (Fin.cons x y) ≤ 1) :
    Generated base S (fun v : Fin (p + 1) → ℕ =>
      lenODE1 g (fun x y => h (Fin.cons x y)) (v 0) (Fin.tail v)) := by
  rcases H.hasODE1 with h1 | h2 | h2s | h1s
  · exact Generated.ode1 h1 hg hh (isLenODE1_lenODE1 h01)
  · have his : IsLenODE2 g (fun _ => 1) (fun x y => h (Fin.cons x y))
        (lenODE1 g (fun x y => h (Fin.cons x y))) := by
      rw [lenODE1_eq_lenODE2]
      exact ⟨isLenODE2Star_lenODE2 h01, fun _ _ _ => Nat.one_ne_zero⟩
    exact Generated.ode2 h2 hg (H.one p) hh his
  · have his : IsLenODE2Star g (fun _ => 1) (fun x y => h (Fin.cons x y))
        (lenODE1 g (fun x y => h (Fin.cons x y))) := by
      rw [lenODE1_eq_lenODE2]
      exact isLenODE2Star_lenODE2 h01
    exact Generated.ode2Star h2s hg (H.one p) hh his
  · have his : IsLenODE1Star g (fun x y => h (Fin.cons x y)) (fun _ _ => 1)
        (lenODE1 g (fun x y => h (Fin.cons x y))) := by
      have h1 := isLenODE1_lenODE1 (g := g) h01
      refine ⟨h01, fun _ _ => le_rfl, h1.2.1, fun x y => ?_⟩
      simpa [one_mul] using h1.2.2 x y
    exact Generated.ode1Star h1s hg hh (H.one (p + 1)) his

/-- Closure under `ℓ-ODE₃` derived from `hasODE3` or `hasODE4`. -/
theorem of_lenODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : Generated base S g) :
    Generated base S (fun v : Fin (p + 1) → ℕ => lenODE3 g (v 0) (Fin.tail v)) := by
  rcases H.hasODE3 with h3 | h4
  · exact Generated.ode3 h3 hg (isLenODE3_lenODE3 g)
  · have his : IsLenODE4 false g (fun _ => 1) (lenODE3 g) := by
      rw [remark_ODE4_subsumes.2]
      exact isLenODE4_lenODE4 false g (fun _ => 1)
    exact Generated.ode4 h4 hg (H.one p) his

/-- The binary smash function `#` (`ArXiv_TCS.tex:1812-1826`). -/
theorem smash_base : Generated base S (fun v : Fin 2 → ℕ => smash (v 0) (v 1)) := by
  rcases H.hasSmash with hb | h2 | hwk | h4 | h2s
  · exact .basic hb
  · have his : IsLenODE2 (p := 1) (fun _ => 1) (fun y => y 0) (fun _ _ => 0)
        (fun x y => smash x (y 0)) := by
      have heq : (fun x (y : Fin 1 → ℕ) => smash x (y 0)) =
          lenODE2 (fun _ => 1) (fun y => y 0) (fun _ _ => 0) := by
        funext x y; simp [smash, lenODE2_eq_sum, mul_comm]
      rw [heq]
      exact ⟨isLenODE2Star_lenODE2 (fun _ _ => Nat.zero_le 1),
        fun _ _ h => absurd h Nat.zero_ne_one⟩
    exact (Generated.ode2 h2 (H.one 1) (.proj 0) (H.zero 2) his).of_eq fun v => rfl
  · have his : IsWkODE2 (p := 0) (fun _ => 1) (fun x y => smash x (y 0)) := by
      have heq : (fun x (y : Fin 1 → ℕ) => smash x (y 0)) = wkODE2 (fun _ => 1) := by
        funext x y; simp [smash, wkODE2_eq_mul_pow, mul_comm]
      rw [heq]
      exact isWkODE2_wkODE2 (fun _ => 1)
    exact (Generated.wkOde2 hwk (H.one 1) his).of_eq fun v => rfl
  · have his : IsLenODE4 (p := 1) true (fun _ => 1) (fun y => y 0)
        (fun x y => smash x (y 0)) := by
      have heq : (fun x (y : Fin 1 → ℕ) => smash x (y 0)) =
          lenODE4 true (fun _ => 1) (fun y => y 0) := by
        funext x y; simp [smash, lenODE4_eq_ite, mul_comm]
      rw [heq]
      exact isLenODE4_lenODE4 true (fun _ => 1) (fun y => y 0)
    exact (Generated.ode4 h4 (H.one 1) (.proj 0) his).of_eq fun v => rfl
  · have his : IsLenODE2Star (p := 1) (fun _ => 1) (fun y => y 0) (fun _ _ => 0)
        (fun x y => smash x (y 0)) := by
      have heq : (fun x (y : Fin 1 → ℕ) => smash x (y 0)) =
          lenODE2 (fun _ => 1) (fun y => y 0) (fun _ _ => 0) := by
        funext x y; simp [smash, lenODE2_eq_sum, mul_comm]
      rw [heq]
      exact isLenODE2Star_lenODE2 (fun _ _ => Nat.zero_le 1)
    exact (Generated.ode2Star h2s (H.one 1) (.proj 0) (H.zero 2) his).of_eq fun v => rfl

theorem smash {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) :
    Generated base S (fun x => Papers.arxiv_2508_19392.smash (f x) (g x)) :=
  (Generated.comp2 H.smash_base hf hg).of_eq fun _ => rfl

/-- `2^(ℓ(x)) * y` via `ℓ-ODE₁` (`ArXiv_TCS.tex:869-870, 1894`). -/
theorem twoPowEllMul_base :
    Generated base S (fun v : Fin 2 → ℕ => 2 ^ Papers.arxiv_2508_19392.ell (v 0) * v 1) := by
  exact (H.of_lenODE1 (p := 1) (.proj 0) (H.zero 2) (fun _ _ => Nat.zero_le 1)).of_eq fun v => by
    simp [lenODE1_eq_sum, Fin.tail]

theorem twoPowEllMul {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) :
    Generated base S (fun x => 2 ^ Papers.arxiv_2508_19392.ell (f x) * g x) :=
  (Generated.comp2 H.twoPowEllMul_base hf hg).of_eq fun _ => rfl

theorem twoPowEll {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => 2 ^ Papers.arxiv_2508_19392.ell (f x)) :=
  (H.twoPowEllMul hf (H.one p)).of_eq fun x => by simp

/-- Log most significant part `msp(x, y) = ⌊y / 2^(ℓ(x))⌋` via `ℓ-ODE₃`
(`ArXiv_TCS.tex:1868-1877`). -/
theorem msp_base : Generated base S (fun v : Fin 2 → ℕ => msp (v 0) (v 1)) :=
  (H.of_lenODE3 (p := 1) (.proj 0)).of_eq fun v => by simp [lenODE3_eq_div_pow, msp, Fin.tail]

theorem msp {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) :
    Generated base S (fun x => Papers.arxiv_2508_19392.msp (f x) (g x)) :=
  (Generated.comp2 H.msp_base hf hg).of_eq fun _ => rfl

/-- Basic conditional `if(x, y, z)` (`ArXiv_TCS.tex:1885-1901`). -/
theorem ifNat {p : ℕ} {c t e : (Fin p → ℕ) → ℕ}
    (hc : Generated base S c) (ht : Generated base S t) (he : Generated base S e) :
    Generated base S (fun x => Papers.arxiv_2508_19392.ifNat (c x) (t x) (e x)) := by
  have h1 := H.sub (H.twoPowEllMul (H.cosg hc) ht) ht
  have h2 := H.sub (H.twoPowEllMul (H.sg hc) he) he
  exact (H.add h1 h2).of_eq fun x => by
    rw [ifNat_eq_ite]
    by_cases hx : c x = 0
    · simp [hx, cosgNat_eq_sub, sgNat_eq_ite]
      omega
    · have hpos : 0 < c x := Nat.pos_of_ne_zero hx
      simp [hx, cosgNat_pos hpos, sgNat_pos hpos]
      omega

/-- General conditional `cond(x, v, y, z)` (`ArXiv_TCS.tex:1903-1908`): `y` if `x < v` else `z`. -/
theorem condNat {p : ℕ} {a b t e : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b)
    (ht : Generated base S t) (he : Generated base S e) :
    Generated base S (fun x => Papers.arxiv_2508_19392.condNat (a x) (b x) (t x) (e x)) :=
  (H.ifNat (H.cosg (H.sub hb ha)) ht he).of_eq fun x => by
    rw [condNat_eq_ite, ifNat_eq_ite]
    by_cases hlt : a x < b x
    · have hpos : 0 < b x - a x := by omega
      simp [hlt, cosgNat_pos hpos]
    · have h0 : b x - a x = 0 := by omega
      simp [hlt, h0, cosgNat_eq_sub]

/-- Equality indicator: `1` if `a = b`, `0` otherwise. -/
theorem eqInd {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x => if a x = b x then 1 else 0) :=
  (H.ifNat (H.add (H.sub ha hb) (H.sub hb ha)) (H.one p) (H.zero p)).of_eq fun x => by
    rw [ifNat_eq_ite]
    by_cases h : a x = b x
    · simp [h]
    · simp [h]; omega

/-- Strict-order indicator: `1` if `a < b`, `0` otherwise. -/
theorem ltInd {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x => if a x < b x then 1 else 0) :=
  (H.sg (H.sub hb ha)).of_eq fun x => by
    by_cases h : a x < b x
    · simp [h, sgNat_pos (show 0 < b x - a x by omega)]
    · simp [h, show b x - a x = 0 by omega]

/-- Weak-order indicator: `1` if `a ≤ b`, `0` otherwise. -/
theorem leInd {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x => if a x ≤ b x then 1 else 0) :=
  (H.cosg (H.sub ha hb)).of_eq fun x => by
    by_cases h : a x ≤ b x
    · simp [h, show a x - b x = 0 by omega]
    · simp [h, cosgNat_pos (show 0 < a x - b x by omega)]

/-- Special bit function `bit(x, y) = msp(y, x) - 2 * msp(2y + 1, x)`
(`ArXiv_TCS.tex:1931-1936`). -/
theorem specialBit {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (hg : Generated base S g) :
    Generated base S (fun x => Papers.arxiv_2508_19392.specialBit (f x) (g x)) :=
  (H.sub (H.msp hg hf) (H.twoMul (H.msp (H.binSucc1 hg) hf))).of_eq fun x => by
    simp only [specialBit_eq_bitFun, bitFun_eq_div_mod, msp_eq_div,
      binSucc1_eq_two_mul_add_one, ell_two_mul_add_one, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

theorem fAux_gen {p : ℕ} {t i : (Fin p → ℕ) → ℕ}
    (ht : Generated base S t) (hi : Generated base S i) :
    Generated base S (fun x => fAux (t x) (i x)) := by
  have hbase : Generated base S (fun v : Fin 2 → ℕ => fAux (v 0) (v 1)) := by
    have hg : Generated base S (fun y : Fin 1 → ℕ =>
        Papers.arxiv_2508_19392.ifNat (y 0) 1 0) :=
      H.ifNat (.proj 0) (H.one 1) (H.zero 1)
    have hh : Generated base S (fun v : Fin 2 → ℕ =>
        if Papers.arxiv_2508_19392.ell (v 0 + 1) = v 1 then 1 else 0) :=
      H.eqInd (H.ell (H.add (.proj 0) (H.one 2))) (.proj 1)
    have h01 : ∀ s (y : Fin 1 → ℕ),
        (if Papers.arxiv_2508_19392.ell (s + 1) = y 0 then 1 else 0) ≤ 1 := by
      intro s y; split_ifs <;> omega
    exact (H.of_lenODE1 hg hh h01).of_eq fun v => by
      dsimp only [fAux, lenODE1_eq_sum]
      congr 1
  exact (Generated.comp2 hbase ht hi).of_eq fun _ => rfl

theorem bexp_gen {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (hg : Generated base S g) :
    Generated base S (fun x => bexp (f x) (g x)) :=
  H.msp (H.sub (H.fAux_gen hf hg) (H.one p)) (H.twoPowEll hf)

/-- The `BIT` function `BIT(x, y) = bit(x, bexp(x, y) - 1)` (`ArXiv_TCS.tex:1860-1863`). -/
theorem bitFun_gen {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : Generated base S f) (hg : Generated base S g) :
    Generated base S (fun x => bitFun (f x) (g x)) :=
  (H.specialBit hf (H.sub (H.bexp_gen hf hg) (H.one p))).of_eq fun x => by
    simp only [specialBit_eq_bitFun]
    by_cases hle : g x ≤ Papers.arxiv_2508_19392.ell (f x)
    · rw [bexp_eq_of_le hle]
      have hα : Papers.arxiv_2508_19392.ell (2 ^ g x - 1) = g x := ell_alpha _
      rw [hα]
    · have hlt : Papers.arxiv_2508_19392.ell (f x) < g x := by omega
      rw [bexp_eq_of_lt hlt]
      have hα : Papers.arxiv_2508_19392.ell (2 ^ Papers.arxiv_2508_19392.ell (f x) - 1) =
          Papers.arxiv_2508_19392.ell (f x) := ell_alpha _
      rw [hα, bitFun_eq_zero_of_ell_le le_rfl, bitFun_eq_zero_of_ell_le (by omega)]

/-- Simulation of the `CRN` schema via `ℓ-ODE₁` (Section 3.2.3, `ArXiv_TCS.tex:1980-1996`). -/
theorem of_crn {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : Generated base S g) (hh₀ : Generated base S h₀) (hh₁ : Generated base S h₁)
    (hf : IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f) :
    Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) := by
  let stepH : (Fin (p + 2) → ℕ) → ℕ := fun w =>
    let t := w 0
    let x := w 1
    let y : Fin p → ℕ := fun i => w i.succ.succ
    let sh := fAux x (Papers.arxiv_2508_19392.ell (t + 1))
    let pref := Papers.arxiv_2508_19392.msp sh x
    Papers.arxiv_2508_19392.ifNat
      (Papers.arxiv_2508_19392.specialBit x (sh - 1))
      (h₀ (Fin.cons pref y))
      (h₁ (Fin.cons pref y))
  have hStep : Generated base S stepH := by
    have hsh : Generated base S (fun w : Fin (p + 2) → ℕ =>
        fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1))) :=
      H.fAux_gen (.proj 1) (H.ell (H.add (.proj 0) (H.one (p + 2))))
    have hpref : Generated base S (fun w : Fin (p + 2) → ℕ =>
        Papers.arxiv_2508_19392.msp (fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1)))
          (w 1)) :=
      H.msp hsh (.proj 1)
    have hbit : Generated base S (fun w : Fin (p + 2) → ℕ =>
        Papers.arxiv_2508_19392.specialBit (w 1)
          (fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1)) - 1)) :=
      H.specialBit (.proj 1) (H.sub hsh (H.one (p + 2)))
    have h0' : Generated base S (fun w : Fin (p + 2) → ℕ =>
        h₀ (Fin.cons (Papers.arxiv_2508_19392.msp
          (fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1))) (w 1))
          (fun i => w i.succ.succ))) :=
      Generated.apply_cons hh₀ hpref (fun i => .proj i.succ.succ)
    have h1' : Generated base S (fun w : Fin (p + 2) → ℕ =>
        h₁ (Fin.cons (Papers.arxiv_2508_19392.msp
          (fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1))) (w 1))
          (fun i => w i.succ.succ))) :=
      Generated.apply_cons hh₁ hpref (fun i => .proj i.succ.succ)
    exact H.ifNat hbit h0' h1'
  have hStep01 : ∀ t (xy : Fin (p + 1) → ℕ), stepH (Fin.cons t xy) ≤ 1 := by
    intro t xy
    dsimp only [stepH, ifNat_eq_ite]
    split_ifs
    · exact hf.1 _ _
    · exact hf.2.1 _ _
  have hg' : Generated base S (fun xy : Fin (p + 1) → ℕ => g (Fin.tail xy)) :=
    Generated.reindex hg Fin.succ
  have hF : Generated base S (fun w : Fin (p + 2) → ℕ =>
      lenODE1 (fun xy : Fin (p + 1) → ℕ => g (Fin.tail xy))
        (fun t xy => stepH (Fin.cons t xy)) (w 0) (Fin.tail w)) :=
    H.of_lenODE1 hg' hStep hStep01
  have hdiag : Generated base S (fun v : Fin (p + 1) → ℕ =>
      lenODE1 (fun xy : Fin (p + 1) → ℕ => g (Fin.tail xy))
        (fun t xy => stepH (Fin.cons t xy)) (v 0) v) :=
    (Generated.apply_cons hF (.proj 0) (fun j => .proj j)).of_eq fun v => by simp
  refine hdiag.of_eq fun v => ?_
  suffices hmain : ∀ (x : ℕ) (y : Fin p → ℕ),
      lenODE1 (fun xy : Fin (p + 1) → ℕ => g (Fin.tail xy))
        (fun t xy => stepH (Fin.cons t xy)) x (Fin.cons x y) = f x y by
    have hv : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    rw [← hv]
    exact hmain (v 0) (Fin.tail v)
  intro x y
  -- Auxiliary lemma: `F(t, x, y)` computes `f(⌊x / 2^(ℓ(x) - ℓ(t))⌋, y)` for `ℓ(t) ≤ ℓ(x)`.
  suffices hgen : ∀ k ≤ Papers.arxiv_2508_19392.ell x,
      2 ^ k * g y + ∑ u ∈ range k, 2 ^ (k - u - 1) * stepH (Fin.cons (alpha u) (Fin.cons x y)) =
        f (x / 2 ^ (Papers.arxiv_2508_19392.ell x - k)) y by
    have := hgen (Papers.arxiv_2508_19392.ell x) le_rfl
    simpa [lenODE1_eq_sum] using this
  intro k hk
  induction k with
  | zero =>
    have hdiv : x / 2 ^ Papers.arxiv_2508_19392.ell x = 0 :=
      Nat.div_eq_of_lt (lt_two_pow_ell x)
    simp [hdiv, hf.2.2.1]
  | succ k ih =>
    have hk' : k ≤ Papers.arxiv_2508_19392.ell x := by omega
    have hprev := ih hk'
    set d := Papers.arxiv_2508_19392.ell x - (k + 1)
    set q := x / 2 ^ (d + 1)
    have hq_eq : x / 2 ^ (Papers.arxiv_2508_19392.ell x - k) = q := by
      congr 2; omega
    rw [hq_eq] at hprev
    have hstep_val : stepH (Fin.cons (alpha k) (Fin.cons x y)) =
        if bitFun x d = 0 then h₀ (Fin.cons q y) else h₁ (Fin.cons q y) := by
      have hα : Papers.arxiv_2508_19392.ell (alpha k + 1) = k + 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : alpha k + 1 = 2 ^ k := by simp [alpha_eq_two_pow_sub_one]; omega
        rw [this, ell_two_pow]
      have hsh : fAux x (k + 1) = 2 ^ d := fAux_eq_of_le hk
      have hlen1 : Papers.arxiv_2508_19392.ell (2 ^ d - 1) = d := ell_alpha d
      have hlen2 : Papers.arxiv_2508_19392.ell (2 ^ d) = d + 1 := ell_two_pow d
      let w : Fin (p + 2) → ℕ := Fin.cons (alpha k) (Fin.cons x y)
      have h0v : w 0 = alpha k := rfl
      have h1v : w 1 = x := rfl
      have htv : (fun i : Fin p => w i.succ.succ) = y := rfl
      change Papers.arxiv_2508_19392.ifNat
        (Papers.arxiv_2508_19392.specialBit (w 1)
          (fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1)) - 1))
        (h₀ (Fin.cons (Papers.arxiv_2508_19392.msp
          (fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1))) (w 1))
          (fun i => w i.succ.succ)))
        (h₁ (Fin.cons (Papers.arxiv_2508_19392.msp
          (fAux (w 1) (Papers.arxiv_2508_19392.ell (w 0 + 1))) (w 1))
          (fun i => w i.succ.succ))) = _
      rw [h0v, h1v, htv, hα, hsh]
      simp only [specialBit_eq_bitFun, msp_eq_div,
        hlen1, hlen2, ifNat_eq_ite, q]
    have hsum_step :
        2 ^ (k + 1) * g y +
          ∑ u ∈ range (k + 1), 2 ^ (k + 1 - u - 1) *
            stepH (Fin.cons (alpha u) (Fin.cons x y)) =
        2 * (2 ^ k * g y +
          ∑ u ∈ range k, 2 ^ (k - u - 1) *
            stepH (Fin.cons (alpha u) (Fin.cons x y))) +
          stepH (Fin.cons (alpha k) (Fin.cons x y)) := by
      rw [pow_succ', Finset.sum_range_succ, show k + 1 - k - 1 = 0 by omega, pow_zero, one_mul]
      have hs : ∑ u ∈ range k, 2 ^ (k + 1 - u - 1) *
            stepH (Fin.cons (alpha u) (Fin.cons x y)) =
          2 * ∑ u ∈ range k, 2 ^ (k - u - 1) *
            stepH (Fin.cons (alpha u) (Fin.cons x y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hlt : u < k := Finset.mem_range.mp hu
        rw [show k + 1 - u - 1 = (k - u - 1) + 1 by omega, pow_succ']
        ring
      rw [hs]
      ring
    rw [hsum_step, hprev, hstep_val]
    have hdiv_step : x / 2 ^ d = 2 * q + bitFun x d := by
      have : x / 2 ^ d / 2 = q := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      simp only [bitFun_eq_div_mod]
      omega
    rw [hdiv_step]
    by_cases hb : bitFun x d = 0
    · rw [ite_eq_left hb, hb, add_zero]
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hlt : x < 2 ^ (d + 1) := by
          have : x / 2 ^ (d + 1) = 0 := hq0
          exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this
        have hle_ell : Papers.arxiv_2508_19392.ell x ≤ d + 1 := ell_le_iff.mpr hlt
        have hk0 : k = 0 := by omega
        have hd_eq : d + 1 = Papers.arxiv_2508_19392.ell x := by omega
        have hxpos : 0 < x := ell_pos_iff.mp (by omega)
        have hge : 2 ^ d ≤ x := by
          have := two_pow_ell_sub_one_le hxpos
          rwa [show Papers.arxiv_2508_19392.ell x - 1 = d by omega] at this
        have hq1 : x / 2 ^ d = 1 := by
          have : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
          have h1 : 1 ≤ x / 2 ^ d := Nat.div_pos hge (Nat.two_pow_pos d)
          have h2 : x / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by omega)
          omega
        simp only [bitFun_eq_div_mod, hq1] at hb
        omega
      exact (hf.2.2.2.1 q y hq_ne).symm
    · have hb1 : bitFun x d = 1 := by
        have := bitFun_le_one x d; omega
      rw [ite_eq_right hb, hb1]
      exact (hf.2.2.2.2 q y).symm

/-- Every function in Clote's `𝒜₀` belongs to any `HasACDLCore` algebra
(Section 3.2, `ArXiv_TCS.tex:1789-2014`). -/
theorem cloteA0_subset : FuncClassSub CloteA0 (genClass base S) := by
  intro p f hf
  induction hf with
  | @basic p f h =>
    cases p with
    | zero =>
      simp only [cloteA0Base, Set.mem_singleton_iff] at h
      subst h; exact H.zero 0
    | succ n =>
      cases n with
      | zero =>
        simp only [cloteA0Base, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl
        · exact H.binSucc0 (.proj 0)
        · exact H.binSucc1 (.proj 0)
        · exact H.ell (.proj 0)
      | succ m =>
        cases m with
        | zero =>
          simp only [cloteA0Base, Set.mem_insert_iff, Set.mem_singleton_iff] at h
          rcases h with rfl | rfl
          · exact H.bitFun_gen (.proj 0) (.proj 1)
          · exact H.smash_base
        | succ _ => simp [cloteA0Base] at h
  | proj i => exact .proj i
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn _ _ _ _ his ihg ih0 ih1 => exact H.of_crn ihg ih0 ih1 his
  | ode1 h => simp at h
  | ode2 h => simp at h
  | wkOde2 h => simp at h
  | ode3 h => simp at h
  | ode4 h => simp at h
  | ode2Star h => simp at h
  | ode1Star h => simp at h

/-! ### Bounded quantifiers, polynomial clocks, small multiplication, and Lemma 3.35 (`min`) -/

/-- Bounded existential quantifier `∃ z ≤ ℓ(M(x)), P(z, x) = 1` (Remark 3.10). -/
theorem boundedExists {p : ℕ} {M : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hP : Generated base S P)
    (h01 : ∀ z x, P (Fin.cons z x) ≤ 1) :
    Generated base S (fun x => by
      classical exact if ∃ z ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons z x) = 1
        then 1 else 0) := by
  have hg : Generated base S (fun x => P (Fin.cons 0 x)) :=
    Generated.apply_cons hP (H.zero p) (fun j => .proj j)
  have hh : Generated base S (fun v : Fin (p + 1) → ℕ =>
      P (Fin.cons (Papers.arxiv_2508_19392.ell (v 0 + 1)) (Fin.tail v))) :=
    Generated.apply_cons hP (H.ell (H.add (.proj 0) (H.one (p + 1)))) (fun j => .proj j.succ)
  have hode := H.of_lenODE1 hg hh (fun t y => by simpa using h01 _ y)
  have hcomp := H.sg (Generated.apply_cons hode hM (fun j => .proj j))
  refine hcomp.of_eq fun x => ?_
  classical
  have hiff := bounded_exists_via_lenODE1 (fun z y => P (Fin.cons z y) = 1) (M x) x
  have hconv : lenODE1 (fun y => if P (Fin.cons 0 y) = 1 then 1 else 0)
      (fun t y => if P (Fin.cons (Papers.arxiv_2508_19392.ell (t + 1)) y) = 1 then 1 else 0)
      (M x) x =
      lenODE1 (fun y => P (Fin.cons 0 y))
        (fun t y => P (Fin.cons (Papers.arxiv_2508_19392.ell (t + 1)) y)) (M x) x := by
    have h0 : ∀ y, (if P (Fin.cons 0 y) = 1 then 1 else 0) = P (Fin.cons 0 y) := fun y => by
      have := h01 0 y; split_ifs <;> omega
    have h1 : ∀ t y,
        (if P (Fin.cons (Papers.arxiv_2508_19392.ell (t + 1)) y) = 1 then 1 else 0) =
        P (Fin.cons (Papers.arxiv_2508_19392.ell (t + 1)) y) := fun t y => by
      have := h01 (Papers.arxiv_2508_19392.ell (t + 1)) y; split_ifs <;> omega
    simp only [lenODE1_eq_sum, h0, h1]
  rw [hconv] at hiff
  have hsgle := sgNat_le_one (lenODE1 (fun y => P (Fin.cons 0 y))
    (fun t y => P (Fin.cons (Papers.arxiv_2508_19392.ell (t + 1)) y)) (M x) x)
  change sgNat (lenODE1 (fun y => P (Fin.cons 0 y))
    (fun t y => P (Fin.cons (Papers.arxiv_2508_19392.ell (t + 1)) y)) (M x) x) = _
  split_ifs with hex
  · exact hiff.mpr hex
  · have hne : sgNat _ ≠ 1 := fun h => hex (hiff.mp h)
    omega

/-- Bounded universal quantifier `∀ z ≤ ℓ(M(x)), P(z, x) = 1` (Remark 3.10). -/
theorem boundedForall {p : ℕ} {M : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hP : Generated base S P)
    (h01 : ∀ z x, P (Fin.cons z x) ≤ 1) :
    Generated base S (fun x => by
      classical exact if ∀ z ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons z x) = 1
        then 1 else 0) := by
  have hnot := H.boundedExists hM (H.cosg hP) (fun z x => cosgNat_le_one _)
  refine (H.cosg hnot).of_eq fun x => ?_
  classical
  have hiff : (∃ z ≤ Papers.arxiv_2508_19392.ell (M x), cosgNat (P (Fin.cons z x)) = 1) ↔
      ¬∀ z ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons z x) = 1 := by
    push Not
    refine exists_congr fun z => and_congr_right fun _ => ?_
    have hle := h01 z x
    interval_cases P (Fin.cons z x) <;> simp [cosgNat_eq_sub, sgNat_eq_ite]
  by_cases hall : ∀ z ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons z x) = 1
  · have hne : ¬∃ z ≤ Papers.arxiv_2508_19392.ell (M x), cosgNat (P (Fin.cons z x)) = 1 :=
      fun h => (hiff.mp h) hall
    rw [ite_eq_right hne, ite_eq_left hall, cosgNat_zero]
  · have hex : ∃ z ≤ Papers.arxiv_2508_19392.ell (M x), cosgNat (P (Fin.cons z x)) = 1 :=
      hiff.mpr hall
    rw [ite_eq_left hex, ite_eq_right hall, cosgNat_pos Nat.one_pos]

theorem polyClock_gen (k : ℕ) {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => polyClock k (f x)) := by
  induction k with
  | zero => exact H.one p
  | succ k ih => exact H.smash ih (H.binSucc1 hf)

/-- Small-number multiplication: for `a(x), b(x) ≤ ℓ(M(x))`, `a(x) * b(x)` is in `Generated` via
`ℓ((bexp(M, a) - 1) # (bexp(M, b) - 1)) - 1`. -/
theorem smallMul {p : ℕ} {M a b : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (ha : Generated base S a) (hb : Generated base S b)
    (hleA : ∀ x, a x ≤ Papers.arxiv_2508_19392.ell (M x))
    (hleB : ∀ x, b x ≤ Papers.arxiv_2508_19392.ell (M x)) :
    Generated base S (fun x => a x * b x) := by
  have h1 := H.sub (H.bexp_gen hM ha) (H.one p)
  have h2 := H.sub (H.bexp_gen hM hb) (H.one p)
  exact (H.sub (H.ell (H.smash h1 h2)) (H.one p)).of_eq fun x => by
    rw [bexp_eq_of_le (hleA x), bexp_eq_of_le (hleB x), smash_eq_pow]
    have ha' : Papers.arxiv_2508_19392.ell (2 ^ a x - 1) = a x := ell_alpha _
    have hb' : Papers.arxiv_2508_19392.ell (2 ^ b x - 1) = b x := ell_alpha _
    rw [ha', hb', ell_two_pow]
    omega

/-- Small power `a(x)^k` for fixed exponent `k` and `a(x) ≤ ℓ(M(x))` via `polyClock`. -/
theorem ellPow_gen (k : ℕ) {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => Papers.arxiv_2508_19392.ell (f x) ^ k) := by
  induction k with
  | zero => exact (H.one p).of_eq fun _ => by simp
  | succ k ih =>
    have hM := H.polyClock_gen (k + 1) hf
    refine (H.smallMul hM ih (H.ell hf) ?_ ?_).of_eq fun x => by rw [pow_succ]
    · intro x
      have h1 : Papers.arxiv_2508_19392.ell (f x) ^ k ≤
          (Papers.arxiv_2508_19392.ell (f x) + 1) ^ k :=
        Nat.pow_le_pow_left (Nat.le_succ _) k
      have h2 : (Papers.arxiv_2508_19392.ell (f x) + 1) ^ k ≤
          (Papers.arxiv_2508_19392.ell (f x) + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k)
      exact (h1.trans h2).trans (ell_polyClock_ge (k + 1) (f x))
    · intro x
      have h1 : Papers.arxiv_2508_19392.ell (f x) ≤
          (Papers.arxiv_2508_19392.ell (f x) + 1) ^ (k + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)
      exact h1.trans (ell_polyClock_ge (k + 1) (f x))

/-- Bit reconstruction: if `b(j, x) ∈ {0, 1}` is in `Generated` and `L(x) ≤ ℓ(M(x))`, then
`∑_{j < L(x)} b(j, x) * 2^j` is in `Generated` via `ℓ-ODE₁` + `msp`. -/
theorem bitReconstruct {p : ℕ} {M : (Fin p → ℕ) → ℕ} {b : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hb : Generated base S b)
    (h01 : ∀ j x, b (Fin.cons j x) ≤ 1) :
    Generated base S (fun x =>
      ∑ j ∈ range (Papers.arxiv_2508_19392.ell (M x)), b (Fin.cons j x) * 2 ^ j) := by
  have hh : Generated base S (fun v : Fin (p + 1) → ℕ =>
      b (Fin.cons (Papers.arxiv_2508_19392.ell (M (Fin.tail v)) -
        Papers.arxiv_2508_19392.ell (v 0 + 1)) (Fin.tail v))) :=
    Generated.apply_cons hb
      (H.sub (H.ell (Generated.reindex hM Fin.succ))
        (H.ell (H.add (.proj 0) (H.one (p + 1)))))
      (fun j => .proj j.succ)
  have hode := H.of_lenODE1 (H.zero p) hh (fun t y => by simpa using h01 _ y)
  refine (Generated.apply_cons hode hM (fun j => .proj j)).of_eq fun x => ?_
  simp only [lenODE1_eq_sum, mul_zero, zero_add, Fin.cons_zero, Fin.tail_cons]
  have hrev : ∀ u ∈ range (Papers.arxiv_2508_19392.ell (M x)),
      2 ^ (Papers.arxiv_2508_19392.ell (M x) - u - 1) *
        b (Fin.cons (Papers.arxiv_2508_19392.ell (M x) -
          Papers.arxiv_2508_19392.ell (alpha u + 1)) x) =
      b (Fin.cons (Papers.arxiv_2508_19392.ell (M x) - 1 - u) x) *
        2 ^ (Papers.arxiv_2508_19392.ell (M x) - 1 - u) := by
    intro u _
    have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    have hα : alpha u + 1 = 2 ^ u := by simp [alpha_eq_two_pow_sub_one]; omega
    rw [hα, ell_two_pow, show Papers.arxiv_2508_19392.ell (M x) - (u + 1) =
        Papers.arxiv_2508_19392.ell (M x) - 1 - u by omega,
      show Papers.arxiv_2508_19392.ell (M x) - u - 1 =
        Papers.arxiv_2508_19392.ell (M x) - 1 - u by omega, mul_comm]
  rw [Finset.sum_congr rfl hrev]
  exact Finset.sum_range_reflect (fun j => b (Fin.cons j x) * 2 ^ j) _

/-- Bounded minimum `boundedMinVal (B x) (fun i => g (Fin.cons i x)) (fun i => P (Fin.cons i x)) d`
is in `Generated` whenever `B(x) ≤ ℓ(M(x))` and `g(i, x) < 2^(ℓ(N(x)))` for `i ≤ B(x)`.
Covers Lemma 3.35 (`ArXiv_TCS.tex:2378-2381`) in full generality. -/
theorem boundedMin_gen {p : ℕ} {M N B d : (Fin p → ℕ) → ℕ} {g P : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hN : Generated base S N) (hB : Generated base S B)
    (hd : Generated base S d) (hg : Generated base S g) (hP : Generated base S P)
    (hBM : ∀ x, B x ≤ Papers.arxiv_2508_19392.ell (M x))
    (hgN : ∀ i x, i ≤ B x → P (Fin.cons i x) = 1 →
      g (Fin.cons i x) < 2 ^ Papers.arxiv_2508_19392.ell (N x)) :
    Generated base S (fun x =>
      boundedMinVal (B x) (fun i => g (Fin.cons i x)) (fun i => P (Fin.cons i x)) (d x)) := by
  -- `inDom(i, x) = 1` iff `i ≤ B x ∧ P(i, x) = 1`;
  -- `isMin(i, x) = 1` iff `i` minimizes `g(·, x)` on `inDom`.
  let inDom : (Fin (p + 1) → ℕ) → ℕ := fun v =>
    if v 0 ≤ B (Fin.tail v) ∧ P v = 1 then 1 else 0
  have hInDom : Generated base S inDom := by
    have h1 := H.leInd (.proj 0) (Generated.reindex hB Fin.succ)
    have h2 := H.eqInd hP (H.one (p + 1))
    exact (H.ifNat h1 (H.zero (p + 1)) h2).of_eq fun v => by
      dsimp only [inDom, ifNat_eq_ite]
      have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
      rw [htail]
      by_cases hle : v 0 ≤ B (Fin.tail v) <;> by_cases hp : P v = 1 <;> simp [hle, hp]
  -- `leAt(j, i, x) = 1` iff `inDom(j, x) = 1 → g(i, x) ≤ g(j, x)`.
  let leAt : (Fin (p + 2) → ℕ) → ℕ := fun w =>
    let j := w 0
    let i := w 1
    let x := fun r : Fin p => w r.succ.succ
    if inDom (Fin.cons j x) = 1 → g (Fin.cons i x) ≤ g (Fin.cons j x) then 1 else 0
  have hLeAt : Generated base S leAt := by
    have hdom : Generated base S (fun w : Fin (p + 2) → ℕ =>
        inDom (Fin.cons (w 0) (fun r => w r.succ.succ))) :=
      Generated.apply_cons hInDom (.proj 0) (fun r => .proj r.succ.succ)
    have hgi : Generated base S (fun w : Fin (p + 2) → ℕ =>
        g (Fin.cons (w 1) (fun r => w r.succ.succ))) :=
      Generated.apply_cons hg (.proj 1) (fun r => .proj r.succ.succ)
    have hgj : Generated base S (fun w : Fin (p + 2) → ℕ =>
        g (Fin.cons (w 0) (fun r => w r.succ.succ))) :=
      Generated.apply_cons hg (.proj 0) (fun r => .proj r.succ.succ)
    exact (H.ifNat hdom (H.one (p + 2)) (H.leInd hgi hgj)).of_eq fun w => by
      dsimp only [leAt, ifNat_eq_ite]
      have h01 : inDom (Fin.cons (w 0) (fun r => w r.succ.succ)) ≤ 1 := by
        dsimp only [inDom]; split_ifs <;> omega
      by_cases hd0 : inDom (Fin.cons (w 0) (fun r => w r.succ.succ)) = 0
      · simp [hd0]
      · have hd1 : inDom (Fin.cons (w 0) (fun r => w r.succ.succ)) = 1 := by omega
        simp [hd1]
  have hAllLe : Generated base S (fun v : Fin (p + 1) → ℕ => by
      classical
      exact if (∀ j ≤ Papers.arxiv_2508_19392.ell (M (Fin.tail v)), leAt (Fin.cons j v) = 1)
        then 1 else 0) :=
    H.boundedForall (Generated.reindex hM Fin.succ) hLeAt (fun j v => by
      dsimp only [leAt]; split_ifs <;> omega)
  -- `isMin(i, x) = 1` iff `inDom(i, x) = 1` and `∀ j ≤ ℓ(M x), leAt(j, i, x) = 1`.
  let isMin : (Fin (p + 1) → ℕ) → ℕ := fun v => by
    classical
    exact if inDom v = 1 ∧
        (∀ j ≤ Papers.arxiv_2508_19392.ell (M (Fin.tail v)), leAt (Fin.cons j v) = 1)
      then 1 else 0
  have hIsMin : Generated base S isMin :=
    (H.ifNat hInDom (H.zero (p + 1)) hAllLe).of_eq fun v => by
      classical
      dsimp only [isMin, ifNat_eq_ite]
      have h01 : inDom v ≤ 1 := by dsimp only [inDom]; split_ifs <;> omega
      by_cases h0 : inDom v = 0
      · simp [h0]
      · have h1 : inDom v = 1 := by omega
        simp [h1]
  -- `minBit(b, x) = 1` iff `∃ i ≤ ℓ(M x), isMin(i, x) = 1 ∧ BIT(g(i, x), b) = 1`.
  let witnessBit : (Fin (p + 2) → ℕ) → ℕ := fun w =>
    let i := w 0
    let b := w 1
    let x := fun r : Fin p => w r.succ.succ
    if isMin (Fin.cons i x) = 1 ∧ bitFun (g (Fin.cons i x)) b = 1 then 1 else 0
  have hWitBit : Generated base S witnessBit := by
    have hm : Generated base S (fun w : Fin (p + 2) → ℕ =>
        isMin (Fin.cons (w 0) (fun r => w r.succ.succ))) :=
      Generated.apply_cons hIsMin (.proj 0) (fun r => .proj r.succ.succ)
    have hgi : Generated base S (fun w : Fin (p + 2) → ℕ =>
        g (Fin.cons (w 0) (fun r => w r.succ.succ))) :=
      Generated.apply_cons hg (.proj 0) (fun r => .proj r.succ.succ)
    have hbit := H.bitFun_gen hgi (.proj 1)
    exact (H.ifNat hm (H.zero (p + 2)) hbit).of_eq fun w => by
      dsimp only [witnessBit, ifNat_eq_ite]
      have hm01 : isMin (Fin.cons (w 0) (fun r => w r.succ.succ)) ≤ 1 := by
        dsimp only [isMin]; split_ifs <;> omega
      have hb01 := bitFun_le_one (g (Fin.cons (w 0) (fun r => w r.succ.succ))) (w 1)
      by_cases hm0 : isMin (Fin.cons (w 0) (fun r => w r.succ.succ)) = 0
      · simp [hm0]
      · have hm1 : isMin (Fin.cons (w 0) (fun r => w r.succ.succ)) = 1 := by omega
        by_cases hb1 : bitFun (g (Fin.cons (w 0) (fun r => w r.succ.succ))) (w 1) = 1
        · simp [hm1, hb1]
        · have hb0 : bitFun (g (Fin.cons (w 0) (fun r => w r.succ.succ))) (w 1) = 0 := by omega
          simp [hm1, hb0]
  have hMinBit : Generated base S (fun v : Fin (p + 1) → ℕ => by
      classical
      exact if (∃ i ≤ Papers.arxiv_2508_19392.ell (M (Fin.tail v)), witnessBit (Fin.cons i v) = 1)
        then 1 else 0) :=
    H.boundedExists (Generated.reindex hM Fin.succ) hWitBit (fun i v => by
      dsimp only [witnessBit]; split_ifs <;> omega)
  have hRecon := H.bitReconstruct hN hMinBit (fun b x => by classical split_ifs <;> omega)
  have hHasWit : Generated base S (fun x => by
      classical
      exact if (∃ i ≤ Papers.arxiv_2508_19392.ell (M x), inDom (Fin.cons i x) = 1)
        then 1 else 0) :=
    H.boundedExists hM hInDom (fun i x => by dsimp only [inDom]; split_ifs <;> omega)
  refine (H.ifNat hHasWit hd hRecon).of_eq fun x => ?_
  classical
  -- Show `isMin (Fin.cons i x) = 1 ↔ i ≤ B x ∧ P(i, x) = 1 ∧ g(i, x) = boundedMinVal ...`.
  have hinDom_val : ∀ k, inDom (Fin.cons k x) =
      if k ≤ B x ∧ P (Fin.cons k x) = 1 then 1 else 0 := fun _ => rfl
  have hDomEquiv : (∃ i ≤ Papers.arxiv_2508_19392.ell (M x), inDom (Fin.cons i x) = 1) ↔
      ∃ i ≤ B x, P (Fin.cons i x) = 1 := by
    constructor
    · rintro ⟨i, _, hi⟩
      rw [hinDom_val] at hi
      by_cases h : i ≤ B x ∧ P (Fin.cons i x) = 1
      · exact ⟨i, h.1, h.2⟩
      · rw [ite_eq_right h] at hi; exact absurd hi Nat.zero_ne_one
    · rintro ⟨i, hiB, hpi⟩
      refine ⟨i, hiB.trans (hBM x), ?_⟩
      rw [hinDom_val, ite_eq_left ⟨hiB, hpi⟩]
  dsimp only [ifNat_eq_ite]
  by_cases hex : ∃ i ≤ B x, P (Fin.cons i x) = 1
  · have hex' : ∃ i ≤ Papers.arxiv_2508_19392.ell (M x), inDom (Fin.cons i x) = 1 :=
      hDomEquiv.mpr hex
    rw [ite_eq_right (by simp [hex'])]
    obtain ⟨⟨i₀, hi₀B, hpi₀, hgi₀⟩, hmin_le⟩ := boundedMinVal_spec (d := d x) hex
    set mVal := boundedMinVal (B x) (fun i => g (Fin.cons i x))
      (fun i => P (Fin.cons i x)) (d x)
    have hleAt_val : ∀ j i, leAt (Fin.cons j (Fin.cons i x)) =
        if (inDom (Fin.cons j x) = 1 → g (Fin.cons i x) ≤ g (Fin.cons j x)) then 1 else 0 :=
      fun _ _ => rfl
    have hisMin_iff : ∀ i, isMin (Fin.cons i x) = 1 ↔
        i ≤ B x ∧ P (Fin.cons i x) = 1 ∧ g (Fin.cons i x) = mVal := by
      intro i
      dsimp only [isMin]
      simp only [Fin.tail_cons, hleAt_val]
      constructor
      · intro h
        by_cases hc : inDom (Fin.cons i x) = 1 ∧
            ∀ j ≤ Papers.arxiv_2508_19392.ell (M x),
              (if (inDom (Fin.cons j x) = 1 → g (Fin.cons i x) ≤ g (Fin.cons j x))
                then 1 else 0) = 1
        · rcases hc with ⟨hdom, hall⟩
          rw [hinDom_val] at hdom
          by_cases hdi : i ≤ B x ∧ P (Fin.cons i x) = 1
          · refine ⟨hdi.1, hdi.2, le_antisymm ?_ (hmin_le i hdi.1 hdi.2)⟩
            have hi₀_all := hall i₀ (hi₀B.trans (hBM x))
            by_cases hle_imp : inDom (Fin.cons i₀ x) = 1 → g (Fin.cons i x) ≤ g (Fin.cons i₀ x)
            · have hi₀_dom : inDom (Fin.cons i₀ x) = 1 := by
                rw [hinDom_val]; exact ite_eq_left ⟨hi₀B, hpi₀⟩
              exact (hle_imp hi₀_dom).trans hgi₀.le
            · rw [ite_eq_right hle_imp] at hi₀_all
              exact absurd hi₀_all Nat.zero_ne_one
          · rw [ite_eq_right hdi] at hdom; exact absurd hdom Nat.zero_ne_one
        · rw [ite_eq_right hc] at h; exact absurd h Nat.zero_ne_one
      · rintro ⟨hiB, hpi, hgi⟩
        rw [ite_eq_left]
        refine ⟨by rw [hinDom_val]; exact ite_eq_left ⟨hiB, hpi⟩, fun j _ => ?_⟩
        rw [ite_eq_left]
        intro hdomj
        rw [hinDom_val] at hdomj
        by_cases hdj : j ≤ B x ∧ P (Fin.cons j x) = 1
        · exact hgi.le.trans (hmin_le j hdj.1 hdj.2)
        · rw [ite_eq_right hdj] at hdomj; exact absurd hdomj Nat.zero_ne_one
    have hbit_eq : ∀ b,
        (if ∃ i ≤ Papers.arxiv_2508_19392.ell (M x),
          witnessBit (Fin.cons i (Fin.cons b x)) = 1 then 1 else 0) = bitFun mVal b := by
      intro b
      have hwit_val : ∀ i, witnessBit (Fin.cons i (Fin.cons b x)) =
          if isMin (Fin.cons i x) = 1 ∧ bitFun (g (Fin.cons i x)) b = 1 then 1 else 0 :=
        fun _ => rfl
      simp_rw [hwit_val]
      by_cases hbm : bitFun mVal b = 1
      · rw [hbm, ite_eq_left]
        refine ⟨i₀, hi₀B.trans (hBM x), ?_⟩
        rw [ite_eq_left ⟨(hisMin_iff i₀).mpr ⟨hi₀B, hpi₀, hgi₀⟩, by rwa [hgi₀]⟩]
      · have hbm0 : bitFun mVal b = 0 := by have := bitFun_le_one mVal b; omega
        rw [hbm0, ite_eq_right]
        rintro ⟨i, _, hw⟩
        by_cases hpair : isMin (Fin.cons i x) = 1 ∧ bitFun (g (Fin.cons i x)) b = 1
        · have hgi := ((hisMin_iff i).mp hpair.1).2.2
          rw [hgi, hbm0] at hpair
          exact absurd hpair.2 Nat.zero_ne_one
        · rw [ite_eq_right hpair] at hw; exact absurd hw Nat.zero_ne_one
    simp only [Fin.tail_cons]
    simp_rw [hbit_eq]
    have hltN : mVal < 2 ^ Papers.arxiv_2508_19392.ell (N x) := hgi₀ ▸ hgN i₀ x hi₀B hpi₀
    have hell : Papers.arxiv_2508_19392.ell mVal ≤ Papers.arxiv_2508_19392.ell (N x) :=
      ell_le_iff.mpr hltN
    conv_rhs => rw [← sum_bitFun_mul_two_pow mVal]
    refine (Finset.sum_subset (Finset.range_mono hell) fun j _ hj => ?_).symm
    have hge : Papers.arxiv_2508_19392.ell mVal ≤ j := by
      simp only [Finset.mem_range] at hj; omega
    simp [bitFun_eq_zero_of_ell_le hge]
  · have hex' : ¬∃ i ≤ Papers.arxiv_2508_19392.ell (M x), inDom (Fin.cons i x) = 1 :=
      fun h => hex (hDomEquiv.mp h)
    rw [ite_eq_left (by simp [hex']), boundedMinVal_eq_default hex]

end HasACDLCore

/-- Every function in Clote's `𝒜₀` is in `𝔸ℂ𝔻𝕃`, `ACDLSmash`, `ACDLWk`, and `ACDL4`. -/
theorem cloteA0_subset_ACDL : FuncClassSub CloteA0 ACDL :=
  hasACDLCore_ACDL.cloteA0_subset

theorem cloteA0_subset_ACDLSmash : FuncClassSub CloteA0 ACDLSmash :=
  hasACDLCore_ACDLSmash.cloteA0_subset

theorem cloteA0_subset_ACDLWk : FuncClassSub CloteA0 ACDLWk :=
  hasACDLCore_ACDLWk.cloteA0_subset

theorem cloteA0_subset_ACDL4 : FuncClassSub CloteA0 ACDL4 :=
  hasACDLCore_ACDL4.cloteA0_subset

/-- Every function in Clote–Takeuti's `𝒯𝒞₀` is in `𝕋ℂ𝔻𝕃`. -/
theorem cloteTC0_subset_TCDL : FuncClassSub CloteTC0 TCDL := by
  intro p f hf
  induction hf with
  | @basic p f h =>
    cases p with
    | zero => exact hasACDLCore_TCDL.cloteA0_subset 0 (.basic h)
    | succ n =>
      cases n with
      | zero => exact hasACDLCore_TCDL.cloteA0_subset 1 (.basic h)
      | succ m =>
        cases m with
        | zero =>
          simp only [cloteTC0Base, Set.mem_union, Set.mem_singleton_iff] at h
          rcases h with h0 | rfl
          · exact hasACDLCore_TCDL.cloteA0_subset 2 (.basic h0)
          · exact .basic (Or.inr rfl)
        | succ _ => exact hasACDLCore_TCDL.cloteA0_subset _ (.basic h)
  | proj i => exact .proj i
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn _ _ _ _ his ihg ih0 ih1 => exact hasACDLCore_TCDL.of_crn ihg ih0 ih1 his
  | ode1 h => simp at h
  | ode2 h => simp at h
  | wkOde2 h => simp at h
  | ode3 h => simp at h
  | ode4 h => simp at h
  | ode2Star h => simp at h
  | ode1Star h => simp at h

/-! ### Base-Class Characterization Lemmas -/

theorem cloteA0Base_zero_eq : cloteA0Base 0 = {fun _ => 0} := rfl

theorem cloteA0Base_one_eq :
    cloteA0Base 1 = {fun v => binSucc0 (v 0), fun v => binSucc1 (v 0), fun v => ell (v 0)} := rfl

theorem cloteA0Base_two_eq :
    cloteA0Base 2 = {fun v => bitFun (v 0) (v 1), fun v => smash (v 0) (v 1)} := rfl

theorem cloteA0Base_ge_three (k : ℕ) : cloteA0Base (k + 3) = ∅ := rfl

theorem acdlBase_zero_eq : acdlBase 0 = {fun _ => 0, fun _ => 1} := rfl

theorem acdlBase_one_eq :
    acdlBase 1 = {fun v => ell (v 0), fun v => sgNat (v 0), fun v => v 0 / 2} := rfl

theorem acdlBase_two_eq :
    acdlBase 2 = {fun v => v 0 + v 1, fun v => v 0 - v 1} := rfl

theorem acdlBase_ge_three (k : ℕ) : acdlBase (k + 3) = ∅ := rfl

theorem acdlSmashBase_two_eq :
    acdlSmashBase 2 = acdlBase 2 ∪ {fun v => smash (v 0) (v 1)} := rfl

theorem acdlSmashBase_zero_eq : acdlSmashBase 0 = acdlBase 0 := rfl

theorem acdlSmashBase_one_eq : acdlSmashBase 1 = acdlBase 1 := rfl

theorem acdlSmashBase_ge_three (k : ℕ) : acdlSmashBase (k + 3) = acdlBase (k + 3) := rfl

theorem tcdlBase_two_eq :
    tcdlBase 2 = acdlBase 2 ∪ {fun v => v 0 * v 1} := rfl

theorem tcdlBase_zero_eq : tcdlBase 0 = acdlBase 0 := rfl

theorem tcdlBase_one_eq : tcdlBase 1 = acdlBase 1 := rfl

theorem tcdlBase_ge_three (k : ℕ) : tcdlBase (k + 3) = acdlBase (k + 3) := rfl

end Papers.arxiv_2508_19392
