module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, Chris Martens, Frank
   Pfenning, "Substructural Parametricity", arXiv:2503.03153, https://arxiv.org/abs/2503.03153.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03153.Syntax

/-!
# Substructural Typing Judgments (Ordered, Mixed, Extended, and Linear)

Curry-style typing judgments of `arXiv:2503.03153`:

- `MinHasType`: purely ordered minimalist fragment (Section 2, Figure 1).
- `MixedHasType`: mixed ordered/unrestricted fragment (Section 5, Figures 1 and 3).
- `HasTypeRec` / `HasType`: extended calculus with unit, sums, twist, equirecursive type
  equivalence, structural recursion over subvalues, and (under `Discipline.linear`) the
  exchange rule (Sections 6 and 9, Figure 4 with repaired `1E`/`⊕E` premises).

## Main definitions

- `Papers.arxiv_2503_03153.Ctx`, `RecEntry`, `RecCtx`
- `Papers.arxiv_2503_03153.MinHasType`
- `Papers.arxiv_2503_03153.MixedHasType`
- `Papers.arxiv_2503_03153.HasTypeRec`, `Papers.arxiv_2503_03153.HasType`

## Main results

- `Papers.arxiv_2503_03153.MinHasType.toMixed`, `MixedHasType.toHasType`,
  `HasType.toLinear`: faithful embeddings across the four fragments.
- `Papers.arxiv_2503_03153.HasTypeRec.freeVars_subset`: every free variable of a well-typed
  expression appears in `Γ`, `Ω`, or an active recursive binding in `Ψ`.
-/

public section

namespace Papers.arxiv_2503_03153

/-- Typing context mapping term variables to types. -/
public abbrev Ctx : Type := List (Var × Ty)

/-- List of variable names bound in a typing context. -/
@[expose] public def ctxDom (Γ : Ctx) : List Var := Γ.map Prod.fst

/-- Shifting all free type variables up by `1` in every type of a context. -/
@[expose] public def ctxShift (Γ : Ctx) : Ctx := Γ.map fun p ↦ (p.1, p.2.shift)

/-- Pointwise equirecursive type equivalence on contexts with identical variable names. -/
@[expose] public def CtxEquiv (sig : Sig) (Γ₁ Γ₂ : Ctx) : Prop :=
  List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ TyEquiv sig p.2 q.2) Γ₁ Γ₂

/-- `ctxDom` distributes over context concatenation. -/
public theorem ctxDom_append (Ω₁ Ω₂ : Ctx) : ctxDom (Ω₁ ++ Ω₂) = ctxDom Ω₁ ++ ctxDom Ω₂ :=
  List.map_append

/-- `ctxDom` is preserved by `ctxShift`. -/
public theorem ctxDom_ctxShift (Γ : Ctx) : ctxDom (ctxShift Γ) = ctxDom Γ := by
  simp [ctxDom, ctxShift]

/-- `ctxDom` is preserved by `CtxEquiv`. -/
public theorem CtxEquiv.ctxDom_eq {sig : Sig} {Γ₁ Γ₂ : Ctx} (h : CtxEquiv sig Γ₁ Γ₂) :
    ctxDom Γ₁ = ctxDom Γ₂ := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
      simp only [ctxDom, List.map_cons, hp.1]
      exact congrArg _ ih

/-- An active structurally recursive function binding tracked during typing of a `fix` body. -/
@[ext]
public structure RecEntry : Type where
  /-- Recursive function variable name. -/
  fn : Var
  /-- Domain type of the recursive function. -/
  argTy : Ty
  /-- Codomain type of the recursive function. -/
  retTy : Ty
  /-- Variables whose runtime values have size `≤` the current recursion argument. -/
  roots : List Var
  /-- Variables whose runtime values have size `<` the current recursion argument. -/
  smaller : List Var

/-- Context of active structurally recursive function bindings. -/
public abbrev RecCtx : Type := List RecEntry

/-- Function names bound in a recursion context. -/
@[expose] public def recFns (Ψ : RecCtx) : List Var := Ψ.map RecEntry.fn

/-- All variables (function names, roots, and strictly smaller subvalue variables) tracked in
`Ψ`. -/
@[expose] public def recVars (Ψ : RecCtx) : List Var :=
  Ψ.flatMap fun r ↦ r.fn :: (r.roots ++ r.smaller)

/-- Shifting all type variables up by `1` in a recursion context. -/
@[expose] public def recShift (Ψ : RecCtx) : RecCtx :=
  Ψ.map fun r ↦ { r with argTy := r.argTy.shift, retTy := r.retTy.shift }

/-- Recording variables `ys` as strictly smaller subvalues of `z` in every active recursion entry
that tracks `z`. -/
@[expose] public def recAddSmallerIf (z : Var) (ys : List Var) (Ψ : RecCtx) : RecCtx :=
  Ψ.map fun r ↦
    if z ∈ r.roots ∨ z ∈ r.smaller then { r with smaller := ys ++ r.smaller } else r

/-- Extending active recursion entries with pattern-bound variables `ys` when destructing an
expression `e` (if `e` is a tracked variable `var z`). -/
@[expose] public def recBindFromExpr (e : Expr) (ys : List Var) (Ψ : RecCtx) : RecCtx :=
  match e with
  | .var z => recAddSmallerIf z ys Ψ
  | _ => Ψ

/-- Purely ordered minimalist typing judgment `Δ | Ω ⊢ e : A` (Section 2, Figure 1). -/
public inductive MinHasType : ℕ → Ctx → Expr → Ty → Prop where
  | hyp {Δ : ℕ} {x : Var} {A : Ty} :
      MinHasType Δ [(x, A)] (.var x) A
  | rarrowI {Δ : ℕ} {Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Ω →
      MinHasType Δ (Ω ++ [(x, A)]) e B →
      MinHasType Δ Ω (.lam x e) (.rarrow A B)
  | rarrowE {Δ : ℕ} {Ω Ω_A : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω) (ctxDom Ω_A) →
      MinHasType Δ Ω e₁ (.rarrow A B) →
      MinHasType Δ Ω_A e₂ A →
      MinHasType Δ (Ω ++ Ω_A) (.app e₁ e₂) B
  | lunderI {Δ : ℕ} {Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Ω →
      MinHasType Δ ((x, A) :: Ω) e B →
      MinHasType Δ Ω (.lam x e) (.lunder A B)
  | lunderE {Δ : ℕ} {Ω Ω_A : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω_A) (ctxDom Ω) →
      MinHasType Δ Ω e₁ (.lunder A B) →
      MinHasType Δ Ω_A e₂ A →
      MinHasType Δ (Ω_A ++ Ω) (.app e₁ e₂) B
  | fuseI {Δ : ℕ} {Ω_A Ω_B : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω_A) (ctxDom Ω_B) →
      MinHasType Δ Ω_A e₁ A →
      MinHasType Δ Ω_B e₂ B →
      MinHasType Δ (Ω_A ++ Ω_B) (.pair e₁ e₂) (.fuse A B)
  | fuseE {Δ : ℕ} {Ω_L Ω Ω_R : Ctx} {e e' : Expr} {x y : Var} {A B C : Ty} :
      x ≠ y →
      x ∉ ctxDom Ω_L → x ∉ ctxDom Ω_R →
      y ∉ ctxDom Ω_L → y ∉ ctxDom Ω_R →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      MinHasType Δ Ω e (.fuse A B) →
      MinHasType Δ (Ω_L ++ [(x, A), (y, B)] ++ Ω_R) e' C →
      MinHasType Δ (Ω_L ++ Ω ++ Ω_R) (.matchPair e x y e') C
  | allI {Δ : ℕ} {Ω : Ctx} {e : Expr} {A : Ty} :
      MinHasType (Δ + 1) (ctxShift Ω) e A →
      MinHasType Δ Ω e (.all A)
  | allE {Δ : ℕ} {Ω : Ctx} {e : Expr} {A B : Ty} :
      MinHasType Δ Ω e (.all A) →
      B.WF emptySig Δ →
      MinHasType Δ Ω e (Ty.substTy0 B A)

/-- Mixed ordered/unrestricted typing judgment `Δ | Γ ; Ω ⊢ e : A` (Section 5, Figures 1 and 3). -/
public inductive MixedHasType : ℕ → Ctx → Ctx → Expr → Ty → Prop where
  | hyp {Δ : ℕ} {Γ : Ctx} {x : Var} {A : Ty} :
      x ∉ ctxDom Γ →
      MixedHasType Δ Γ [(x, A)] (.var x) A
  | uhyp {Δ : ℕ} {Γ : Ctx} {x : Var} {A : Ty} :
      Γ.lookup x = some A →
      MixedHasType Δ Γ [] (.var x) A
  | rarrowI {Δ : ℕ} {Γ Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Γ → x ∉ ctxDom Ω →
      MixedHasType Δ Γ (Ω ++ [(x, A)]) e B →
      MixedHasType Δ Γ Ω (.lam x e) (.rarrow A B)
  | rarrowE {Δ : ℕ} {Γ Ω Ω_A : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω) (ctxDom Ω_A) →
      MixedHasType Δ Γ Ω e₁ (.rarrow A B) →
      MixedHasType Δ Γ Ω_A e₂ A →
      MixedHasType Δ Γ (Ω ++ Ω_A) (.app e₁ e₂) B
  | lunderI {Δ : ℕ} {Γ Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Γ → x ∉ ctxDom Ω →
      MixedHasType Δ Γ ((x, A) :: Ω) e B →
      MixedHasType Δ Γ Ω (.lam x e) (.lunder A B)
  | lunderE {Δ : ℕ} {Γ Ω Ω_A : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω_A) (ctxDom Ω) →
      MixedHasType Δ Γ Ω e₁ (.lunder A B) →
      MixedHasType Δ Γ Ω_A e₂ A →
      MixedHasType Δ Γ (Ω_A ++ Ω) (.app e₁ e₂) B
  | uarrowI {Δ : ℕ} {Γ Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Ω →
      MixedHasType Δ ((x, A) :: Γ) Ω e B →
      MixedHasType Δ Γ Ω (.lam x e) (.uarrow A B)
  | uarrowE {Δ : ℕ} {Γ Ω : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      MixedHasType Δ Γ Ω e₁ (.uarrow A B) →
      MixedHasType Δ Γ [] e₂ A →
      MixedHasType Δ Γ Ω (.app e₁ e₂) B
  | fuseI {Δ : ℕ} {Γ Ω_A Ω_B : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω_A) (ctxDom Ω_B) →
      MixedHasType Δ Γ Ω_A e₁ A →
      MixedHasType Δ Γ Ω_B e₂ B →
      MixedHasType Δ Γ (Ω_A ++ Ω_B) (.pair e₁ e₂) (.fuse A B)
  | fuseE {Δ : ℕ} {Γ Ω_L Ω Ω_R : Ctx} {e e' : Expr} {x y : Var} {A B C : Ty} :
      x ≠ y →
      x ∉ ctxDom Γ → x ∉ ctxDom Ω_L → x ∉ ctxDom Ω_R →
      y ∉ ctxDom Γ → y ∉ ctxDom Ω_L → y ∉ ctxDom Ω_R →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      MixedHasType Δ Γ Ω e (.fuse A B) →
      MixedHasType Δ Γ (Ω_L ++ [(x, A), (y, B)] ++ Ω_R) e' C →
      MixedHasType Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchPair e x y e') C
  | allI {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty} :
      MixedHasType (Δ + 1) (ctxShift Γ) (ctxShift Ω) e A →
      MixedHasType Δ Γ Ω e (.all A)
  | allE {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A B : Ty} :
      MixedHasType Δ Γ Ω e (.all A) →
      B.WF emptySig Δ →
      MixedHasType Δ Γ Ω e (Ty.substTy0 B A)

/-- Extended typing judgment `Δ | Γ ; Ω ⊢ e : A` under discipline `mode`, equirecursive signature
`sig`, and active structural recursion context `Ψ` (Sections 6 and 9). -/
public inductive HasTypeRec (mode : Discipline) (sig : Sig) :
    RecCtx → ℕ → Ctx → Ctx → Expr → Ty → Prop where
  | hyp {Ψ : RecCtx} {Δ : ℕ} {Γ : Ctx} {x : Var} {A : Ty} :
      x ∉ ctxDom Γ → x ∉ recFns Ψ →
      HasTypeRec mode sig Ψ Δ Γ [(x, A)] (.var x) A
  | uhyp {Ψ : RecCtx} {Δ : ℕ} {Γ : Ctx} {x : Var} {A : Ty} :
      Γ.lookup x = some A → x ∉ recFns Ψ →
      HasTypeRec mode sig Ψ Δ Γ [] (.var x) A
  | rarrowI {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Γ → x ∉ ctxDom Ω → x ∉ recVars Ψ →
      HasTypeRec mode sig Ψ Δ Γ (Ω ++ [(x, A)]) e B →
      HasTypeRec mode sig Ψ Δ Γ Ω (.lam x e) (.rarrow A B)
  | rarrowE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω Ω_A : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω) (ctxDom Ω_A) →
      HasTypeRec mode sig Ψ Δ Γ Ω e₁ (.rarrow A B) →
      HasTypeRec mode sig Ψ Δ Γ Ω_A e₂ A →
      HasTypeRec mode sig Ψ Δ Γ (Ω ++ Ω_A) (.app e₁ e₂) B
  | lunderI {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Γ → x ∉ ctxDom Ω → x ∉ recVars Ψ →
      HasTypeRec mode sig Ψ Δ Γ ((x, A) :: Ω) e B →
      HasTypeRec mode sig Ψ Δ Γ Ω (.lam x e) (.lunder A B)
  | lunderE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω Ω_A : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω_A) (ctxDom Ω) →
      HasTypeRec mode sig Ψ Δ Γ Ω e₁ (.lunder A B) →
      HasTypeRec mode sig Ψ Δ Γ Ω_A e₂ A →
      HasTypeRec mode sig Ψ Δ Γ (Ω_A ++ Ω) (.app e₁ e₂) B
  | uarrowI {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {x : Var} {e : Expr} {A B : Ty} :
      x ∉ ctxDom Ω → x ∉ recVars Ψ →
      HasTypeRec mode sig Ψ Δ ((x, A) :: Γ) Ω e B →
      HasTypeRec mode sig Ψ Δ Γ Ω (.lam x e) (.uarrow A B)
  | uarrowE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      HasTypeRec mode sig Ψ Δ Γ Ω e₁ (.uarrow A B) →
      HasTypeRec mode sig Ψ Δ Γ [] e₂ A →
      HasTypeRec mode sig Ψ Δ Γ Ω (.app e₁ e₂) B
  | fuseI {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_A Ω_B : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω_A) (ctxDom Ω_B) →
      HasTypeRec mode sig Ψ Δ Γ Ω_A e₁ A →
      HasTypeRec mode sig Ψ Δ Γ Ω_B e₂ B →
      HasTypeRec mode sig Ψ Δ Γ (Ω_A ++ Ω_B) (.pair e₁ e₂) (.fuse A B)
  | fuseE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_L Ω Ω_R : Ctx} {e e' : Expr} {x y : Var} {A B C : Ty} :
      x ≠ y →
      x ∉ ctxDom Γ → x ∉ ctxDom Ω_L → x ∉ ctxDom Ω_R → x ∉ recVars Ψ →
      y ∉ ctxDom Γ → y ∉ ctxDom Ω_L → y ∉ ctxDom Ω_R → y ∉ recVars Ψ →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      HasTypeRec mode sig Ψ Δ Γ Ω e (.fuse A B) →
      HasTypeRec mode sig (recBindFromExpr e [x, y] Ψ) Δ Γ (Ω_L ++ [(x, A), (y, B)] ++ Ω_R) e' C →
      HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchPair e x y e') C
  | twistI {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_A Ω_B : Ctx} {e₁ e₂ : Expr} {A B : Ty} :
      List.Disjoint (ctxDom Ω_B) (ctxDom Ω_A) →
      HasTypeRec mode sig Ψ Δ Γ Ω_A e₁ A →
      HasTypeRec mode sig Ψ Δ Γ Ω_B e₂ B →
      HasTypeRec mode sig Ψ Δ Γ (Ω_B ++ Ω_A) (.pair e₁ e₂) (.twist A B)
  | twistE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_L Ω Ω_R : Ctx} {e e' : Expr} {x y : Var} {A B C : Ty} :
      x ≠ y →
      x ∉ ctxDom Γ → x ∉ ctxDom Ω_L → x ∉ ctxDom Ω_R → x ∉ recVars Ψ →
      y ∉ ctxDom Γ → y ∉ ctxDom Ω_L → y ∉ ctxDom Ω_R → y ∉ recVars Ψ →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      HasTypeRec mode sig Ψ Δ Γ Ω e (.twist A B) →
      HasTypeRec mode sig (recBindFromExpr e [x, y] Ψ) Δ Γ (Ω_L ++ [(y, B), (x, A)] ++ Ω_R) e' C →
      HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchPair e x y e') C
  | unitI {Ψ : RecCtx} {Δ : ℕ} {Γ : Ctx} :
      HasTypeRec mode sig Ψ Δ Γ [] .unit .unit
  | unitE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_L Ω Ω_R : Ctx} {e e' : Expr} {C : Ty} :
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      HasTypeRec mode sig Ψ Δ Γ Ω e .unit →
      HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ Ω_R) e' C →
      HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchUnit e e') C
  | sumI {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {k : Label} {e : Expr}
      {tyBs : List (Label × Ty)} {A_k : Ty} :
      tyBs.lookup k = some A_k →
      HasTypeRec mode sig Ψ Δ Γ Ω e A_k →
      HasTypeRec mode sig Ψ Δ Γ Ω (.inj k e) (.sum tyBs)
  | sumE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_L Ω Ω_R : Ctx} {e : Expr}
      {tyBs : List (Label × Ty)} {bs : List (Label × Var × Expr)} {C : Ty} :
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      (bs.map Prod.fst).Nodup →
      (∀ l x_l e_l, (l, x_l, e_l) ∈ bs → ∃ A_l, tyBs.lookup l = some A_l) →
      (∀ l A_l, tyBs.lookup l = some A_l →
        ∃ x_l e_l, bs.lookup l = some (x_l, e_l) ∧
          x_l ∉ ctxDom Γ ∧ x_l ∉ ctxDom Ω_L ∧ x_l ∉ ctxDom Ω_R ∧ x_l ∉ recVars Ψ) →
      HasTypeRec mode sig Ψ Δ Γ Ω e (.sum tyBs) →
      (∀ l A_l x_l e_l, tyBs.lookup l = some A_l → bs.lookup l = some (x_l, e_l) →
        HasTypeRec mode sig (recBindFromExpr e [x_l] Ψ) Δ Γ
          (Ω_L ++ [(x_l, A_l)] ++ Ω_R) e_l C) →
      HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchSum e bs) C
  | allI {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty} :
      HasTypeRec mode sig (recShift Ψ) (Δ + 1) (ctxShift Γ) (ctxShift Ω) e A →
      HasTypeRec mode sig Ψ Δ Γ Ω e (.all A)
  | allE {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A B : Ty} :
      HasTypeRec mode sig Ψ Δ Γ Ω e (.all A) →
      B.WF sig Δ →
      HasTypeRec mode sig Ψ Δ Γ Ω e (Ty.substTy0 B A)
  | conv {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A B : Ty} :
      HasTypeRec mode sig Ψ Δ Γ Ω e A →
      TyEquiv sig A B →
      HasTypeRec mode sig Ψ Δ Γ Ω e B
  | convOrd {Ψ : RecCtx} {Δ : ℕ} {Γ Ω₁ Ω₂ : Ctx} {e : Expr} {C : Ty} :
      HasTypeRec mode sig Ψ Δ Γ Ω₁ e C →
      CtxEquiv sig Ω₁ Ω₂ →
      HasTypeRec mode sig Ψ Δ Γ Ω₂ e C
  | convUnr {Ψ : RecCtx} {Δ : ℕ} {Γ₁ Γ₂ Ω : Ctx} {e : Expr} {C : Ty} :
      HasTypeRec mode sig Ψ Δ Γ₁ Ω e C →
      CtxEquiv sig Γ₁ Γ₂ →
      HasTypeRec mode sig Ψ Δ Γ₂ Ω e C
  | fix {Ψ : RecCtx} {Δ : ℕ} {Γ : Ctx} {f x : Var} {body : Expr} {A B : Ty} :
      f ≠ x →
      f ∉ ctxDom Γ → f ∉ recVars Ψ →
      x ∉ ctxDom Γ → x ∉ recVars Ψ →
      HasTypeRec mode sig (⟨f, A, B, [x], []⟩ :: Ψ) Δ Γ [(x, A)] body B →
      HasTypeRec mode sig Ψ Δ Γ [] (.fix f x body) (.rarrow A B)
  | recCall {Ψ : RecCtx} {Δ : ℕ} {Γ : Ctx} {r : RecEntry} {y : Var} :
      r ∈ Ψ → y ∈ r.smaller →
      r.fn ∉ ctxDom Γ → y ∉ ctxDom Γ → y ∉ recFns Ψ →
      HasTypeRec mode sig Ψ Δ Γ [(y, r.argTy)] (.app (.var r.fn) (.var y)) r.retTy
  | exchange {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_L Ω_R : Ctx} {x y : Var} {A B C : Ty} {e : Expr} :
      mode = .linear →
      x ≠ y →
      HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ [(y, B), (x, A)] ++ Ω_R) e C →
      HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ [(x, A), (y, B)] ++ Ω_R) e C

/-- Top-level extended typing judgment `Δ | Γ ; Ω ⊢ e : A` (with no ambient open recursive
bindings). -/
@[expose] public def HasType (mode : Discipline) (sig : Sig) (Δ : ℕ) (Γ Ω : Ctx)
    (e : Expr) (A : Ty) : Prop :=
  HasTypeRec mode sig [] Δ Γ Ω e A

/-- Helper: `Ty.WF` is monotonic when extending `emptySig` to any signature `sig`. -/
public theorem Ty.WF.of_emptySig {sig : Sig} {Δ : ℕ} {A : Ty} (h : A.WF emptySig Δ) :
    A.WF sig Δ := by
  match A with
  | .tvar _ => exact h
  | .unit => trivial
  | .fuse A B | .twist A B | .rarrow A B | .lunder A B | .uarrow A B =>
      simp only [Ty.WF_fuse, Ty.WF_twist, Ty.WF_rarrow, Ty.WF_lunder, Ty.WF_uarrow] at h ⊢
      exact ⟨h.1.of_emptySig, h.2.of_emptySig⟩
  | .all A =>
      simp only [Ty.WF_all] at h ⊢
      exact h.of_emptySig
  | .sum bs =>
      simp only [Ty.WF_sum, Ty.wfBranches_iff] at h ⊢
      refine ⟨h.1, fun p hp ↦ ?_⟩
      have h1 := List.sizeOf_lt_of_mem hp
      rcases p with ⟨l, B⟩
      simp only [Prod.mk.sizeOf_spec] at h1
      have hsz : sizeOf B < sizeOf bs := by omega
      exact (h.2 (l, B) hp).of_emptySig
  | .recApp _ _ =>
      simp only [Ty.WF_recApp] at h
      rcases h with ⟨_, hd, _, _⟩
      cases hd
termination_by sizeOf A

/-- Every purely ordered minimalist derivation embeds into the mixed ordered/unrestricted system. -/
public theorem MinHasType.toMixed {Δ : ℕ} {Ω : Ctx} {e : Expr} {A : Ty}
    (h : MinHasType Δ Ω e A) : MixedHasType Δ [] Ω e A := by
  induction h with
  | hyp => exact .hyp (by simp [ctxDom])
  | rarrowI hx _ ih => exact .rarrowI (by simp [ctxDom]) hx ih
  | rarrowE hd _ _ ih₁ ih₂ => exact .rarrowE hd ih₁ ih₂
  | lunderI hx _ ih => exact .lunderI (by simp [ctxDom]) hx ih
  | lunderE hd _ _ ih₁ ih₂ => exact .lunderE hd ih₁ ih₂
  | fuseI hd _ _ ih₁ ih₂ => exact .fuseI hd ih₁ ih₂
  | fuseE hxy hxL hxR hyL hyR hLO hLR hOR _ _ ih₁ ih₂ =>
      exact .fuseE hxy (by simp [ctxDom]) hxL hxR (by simp [ctxDom]) hyL hyR hLO hLR hOR ih₁ ih₂
  | allI _ ih => exact .allI ih
  | allE _ hB ih => exact .allE ih hB

/-- Every mixed ordered/unrestricted derivation embeds into the extended ordered typing system
under any signature `sig`. -/
public theorem MixedHasType.toHasType {sig : Sig} {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (h : MixedHasType Δ Γ Ω e A) : HasType .ordered sig Δ Γ Ω e A := by
  unfold HasType
  induction h with
  | hyp hx => exact .hyp hx (by simp [recFns])
  | uhyp hx => exact .uhyp hx (by simp [recFns])
  | rarrowI hxΓ hxΩ _ ih => exact .rarrowI hxΓ hxΩ (by simp [recVars]) ih
  | rarrowE hd _ _ ih₁ ih₂ => exact .rarrowE hd ih₁ ih₂
  | lunderI hxΓ hxΩ _ ih => exact .lunderI hxΓ hxΩ (by simp [recVars]) ih
  | lunderE hd _ _ ih₁ ih₂ => exact .lunderE hd ih₁ ih₂
  | uarrowI hxΩ _ ih => exact .uarrowI hxΩ (by simp [recVars]) ih
  | uarrowE _ _ ih₁ ih₂ => exact .uarrowE ih₁ ih₂
  | fuseI hd _ _ ih₁ ih₂ => exact .fuseI hd ih₁ ih₂
  | @fuseE _ _ _ _ _ e _ x y _ _ _ hxy hxΓ hxL hxR hyΓ hyL hyR hLO hLR hOR _ _ ih₁ ih₂ =>
      refine .fuseE hxy hxΓ hxL hxR (by simp [recVars]) hyΓ hyL hyR (by simp [recVars])
        hLO hLR hOR ih₁ ?_
      have hr : recBindFromExpr e [x, y] [] = [] := by
        cases e <;> rfl
      rw [hr]
      exact ih₂
  | allI _ ih =>
      exact .allI (by simpa [recShift] using ih)
  | allE _ hB ih => exact .allE ih hB.of_emptySig

/-- Every ordered derivation embeds into the linear typing system (Section 9). -/
public theorem HasTypeRec.toLinear {sig : Sig} {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx}
    {e : Expr} {A : Ty} (h : HasTypeRec .ordered sig Ψ Δ Γ Ω e A) :
    HasTypeRec .linear sig Ψ Δ Γ Ω e A := by
  induction h with
  | hyp h₁ h₂ => exact .hyp h₁ h₂
  | uhyp h₁ h₂ => exact .uhyp h₁ h₂
  | rarrowI h₁ h₂ h₃ _ ih => exact .rarrowI h₁ h₂ h₃ ih
  | rarrowE hd _ _ ih₁ ih₂ => exact .rarrowE hd ih₁ ih₂
  | lunderI h₁ h₂ h₃ _ ih => exact .lunderI h₁ h₂ h₃ ih
  | lunderE hd _ _ ih₁ ih₂ => exact .lunderE hd ih₁ ih₂
  | uarrowI h₁ h₂ _ ih => exact .uarrowI h₁ h₂ ih
  | uarrowE _ _ ih₁ ih₂ => exact .uarrowE ih₁ ih₂
  | fuseI hd _ _ ih₁ ih₂ => exact .fuseI hd ih₁ ih₂
  | fuseE h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ _ _ ih₁ ih₂ =>
      exact .fuseE h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ ih₁ ih₂
  | twistI hd _ _ ih₁ ih₂ => exact .twistI hd ih₁ ih₂
  | twistE h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ _ _ ih₁ ih₂ =>
      exact .twistE h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ ih₁ ih₂
  | unitI => exact .unitI
  | unitE h₁ h₂ h₃ _ _ ih₁ ih₂ => exact .unitE h₁ h₂ h₃ ih₁ ih₂
  | sumI hk _ ih => exact .sumI hk ih
  | sumE h₁ h₂ h₃ hnod hsub hbr _ _ ih₁ ih₂ =>
      exact .sumE h₁ h₂ h₃ hnod hsub hbr ih₁ (fun l A_l x_l e_l hl hb ↦ ih₂ l A_l x_l e_l hl hb)
  | allI _ ih => exact .allI ih
  | allE _ hB ih => exact .allE ih hB
  | conv _ heq ih => exact .conv ih heq
  | convOrd _ heq ih => exact .convOrd ih heq
  | convUnr _ heq ih => exact .convUnr ih heq
  | fix h₁ h₂ h₃ h₄ h₅ _ ih => exact .fix h₁ h₂ h₃ h₄ h₅ ih
  | recCall h₁ h₂ h₃ h₄ h₅ => exact .recCall h₁ h₂ h₃ h₄ h₅
  | exchange hm => cases hm

/-- Every top-level ordered derivation embeds into the top-level linear typing system. -/
public theorem HasType.toLinear {sig : Sig} {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (h : HasType .ordered sig Δ Γ Ω e A) : HasType .linear sig Δ Γ Ω e A :=
  HasTypeRec.toLinear h

/-- Helper: `recFns` is invariant under `recBindFromExpr`. -/
public theorem recFns_recBindFromExpr (e : Expr) (ys : List Var) (Ψ : RecCtx) :
    recFns (recBindFromExpr e ys Ψ) = recFns Ψ := by
  cases e with
  | var z =>
      induction Ψ with
      | nil => rfl
      | cons r rs ih =>
          simp only [recBindFromExpr, recAddSmallerIf, recFns, List.map_cons] at ih ⊢
          split <;> simp [ih]
  | _ => rfl

/-- Helper: `recFns` is invariant under `recShift`. -/
public theorem recFns_recShift (Ψ : RecCtx) : recFns (recShift Ψ) = recFns Ψ := by
  simp [recFns, recShift]

/-- Helper: every variable bound in `Γ` with `Γ.lookup x = some A` lies in `ctxDom Γ`. -/
public theorem mem_ctxDom_of_lookup {Γ : Ctx} {x : Var} {A : Ty} (h : Γ.lookup x = some A) :
    x ∈ ctxDom Γ :=
  List.mem_map.mpr ⟨(x, A), mem_of_lookup_eq_some h, rfl⟩

/-- Helper: in a list with unique keys, `(k, v) ∈ xs` implies `xs.lookup k = some v`. -/
public theorem lookup_eq_some_of_mem_nodup {α β : Type*} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} (hnod : (xs.map Prod.fst).Nodup) {k : α} {v : β}
    (hmem : (k, v) ∈ xs) : xs.lookup k = some v := by
  induction xs with
  | nil => cases hmem
  | cons p ps ih =>
      rcases p with ⟨k', v'⟩
      simp only [List.map_cons, List.nodup_cons] at hnod
      simp only [List.lookup]
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq; simp
      · have hne : k ≠ k' := by
          intro heq
          subst heq
          exact hnod.1 (List.mem_map.mpr ⟨(k, v), htail, rfl⟩)
        have hbeq : (k == k') = false := beq_false_of_ne hne
        rw [hbeq]
        exact ih hnod.2 htail

/-- Every free variable of a well-typed expression lies in `Γ`, `Ω`, or `recFns Ψ`. -/
public theorem HasTypeRec.freeVars_subset {mode : Discipline} {sig : Sig} {Ψ : RecCtx} {Δ : ℕ}
    {Γ Ω : Ctx} {e : Expr} {A : Ty} (h : HasTypeRec mode sig Ψ Δ Γ Ω e A) :
    ∀ z ∈ e.freeVars, z ∈ ctxDom Γ ∨ z ∈ ctxDom Ω ∨ z ∈ recFns Ψ := by
  induction h with
  | hyp =>
      intro z hz
      simp only [Expr.freeVars_var, List.mem_singleton] at hz
      subst hz
      right; left; simp [ctxDom]
  | uhyp hlook =>
      intro z hz
      simp only [Expr.freeVars_var, List.mem_singleton] at hz
      subst hz
      left; exact mem_ctxDom_of_lookup hlook
  | rarrowI _ _ _ _ ih =>
      intro z hz
      simp only [Expr.freeVars_lam, List.mem_filter, bne_iff_ne] at hz
      rcases ih z hz.1 with hΓ | hΩ | hΨ
      · exact Or.inl hΓ
      · simp only [ctxDom, List.map_append, List.mem_append, List.map_singleton,
          List.mem_singleton] at hΩ
        rcases hΩ with hΩ' | hzx
        · exact Or.inr (Or.inl hΩ')
        · exact False.elim (hz.2 hzx)
      · exact Or.inr (Or.inr hΨ)
  | rarrowE _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_app, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · rcases ih₂ z h₂ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
  | lunderI _ _ _ _ ih =>
      intro z hz
      simp only [Expr.freeVars_lam, List.mem_filter, bne_iff_ne] at hz
      rcases ih z hz.1 with hΓ | hΩ | hΨ
      · exact Or.inl hΓ
      · simp only [ctxDom, List.map_cons, List.mem_cons] at hΩ
        rcases hΩ with hzx | hΩ'
        · exact False.elim (hz.2 hzx)
        · exact Or.inr (Or.inl hΩ')
      · exact Or.inr (Or.inr hΨ)
  | lunderE _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_app, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · rcases ih₂ z h₂ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
  | uarrowI _ _ _ ih =>
      intro z hz
      simp only [Expr.freeVars_lam, List.mem_filter, bne_iff_ne] at hz
      rcases ih z hz.1 with hΓ | hΩ | hΨ
      · simp only [ctxDom, List.map_cons, List.mem_cons] at hΓ
        rcases hΓ with hzx | hΓ'
        · exact False.elim (hz.2 hzx)
        · exact Or.inl hΓ'
      · exact Or.inr (Or.inl hΩ)
      · exact Or.inr (Or.inr hΨ)
  | uarrowE _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_app, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · exact ih₁ z h₁
      · rcases ih₂ z h₂ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · simp [ctxDom] at hΩ
        · exact Or.inr (Or.inr hΨ)
  | fuseI _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_pair, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · rcases ih₂ z h₂ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
  | fuseE _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_matchPair, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h₂
        rcases ih₂ z h₂.1 with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · simp only [ctxDom, List.map_append, List.mem_append, List.map_cons,
            List.mem_cons, List.map_nil, List.not_mem_nil, or_false] at hΩ
          rcases hΩ with (hL | (hzx | hzy)) | hR
          · exact Or.inr (Or.inl (by simp [ctxDom, hL]))
          · exact False.elim (h₂.2.1 hzx)
          · exact False.elim (h₂.2.2 hzy)
          · exact Or.inr (Or.inl (by simp [ctxDom, hR]))
        · rw [recFns_recBindFromExpr] at hΨ
          exact Or.inr (Or.inr hΨ)
  | twistI _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_pair, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · rcases ih₂ z h₂ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
  | twistE _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_matchPair, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h₂
        rcases ih₂ z h₂.1 with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · simp only [ctxDom, List.map_append, List.mem_append, List.map_cons,
            List.mem_cons, List.map_nil, List.not_mem_nil, or_false] at hΩ
          rcases hΩ with (hL | (hzy | hzx)) | hR
          · exact Or.inr (Or.inl (by simp [ctxDom, hL]))
          · exact False.elim (h₂.2.2 hzy)
          · exact False.elim (h₂.2.1 hzx)
          · exact Or.inr (Or.inl (by simp [ctxDom, hR]))
        · rw [recFns_recBindFromExpr] at hΨ
          exact Or.inr (Or.inr hΨ)
  | unitI => intro z hz; simp at hz
  | unitE _ _ _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_matchUnit, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · rcases ih₂ z h₂ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · simp only [ctxDom, List.map_append, List.mem_append] at hΩ
          rcases hΩ with hL | hR
          · exact Or.inr (Or.inl (by simp [ctxDom, hL]))
          · exact Or.inr (Or.inl (by simp [ctxDom, hR]))
        · exact Or.inr (Or.inr hΨ)
  | sumI _ _ ih => exact ih
  | sumE _ _ _ hnod hsub _ _ _ ih₁ ih₂ =>
      intro z hz
      simp only [Expr.freeVars_matchSum, Expr.freeVarsBranches_eq_flatMap, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · rcases ih₁ z h₁ with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · exact Or.inr (Or.inl (by simp [ctxDom_append, hΩ]))
        · exact Or.inr (Or.inr hΨ)
      · simp only [List.mem_flatMap, List.mem_filter, bne_iff_ne] at h₂
        rcases h₂ with ⟨⟨l, x_l, e_l⟩, hmem, hz_el, hzx⟩
        rcases hsub l x_l e_l hmem with ⟨A_l, hty⟩
        have hlook' := lookup_eq_some_of_mem_nodup hnod hmem
        rcases ih₂ l A_l x_l e_l hty hlook' z hz_el with hΓ | hΩ | hΨ
        · exact Or.inl hΓ
        · simp only [ctxDom, List.map_append, List.mem_append, List.map_singleton,
            List.mem_singleton] at hΩ
          rcases hΩ with (hL | hzx') | hR
          · exact Or.inr (Or.inl (by simp [ctxDom, hL]))
          · exact False.elim (hzx hzx')
          · exact Or.inr (Or.inl (by simp [ctxDom, hR]))
        · rw [recFns_recBindFromExpr] at hΨ
          exact Or.inr (Or.inr hΨ)
  | allI _ ih =>
      intro z hz
      simpa [ctxDom_ctxShift, recFns_recShift] using ih z hz
  | allE _ _ ih => exact ih
  | conv _ _ ih => exact ih
  | convOrd _ heq ih =>
      intro z hz
      simpa [heq.ctxDom_eq] using ih z hz
  | convUnr _ heq ih =>
      intro z hz
      simpa [heq.ctxDom_eq] using ih z hz
  | fix _ _ _ _ _ _ ih =>
      intro z hz
      simp only [Expr.freeVars_fix, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hz
      rcases ih z hz.1 with hΓ | hΩ | hΨ
      · exact Or.inl hΓ
      · simp only [ctxDom, List.map_singleton, List.mem_singleton] at hΩ
        exact False.elim (hz.2.2 hΩ)
      · simp only [recFns, List.map_cons, List.mem_cons] at hΨ
        rcases hΨ with hzf | hΨ'
        · exact False.elim (hz.2.1 hzf)
        · exact Or.inr (Or.inr hΨ')
  | recCall hr _ _ _ _ =>
      intro z hz
      simp only [Expr.freeVars_app, Expr.freeVars_var, List.mem_append, List.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inr (List.mem_map.mpr ⟨_, hr, rfl⟩))
      · exact Or.inr (Or.inl (by simp [ctxDom]))
  | exchange _ _ _ ih =>
      intro z hz
      rcases ih z hz with hΓ | hΩ | hΨ
      · exact Or.inl hΓ
      · simp only [ctxDom, List.map_append, List.mem_append, List.map_cons,
          List.mem_cons, List.map_nil, List.not_mem_nil, or_false] at hΩ
        rcases hΩ with (hL | (hzy | hzx)) | hR
        · exact Or.inr (Or.inl (by simp [ctxDom, hL]))
        · exact Or.inr (Or.inl (by simp [ctxDom, hzy]))
        · exact Or.inr (Or.inl (by simp [ctxDom, hzx]))
        · exact Or.inr (Or.inl (by simp [ctxDom, hR]))
      · exact Or.inr (Or.inr hΨ)

/-! ### Structural API Lemmas -/

/-- `ctxDom` of the empty context is empty. -/
@[simp] public theorem ctxDom_nil : ctxDom [] = [] := rfl

/-- `ctxDom` of a cons context prepends the variable name. -/
@[simp] public theorem ctxDom_cons (x : Var) (A : Ty) (Ω : Ctx) :
    ctxDom ((x, A) :: Ω) = x :: ctxDom Ω := rfl

/-- `ctxDom` equals mapping `Prod.fst`. -/
public theorem ctxDom_eq_map (Ω : Ctx) : ctxDom Ω = Ω.map Prod.fst := rfl

/-- `recFns` of the empty recursion context is empty. -/
@[simp] public theorem recFns_nil : recFns [] = [] := rfl

/-- `recFns` of a cons recursion context prepends the function name. -/
@[simp] public theorem recFns_cons (r : RecEntry) (Ψ : RecCtx) :
    recFns (r :: Ψ) = r.fn :: recFns Ψ := rfl

/-- `recFns` equals mapping `RecEntry.fn`. -/
public theorem recFns_eq_map (Ψ : RecCtx) : recFns Ψ = Ψ.map RecEntry.fn := rfl

/-- `recShift` of the empty recursion context is empty. -/
@[simp] public theorem recShift_nil : recShift [] = [] := rfl

/-- `recShift` of a cons recursion context shifts the head entry and tail. -/
@[simp] public theorem recShift_cons (r : RecEntry) (Ψ : RecCtx) :
    recShift (r :: Ψ) =
      { r with argTy := r.argTy.shift, retTy := r.retTy.shift } :: recShift Ψ := rfl

/-- `recShift` as a `List.map`. -/
public theorem recShift_eq_map (Ψ : RecCtx) :
    recShift Ψ = Ψ.map fun r ↦ { r with argTy := r.argTy.shift, retTy := r.retTy.shift } := rfl

/-- `recAddSmallerIf` on an empty recursion context is empty. -/
@[simp] public theorem recAddSmallerIf_nil (z : Var) (ys : List Var) :
    recAddSmallerIf z ys [] = [] := rfl

/-- `recAddSmallerIf` on a cons recursion context updates the head entry if `z` is tracked. -/
@[simp] public theorem recAddSmallerIf_cons (z : Var) (ys : List Var) (r : RecEntry)
    (Ψ : RecCtx) :
    recAddSmallerIf z ys (r :: Ψ) =
      (if z ∈ r.roots ∨ z ∈ r.smaller then { r with smaller := ys ++ r.smaller } else r) ::
        recAddSmallerIf z ys Ψ := rfl

/-- `recAddSmallerIf` as a `List.map`. -/
public theorem recAddSmallerIf_eq_map (z : Var) (ys : List Var) (Ψ : RecCtx) :
    recAddSmallerIf z ys Ψ = Ψ.map fun r ↦
      if z ∈ r.roots ∨ z ∈ r.smaller then { r with smaller := ys ++ r.smaller } else r := rfl

/-- `recBindFromExpr` on a variable expression delegates to `recAddSmallerIf`. -/
@[simp] public theorem recBindFromExpr_var (z : Var) (ys : List Var) (Ψ : RecCtx) :
    recBindFromExpr (.var z) ys Ψ = recAddSmallerIf z ys Ψ := rfl

/-- Membership characterization for `recBindFromExpr` on an arbitrary expression. -/
public theorem mem_recBindFromExpr_iff {e : Expr} {ys : List Var} {Ψ : RecCtx} {r : RecEntry} :
    r ∈ recBindFromExpr e ys Ψ ↔
      match e with
      | .var z => ∃ r' ∈ Ψ,
          (if z ∈ r'.roots ∨ z ∈ r'.smaller then
            { r' with smaller := ys ++ r'.smaller } else r') = r
      | _ => r ∈ Ψ := by
  cases e <;> simp [recBindFromExpr, recAddSmallerIf]

end Papers.arxiv_2503_03153
