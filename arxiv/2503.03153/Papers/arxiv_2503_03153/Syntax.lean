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

public import Papers.arxiv_2503_03153.Types

/-!
# Expressions, Values, Closed Values, and Capture-Free Substitution

Untyped expressions, values, closed values, free variables, and simultaneous closed-value
substitution for the Curry-style substructural polymorphic lambda calculus of
`arXiv:2503.03153` (Sections 2, 5, and 6).

## Main definitions

- `Papers.arxiv_2503_03153.Expr`, `Val`, `ClosedVal`: expressions, syntactic values, and closed
  values with structural size.
- `Papers.arxiv_2503_03153.Expr.freeVars`, `Expr.IsClosed`, `Expr.subst`, `Expr.substEnv`,
  `envOfList`: free-variable analysis and closed-value substitution.
-/

public section

namespace Papers.arxiv_2503_03153

private theorem sizeOf_snd_snd_lt_of_mem {α β γ : Type*} [SizeOf α] [SizeOf β] [SizeOf γ]
    {b : α × β × γ} {xs : List (α × β × γ)} (h : b ∈ xs) : sizeOf b.2.2 < sizeOf xs := by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 : sizeOf b.2.2 < sizeOf b := by
    rcases b with ⟨_, _, _⟩
    simp_wf
    omega
  exact Nat.lt_trans h2 h1

/-- Untyped expressions of the substructural polymorphic lambda calculus (Sections 2, 5, 6),
extended with structurally recursive function literals `fix f x body`. -/
public inductive Expr : Type where
  | var (x : Var)
  | unit
  | lam (x : Var) (body : Expr)
  | fix (f x : Var) (body : Expr)
  | app (e₁ e₂ : Expr)
  | pair (e₁ e₂ : Expr)
  | matchPair (e : Expr) (x y : Var) (body : Expr)
  | matchUnit (e body : Expr)
  | inj (l : Label) (e : Expr)
  | matchSum (e : Expr) (branches : List (Label × Var × Expr))
  deriving Repr

/-- Closed syntactic values of the calculus (Figures 2 and 5, plus recursive functions). -/
public inductive Val : Type where
  | unit
  | lam (x : Var) (body : Expr)
  | fix (f x : Var) (body : Expr)
  | pair (v₁ v₂ : Val)
  | inj (l : Label) (v : Val)
  deriving Repr

/-- Embedding values into expressions. -/
@[expose] public def Val.toExpr : Val → Expr
  | .unit => .unit
  | .lam x body => .lam x body
  | .fix f x body => .fix f x body
  | .pair v₁ v₂ => .pair v₁.toExpr v₂.toExpr
  | .inj l v => .inj l v.toExpr

/-- Structural size of a value (always `≥ 1`, strictly decreasing on pair and sum subvalues). -/
@[expose] public def Val.size : Val → ℕ
  | .unit => 1
  | .lam _ _ => 1
  | .fix _ _ _ => 1
  | .pair v₁ v₂ => 1 + v₁.size + v₂.size
  | .inj _ v => 1 + v.size

/-- `Val.toExpr` is injective. -/
public theorem Val.toExpr_injective : Function.Injective Val.toExpr := by
  intro v₁ v₂ h
  induction v₁ generalizing v₂ with
  | unit => cases v₂ <;> cases h; rfl
  | lam x e => cases v₂ <;> cases h; rfl
  | fix f x e => cases v₂ <;> cases h; rfl
  | pair a b iha ihb =>
      cases v₂ with
      | pair a' b' =>
          simp only [Val.toExpr, Expr.pair.injEq] at h
          rw [iha h.1, ihb h.2]
      | _ => cases h
  | inj l a iha =>
      cases v₂ with
      | inj l' a' =>
          simp only [Val.toExpr, Expr.inj.injEq] at h
          rw [h.1, iha h.2]
      | _ => cases h

mutual
/-- Free term variables of an expression. -/
@[expose] public def Expr.freeVars : Expr → List Var
  | .var x => [x]
  | .unit => []
  | .lam x body => body.freeVars.filter (· != x)
  | .fix f x body => body.freeVars.filter (fun z ↦ z != f && z != x)
  | .app e₁ e₂ => e₁.freeVars ++ e₂.freeVars
  | .pair e₁ e₂ => e₁.freeVars ++ e₂.freeVars
  | .matchPair e x y body =>
      e.freeVars ++ body.freeVars.filter (fun z ↦ z != x && z != y)
  | .matchUnit e body => e.freeVars ++ body.freeVars
  | .inj _ e => e.freeVars
  | .matchSum e bs => e.freeVars ++ Expr.freeVarsBranches bs

/-- Free variables of a list of sum-match branches. -/
@[expose] public def Expr.freeVarsBranches : List (Label × Var × Expr) → List Var
  | [] => []
  | (_, x, body) :: bs => body.freeVars.filter (· != x) ++ Expr.freeVarsBranches bs
end

/-- `Expr.freeVarsBranches` agrees with `List.flatMap`. -/
public theorem Expr.freeVarsBranches_eq_flatMap (bs : List (Label × Var × Expr)) :
    Expr.freeVarsBranches bs = bs.flatMap fun b ↦ b.2.2.freeVars.filter (· != b.2.1) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rcases b with ⟨l, x, body⟩
      simp [Expr.freeVarsBranches, ih]

/-- An expression is closed when it has no free term variables. -/
@[expose] public def Expr.IsClosed (e : Expr) : Prop := ∀ x, x ∉ e.freeVars

/-- A closed value (value bundled with a proof that its underlying expression is closed). -/
@[ext]
public structure ClosedVal : Type where
  /-- Underlying value. -/
  val : Val
  /-- Closedness proof. -/
  closed : val.toExpr.IsClosed

/-- Underlying expression of a closed value. -/
@[expose] public def ClosedVal.toExpr (v : ClosedVal) : Expr := v.val.toExpr

/-- Structural size of a closed value. -/
@[expose] public def ClosedVal.size (v : ClosedVal) : ℕ := v.val.size

/-- The closed unit value `()`. -/
@[expose] public def ClosedVal.unit : ClosedVal :=
  ⟨.unit, by intro x hx; simp [Val.toExpr, Expr.freeVars] at hx⟩

/-- Closedness of the first projection of a closed pair value. -/
public theorem Val.closed_pair_left {v₁ v₂ : Val} (h : (Val.pair v₁ v₂).toExpr.IsClosed) :
    v₁.toExpr.IsClosed := by
  intro x hx
  exact h x (by simp [Val.toExpr, Expr.freeVars, hx])

/-- Closedness of the second projection of a closed pair value. -/
public theorem Val.closed_pair_right {v₁ v₂ : Val} (h : (Val.pair v₁ v₂).toExpr.IsClosed) :
    v₂.toExpr.IsClosed := by
  intro x hx
  exact h x (by simp [Val.toExpr, Expr.freeVars, hx])

/-- Closedness of the payload of a closed sum injection value. -/
public theorem Val.closed_inj {l : Label} {v : Val} (h : (Val.inj l v).toExpr.IsClosed) :
    v.toExpr.IsClosed := by
  intro x hx
  exact h x (by simp [Val.toExpr, Expr.freeVars, hx])

/-- Pairing two closed values. -/
@[expose] public def ClosedVal.pair (v₁ v₂ : ClosedVal) : ClosedVal :=
  ⟨.pair v₁.val v₂.val, by
    intro x hx
    simp only [Val.toExpr, Expr.freeVars, List.mem_append] at hx
    rcases hx with h₁ | h₂
    · exact v₁.closed x h₁
    · exact v₂.closed x h₂⟩

/-- Injecting a closed value under a sum label. -/
@[expose] public def ClosedVal.inj (l : Label) (v : ClosedVal) : ClosedVal :=
  ⟨.inj l v.val, by
    intro x hx
    simp only [Val.toExpr, Expr.freeVars] at hx
    exact v.closed x hx⟩

/-- `ClosedVal.toExpr` is injective. -/
public theorem ClosedVal.toExpr_injective : Function.Injective ClosedVal.toExpr := by
  intro v₁ v₂ h
  exact ClosedVal.ext (Val.toExpr_injective h)

mutual
/-- Single-variable substitution of a closed expression `v` for `x` in `e`. -/
@[expose] public def Expr.subst (e : Expr) (x : Var) (v : Expr) : Expr :=
  match e with
  | .var y => if y == x then v else .var y
  | .unit => .unit
  | .lam y body => if y == x then .lam y body else .lam y (body.subst x v)
  | .fix f y body =>
      if f == x || y == x then .fix f y body else .fix f y (body.subst x v)
  | .app e₁ e₂ => .app (e₁.subst x v) (e₂.subst x v)
  | .pair e₁ e₂ => .pair (e₁.subst x v) (e₂.subst x v)
  | .matchPair e y₁ y₂ body =>
      .matchPair (e.subst x v) y₁ y₂
        (if y₁ == x || y₂ == x then body else body.subst x v)
  | .matchUnit e body => .matchUnit (e.subst x v) (body.subst x v)
  | .inj l e => .inj l (e.subst x v)
  | .matchSum e bs => .matchSum (e.subst x v) (Expr.substBranches bs x v)

/-- Structural helper substituting into sum-match branches. -/
@[expose] public def Expr.substBranches :
    List (Label × Var × Expr) → Var → Expr → List (Label × Var × Expr)
  | [], _, _ => []
  | (l, y, body) :: bs, x, v =>
      (l, y, if y == x then body else body.subst x v) :: Expr.substBranches bs x v
end

/-- `Expr.substBranches` agrees with `List.map`. -/
public theorem Expr.substBranches_eq_map (bs : List (Label × Var × Expr)) (x : Var) (v : Expr) :
    Expr.substBranches bs x v =
      bs.map fun b ↦ (b.1, b.2.1, if b.2.1 == x then b.2.2 else b.2.2.subst x v) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rcases b with ⟨l, y, body⟩
      simp [Expr.substBranches, ih]

mutual
/-- Simultaneous substitution of a partial environment `σ : Var → Option Expr` of closed
expressions into `e`. -/
@[expose] public def Expr.substEnv (e : Expr) (σ : Var → Option Expr) : Expr :=
  match e with
  | .var y => (σ y).getD (.var y)
  | .unit => .unit
  | .lam y body => .lam y (body.substEnv fun z ↦ if z == y then none else σ z)
  | .fix f y body =>
      .fix f y (body.substEnv fun z ↦ if z == f || z == y then none else σ z)
  | .app e₁ e₂ => .app (e₁.substEnv σ) (e₂.substEnv σ)
  | .pair e₁ e₂ => .pair (e₁.substEnv σ) (e₂.substEnv σ)
  | .matchPair e y₁ y₂ body =>
      .matchPair (e.substEnv σ) y₁ y₂
        (body.substEnv fun z ↦ if z == y₁ || z == y₂ then none else σ z)
  | .matchUnit e body => .matchUnit (e.substEnv σ) (body.substEnv σ)
  | .inj l e => .inj l (e.substEnv σ)
  | .matchSum e bs => .matchSum (e.substEnv σ) (Expr.substEnvBranches bs σ)

/-- Structural helper for simultaneous substitution into sum-match branches. -/
@[expose] public def Expr.substEnvBranches :
    List (Label × Var × Expr) → (Var → Option Expr) → List (Label × Var × Expr)
  | [], _ => []
  | (l, y, body) :: bs, σ =>
      (l, y, body.substEnv fun z ↦ if z == y then none else σ z) ::
        Expr.substEnvBranches bs σ
end

/-- `Expr.substEnvBranches` agrees with `List.map`. -/
public theorem Expr.substEnvBranches_eq_map (bs : List (Label × Var × Expr))
    (σ : Var → Option Expr) :
    Expr.substEnvBranches bs σ =
      bs.map fun b ↦
        (b.1, b.2.1, b.2.2.substEnv fun z ↦ if z == b.2.1 then none else σ z) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rcases b with ⟨l, y, body⟩
      simp [Expr.substEnvBranches, ih]

/-- Updating a substitution environment at a single variable. -/
@[expose] public def envUpdate (σ : Var → Option Expr) (x : Var) (v : Option Expr) :
    Var → Option Expr :=
  fun z ↦ if z == x then v else σ z

/-- Converting an association list of closed values into a substitution environment. -/
@[expose] public def envOfList (xs : List (Var × ClosedVal)) : Var → Option Expr :=
  fun z ↦ (xs.lookup z).map ClosedVal.toExpr

/-- Substituting for a variable not free in `e` leaves `e` unchanged. -/
public theorem Expr.subst_of_not_mem_freeVars (e : Expr) {x : Var} {v : Expr}
    (h : x ∉ e.freeVars) : e.subst x v = e := by
  match e with
  | .var y =>
      simp only [Expr.freeVars, List.mem_singleton] at h
      simp [Expr.subst, Ne.symm h]
  | .unit => rfl
  | .lam y body =>
      simp only [Expr.subst]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [beq_iff_eq, hyx, ↓reduceIte]
        congr 1
        apply body.subst_of_not_mem_freeVars
        intro hmem
        apply h
        simp [Expr.freeVars, hmem, Ne.symm hyx]
  | .fix f y body =>
      simp only [Expr.subst]
      by_cases hfy : f = x ∨ y = x
      · rcases hfy with rfl | rfl <;> simp
      · push Not at hfy
        have hcond : (f == x || y == x) = false := by simp [hfy.1, hfy.2]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply body.subst_of_not_mem_freeVars
        intro hmem
        apply h
        simp [Expr.freeVars, hmem, Ne.symm hfy.1, Ne.symm hfy.2]
  | .app e₁ e₂ =>
      simp only [Expr.freeVars, List.mem_append, not_or] at h
      simp [Expr.subst, e₁.subst_of_not_mem_freeVars h.1, e₂.subst_of_not_mem_freeVars h.2]
  | .pair e₁ e₂ =>
      simp only [Expr.freeVars, List.mem_append, not_or] at h
      simp [Expr.subst, e₁.subst_of_not_mem_freeVars h.1, e₂.subst_of_not_mem_freeVars h.2]
  | .matchPair e₁ y₁ y₂ body =>
      simp only [Expr.freeVars, List.mem_append, not_or] at h
      simp only [Expr.subst, e₁.subst_of_not_mem_freeVars h.1]
      congr 1
      by_cases hy : y₁ = x ∨ y₂ = x
      · rcases hy with rfl | rfl <;> simp
      · push Not at hy
        have hcond : (y₁ == x || y₂ == x) = false := by simp [hy.1, hy.2]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply body.subst_of_not_mem_freeVars
        intro hmem
        apply h.2
        simp [hmem, Ne.symm hy.1, Ne.symm hy.2]
  | .matchUnit e₁ body =>
      simp only [Expr.freeVars, List.mem_append, not_or] at h
      simp [Expr.subst, e₁.subst_of_not_mem_freeVars h.1, body.subst_of_not_mem_freeVars h.2]
  | .inj l e₁ =>
      simp only [Expr.freeVars] at h
      simp [Expr.subst, e₁.subst_of_not_mem_freeVars h]
  | .matchSum e₁ bs =>
      simp only [Expr.freeVars, Expr.freeVarsBranches_eq_flatMap, List.mem_append, not_or] at h
      simp only [Expr.subst, Expr.substBranches_eq_map, e₁.subst_of_not_mem_freeVars h.1]
      congr 1
      suffices ∀ xs : List (Label × Var × Expr),
          (∀ b ∈ xs, x ∉ b.2.2.freeVars.filter (· != b.2.1)) →
          (∀ b ∈ xs, x ∉ b.2.2.freeVars → b.2.2.subst x v = b.2.2) →
          xs.map (fun b ↦ (b.1, b.2.1, if b.2.1 == x then b.2.2 else b.2.2.subst x v)) = xs by
        refine this bs ?_ fun b hb hnot ↦ ?_
        · intro b hb hmem
          apply h.2
          exact List.mem_flatMap.mpr ⟨b, hb, hmem⟩
        · have hsz : sizeOf b.2.2 < sizeOf bs := sizeOf_snd_snd_lt_of_mem hb
          exact b.2.2.subst_of_not_mem_freeVars hnot
      intro xs hxs hih
      induction xs with
      | nil => rfl
      | cons b bs' ih =>
          simp only [List.map_cons]
          congr 1
          · rcases b with ⟨l, y, body⟩
            by_cases hyx : y = x
            · subst hyx; simp
            · simp only [beq_iff_eq, hyx, ↓reduceIte]
              have hnot : x ∉ body.freeVars := by
                intro hm
                exact hxs (l, y, body) List.mem_cons_self (by simp [hm, Ne.symm hyx])
              rw [hih (l, y, body) List.mem_cons_self hnot]
          · exact ih (fun c hc ↦ hxs c (List.mem_cons_of_mem _ hc))
              (fun c hc ↦ hih c (List.mem_cons_of_mem _ hc))
termination_by sizeOf e

/-- Substituting into a closed expression is a no-op. -/
public theorem Expr.subst_of_closed (e : Expr) {x : Var} {v : Expr} (he : e.IsClosed) :
    e.subst x v = e :=
  e.subst_of_not_mem_freeVars (he x)

/-- Simultaneous substitution depends only on the values of `σ` at free variables of `e`. -/
public theorem Expr.substEnv_congr (e : Expr) {σ₁ σ₂ : Var → Option Expr}
    (h : ∀ x ∈ e.freeVars, σ₁ x = σ₂ x) : e.substEnv σ₁ = e.substEnv σ₂ := by
  match e with
  | .var y =>
      simp only [Expr.substEnv]
      rw [h y (by simp [Expr.freeVars])]
  | .unit => rfl
  | .lam y body =>
      simp only [Expr.substEnv]
      congr 1
      apply body.substEnv_congr
      intro z hz
      by_cases hzy : z = y
      · subst hzy; simp
      · simp only [beq_iff_eq, hzy, ↓reduceIte]
        exact h z (by simp [Expr.freeVars, hz, hzy])
  | .fix f y body =>
      simp only [Expr.substEnv]
      congr 1
      apply body.substEnv_congr
      intro z hz
      by_cases hzy : z = f ∨ z = y
      · rcases hzy with rfl | rfl <;> simp
      · push Not at hzy
        have hc : (z == f || z == y) = false := by simp [hzy.1, hzy.2]
        rw [hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact h z (by simp [Expr.freeVars, hz, hzy.1, hzy.2])
  | .app e₁ e₂ =>
      simp only [Expr.substEnv]
      rw [e₁.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz])),
        e₂.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz]))]
  | .pair e₁ e₂ =>
      simp only [Expr.substEnv]
      rw [e₁.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz])),
        e₂.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz]))]
  | .matchPair e₁ y₁ y₂ body =>
      simp only [Expr.substEnv]
      rw [e₁.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz]))]
      congr 1
      apply body.substEnv_congr
      intro z hz
      by_cases hy : z = y₁ ∨ z = y₂
      · rcases hy with rfl | rfl <;> simp
      · push Not at hy
        have hc : (z == y₁ || z == y₂) = false := by simp [hy.1, hy.2]
        rw [hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact h z (by simp [Expr.freeVars, hz, hy.1, hy.2])
  | .matchUnit e₁ body =>
      simp only [Expr.substEnv]
      rw [e₁.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz])),
        body.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz]))]
  | .inj l e₁ =>
      simp only [Expr.substEnv]
      rw [e₁.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz]))]
  | .matchSum e₁ bs =>
      simp only [Expr.substEnv, Expr.substEnvBranches_eq_map]
      rw [e₁.substEnv_congr (fun z hz ↦ h z (by simp [Expr.freeVars, hz]))]
      congr 1
      suffices ∀ xs : List (Label × Var × Expr),
          (∀ b ∈ xs, ∀ z ∈ b.2.2.freeVars.filter (· != b.2.1), σ₁ z = σ₂ z) →
          (∀ b ∈ xs, (∀ z ∈ b.2.2.freeVars,
            (if z == b.2.1 then none else σ₁ z) = (if z == b.2.1 then none else σ₂ z)) →
            b.2.2.substEnv (fun z ↦ if z == b.2.1 then none else σ₁ z) =
            b.2.2.substEnv (fun z ↦ if z == b.2.1 then none else σ₂ z)) →
          xs.map (fun b ↦ (b.1, b.2.1,
            b.2.2.substEnv fun z ↦ if z == b.2.1 then none else σ₁ z)) =
          xs.map (fun b ↦ (b.1, b.2.1,
            b.2.2.substEnv fun z ↦ if z == b.2.1 then none else σ₂ z)) by
        refine this bs ?_ fun b hb hcongr ↦ ?_
        · intro b hb z hz
          apply h z
          simp only [Expr.freeVars, Expr.freeVarsBranches_eq_flatMap, List.mem_append]
          right
          exact List.mem_flatMap.mpr ⟨b, hb, hz⟩
        · have hsz : sizeOf b.2.2 < sizeOf bs := sizeOf_snd_snd_lt_of_mem hb
          exact b.2.2.substEnv_congr hcongr
      intro xs hxs hih
      induction xs with
      | nil => rfl
      | cons b bs' ih =>
          simp only [List.map_cons]
          congr 1
          · congr 1; congr 1
            apply hih b List.mem_cons_self
            intro z hz
            by_cases hzy : z = b.2.1
            · subst hzy; simp
            · simp only [beq_iff_eq, hzy, ↓reduceIte]
              exact hxs b List.mem_cons_self z (by simp [hz, hzy])
          · exact ih (fun c hc ↦ hxs c (List.mem_cons_of_mem _ hc))
              (fun c hc ↦ hih c (List.mem_cons_of_mem _ hc))
termination_by sizeOf e

/-- Simultaneous substitution with the empty environment is the identity. -/
public theorem Expr.substEnv_empty (e : Expr) : e.substEnv (fun _ ↦ none) = e := by
  match e with
  | .var _ | .unit => rfl
  | .lam y body =>
      simp only [Expr.substEnv]
      have h : (fun z ↦ if z == y then none else (none : Option Expr)) = (fun _ ↦ none) := by
        funext z; simp
      rw [h, body.substEnv_empty]
  | .fix f y body =>
      simp only [Expr.substEnv]
      have h : (fun z ↦ if z == f || z == y then none else (none : Option Expr)) =
          (fun _ ↦ none) := by
        funext z; simp
      rw [h, body.substEnv_empty]
  | .app e₁ e₂ => simp [Expr.substEnv, e₁.substEnv_empty, e₂.substEnv_empty]
  | .pair e₁ e₂ => simp [Expr.substEnv, e₁.substEnv_empty, e₂.substEnv_empty]
  | .matchPair e₁ y₁ y₂ body =>
      simp only [Expr.substEnv, e₁.substEnv_empty]
      have h : (fun z ↦ if z == y₁ || z == y₂ then none else (none : Option Expr)) =
          (fun _ ↦ none) := by
        funext z; simp
      rw [h, body.substEnv_empty]
  | .matchUnit e₁ body => simp [Expr.substEnv, e₁.substEnv_empty, body.substEnv_empty]
  | .inj l e₁ => simp [Expr.substEnv, e₁.substEnv_empty]
  | .matchSum e₁ bs =>
      simp only [Expr.substEnv, Expr.substEnvBranches_eq_map, e₁.substEnv_empty]
      congr 1
      suffices ∀ xs : List (Label × Var × Expr),
          (∀ b ∈ xs, b.2.2.substEnv (fun _ ↦ none) = b.2.2) →
          xs.map (fun b ↦ (b.1, b.2.1,
            b.2.2.substEnv fun z ↦ if z == b.2.1 then none else none)) = xs by
        refine this bs fun b hb ↦ ?_
        have hsz : sizeOf b.2.2 < sizeOf bs := sizeOf_snd_snd_lt_of_mem hb
        exact b.2.2.substEnv_empty
      intro xs hih
      induction xs with
      | nil => rfl
      | cons b bs' ih =>
          simp only [List.map_cons]
          congr 1
          · rcases b with ⟨l, y, body⟩
            have h : (fun z ↦ if z == y then none else (none : Option Expr)) =
                (fun _ ↦ none) := by
              funext z; simp
            simp only [h, hih (l, y, body) List.mem_cons_self]
          · exact ih (fun c hc ↦ hih c (List.mem_cons_of_mem _ hc))
termination_by sizeOf e

/-- Closed-value single substitution commutes with simultaneous substitution of a closed
environment. -/
public theorem Expr.subst_substEnv (e : Expr) {σ : Var → Option Expr} {x : Var} {w : Expr}
    (hσ : ∀ z u, σ z = some u → u.IsClosed) :
    (e.substEnv (fun z ↦ if z == x then none else σ z)).subst x w =
      e.substEnv (fun z ↦ if z == x then some w else σ z) := by
  match e with
  | .var y =>
      simp only [Expr.substEnv]
      by_cases hyx : y = x
      · subst hyx; simp [Expr.subst]
      · simp only [beq_iff_eq, hyx, ↓reduceIte]
        cases h : σ y with
        | none => simp [Expr.subst, hyx]
        | some u =>
            simp only [Option.getD_some]
            exact u.subst_of_closed (hσ y u h)
  | .unit => rfl
  | .lam y body =>
      simp only [Expr.substEnv, Expr.subst]
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true, ↓reduceIte]
        congr 1
        apply body.substEnv_congr
        intro z _
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [hzy]
      · simp only [beq_iff_eq, hyx, ↓reduceIte]
        congr 1
        have h1 : (fun z ↦ if z = y then none else if z = x then none else σ z) =
            (fun z ↦ if z == x then none else if z == y then none else σ z) := by
          funext z; by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp [hzy, hzx]
        have h2 : (fun z ↦ if z == x then some w else if z == y then none else σ z) =
            (fun z ↦ if z = y then none else if z = x then some w else σ z) := by
          funext z
          by_cases hzy : z = y
          · subst hzy; simp [hyx]
          · simp [hzy]
        rw [h1, body.subst_substEnv (σ := fun z ↦ if z == y then none else σ z) (by
          intro z u hu
          by_cases hzy : z = y
          · subst hzy; simp at hu
          · exact hσ z u (by simpa [hzy] using hu)), h2]
  | .fix f y body =>
      simp only [Expr.substEnv, Expr.subst]
      by_cases hfy : f = x ∨ y = x
      · have hc : (f == x || y == x) = true := by
          rcases hfy with rfl | rfl <;> simp
        rw [hc]; simp only [↓reduceIte]
        congr 1
        apply body.substEnv_congr
        intro z _
        by_cases hzf : z = f ∨ z = y
        · rcases hzf with rfl | rfl <;> simp
        · push Not at hzf
          have hzx : z ≠ x := by
            rcases hfy with rfl | rfl
            · exact hzf.1
            · exact hzf.2
          simp [hzf.1, hzf.2, hzx]
      · push Not at hfy
        have hc : (f == x || y == x) = false := by simp [hfy.1, hfy.2]
        rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        have h1 : (fun z ↦ if z == f || z == y then none else if z == x then none else σ z) =
            (fun z ↦ if z == x then none else if z == f || z == y then none else σ z) := by
          funext z
          by_cases h1' : z = f ∨ z = y
          · rcases h1' with rfl | rfl <;> simp
          · push Not at h1'; by_cases hzx : z = x <;> simp [h1'.1, h1'.2, hzx]
        have h2 : (fun z ↦ if z == x then some w else if z == f || z == y then none else σ z) =
            (fun z ↦ if z == f || z == y then none else if z == x then some w else σ z) := by
          funext z
          by_cases h1' : z = f ∨ z = y
          · rcases h1' with rfl | rfl <;> simp [hfy.1, hfy.2]
          · push Not at h1'; simp [h1'.1, h1'.2]
        rw [h1, body.subst_substEnv (σ := fun z ↦ if z == f || z == y then none else σ z) (by
          intro z u hu
          by_cases h1' : z = f ∨ z = y
          · rcases h1' with rfl | rfl <;> simp at hu
          · push Not at h1'; exact hσ z u (by simpa [h1'.1, h1'.2] using hu)), h2]
  | .app e₁ e₂ =>
      simp only [Expr.substEnv, Expr.subst, e₁.subst_substEnv hσ, e₂.subst_substEnv hσ]
  | .pair e₁ e₂ =>
      simp only [Expr.substEnv, Expr.subst, e₁.subst_substEnv hσ, e₂.subst_substEnv hσ]
  | .matchPair e₁ y₁ y₂ body =>
      simp only [Expr.substEnv, Expr.subst, e₁.subst_substEnv hσ]
      congr 1
      by_cases hy : y₁ = x ∨ y₂ = x
      · have hc : (y₁ == x || y₂ == x) = true := by
          rcases hy with rfl | rfl <;> simp
        rw [hc]; simp only [↓reduceIte]
        apply body.substEnv_congr
        intro z _
        by_cases hzy : z = y₁ ∨ z = y₂
        · rcases hzy with rfl | rfl <;> simp
        · push Not at hzy
          have hzx : z ≠ x := by
            rcases hy with rfl | rfl
            · exact hzy.1
            · exact hzy.2
          simp [hzy.1, hzy.2, hzx]
      · push Not at hy
        have hc : (y₁ == x || y₂ == x) = false := by simp [hy.1, hy.2]
        rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (fun z ↦ if z == y₁ || z == y₂ then none else if z == x then none else σ z) =
            (fun z ↦ if z == x then none else if z == y₁ || z == y₂ then none else σ z) := by
          funext z
          by_cases h1' : z = y₁ ∨ z = y₂
          · rcases h1' with rfl | rfl <;> simp
          · push Not at h1'; by_cases hzx : z = x <;> simp [h1'.1, h1'.2, hzx]
        have h2 : (fun z ↦ if z == x then some w else if z == y₁ || z == y₂ then none else σ z) =
            (fun z ↦ if z == y₁ || z == y₂ then none else if z == x then some w else σ z) := by
          funext z
          by_cases h1' : z = y₁ ∨ z = y₂
          · rcases h1' with rfl | rfl <;> simp [hy.1, hy.2]
          · push Not at h1'; simp [h1'.1, h1'.2]
        rw [h1, body.subst_substEnv (σ := fun z ↦ if z == y₁ || z == y₂ then none else σ z) (by
          intro z u hu
          by_cases h1' : z = y₁ ∨ z = y₂
          · rcases h1' with rfl | rfl <;> simp at hu
          · push Not at h1'; exact hσ z u (by simpa [h1'.1, h1'.2] using hu)), h2]
  | .matchUnit e₁ body =>
      simp only [Expr.substEnv, Expr.subst, e₁.subst_substEnv hσ, body.subst_substEnv hσ]
  | .inj l e₁ =>
      simp only [Expr.substEnv, Expr.subst, e₁.subst_substEnv hσ]
  | .matchSum e₁ bs =>
      simp only [Expr.substEnv, Expr.subst, Expr.substEnvBranches_eq_map, Expr.substBranches_eq_map,
        e₁.subst_substEnv hσ]
      congr 1
      simp only [List.map_map]
      suffices ∀ xs : List (Label × Var × Expr),
          (∀ b ∈ xs, ∀ σ' : Var → Option Expr, (∀ z u, σ' z = some u → u.IsClosed) →
            (b.2.2.substEnv fun z ↦ if z == x then none else σ' z).subst x w =
            b.2.2.substEnv fun z ↦ if z == x then some w else σ' z) →
          xs.map ((fun b ↦ (b.1, b.2.1, if b.2.1 == x then b.2.2 else b.2.2.subst x w)) ∘
            fun b ↦ (b.1, b.2.1, b.2.2.substEnv fun z ↦
              if z == b.2.1 then none else if z == x then none else σ z)) =
          xs.map (fun b ↦ (b.1, b.2.1, b.2.2.substEnv fun z ↦
            if z == b.2.1 then none else if z == x then some w else σ z)) by
        refine this bs fun b hb σ' hσ' ↦ ?_
        have hsz : sizeOf b.2.2 < sizeOf bs := sizeOf_snd_snd_lt_of_mem hb
        exact b.2.2.subst_substEnv hσ'
      intro xs hih
      induction xs with
      | nil => rfl
      | cons b bs' ih =>
          simp only [List.map_cons, Function.comp_apply]
          congr 1
          · rcases b with ⟨l, y, body⟩
            by_cases hyx : y = x
            · subst hyx
              simp only [beq_self_eq_true, ↓reduceIte]
              congr 1; congr 1
              apply body.substEnv_congr
              intro z _
              by_cases hzy : z = y <;> simp [hzy]
            · simp only [beq_iff_eq, hyx, ↓reduceIte]
              congr 1; congr 1
              have h1 : (fun z ↦ if z = y then none else if z = x then none else σ z) =
                  (fun z ↦ if z == x then none else if z == y then none else σ z) := by
                funext z; by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp [hzy, hzx]
              have h2 : (fun z ↦ if z == x then some w else if z == y then none else σ z) =
                  (fun z ↦ if z = y then none else if z = x then some w else σ z) := by
                funext z
                by_cases hzy : z = y
                · subst hzy; simp [hyx]
                · simp [hzy]
              rw [h1, hih (l, y, body) List.mem_cons_self
                (fun z ↦ if z == y then none else σ z) (by
                  intro z u hu
                  by_cases hzy : z = y
                  · subst hzy; simp at hu
                  · exact hσ z u (by simpa [hzy] using hu)), h2]
          · exact ih (fun c hc ↦ hih c (List.mem_cons_of_mem _ hc))
termination_by sizeOf e

/-- Free variables of `e.substEnv σ` are bounded by free variables of `e` not mapped by `σ`,
assuming every value in `σ` is closed. -/
public theorem Expr.mem_freeVars_substEnv (e : Expr) {σ : Var → Option Expr} {z : Var}
    (hσ : ∀ y u, σ y = some u → u.IsClosed)
    (hz : z ∈ (e.substEnv σ).freeVars) : z ∈ e.freeVars ∧ σ z = none := by
  match e with
  | .var y =>
      simp only [Expr.substEnv] at hz
      cases h : σ y with
      | none =>
          rw [h, Option.getD_none] at hz
          simp only [Expr.freeVars, List.mem_singleton] at hz
          subst hz
          exact ⟨by simp [Expr.freeVars], h⟩
      | some u =>
          rw [h, Option.getD_some] at hz
          exact False.elim (hσ y u h z hz)
  | .unit => simp [Expr.substEnv, Expr.freeVars] at hz
  | .lam y body =>
      simp only [Expr.substEnv, Expr.freeVars, List.mem_filter, bne_iff_ne] at hz
      have hres := body.mem_freeVars_substEnv (σ := fun w ↦ if w == y then none else σ w) (by
        intro w u hu
        by_cases hwy : w = y
        · subst hwy; simp at hu
        · exact hσ w u (by simpa [hwy] using hu)) hz.1
      refine ⟨by simp [Expr.freeVars, hres.1, hz.2], ?_⟩
      simpa [hz.2] using hres.2
  | .fix f y body =>
      simp only [Expr.substEnv, Expr.freeVars, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hz
      have hres := body.mem_freeVars_substEnv
        (σ := fun w ↦ if w == f || w == y then none else σ w) (by
          intro w u hu
          by_cases hwy : w = f ∨ w = y
          · rcases hwy with rfl | rfl <;> simp at hu
          · push Not at hwy; exact hσ w u (by simpa [hwy.1, hwy.2] using hu)) hz.1
      refine ⟨by simp [Expr.freeVars, hres.1, hz.2.1, hz.2.2], ?_⟩
      simpa [hz.2.1, hz.2.2] using hres.2
  | .app e₁ e₂ =>
      simp only [Expr.substEnv, Expr.freeVars, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · have r := e₁.mem_freeVars_substEnv hσ h₁
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
      · have r := e₂.mem_freeVars_substEnv hσ h₂
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
  | .pair e₁ e₂ =>
      simp only [Expr.substEnv, Expr.freeVars, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · have r := e₁.mem_freeVars_substEnv hσ h₁
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
      · have r := e₂.mem_freeVars_substEnv hσ h₂
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
  | .matchPair e₁ y₁ y₂ body =>
      simp only [Expr.substEnv, Expr.freeVars, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · have r := e₁.mem_freeVars_substEnv hσ h₁
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
      · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h₂
        have r := body.mem_freeVars_substEnv
          (σ := fun w ↦ if w == y₁ || w == y₂ then none else σ w) (by
            intro w u hu
            by_cases hwy : w = y₁ ∨ w = y₂
            · rcases hwy with rfl | rfl <;> simp at hu
            · push Not at hwy; exact hσ w u (by simpa [hwy.1, hwy.2] using hu)) h₂.1
        refine ⟨by simp [Expr.freeVars, r.1, h₂.2.1, h₂.2.2], ?_⟩
        simpa [h₂.2.1, h₂.2.2] using r.2
  | .matchUnit e₁ body =>
      simp only [Expr.substEnv, Expr.freeVars, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · have r := e₁.mem_freeVars_substEnv hσ h₁
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
      · have r := body.mem_freeVars_substEnv hσ h₂
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
  | .inj l e₁ =>
      have r := e₁.mem_freeVars_substEnv hσ hz
      exact ⟨r.1, r.2⟩
  | .matchSum e₁ bs =>
      simp only [Expr.substEnv, Expr.freeVars, Expr.substEnvBranches_eq_map,
        Expr.freeVarsBranches_eq_flatMap, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · have r := e₁.mem_freeVars_substEnv hσ h₁
        exact ⟨by simp [Expr.freeVars, r.1], r.2⟩
      · simp only [List.mem_flatMap, List.mem_map] at h₂
        rcases h₂ with ⟨b', ⟨b, hb, rfl⟩, hzb⟩
        simp only [List.mem_filter, bne_iff_ne] at hzb
        have hsz : sizeOf b.2.2 < sizeOf bs := sizeOf_snd_snd_lt_of_mem hb
        have r := b.2.2.mem_freeVars_substEnv
          (σ := fun w ↦ if w == b.2.1 then none else σ w) (by
            intro w u hu
            by_cases hwy : w = b.2.1
            · subst hwy; simp at hu
            · exact hσ w u (by simpa [hwy] using hu)) hzb.1
        refine ⟨?_, by simpa [hzb.2] using r.2⟩
        simp only [Expr.freeVars, Expr.freeVarsBranches_eq_flatMap, List.mem_append]
        right
        exact List.mem_flatMap.mpr ⟨b, hb, by simp [r.1, hzb.2]⟩
termination_by sizeOf e

/-- Free variables of `e.subst x w` for a closed `w`. -/
public theorem Expr.mem_freeVars_subst (e : Expr) {x : Var} {w : Expr} {z : Var}
    (hw : w.IsClosed) (hz : z ∈ (e.subst x w).freeVars) :
    z ∈ e.freeVars ∧ z ≠ x := by
  have heq : e.subst x w = e.substEnv (fun y ↦ if y == x then some w else none) := by
    have h := e.subst_substEnv (σ := fun _ ↦ none) (x := x) (w := w) (by intro _ _ h; cases h)
    have hnone : (fun z ↦ if z == x then none else (none : Option Expr)) = (fun _ ↦ none) := by
      funext z; simp
    rw [hnone, e.substEnv_empty] at h
    exact h
  rw [heq] at hz
  have r := e.mem_freeVars_substEnv (σ := fun y ↦ if y == x then some w else none) (by
    intro y u hu
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu
      subst hu; exact hw
    · simp [hyx] at hu) hz
  refine ⟨r.1, ?_⟩
  intro hzx
  subst hzx
  simp at r

/-- Simultaneous substitution closes an expression when all free variables are mapped to closed
expressions. -/
public theorem Expr.isClosed_substEnv (e : Expr) {σ : Var → Option Expr}
    (hσ : ∀ y u, σ y = some u → u.IsClosed)
    (hdom : ∀ y ∈ e.freeVars, (σ y).isSome) : (e.substEnv σ).IsClosed := by
  intro z hz
  have r := e.mem_freeVars_substEnv hσ hz
  have hs := hdom z r.1
  rw [r.2] at hs
  cases hs

/-- Single closed substitution closes an expression whose only free variable is `x`. -/
public theorem Expr.isClosed_subst (e : Expr) {x : Var} {w : Expr} (hw : w.IsClosed)
    (he : ∀ z ∈ e.freeVars, z = x) : (e.subst x w).IsClosed := by
  intro z hz
  have r := e.mem_freeVars_subst hw hz
  exact r.2 (he z r.1)

/-! ### Structural API Lemmas -/

/-- Embedding of the unit value. -/
@[simp] public theorem Val.toExpr_unit : Val.unit.toExpr = .unit := rfl

/-- Embedding of a lambda value. -/
@[simp] public theorem Val.toExpr_lam (x : Var) (body : Expr) :
    (Val.lam x body).toExpr = .lam x body := rfl

/-- Embedding of a recursive function value. -/
@[simp] public theorem Val.toExpr_fix (f x : Var) (body : Expr) :
    (Val.fix f x body).toExpr = .fix f x body := rfl

/-- Embedding of a pair value. -/
@[simp] public theorem Val.toExpr_pair (v₁ v₂ : Val) :
    (Val.pair v₁ v₂).toExpr = .pair v₁.toExpr v₂.toExpr := rfl

/-- Embedding of a sum injection value. -/
@[simp] public theorem Val.toExpr_inj (l : Label) (v : Val) :
    (Val.inj l v).toExpr = .inj l v.toExpr := rfl

/-- Size of the unit value. -/
@[simp] public theorem Val.size_unit : Val.unit.size = 1 := rfl

/-- Size of a lambda value. -/
@[simp] public theorem Val.size_lam (x : Var) (body : Expr) : (Val.lam x body).size = 1 := rfl

/-- Size of a recursive function value. -/
@[simp] public theorem Val.size_fix (f x : Var) (body : Expr) :
    (Val.fix f x body).size = 1 := rfl

/-- Size of a pair value. -/
@[simp] public theorem Val.size_pair (v₁ v₂ : Val) :
    (Val.pair v₁ v₂).size = 1 + v₁.size + v₂.size := rfl

/-- Size of a sum injection value. -/
@[simp] public theorem Val.size_inj (l : Label) (v : Val) :
    (Val.inj l v).size = 1 + v.size := rfl

/-- Size of a closed value constructed from a value and closedness proof. -/
@[simp] public theorem ClosedVal.size_mk (v : Val) (hv : v.toExpr.IsClosed) :
    (⟨v, hv⟩ : ClosedVal).size = v.size := rfl

/-- Underlying value of `ClosedVal.unit`. -/
@[simp] public theorem ClosedVal.val_unit : ClosedVal.unit.val = .unit := rfl

/-- Underlying value of `ClosedVal.pair`. -/
@[simp] public theorem ClosedVal.val_pair (v₁ v₂ : ClosedVal) :
    (ClosedVal.pair v₁ v₂).val = .pair v₁.val v₂.val := rfl

/-- Underlying value of `ClosedVal.inj`. -/
@[simp] public theorem ClosedVal.val_inj (l : Label) (v : ClosedVal) :
    (ClosedVal.inj l v).val = .inj l v.val := rfl

/-- Underlying expression of `ClosedVal.unit`. -/
@[simp] public theorem ClosedVal.toExpr_unit : ClosedVal.unit.toExpr = .unit := rfl

/-- Underlying expression of `ClosedVal.pair`. -/
@[simp] public theorem ClosedVal.toExpr_pair (v₁ v₂ : ClosedVal) :
    (ClosedVal.pair v₁ v₂).toExpr = .pair v₁.toExpr v₂.toExpr := rfl

/-- Underlying expression of `ClosedVal.inj`. -/
@[simp] public theorem ClosedVal.toExpr_inj (l : Label) (v : ClosedVal) :
    (ClosedVal.inj l v).toExpr = .inj l v.toExpr := rfl

/-- Underlying expression of `⟨v, hv⟩ : ClosedVal`. -/
@[simp] public theorem ClosedVal.toExpr_mk (v : Val) (hv : v.toExpr.IsClosed) :
    (⟨v, hv⟩ : ClosedVal).toExpr = v.toExpr := rfl

/-- `v.val.toExpr` equals `v.toExpr`. -/
public theorem ClosedVal.val_toExpr_eq (v : ClosedVal) : v.val.toExpr = v.toExpr := rfl

/-- Size of `ClosedVal.unit`. -/
@[simp] public theorem ClosedVal.size_unit : ClosedVal.unit.size = 1 := rfl

/-- Size of `ClosedVal.pair`. -/
@[simp] public theorem ClosedVal.size_pair (v₁ v₂ : ClosedVal) :
    (ClosedVal.pair v₁ v₂).size = 1 + v₁.size + v₂.size := rfl

/-- Size of `ClosedVal.inj`. -/
@[simp] public theorem ClosedVal.size_inj (l : Label) (v : ClosedVal) :
    (ClosedVal.inj l v).size = 1 + v.size := rfl

/-- Strict size decrease for the left component of a raw pair value. -/
public theorem ClosedVal.size_lt_of_pair_left {v : ClosedVal} {v₁ v₂ : Val}
    (h : v.val = .pair v₁ v₂) : v₁.size < v.size := by
  simp only [ClosedVal.size, h, Val.size]
  omega

/-- Strict size decrease for the right component of a raw pair value. -/
public theorem ClosedVal.size_lt_of_pair_right {v : ClosedVal} {v₁ v₂ : Val}
    (h : v.val = .pair v₁ v₂) : v₂.size < v.size := by
  simp only [ClosedVal.size, h, Val.size]
  omega

/-- Strict size decrease for the payload of a raw injection value. -/
public theorem ClosedVal.size_lt_of_inj {v : ClosedVal} {l : Label} {v' : Val}
    (h : v.val = .inj l v') : v'.size < v.size := by
  simp only [ClosedVal.size, h, Val.size]
  omega

/-- Strict size decrease for the left component of a closed pair. -/
public theorem ClosedVal.size_lt_pair_left {v a b : ClosedVal}
    (h : v = ClosedVal.pair a b) : a.size < v.size := by
  subst h
  simp only [ClosedVal.size_pair]
  omega

/-- Strict size decrease for the right component of a closed pair. -/
public theorem ClosedVal.size_lt_pair_right {v a b : ClosedVal}
    (h : v = ClosedVal.pair a b) : b.size < v.size := by
  subst h
  simp only [ClosedVal.size_pair]
  omega

/-- Strict size decrease for the payload of a closed sum injection. -/
public theorem ClosedVal.size_lt_inj {v u : ClosedVal} {l : Label}
    (h : v = ClosedVal.inj l u) : u.size < v.size := by
  subst h
  simp only [ClosedVal.size_inj]
  omega

/-- Free variables of a variable expression. -/
@[simp] public theorem Expr.freeVars_var (x : Var) : (Expr.var x).freeVars = [x] := rfl

/-- Free variables of the unit expression. -/
@[simp] public theorem Expr.freeVars_unit : Expr.unit.freeVars = [] := rfl

/-- Free variables of a lambda expression. -/
@[simp] public theorem Expr.freeVars_lam (x : Var) (body : Expr) :
    (Expr.lam x body).freeVars = body.freeVars.filter (· != x) := rfl

/-- Free variables of a recursive function expression. -/
@[simp] public theorem Expr.freeVars_fix (f x : Var) (body : Expr) :
    (Expr.fix f x body).freeVars = body.freeVars.filter (fun z ↦ z != f && z != x) := rfl

/-- Free variables of an application expression. -/
@[simp] public theorem Expr.freeVars_app (e₁ e₂ : Expr) :
    (Expr.app e₁ e₂).freeVars = e₁.freeVars ++ e₂.freeVars := rfl

/-- Free variables of a pair expression. -/
@[simp] public theorem Expr.freeVars_pair (e₁ e₂ : Expr) :
    (Expr.pair e₁ e₂).freeVars = e₁.freeVars ++ e₂.freeVars := rfl

/-- Free variables of a pair match expression. -/
@[simp] public theorem Expr.freeVars_matchPair (e : Expr) (x y : Var) (body : Expr) :
    (Expr.matchPair e x y body).freeVars =
      e.freeVars ++ body.freeVars.filter (fun z ↦ z != x && z != y) := rfl

/-- Free variables of a unit match expression. -/
@[simp] public theorem Expr.freeVars_matchUnit (e body : Expr) :
    (Expr.matchUnit e body).freeVars = e.freeVars ++ body.freeVars := rfl

/-- Free variables of a sum injection expression. -/
@[simp] public theorem Expr.freeVars_inj (l : Label) (e : Expr) :
    (Expr.inj l e).freeVars = e.freeVars := rfl

/-- Free variables of a sum match expression. -/
@[simp] public theorem Expr.freeVars_matchSum (e : Expr) (bs : List (Label × Var × Expr)) :
    (Expr.matchSum e bs).freeVars = e.freeVars ++ Expr.freeVarsBranches bs := rfl

/-- Free variables of empty sum-match branches. -/
@[simp] public theorem Expr.freeVarsBranches_nil : Expr.freeVarsBranches [] = [] := rfl

/-- Free variables of a cons cell of sum-match branches. -/
@[simp] public theorem Expr.freeVarsBranches_cons (l : Label) (x : Var) (body : Expr)
    (bs : List (Label × Var × Expr)) :
    Expr.freeVarsBranches ((l, x, body) :: bs) =
      body.freeVars.filter (· != x) ++ Expr.freeVarsBranches bs := rfl

/-- Substituting into a variable. -/
@[simp] public theorem Expr.subst_var (y x : Var) (v : Expr) :
    (Expr.var y).subst x v = if y == x then v else .var y := rfl

/-- Substituting into unit. -/
@[simp] public theorem Expr.subst_unit (x : Var) (v : Expr) : Expr.unit.subst x v = .unit := rfl

/-- Substituting into a lambda. -/
@[simp] public theorem Expr.subst_lam (y : Var) (body : Expr) (x : Var) (v : Expr) :
    (Expr.lam y body).subst x v = if y == x then .lam y body else .lam y (body.subst x v) := rfl

/-- Substituting into a recursive function. -/
@[simp] public theorem Expr.subst_fix (f y : Var) (body : Expr) (x : Var) (v : Expr) :
    (Expr.fix f y body).subst x v =
      if f == x || y == x then .fix f y body else .fix f y (body.subst x v) := rfl

/-- Substituting into an application. -/
@[simp] public theorem Expr.subst_app (e₁ e₂ : Expr) (x : Var) (v : Expr) :
    (Expr.app e₁ e₂).subst x v = .app (e₁.subst x v) (e₂.subst x v) := rfl

/-- Substituting into a pair. -/
@[simp] public theorem Expr.subst_pair (e₁ e₂ : Expr) (x : Var) (v : Expr) :
    (Expr.pair e₁ e₂).subst x v = .pair (e₁.subst x v) (e₂.subst x v) := rfl

/-- Substituting into a pair match. -/
@[simp] public theorem Expr.subst_matchPair (e : Expr) (y₁ y₂ : Var) (body : Expr)
    (x : Var) (v : Expr) :
    (Expr.matchPair e y₁ y₂ body).subst x v =
      .matchPair (e.subst x v) y₁ y₂
        (if y₁ == x || y₂ == x then body else body.subst x v) := rfl

/-- Substituting into a unit match. -/
@[simp] public theorem Expr.subst_matchUnit (e body : Expr) (x : Var) (v : Expr) :
    (Expr.matchUnit e body).subst x v = .matchUnit (e.subst x v) (body.subst x v) := rfl

/-- Substituting into a sum injection. -/
@[simp] public theorem Expr.subst_inj (l : Label) (e : Expr) (x : Var) (v : Expr) :
    (Expr.inj l e).subst x v = .inj l (e.subst x v) := rfl

/-- Substituting into a sum match. -/
@[simp] public theorem Expr.subst_matchSum (e : Expr) (bs : List (Label × Var × Expr))
    (x : Var) (v : Expr) :
    (Expr.matchSum e bs).subst x v = .matchSum (e.subst x v) (Expr.substBranches bs x v) := rfl

/-- Substituting into empty sum-match branches. -/
@[simp] public theorem Expr.substBranches_nil (x : Var) (v : Expr) :
    Expr.substBranches [] x v = [] := rfl

/-- Substituting into a cons cell of sum-match branches. -/
@[simp] public theorem Expr.substBranches_cons (l : Label) (y : Var) (body : Expr)
    (bs : List (Label × Var × Expr)) (x : Var) (v : Expr) :
    Expr.substBranches ((l, y, body) :: bs) x v =
      (l, y, if y == x then body else body.subst x v) :: Expr.substBranches bs x v := rfl

/-- Simultaneous substitution on a variable. -/
@[simp] public theorem Expr.substEnv_var (y : Var) (σ : Var → Option Expr) :
    (Expr.var y).substEnv σ = (σ y).getD (.var y) := rfl

/-- Simultaneous substitution on unit. -/
@[simp] public theorem Expr.substEnv_unit (σ : Var → Option Expr) :
    Expr.unit.substEnv σ = .unit := rfl

/-- Simultaneous substitution on a lambda. -/
@[simp] public theorem Expr.substEnv_lam (y : Var) (body : Expr) (σ : Var → Option Expr) :
    (Expr.lam y body).substEnv σ =
      .lam y (body.substEnv fun z ↦ if z == y then none else σ z) := rfl

/-- Simultaneous substitution on a recursive function. -/
@[simp] public theorem Expr.substEnv_fix (f y : Var) (body : Expr) (σ : Var → Option Expr) :
    (Expr.fix f y body).substEnv σ =
      .fix f y (body.substEnv fun z ↦ if z == f || z == y then none else σ z) := rfl

/-- Simultaneous substitution on an application. -/
@[simp] public theorem Expr.substEnv_app (e₁ e₂ : Expr) (σ : Var → Option Expr) :
    (Expr.app e₁ e₂).substEnv σ = .app (e₁.substEnv σ) (e₂.substEnv σ) := rfl

/-- Simultaneous substitution on a pair. -/
@[simp] public theorem Expr.substEnv_pair (e₁ e₂ : Expr) (σ : Var → Option Expr) :
    (Expr.pair e₁ e₂).substEnv σ = .pair (e₁.substEnv σ) (e₂.substEnv σ) := rfl

/-- Simultaneous substitution on a pair match. -/
@[simp] public theorem Expr.substEnv_matchPair (e : Expr) (y₁ y₂ : Var) (body : Expr)
    (σ : Var → Option Expr) :
    (Expr.matchPair e y₁ y₂ body).substEnv σ =
      .matchPair (e.substEnv σ) y₁ y₂
        (body.substEnv fun z ↦ if z == y₁ || z == y₂ then none else σ z) := rfl

/-- Simultaneous substitution on a unit match. -/
@[simp] public theorem Expr.substEnv_matchUnit (e body : Expr) (σ : Var → Option Expr) :
    (Expr.matchUnit e body).substEnv σ = .matchUnit (e.substEnv σ) (body.substEnv σ) := rfl

/-- Simultaneous substitution on a sum injection. -/
@[simp] public theorem Expr.substEnv_inj (l : Label) (e : Expr) (σ : Var → Option Expr) :
    (Expr.inj l e).substEnv σ = .inj l (e.substEnv σ) := rfl

/-- Simultaneous substitution on a sum match. -/
@[simp] public theorem Expr.substEnv_matchSum (e : Expr) (bs : List (Label × Var × Expr))
    (σ : Var → Option Expr) :
    (Expr.matchSum e bs).substEnv σ =
      .matchSum (e.substEnv σ) (Expr.substEnvBranches bs σ) := rfl

/-- Simultaneous substitution on empty sum-match branches. -/
@[simp] public theorem Expr.substEnvBranches_nil (σ : Var → Option Expr) :
    Expr.substEnvBranches [] σ = [] := rfl

/-- Simultaneous substitution on a cons cell of sum-match branches. -/
@[simp] public theorem Expr.substEnvBranches_cons (l : Label) (y : Var) (body : Expr)
    (bs : List (Label × Var × Expr)) (σ : Var → Option Expr) :
    Expr.substEnvBranches ((l, y, body) :: bs) σ =
      (l, y, body.substEnv fun z ↦ if z == y then none else σ z) ::
        Expr.substEnvBranches bs σ := rfl

/-- `envOfList []` maps every variable to `none`. -/
@[simp] public theorem envOfList_nil (x : Var) : envOfList [] x = none := rfl

/-- `envOfList` looks up a variable and converts any found closed value to an expression. -/
public theorem envOfList_eq_lookup (xs : List (Var × ClosedVal)) (x : Var) :
    envOfList xs x = (xs.lookup x).map ClosedVal.toExpr := rfl

end Papers.arxiv_2503_03153
