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
# Environment Lookup and Simultaneous Substitution Lemmas

Reusable association-list lookup and closed-value simultaneous substitution lemmas shared by the
unary and binary Fundamental Theorems of `arXiv:2503.03153`.

## Main results

- `Papers.arxiv_2503_03153.exists_lookup_of_mem_map_fst`, `lookup_append_right`,
  `lookup_append_left`, `lookup_append_of_mem_left`, `lookup_append_of_not_mem_right`
- `Papers.arxiv_2503_03153.subst_substEnv_insert`, `subst_pair_substEnv_insert`
- `Papers.arxiv_2503_03153.substEnv_split_left`, `substEnv_split_right`,
  `substEnv_split_mid`, `substEnv_drop_mid_filter`
-/

public section

namespace Papers.arxiv_2503_03153

/-- Helper: if a key belongs to `xs.map Prod.fst`, then `xs.lookup` finds a value. -/
public theorem exists_lookup_of_mem_map_fst {α β : Type*} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} (h : k ∈ xs.map Prod.fst) : ∃ v, xs.lookup k = some v := by
  induction xs with
  | nil => simp at h
  | cons p ps ih =>
      simp only [List.map_cons, List.mem_cons] at h
      simp only [List.lookup]
      by_cases hkp : k = p.1
      · subst hkp; exact ⟨p.2, by simp⟩
      · have hbeq : (k == p.1) = false := beq_false_of_ne hkp
        rw [hbeq]
        rcases h with rfl | htail
        · exact False.elim (hkp rfl)
        · exact ih htail

/-- Helper: `lookup` into an association list returns `none` for keys not in `map Prod.fst`. -/
public theorem lookup_eq_none_of_not_mem {α β : Type*} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} (h : k ∉ xs.map Prod.fst) : xs.lookup k = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.lookup]
      have hbeq : (k == p.1) = false := beq_false_of_ne h.1
      rw [hbeq]
      exact ih h.2

/-- Helper: `lookup` on `xs ++ ys` falls back to `ys` when `k ∉ xs.map Prod.fst`. -/
public theorem lookup_append_right {α β : Type*} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} (h : k ∉ xs.map Prod.fst) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, List.lookup]
      have hbeq : (k == p.1) = false := beq_false_of_ne h.1
      rw [hbeq]
      exact ih h.2

/-- Helper: `lookup` on `xs ++ ys` agrees with `xs` when `xs.lookup k = some v`. -/
public theorem lookup_append_left {α β : Type*} [BEq α]
    {xs ys : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) :
    (xs ++ ys).lookup k = some v := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
      simp only [List.lookup] at h
      simp only [List.cons_append, List.lookup]
      cases hbeq : (k == p.1)
      · rw [hbeq] at h
        exact ih h
      · rw [hbeq] at h
        exact h

/-- Helper: `lookup` on `xs ++ ys` agrees with `xs` whenever `k ∈ xs.map Prod.fst`. -/
public theorem lookup_append_of_mem_left {α β : Type*} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} (h : k ∈ xs.map Prod.fst) :
    (xs ++ ys).lookup k = xs.lookup k := by
  rcases exists_lookup_of_mem_map_fst h with ⟨v, hv⟩
  rw [lookup_append_left hv, hv]

/-- Helper: `lookup` on `xs ++ ys` agrees with `xs` whenever `k ∉ ys.map Prod.fst`. -/
public theorem lookup_append_of_not_mem_right {α β : Type*} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} (h : k ∉ ys.map Prod.fst) :
    (xs ++ ys).lookup k = xs.lookup k := by
  induction xs with
  | nil => exact lookup_eq_none_of_not_mem h
  | cons p ps ih =>
      simp only [List.cons_append, List.lookup]
      cases (k == p.1)
      · exact ih
      · rfl

/-- Every value produced by `envOfList` is closed. -/
public theorem envOfList_closed (xs : List (Var × ClosedVal)) :
    ∀ z u, envOfList xs z = some u → u.IsClosed := by
  intro z u hu
  simp only [envOfList_eq_lookup] at hu
  cases h : xs.lookup z with
  | none => rw [h] at hu; cases hu
  | some v =>
      rw [h] at hu
      simp only [Option.map_some, Option.some.injEq] at hu
      subst hu
      exact v.closed

/-- Substituting a closing `envOfList` closes an expression whenever all free variables lie in
the list's domain. -/
public theorem isClosed_substEnv_envOfList (e : Expr) {xs : List (Var × ClosedVal)}
    (hdom : ∀ z ∈ e.freeVars, z ∈ xs.map Prod.fst) :
    (e.substEnv (envOfList xs)).IsClosed := by
  apply e.isClosed_substEnv (envOfList_closed xs)
  intro z hz
  rcases exists_lookup_of_mem_map_fst (hdom z hz) with ⟨v, hv⟩
  simp [envOfList_eq_lookup, hv]

/-- Substituting a single closed value after simultaneous substitution inserts the binding at the
split point `xs ++ [(x, w)] ++ ys` whenever `x ∉ xs.map Prod.fst`. -/
public theorem subst_substEnv_insert (e : Expr) {xs ys : List (Var × ClosedVal)}
    {x : Var} {w : ClosedVal} (hx : x ∉ xs.map Prod.fst) :
    (e.substEnv (fun z ↦ if z == x then none else envOfList (xs ++ ys) z)).subst x w.toExpr =
      e.substEnv (envOfList (xs ++ [(x, w)] ++ ys)) := by
  rw [e.subst_substEnv (envOfList_closed (xs ++ ys))]
  apply e.substEnv_congr
  intro z _
  by_cases hzx : z = x
  · subst hzx
    simp only [beq_self_eq_true, ↓reduceIte, envOfList_eq_lookup, List.append_assoc]
    rw [lookup_append_right hx]
    simp
  · simp only [beq_iff_eq, hzx, ↓reduceIte, envOfList_eq_lookup, List.append_assoc]
    by_cases hmem : z ∈ xs.map Prod.fst
    · rw [lookup_append_of_mem_left hmem, lookup_append_of_mem_left hmem]
    · rw [lookup_append_right hmem, lookup_append_right hmem]
      have hbeq : (z == x) = false := beq_false_of_ne hzx
      simp [List.lookup, hbeq]

/-- Substituting two distinct closed values after simultaneous substitution inserts both bindings
at the split point `xs ++ [(x, v₁), (y, v₂)] ++ ys`. -/
public theorem subst_pair_substEnv_insert (e : Expr) {xs ys : List (Var × ClosedVal)}
    {x y : Var} {v₁ v₂ : ClosedVal} (hxy : x ≠ y)
    (hx : x ∉ xs.map Prod.fst) (hy : y ∉ xs.map Prod.fst) :
    ((e.substEnv (fun z ↦ if z == x || z == y then none else envOfList (xs ++ ys) z)).subst
        y v₂.toExpr).subst x v₁.toExpr =
      e.substEnv (envOfList (xs ++ [(x, v₁), (y, v₂)] ++ ys)) := by
  have hstep1 :
      (fun z ↦ if z == x || z == y then none else envOfList (xs ++ ys) z) =
      (fun z ↦ if z == y then none else
        (fun w ↦ if w == x then none else envOfList (xs ++ ys) w) z) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp
    · by_cases hzx : z = x <;> simp [hzy, hzx]
  rw [hstep1, e.subst_substEnv (by
    intro z u hu
    by_cases hzx : z = x
    · subst hzx; simp at hu
    · exact envOfList_closed (xs ++ ys) z u (by simpa [hzx] using hu))]
  have hstep2 :
      (fun z ↦ if z == y then some v₂.toExpr else
        if z == x then none else envOfList (xs ++ ys) z) =
      (fun z ↦ if z == x then none else
        (fun w ↦ if w == y then some v₂.toExpr else envOfList (xs ++ ys) w) z) := by
    funext z
    by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [hxy.symm]
      · simp [hzx, hzy]
  rw [hstep2, e.subst_substEnv (by
    intro z u hu
    by_cases hzy : z = y
    · subst hzy
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu
      subst hu; exact v₂.closed
    · exact envOfList_closed (xs ++ ys) z u (by simpa [hzy] using hu))]
  apply e.substEnv_congr
  intro z _
  by_cases hzx : z = x
  · subst hzx
    simp only [beq_self_eq_true, ↓reduceIte, envOfList_eq_lookup, List.append_assoc]
    rw [lookup_append_right hx]
    simp
  · by_cases hzy : z = y
    · subst hzy
      have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, envOfList_eq_lookup,
        List.append_assoc]
      rw [lookup_append_right hy]
      simp [List.lookup, hne]
    · have hbx : (z == x) = false := beq_false_of_ne hzx
      have hby : (z == y) = false := beq_false_of_ne hzy
      simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte, envOfList_eq_lookup, List.append_assoc]
      by_cases hmem : z ∈ xs.map Prod.fst
      · rw [lookup_append_of_mem_left hmem, lookup_append_of_mem_left hmem]
      · rw [lookup_append_right hmem, lookup_append_right hmem]
        simp [List.lookup, hbx, hby]

/-- Simultaneous substitution drops a trailing slice `c` when all free variables of `e` lie in
`a ++ b`. -/
public theorem substEnv_split_left (e : Expr) {a b c : List (Var × ClosedVal)}
    (hdom : ∀ z ∈ e.freeVars, z ∈ (a ++ b).map Prod.fst) :
    e.substEnv (envOfList (a ++ (b ++ c))) = e.substEnv (envOfList (a ++ b)) := by
  apply e.substEnv_congr
  intro z hz
  simp only [envOfList_eq_lookup]
  rw [← List.append_assoc, lookup_append_of_mem_left (hdom z hz)]

/-- Simultaneous substitution drops a disjoint prefix `b` when all free variables of `e` lie in
`a ++ c`. -/
public theorem substEnv_split_right (e : Expr) {a b c : List (Var × ClosedVal)}
    (hdisj : List.Disjoint (b.map Prod.fst) (c.map Prod.fst))
    (hdom : ∀ z ∈ e.freeVars, z ∈ (a ++ c).map Prod.fst) :
    e.substEnv (envOfList (a ++ (b ++ c))) = e.substEnv (envOfList (a ++ c)) := by
  apply e.substEnv_congr
  intro z hz
  simp only [envOfList_eq_lookup]
  by_cases ha : z ∈ a.map Prod.fst
  · rw [lookup_append_of_mem_left ha, lookup_append_of_mem_left ha]
  · rw [lookup_append_right ha, lookup_append_right ha]
    have hc : z ∈ c.map Prod.fst := by
      have hm := hdom z hz
      simp only [List.map_append, List.mem_append] at hm
      exact hm.resolve_left ha
    have hb : z ∉ b.map Prod.fst := fun h1 ↦ hdisj h1 hc
    rw [lookup_append_right hb]

/-- Simultaneous substitution restricts to a middle slice `c` when `b` and `c` are disjoint and
all free variables of `e` lie in `a ++ c`. -/
public theorem substEnv_split_mid (e : Expr) {a b c d : List (Var × ClosedVal)}
    (hdisj : List.Disjoint (b.map Prod.fst) (c.map Prod.fst))
    (hdom : ∀ z ∈ e.freeVars, z ∈ (a ++ c).map Prod.fst) :
    e.substEnv (envOfList (a ++ (b ++ c ++ d))) = e.substEnv (envOfList (a ++ c)) := by
  have h1 : a ++ (b ++ c ++ d) = a ++ (b ++ (c ++ d)) := by simp [List.append_assoc]
  rw [h1]
  apply e.substEnv_congr
  intro z hz
  simp only [envOfList_eq_lookup]
  by_cases ha : z ∈ a.map Prod.fst
  · rw [lookup_append_of_mem_left ha, lookup_append_of_mem_left ha]
  · rw [lookup_append_right ha, lookup_append_right ha]
    have hc : z ∈ c.map Prod.fst := by
      have hm := hdom z hz
      simp only [List.map_append, List.mem_append] at hm
      exact hm.resolve_left ha
    have hb : z ∉ b.map Prod.fst := fun h1' ↦ hdisj h1' hc
    rw [lookup_append_right hb, lookup_append_of_mem_left hc]

/-- Simultaneous substitution drops a disjoint middle slice `c` under a binder filter `p`. -/
public theorem substEnv_drop_mid_filter (e : Expr) (p : Var → Bool)
    {a b c d : List (Var × ClosedVal)}
    (hcd : List.Disjoint (c.map Prod.fst) (d.map Prod.fst))
    (hdom : ∀ z ∈ e.freeVars, p z = false →
      z ∈ a.map Prod.fst ∨ z ∈ b.map Prod.fst ∨ z ∈ d.map Prod.fst) :
    e.substEnv (fun z ↦ if p z then none else envOfList (a ++ (b ++ c ++ d)) z) =
    e.substEnv (fun z ↦ if p z then none else envOfList (a ++ b ++ d) z) := by
  apply e.substEnv_congr
  intro z hz
  cases hp : p z
  · simp only [Bool.false_eq_true, ↓reduceIte, envOfList_eq_lookup]
    by_cases ha : z ∈ a.map Prod.fst
    · rw [lookup_append_of_mem_left ha, List.append_assoc a b d, lookup_append_of_mem_left ha]
    · rw [lookup_append_right ha, List.append_assoc a b d, lookup_append_right ha]
      have hzbd : z ∈ b.map Prod.fst ∨ z ∈ d.map Prod.fst :=
        (hdom z hz hp).resolve_left ha
      rcases hzbd with hzb | hzd
      · rw [List.append_assoc, lookup_append_of_mem_left hzb, lookup_append_of_mem_left hzb]
      · by_cases hzb : z ∈ b.map Prod.fst
        · rw [List.append_assoc, lookup_append_of_mem_left hzb, lookup_append_of_mem_left hzb]
        · have hzc : z ∉ c.map Prod.fst := fun hc ↦ hcd hc hzd
          rw [List.append_assoc, lookup_append_right hzb, lookup_append_right hzc,
            lookup_append_right hzb]
  · simp

/-- Lookup weakening for `θ ++ η₂` inside `θ ++ (η₁ ++ η₂)` when `η₁` and `η₂` are disjoint. -/
public theorem lookup_weaken_right {θ η₁ η₂ : List (Var × ClosedVal)}
    (hdisj : List.Disjoint (η₁.map Prod.fst) (η₂.map Prod.fst))
    {y : Var} {v : ClosedVal} (hv : (θ ++ η₂).lookup y = some v) :
    (θ ++ (η₁ ++ η₂)).lookup y = some v := by
  by_cases hθ : y ∈ θ.map Prod.fst
  · rw [lookup_append_of_mem_left hθ] at hv ⊢
    exact hv
  · rw [lookup_append_right hθ] at hv ⊢
    have hy₂ : y ∈ η₂.map Prod.fst := List.mem_map.mpr ⟨(y, v), mem_of_lookup_eq_some hv, rfl⟩
    have hy₁ : y ∉ η₁.map Prod.fst := fun h1 ↦ hdisj h1 hy₂
    rw [lookup_append_right hy₁]
    exact hv

/-- Lookup weakening for `θ ++ ηM` inside `θ ++ (ηL ++ ηM ++ ηR)` when `ηL` and `ηM` are
disjoint. -/
public theorem lookup_weaken_mid {θ ηL ηM ηR : List (Var × ClosedVal)}
    (hLM : List.Disjoint (ηL.map Prod.fst) (ηM.map Prod.fst))
    {y : Var} {v : ClosedVal} (hv : (θ ++ ηM).lookup y = some v) :
    (θ ++ (ηL ++ ηM ++ ηR)).lookup y = some v := by
  by_cases hθ : y ∈ θ.map Prod.fst
  · rw [lookup_append_of_mem_left hθ] at hv ⊢
    exact hv
  · rw [lookup_append_right hθ] at hv ⊢
    have hyM : y ∈ ηM.map Prod.fst := List.mem_map.mpr ⟨(y, v), mem_of_lookup_eq_some hv, rfl⟩
    have hyL : y ∉ ηL.map Prod.fst := fun h1 ↦ hLM h1 hyM
    rw [List.append_assoc, lookup_append_right hyL, lookup_append_left hv]

/-- Lookup weakening for `θ ++ (ηL ++ ηR)` inside `θ ++ (ηL ++ ηM ++ ηR)` when `ηM` and `ηR` are
disjoint. -/
public theorem lookup_weaken_outer {θ ηL ηM ηR : List (Var × ClosedVal)}
    (hMR : List.Disjoint (ηM.map Prod.fst) (ηR.map Prod.fst))
    {y : Var} {v : ClosedVal} (hv : (θ ++ (ηL ++ ηR)).lookup y = some v) :
    (θ ++ (ηL ++ ηM ++ ηR)).lookup y = some v := by
  by_cases hθ : y ∈ θ.map Prod.fst
  · rw [lookup_append_of_mem_left hθ] at hv ⊢
    exact hv
  · rw [lookup_append_right hθ] at hv ⊢
    by_cases hyL : y ∈ ηL.map Prod.fst
    · rw [lookup_append_of_mem_left hyL] at hv
      rw [List.append_assoc, lookup_append_of_mem_left hyL]
      exact hv
    · rw [lookup_append_right hyL] at hv
      have hyR : y ∈ ηR.map Prod.fst := List.mem_map.mpr ⟨(y, v), mem_of_lookup_eq_some hv, rfl⟩
      have hyM : y ∉ ηM.map Prod.fst := fun h1 ↦ hMR h1 hyR
      rw [List.append_assoc, lookup_append_right hyL, lookup_append_right hyM]
      exact hv

end Papers.arxiv_2503_03153
