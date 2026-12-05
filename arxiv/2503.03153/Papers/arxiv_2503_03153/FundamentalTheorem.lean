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

public import Papers.arxiv_2503_03153.LogicalPredicate
import Papers.arxiv_2503_03153.EnvLemmas

/-!
# Fundamental Theorems of Substructural Logical Relations

Proofs of the Fundamental Theorems of logical relations across all four disciplines of
C. B. Aberlé, Chris Martens, and Frank Pfenning, *Substructural Parametricity*
(`arXiv:2503.03153`, Sections 4, 5, 6, and 9):

- Purely ordered minimalist fragment (Section 4, main.tex:582–586).
- Mixed ordered/unrestricted fragment (Section 5, main.tex:739–744).
- Extended ordered calculus with unit, sums, twist, purely positive equirecursive types, and
  structural recursion (Section 6, main.tex:941–946).
- Linear calculus with exchange over a commutative monoid (Section 9, main.tex:1201–1205).

## Main results

- `Papers.arxiv_2503_03153.fundamental_ordered`: Fundamental Theorem for the extended ordered
  calculus (Section 6).
- `Papers.arxiv_2503_03153.fundamental_linear`: Fundamental Theorem for the linear calculus
  over `[CommMonoid M]` (Section 9).
- `Papers.arxiv_2503_03153.fundamental_purelyOrdered`: Fundamental Theorem for the purely
  ordered minimalist fragment (Section 4).
- `Papers.arxiv_2503_03153.fundamental_mixed`: Fundamental Theorem for the mixed
  ordered/unrestricted fragment (Section 5).
- `Papers.arxiv_2503_03153.mustbe_ordered_pair_of_typed`: Theorem (`ex:mustbe` revisited,
  Section 4, main.tex:667–673).
-/

public section

namespace Papers.arxiv_2503_03153

/-- The variable domain of `η` matches `ctxDom Ω` whenever `m ⊩^S η ∈ [Ω]`. -/
public theorem LogOrdCtx.dom_eq {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Ω : Ctx} {m : M} {η : List (Var × ClosedVal)} (h : LogOrdCtx sig S Ω m η) :
    η.map Prod.fst = ctxDom Ω := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `LogOrdCtx` at a singleton context `(x : A)` (Section 4, main.tex:566–568). -/
public theorem logOrdCtx_singleton_iff {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {x : Var} {A : Ty} {m : M} {η : List (Var × ClosedVal)} :
    LogOrdCtx sig S [(x, A)] m η ↔ ∃ v : ClosedVal, η = [(x, v)] ∧ LogVal sig A S m v := by
  constructor
  · intro h
    cases h with
    | cons hv hnil =>
        cases hnil
        exact ⟨_, rfl, by simpa [mul_one] using hv⟩
  · rintro ⟨v, rfl, hv⟩
    have h := LogOrdCtx.cons (x := x) hv LogOrdCtx.nil
    simpa [mul_one] using h

/-- `LogOrdCtx` splits and joins over context concatenation `Ω₁ ++ Ω₂` (Section 4,
main.tex:569–572). -/
public theorem logOrdCtx_append_iff {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Ω₁ Ω₂ : Ctx} {m : M} {η : List (Var × ClosedVal)} :
    LogOrdCtx sig S (Ω₁ ++ Ω₂) m η ↔
      ∃ m₁ m₂ η₁ η₂, m = m₁ * m₂ ∧ η = η₁ ++ η₂ ∧
        LogOrdCtx sig S Ω₁ m₁ η₁ ∧ LogOrdCtx sig S Ω₂ m₂ η₂ := by
  induction Ω₁ generalizing m η with
  | nil =>
      constructor
      · intro h
        exact ⟨1, m, [], η, (one_mul m).symm, rfl, .nil, h⟩
      · rintro ⟨m₁, m₂, η₁, η₂, rfl, rfl, h₁, h₂⟩
        cases h₁
        simpa [one_mul] using h₂
  | cons p Ω₁' ih =>
      rcases p with ⟨x, A⟩
      constructor
      · intro h
        cases h with
        | cons hv hrest =>
            rcases (ih.mp hrest) with ⟨m₁, m₂, η₁, η₂, rfl, rfl, h₁, h₂⟩
            exact ⟨_ * m₁, m₂, (x, _) :: η₁, η₂, (mul_assoc _ _ _).symm, rfl,
              .cons hv h₁, h₂⟩
      · rintro ⟨m₁, m₂, η₁, η₂, rfl, rfl, h₁, h₂⟩
        cases h₁ with
        | cons hv h₁' =>
            rw [mul_assoc]
            exact .cons hv (ih.mpr ⟨_, m₂, _, η₂, rfl, rfl, h₁', h₂⟩)

/-- Weakening `LogOrdCtx` under a fresh type variable binder. -/
public theorem LogOrdCtx.shift {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {R : SemRel M} {Ω : Ctx} {m : M} {η : List (Var × ClosedVal)}
    (h : LogOrdCtx sig S Ω m η) :
    LogOrdCtx sig (tyEnvCons R S) (ctxShift Ω) m η := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons ((logVal_shift_iff _ R S _ _).mpr hv) ih

/-- Invariance of `LogOrdCtx` under pointwise equirecursive context equivalence. -/
public theorem LogOrdCtx.conv {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Ω₁ Ω₂ : Ctx} {m : M} {η : List (Var × ClosedVal)}
    (h : LogOrdCtx sig S Ω₁ m η) (heq : CtxEquiv sig Ω₁ Ω₂) :
    LogOrdCtx sig S Ω₂ m η := by
  induction heq generalizing m η with
  | nil => exact h
  | @cons p q _ _ hp _ ih =>
      rcases p with ⟨x, A⟩
      rcases q with ⟨x', B⟩
      cases h with
      | cons hv hrest =>
          rcases hp with ⟨hname, hty⟩
          dsimp only at hname hty
          subst hname
          exact .cons ((hty.logVal_iff S _ _).mp hv) (ih hrest)

/-- Exchange lemma for `LogOrdCtx` under pairwise commutativity of `M` (Section 9). -/
public theorem LogOrdCtx.exchange_of_comm {sig : Sig} {M : Type*} [Monoid M]
    (hcomm : ∀ a b : M, a * b = b * a) {S : TyEnv M}
    {Ω_L Ω_R : Ctx} {x y : Var} {A B : Ty} {m : M} {η : List (Var × ClosedVal)}
    (hxy : x ≠ y) (h : LogOrdCtx sig S (Ω_L ++ [(x, A), (y, B)] ++ Ω_R) m η) :
    ∃ η', (∀ z, η'.lookup z = η.lookup z) ∧
      LogOrdCtx sig S (Ω_L ++ [(y, B), (x, A)] ++ Ω_R) m η' := by
  rcases logOrdCtx_append_iff.mp h with ⟨mLR, mR, ηLR, ηR, rfl, rfl, hLR, hR⟩
  rcases logOrdCtx_append_iff.mp hLR with ⟨mL, mxy, ηL, ηxy, rfl, rfl, hL, hxy'⟩
  cases hxy' with
  | @cons _ _ _ mx _ vx _ hx hrest =>
      cases hrest with
      | @cons _ _ _ my _ vy _ hy hnil =>
          cases hnil
          refine ⟨ηL ++ [(y, vy), (x, vx)] ++ ηR, ?_, ?_⟩
          · intro z
            simp only [List.append_assoc]
            by_cases hmem : z ∈ ηL.map Prod.fst
            · rw [lookup_append_of_mem_left hmem, lookup_append_of_mem_left hmem]
            · rw [lookup_append_right hmem, lookup_append_right hmem]
              by_cases hzx : z = x
              · subst hzx
                have hne : (z == y) = false := beq_false_of_ne hxy
                simp [List.lookup, hne]
              · by_cases hzy : z = y
                · subst hzy
                  have hne : (z == x) = false := beq_false_of_ne hzx
                  simp [List.lookup, hne]
                · have hbx : (z == x) = false := beq_false_of_ne hzx
                  have hby : (z == y) = false := beq_false_of_ne hzy
                  simp [List.lookup, hbx, hby]
          · apply logOrdCtx_append_iff.mpr
            refine ⟨mL * (my * (mx * 1)), mR, ηL ++ [(y, vy), (x, vx)], ηR, ?_, rfl, ?_, hR⟩
            · simp only [mul_one, hcomm mx my]
            · apply logOrdCtx_append_iff.mpr
              exact ⟨mL, my * (mx * 1), ηL, [(y, vy), (x, vx)], rfl, rfl, hL,
                .cons hy (.cons hx .nil)⟩

/-- The variable domain of `θ` matches `ctxDom Γ` whenever `ε ⊩^S θ ∈ [Γ]`. -/
public theorem LogUnrCtx.dom_eq {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Γ : Ctx} {θ : List (Var × ClosedVal)} (h : LogUnrCtx sig S Γ θ) :
    θ.map Prod.fst = ctxDom Γ := by
  induction h with
  | nil => rfl
  | cons hp _ ih => simp [ctxDom_eq_map, hp.1, ih]

/-- Looking up an unrestricted variable in `LogUnrCtx` yields a closed value with resource `1`. -/
public theorem LogUnrCtx.lookup {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Γ : Ctx} {θ : List (Var × ClosedVal)} {x : Var} {A : Ty}
    (h : LogUnrCtx sig S Γ θ) (hlook : Γ.lookup x = some A) :
    ∃ v : ClosedVal, θ.lookup x = some v ∧ LogVal sig A S 1 v := by
  induction h with
  | nil => simp [List.lookup] at hlook
  | @cons p q _ _ hp _ ih =>
      simp only [List.lookup] at hlook ⊢
      rw [← hp.1]
      cases hbeq : (x == p.1)
      · rw [hbeq] at hlook
        exact ih hlook
      · rw [hbeq] at hlook
        cases hlook
        exact ⟨q.2, rfl, hp.2⟩

/-- Weakening `LogUnrCtx` under a fresh type variable binder. -/
public theorem LogUnrCtx.shift {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {R : SemRel M} {Γ : Ctx} {θ : List (Var × ClosedVal)}
    (h : LogUnrCtx sig S Γ θ) :
    LogUnrCtx sig (tyEnvCons R S) (ctxShift Γ) θ := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih =>
      exact .cons ⟨hp.1, (logVal_shift_iff _ R S 1 _).mpr hp.2⟩ ih

/-- Invariance of `LogUnrCtx` under pointwise equirecursive context equivalence. -/
public theorem LogUnrCtx.conv {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Γ₁ Γ₂ : Ctx} {θ : List (Var × ClosedVal)}
    (h : LogUnrCtx sig S Γ₁ θ) (heq : CtxEquiv sig Γ₁ Γ₂) :
    LogUnrCtx sig S Γ₂ θ := by
  induction heq generalizing θ with
  | nil => exact h
  | cons hp _ ih =>
      cases h with
      | cons hq hrest =>
          exact .cons ⟨hp.1.symm.trans hq.1, (hp.2.logVal_iff S 1 _).mp hq.2⟩ (ih hrest)

/-- Runtime binding environment for active structurally recursive functions: maps each recursive
function name to its closed value and the current structural size bound `n`. -/
private abbrev RecValEnv : Type := List (Var × ClosedVal × ℕ)

private def recVals (ρ : RecValEnv) : List (Var × ClosedVal) :=
  ρ.map fun p ↦ (p.1, p.2.1)

private theorem recVals_dom (ρ : RecValEnv) : (recVals ρ).map Prod.fst = ρ.map Prod.fst := by
  simp [recVals]

private theorem lookup_recVals {ρ : RecValEnv} {f : Var} {fv : ClosedVal} {n : ℕ}
    (h : ρ.lookup f = some (fv, n)) : (recVals ρ).lookup f = some fv := by
  induction ρ with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
      rcases p with ⟨k, fv', n'⟩
      simp only [recVals, List.map_cons, List.lookup] at h ⊢
      cases hbeq : (f == k)
      · rw [hbeq] at h
        exact ih h
      · rw [hbeq] at h
        cases h
        rfl

/-- Semantic invariant for active structurally recursive bindings in `Ψ`. -/
private def RecEnvOk (sig : Sig) {M : Type*} [Monoid M] (S : TyEnv M)
    (Ψ : RecCtx) (θ η : List (Var × ClosedVal)) (ρ : RecValEnv) : Prop :=
  ρ.map Prod.fst = recFns Ψ ∧
  ∀ r ∈ Ψ, ∃ (fv : ClosedVal) (n : ℕ),
    ρ.lookup r.fn = some (fv, n) ∧
    (∀ (w : ClosedVal) (k : M), w.size < n → LogVal sig r.argTy S k w →
      LogExpr sig r.retTy S k (.app fv.toExpr w.toExpr)) ∧
    (∀ y ∈ r.roots, ∀ v : ClosedVal, (θ ++ η).lookup y = some v → v.size ≤ n) ∧
    (∀ y ∈ r.smaller, ∀ v : ClosedVal, (θ ++ η).lookup y = some v → v.size < n)

private theorem RecEnvOk.shift {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {R : SemRel M} {Ψ : RecCtx} {θ η : List (Var × ClosedVal)} {ρ : RecValEnv}
    (h : RecEnvOk sig S Ψ θ η ρ) :
    RecEnvOk sig (tyEnvCons R S) (recShift Ψ) θ η ρ := by
  refine ⟨by rw [h.1, recFns_recShift], ?_⟩
  intro r' hr'
  simp only [recShift_eq_map, List.mem_map] at hr'
  rcases hr' with ⟨r, hr, rfl⟩
  rcases h.2 r hr with ⟨fv, n, hlook, hih, hroots, hsmall⟩
  refine ⟨fv, n, hlook, ?_, hroots, hsmall⟩
  intro w k hw harg
  have harg' := (logVal_shift_iff r.argTy R S k w).mp harg
  rcases hih w k hw harg' with ⟨u, hev, hu⟩
  exact ⟨u, hev, (logVal_shift_iff r.retTy R S k u).mpr hu⟩

private theorem RecEnvOk.weaken_ord {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Ψ : RecCtx} {θ η η' : List (Var × ClosedVal)} {ρ : RecValEnv}
    (h : RecEnvOk sig S Ψ θ η ρ)
    (hsub : ∀ y v, (θ ++ η').lookup y = some v → (θ ++ η).lookup y = some v) :
    RecEnvOk sig S Ψ θ η' ρ := by
  refine ⟨h.1, ?_⟩
  intro r hr
  rcases h.2 r hr with ⟨fv, n, hlook, hih, hroots, hsmall⟩
  exact ⟨fv, n, hlook, hih, fun y hy v hv ↦ hroots y hy v (hsub y v hv),
    fun y hy v hv ↦ hsmall y hy v (hsub y v hv)⟩

private theorem RecEnvOk.add_fresh {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Ψ : RecCtx} {θ η θ' η' : List (Var × ClosedVal)} {ρ : RecValEnv}
    (h : RecEnvOk sig S Ψ θ η ρ)
    (hsub : ∀ y v, y ∈ recVars Ψ → (θ' ++ η').lookup y = some v → (θ ++ η).lookup y = some v) :
    RecEnvOk sig S Ψ θ' η' ρ := by
  refine ⟨h.1, ?_⟩
  intro r hr
  rcases h.2 r hr with ⟨fv, n, hlook, hih, hroots, hsmall⟩
  refine ⟨fv, n, hlook, hih, ?_, ?_⟩
  · intro y hy v hv
    have hyV : y ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hy]⟩
    exact hroots y hy v (hsub y v hyV hv)
  · intro y hy v hv
    have hyV : y ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hy]⟩
    exact hsmall y hy v (hsub y v hyV hv)

private theorem RecEnvOk.bind_smaller {sig : Sig} {M : Type*} [Monoid M] {S : TyEnv M}
    {Ψ : RecCtx} {θ η η' : List (Var × ClosedVal)} {ρ : RecValEnv}
    {e : Expr} {ys : List Var} {v_e : ClosedVal}
    (h : RecEnvOk sig S Ψ θ η ρ)
    (hmatch : ∀ z, e = .var z → z ∈ recVars Ψ → (θ ++ η).lookup z = some v_e)
    (hbound : ∀ y ∈ ys, ∀ v, (θ ++ η').lookup y = some v → v.size < v_e.size)
    (hkeep : ∀ w v, w ∈ recVars Ψ → (θ ++ η').lookup w = some v → (θ ++ η).lookup w = some v) :
    RecEnvOk sig S (recBindFromExpr e ys Ψ) θ η' ρ := by
  cases e with
  | var z =>
      refine ⟨by rw [h.1, recFns_recBindFromExpr], ?_⟩
      intro r' hr'
      simp only [recBindFromExpr_var, recAddSmallerIf_eq_map, List.mem_map] at hr'
      rcases hr' with ⟨r, hr, rfl⟩
      rcases h.2 r hr with ⟨fv, n, hlook, hih, hroots, hsmall⟩
      by_cases hz : z ∈ r.roots ∨ z ∈ r.smaller
      · simp only [hz, ↓reduceIte]
        have hzV : z ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by
          rcases hz with hzr | hzs
          · simp [hzr]
          · simp [hzs]⟩
        have hve_le : v_e.size ≤ n := by
          have hzlook := hmatch z rfl hzV
          rcases hz with hzr | hzs
          · exact hroots z hzr v_e hzlook
          · exact Nat.le_of_lt (hsmall z hzs v_e hzlook)
        refine ⟨fv, n, hlook, hih, ?_, ?_⟩
        · intro w hw v hv
          have hwV : w ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hw]⟩
          exact hroots w hw v (hkeep w v hwV hv)
        · intro w hw v hv
          simp only [List.mem_append] at hw
          rcases hw with hwys | hws
          · exact Nat.lt_of_lt_of_le (hbound w hwys v hv) hve_le
          · have hwV : w ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hws]⟩
            exact hsmall w hws v (hkeep w v hwV hv)
      · simp only [hz, ↓reduceIte]
        refine ⟨fv, n, hlook, hih, ?_, ?_⟩
        · intro w hw v hv
          have hwV : w ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hw]⟩
          exact hroots w hw v (hkeep w v hwV hv)
        · intro w hw v hv
          have hwV : w ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hw]⟩
          exact hsmall w hw v (hkeep w v hwV hv)
  | _ => exact h.add_fresh (fun y v hyV hv ↦ hkeep y v hyV hv)

private theorem dom_of_freeVars_subset {mode : Discipline} {sig : Sig} {Ψ : RecCtx} {Δ : ℕ}
    {Γ Ω : Ctx} {e : Expr} {A : Ty} (h : HasTypeRec mode sig Ψ Δ Γ Ω e A)
    {M : Type*} [Monoid M] {S : TyEnv M} {m : M} {θ η : List (Var × ClosedVal)} {ρ : RecValEnv}
    (hθ : LogUnrCtx sig S Γ θ) (hη : LogOrdCtx sig S Ω m η) (hρ : ρ.map Prod.fst = recFns Ψ) :
    ∀ z ∈ e.freeVars, z ∈ (recVals ρ ++ θ ++ η).map Prod.fst := by
  intro z hz
  simp only [List.map_append, List.mem_append, recVals_dom, hρ, hθ.dom_eq, hη.dom_eq]
  rcases h.freeVars_subset z hz with hΓ | hΩ | hΨ
  · exact Or.inl (Or.inr hΓ)
  · exact Or.inr hΩ
  · exact Or.inl (Or.inl hΨ)

private theorem not_mem_recFns_of_not_mem_recVars {Ψ : RecCtx} {x : Var} (h : x ∉ recVars Ψ) :
    x ∉ recFns Ψ := by
  intro hm
  rcases List.mem_map.mp hm with ⟨r, hr, rfl⟩
  exact h (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)

/-- Helper: a well-typed bare variable `Expr.var z` cannot lie in `recFns Ψ`. -/
private theorem HasTypeRec.var_not_mem_recFns {mode : Discipline} {sig : Sig} {Ψ : RecCtx} {Δ : ℕ}
    {Γ Ω : Ctx} {z : Var} {A : Ty} (h : HasTypeRec mode sig Ψ Δ Γ Ω (.var z) A) :
    z ∉ recFns Ψ := by
  generalize he : Expr.var z = e at h
  induction h with
  | hyp _ hzΨ => cases he; exact hzΨ
  | uhyp _ hzΨ => cases he; exact hzΨ
  | allI _ ih => simpa [recFns_recShift] using ih he
  | allE _ _ ih => exact ih he
  | conv _ _ ih => exact ih he
  | convOrd _ _ ih => exact ih he
  | convUnr _ _ ih => exact ih he
  | exchange _ _ _ ih => exact ih he
  | _ => cases he

/-- Helper for `RecEnvOk.bind_smaller`: when `e = Expr.var z` evaluates under `recVals ρ ++ θ ++ ηM`
to `v_e`, `z` is bound to `v_e` in `θ ++ (ηL ++ ηM ++ ηR)`. -/
private theorem lookup_var_of_eval {mode : Discipline} {sig : Sig} {M : Type*} [Monoid M]
    {S : TyEnv M} {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_L Ω_M : Ctx} {A : Ty}
    {θ ηL ηM ηR : List (Var × ClosedVal)} {ρ : RecValEnv} {z : Var} {v_e : ClosedVal}
    {mL mM : M}
    (hLM : List.Disjoint (ctxDom Ω_L) (ctxDom Ω_M))
    (hθ : LogUnrCtx sig S Γ θ) (hηL : LogOrdCtx sig S Ω_L mL ηL)
    (hηM : LogOrdCtx sig S Ω_M mM ηM) (hρ : ρ.map Prod.fst = recFns Ψ)
    (hder : HasTypeRec mode sig Ψ Δ Γ Ω_M (.var z) A)
    (hev : Eval ((Expr.var z).substEnv (envOfList (recVals ρ ++ θ ++ ηM))) v_e.val) :
    (θ ++ (ηL ++ ηM ++ ηR)).lookup z = some v_e := by
  have hnotρ : z ∉ recFns Ψ := hder.var_not_mem_recFns
  have hnotρ' : z ∉ (recVals ρ).map Prod.fst := by rw [recVals_dom, hρ]; exact hnotρ
  have hdom : z ∈ (θ ++ ηM).map Prod.fst := by
    simp only [List.map_append, List.mem_append, hθ.dom_eq, hηM.dom_eq]
    rcases hder.freeVars_subset z (by simp) with hΓ | hΩ | hΨ
    · exact Or.inl hΓ
    · exact Or.inr hΩ
    · exact False.elim (hnotρ hΨ)
  rcases exists_lookup_of_mem_map_fst hdom with ⟨u, hu⟩
  have hsub : (Expr.var z).substEnv (envOfList (recVals ρ ++ θ ++ ηM)) = u.toExpr := by
    simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
    rw [lookup_append_right hnotρ', hu]
    rfl
  rw [hsub] at hev
  have hueq : v_e = u := ClosedVal.ext (eval_val_iff.mp hev)
  subst hueq
  have hLM' : List.Disjoint (ηL.map Prod.fst) (ηM.map Prod.fst) := by
    rw [hηL.dom_eq, hηM.dom_eq]; exact hLM
  exact lookup_weaken_mid hLM' hu

private theorem CtxEquiv.symm {sig : Sig} {Γ₁ Γ₂ : Ctx} (h : CtxEquiv sig Γ₁ Γ₂) :
    CtxEquiv sig Γ₂ Γ₁ := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact .cons ⟨hp.1.symm, .symm hp.2⟩ ih

/-- Master Fundamental Theorem for `HasTypeRec` parameterized by a commutativity witness for the
linear discipline (`mode = .linear → ∀ a b : M, a * b = b * a`). -/
private theorem fundamental_hasTypeRec {mode : Discipline} {sig : Sig} {M : Type*} [Monoid M]
    (hcomm : mode = .linear → ∀ a b : M, a * b = b * a)
    {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (hder : HasTypeRec mode sig Ψ Δ Γ Ω e A) :
    ∀ {S : TyEnv M} {m : M} {θ η : List (Var × ClosedVal)} {ρ : RecValEnv},
      LogUnrCtx sig S Γ θ →
      LogOrdCtx sig S Ω m η →
      RecEnvOk sig S Ψ θ η ρ →
      LogExpr sig A S m (e.substEnv (envOfList (recVals ρ ++ θ ++ η))) := by
  induction hder with
  | @hyp Ψ Δ Γ x A hxΓ hxΨ =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_singleton_iff.mp hη with ⟨v, rfl, hv⟩
      have hnotρ : x ∉ (recVals ρ).map Prod.fst := by rw [recVals_dom, hρ.1]; exact hxΨ
      have hnotθ : x ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hxΓ
      have hsub : (Expr.var x).substEnv (envOfList (recVals ρ ++ θ ++ [(x, v)])) = v.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_right hnotρ, lookup_append_right hnotθ]
        simp [List.lookup]
      rw [hsub]
      exact hv.toLogExpr
  | @uhyp Ψ Δ Γ x A hlook hxΨ =>
      intro S m θ η ρ hθ hη hρ
      cases hη
      rcases hθ.lookup hlook with ⟨v, hvlook, hv⟩
      have hnotρ : x ∉ (recVals ρ).map Prod.fst := by rw [recVals_dom, hρ.1]; exact hxΨ
      have hsub : (Expr.var x).substEnv (envOfList (recVals ρ ++ θ ++ [])) = v.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_nil]
        rw [lookup_append_right hnotρ, hvlook]
        rfl
      rw [hsub]
      exact hv.toLogExpr
  | @rarrowI Ψ Δ Γ Ω x e A B hxΓ hxΩ hxΨ hbody ih =>
      intro S m θ η ρ hθ hη hρ
      have hnotρ : x ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hxΨ
      have hnotθ : x ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hxΓ
      have hnotη : x ∉ η.map Prod.fst := by rw [hη.dom_eq]; exact hxΩ
      have hcl : ((Expr.lam x e).substEnv (envOfList (recVals ρ ++ θ ++ η))).IsClosed :=
        isClosed_substEnv_envOfList _ (dom_of_freeVars_subset
          (.rarrowI hxΓ hxΩ hxΨ hbody) hθ hη hρ.1)
      let lamBody := e.substEnv fun z ↦ if z == x then none else envOfList (recVals ρ ++ θ ++ η) z
      let fv : ClosedVal := ⟨.lam x lamBody, hcl⟩
      refine ⟨fv, .lam x lamBody, ?_⟩
      rw [logVal_rarrow_iff]
      intro k w hw
      have hη' : LogOrdCtx sig S (Ω ++ [(x, A)]) (m * k) (η ++ [(x, w)]) :=
        logOrdCtx_append_iff.mpr ⟨m, k, η, [(x, w)], rfl, rfl, hη,
          logOrdCtx_singleton_iff.mpr ⟨w, rfl, hw⟩⟩
      have hρ' : RecEnvOk sig S Ψ θ (η ++ [(x, w)]) ρ := by
        refine hρ.add_fresh fun y v hyV hv ↦ ?_
        have hyx : y ≠ x := fun hxy ↦ hxΨ (hxy ▸ hyV)
        rw [← List.append_assoc, lookup_append_of_not_mem_right (by simp [hyx])] at hv
        exact hv
      rcases ih hθ hη' hρ' with ⟨u, hev, hu⟩
      have hsub := subst_substEnv_insert e (xs := recVals ρ ++ θ ++ η) (ys := []) (x := x) (w := w)
        (by simp [hnotρ, hnotθ, hnotη])
      simp only [List.append_nil] at hsub
      rw [← List.append_assoc, ← hsub] at hev
      exact ⟨u, .app_lam_of_subst hev, hu⟩
  | @rarrowE Ψ Δ Γ Ω Ω_A e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨m₁, m₂, η₁, η₂, rfl, rfl, hη₁, hη₂⟩
      have hdisj' : List.Disjoint (η₁.map Prod.fst) (η₂.map Prod.fst) := by
        rw [hη₁.dom_eq, hη₂.dom_eq]; exact hdisj
      have hρ₁ : RecEnvOk sig S Ψ θ η₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρ₂ : RecEnvOk sig S Ψ θ η₂ ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj' hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨v₁, hev₁, hv₁⟩
      rcases ih₂ hθ hη₂ hρ₂ with ⟨v₂, hev₂, hv₂⟩
      rw [logVal_rarrow_iff] at hv₁
      rcases hv₁ m₂ v₂ hv₂ with ⟨u, hevu, hu⟩
      have hcongr₁ := substEnv_split_left e₁ (a := recVals ρ ++ θ) (b := η₁) (c := η₂)
        (dom_of_freeVars_subset h₁ hθ hη₁ hρ.1)
      have hcongr₂ := substEnv_split_right e₂ (a := recVals ρ ++ θ) (b := η₁) (c := η₂) hdisj'
        (dom_of_freeVars_subset h₂ hθ hη₂ hρ.1)
      simp only [Expr.substEnv_app, hcongr₁, hcongr₂]
      exact ⟨u, Eval.app_of_left hev₁ (Eval.app_of_right hev₂ hevu), hu⟩
  | @lunderI Ψ Δ Γ Ω x e A B hxΓ hxΩ hxΨ hbody ih =>
      intro S m θ η ρ hθ hη hρ
      have hnotρ : x ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hxΨ
      have hnotθ : x ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hxΓ
      have hcl : ((Expr.lam x e).substEnv (envOfList (recVals ρ ++ θ ++ η))).IsClosed :=
        isClosed_substEnv_envOfList _ (dom_of_freeVars_subset
          (.lunderI hxΓ hxΩ hxΨ hbody) hθ hη hρ.1)
      let lamBody := e.substEnv fun z ↦ if z == x then none else envOfList (recVals ρ ++ θ ++ η) z
      let fv : ClosedVal := ⟨.lam x lamBody, hcl⟩
      refine ⟨fv, .lam x lamBody, ?_⟩
      rw [logVal_lunder_iff]
      intro k w hw
      have hη' : LogOrdCtx sig S ((x, A) :: Ω) (k * m) ((x, w) :: η) := .cons hw hη
      have hρ' : RecEnvOk sig S Ψ θ ((x, w) :: η) ρ := by
        refine hρ.add_fresh fun y v hyV hv ↦ ?_
        have hyx : y ≠ x := fun hxy ↦ hxΨ (hxy ▸ hyV)
        by_cases hθy : y ∈ θ.map Prod.fst
        · rw [lookup_append_of_mem_left hθy] at hv ⊢; exact hv
        · rw [lookup_append_right hθy] at hv ⊢
          have hbeq : (y == x) = false := beq_false_of_ne hyx
          simpa [List.lookup, hbeq] using hv
      rcases ih hθ hη' hρ' with ⟨u, hev, hu⟩
      have hsub := subst_substEnv_insert e (xs := recVals ρ ++ θ) (ys := η) (x := x) (w := w)
        (by simp [hnotρ, hnotθ])
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hsub
      rw [List.append_assoc] at hev
      rw [← hsub] at hev
      exact ⟨u, .app_lam_of_subst (by
        simpa [lamBody, ClosedVal.val_toExpr_eq, List.append_assoc] using hev), hu⟩
  | @lunderE Ψ Δ Γ Ω Ω_A e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨mA, m₁, ηA, η₁, rfl, rfl, hηA, hη₁⟩
      have hdisj' : List.Disjoint (ηA.map Prod.fst) (η₁.map Prod.fst) := by
        rw [hηA.dom_eq, hη₁.dom_eq]; exact hdisj
      have hρA : RecEnvOk sig S Ψ θ ηA ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρ₁ : RecEnvOk sig S Ψ θ η₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj' hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨v₁, hev₁, hv₁⟩
      rcases ih₂ hθ hηA hρA with ⟨v₂, hev₂, hv₂⟩
      rw [logVal_lunder_iff] at hv₁
      rcases hv₁ mA v₂ hv₂ with ⟨u, hevu, hu⟩
      have hcongr₁ := substEnv_split_right e₁ (a := recVals ρ ++ θ) (b := ηA) (c := η₁) hdisj'
        (dom_of_freeVars_subset h₁ hθ hη₁ hρ.1)
      have hcongr₂ := substEnv_split_left e₂ (a := recVals ρ ++ θ) (b := ηA) (c := η₁)
        (dom_of_freeVars_subset h₂ hθ hηA hρ.1)
      simp only [Expr.substEnv_app, hcongr₁, hcongr₂]
      exact ⟨u, Eval.app_of_left hev₁ (Eval.app_of_right hev₂ hevu), hu⟩
  | @uarrowI Ψ Δ Γ Ω x e A B hxΩ hxΨ hbody ih =>
      intro S m θ η ρ hθ hη hρ
      have hnotρ : x ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hxΨ
      have hcl : ((Expr.lam x e).substEnv (envOfList (recVals ρ ++ θ ++ η))).IsClosed :=
        isClosed_substEnv_envOfList _ (dom_of_freeVars_subset
          (.uarrowI hxΩ hxΨ hbody) hθ hη hρ.1)
      let lamBody := e.substEnv fun z ↦ if z == x then none else envOfList (recVals ρ ++ θ ++ η) z
      let fv : ClosedVal := ⟨.lam x lamBody, hcl⟩
      refine ⟨fv, .lam x lamBody, ?_⟩
      rw [logVal_uarrow_iff]
      intro w hw
      have hθ' : LogUnrCtx sig S ((x, A) :: Γ) ((x, w) :: θ) := .cons ⟨rfl, hw⟩ hθ
      have hρ' : RecEnvOk sig S Ψ ((x, w) :: θ) η ρ := by
        refine hρ.add_fresh fun y v hyV hv ↦ ?_
        have hyx : y ≠ x := fun hxy ↦ hxΨ (hxy ▸ hyV)
        have hbeq : (y == x) = false := beq_false_of_ne hyx
        simpa [List.cons_append, List.lookup, hbeq] using hv
      rcases ih hθ' hη hρ' with ⟨u, hev, hu⟩
      have hsub := subst_substEnv_insert e (xs := recVals ρ) (ys := θ ++ η) (x := x) (w := w) hnotρ
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hsub hev
      rw [← hsub] at hev
      exact ⟨u, .app_lam_of_subst (by
        simpa [lamBody, ClosedVal.val_toExpr_eq, List.append_assoc] using hev), hu⟩
  | @uarrowE Ψ Δ Γ Ω e₁ e₂ A B h₁ h₂ ih₁ ih₂ =>
      intro S m θ η ρ hθ hη hρ
      have hρ₂ : RecEnvOk sig S Ψ θ [] ρ :=
        hρ.weaken_ord fun y v hv ↦ by
          simp only [List.append_nil] at hv
          exact lookup_append_left hv
      rcases ih₁ hθ hη hρ with ⟨v₁, hev₁, hv₁⟩
      rcases ih₂ hθ .nil hρ₂ with ⟨v₂, hev₂, hv₂⟩
      rw [logVal_uarrow_iff] at hv₁
      rcases hv₁ v₂ hv₂ with ⟨u, hevu, hu⟩
      have hcongr₂ : e₂.substEnv (envOfList (recVals ρ ++ θ ++ η)) =
          e₂.substEnv (envOfList (recVals ρ ++ θ ++ [])) := by
        have h1 := substEnv_split_left e₂ (a := recVals ρ ++ θ) (b := []) (c := η)
          (by simpa using dom_of_freeVars_subset h₂ hθ .nil hρ.1)
        simpa using h1
      simp only [Expr.substEnv_app, hcongr₂]
      exact ⟨u, Eval.app_of_left hev₁ (Eval.app_of_right hev₂ hevu), hu⟩
  | @fuseI Ψ Δ Γ Ω_A Ω_B e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨m₁, m₂, η₁, η₂, rfl, rfl, hη₁, hη₂⟩
      have hdisj' : List.Disjoint (η₁.map Prod.fst) (η₂.map Prod.fst) := by
        rw [hη₁.dom_eq, hη₂.dom_eq]; exact hdisj
      have hρ₁ : RecEnvOk sig S Ψ θ η₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρ₂ : RecEnvOk sig S Ψ θ η₂ ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj' hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨v₁, hev₁, hv₁⟩
      rcases ih₂ hθ hη₂ hρ₂ with ⟨v₂, hev₂, hv₂⟩
      have hcongr₁ := substEnv_split_left e₁ (a := recVals ρ ++ θ) (b := η₁) (c := η₂)
        (dom_of_freeVars_subset h₁ hθ hη₁ hρ.1)
      have hcongr₂ := substEnv_split_right e₂ (a := recVals ρ ++ θ) (b := η₁) (c := η₂) hdisj'
        (dom_of_freeVars_subset h₂ hθ hη₂ hρ.1)
      refine ⟨ClosedVal.pair v₁ v₂, ?_, ?_⟩
      · simp only [Expr.substEnv_pair, hcongr₁, hcongr₂]
        exact .pair hev₁ hev₂
      · rw [logVal_fuse_iff]
        exact ⟨m₁, m₂, rfl, v₁, v₂, rfl, hv₁, hv₂⟩
  | @fuseE Ψ Δ Γ Ω_L Ω Ω_R e e' x y A B C hxy hxΓ hxL hxR hxΨ hyΓ hyL hyR hyΨ
      hLO hLR hOR he he' ihe ihe' =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨mLO, mR, ηLO, ηR, rfl, rfl, hηLO, hηR⟩
      rcases logOrdCtx_append_iff.mp hηLO with ⟨mL, mO, ηL, ηO, rfl, rfl, hηL, hηO⟩
      have hLO' : List.Disjoint (ηL.map Prod.fst) (ηO.map Prod.fst) := by
        rw [hηL.dom_eq, hηO.dom_eq]; exact hLO
      have hOR' : List.Disjoint (ηO.map Prod.fst) (ηR.map Prod.fst) := by
        rw [hηO.dom_eq, hηR.dom_eq]; exact hOR
      have hρO : RecEnvOk sig S Ψ θ ηO ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO' hv
      rcases ihe hθ hηO hρO with ⟨vp, hevp, hvp⟩
      rw [logVal_fuse_iff] at hvp
      rcases hvp with ⟨m₁, m₂, hmO, v₁, v₂, rfl, hv₁, hv₂⟩
      subst hmO
      have hη' : LogOrdCtx sig S (Ω_L ++ [(x, A), (y, B)] ++ Ω_R)
          (mL * (m₁ * m₂) * mR) (ηL ++ [(x, v₁), (y, v₂)] ++ ηR) := by
        apply logOrdCtx_append_iff.mpr
        refine ⟨mL * (m₁ * m₂), mR, ηL ++ [(x, v₁), (y, v₂)], ηR, rfl, rfl, ?_, hηR⟩
        apply logOrdCtx_append_iff.mpr
        refine ⟨mL, m₁ * m₂, ηL, [(x, v₁), (y, v₂)], rfl, rfl, hηL, ?_⟩
        simpa [mul_one] using LogOrdCtx.cons hv₁ (LogOrdCtx.cons hv₂ .nil)
      have hxnotθ : x ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hxΓ
      have hynotθ : y ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hyΓ
      have hxnotL : x ∉ ηL.map Prod.fst := by rw [hηL.dom_eq]; exact hxL
      have hynotL : y ∉ ηL.map Prod.fst := by rw [hηL.dom_eq]; exact hyL
      have hxnotρ : x ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hxΨ
      have hynotρ : y ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hyΨ
      have hρ' : RecEnvOk sig S (recBindFromExpr e [x, y] Ψ) θ
          (ηL ++ [(x, v₁), (y, v₂)] ++ ηR) ρ := by
        refine hρ.bind_smaller (v_e := ClosedVal.pair v₁ v₂) ?_ ?_ ?_
        · intro z hz _
          subst hz
          exact lookup_var_of_eval hLO hθ hηL hηO hρ.1 he hevp
        · intro w hw u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with hw' | hw'
          · rw [hw'] at hu
            rw [lookup_append_right hxnotθ, List.append_assoc, lookup_append_right hxnotL] at hu
            simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hu
            subst hu; simp; omega
          · rw [hw'] at hu
            rw [lookup_append_right hynotθ, List.append_assoc, lookup_append_right hynotL] at hu
            have hne : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
            simp only [List.cons_append, List.lookup, hne, beq_self_eq_true,
              Option.some.injEq] at hu
            subst hu; simp; omega
        · intro w u hwV hu
          have hwx : w ≠ x := fun h ↦ hxΨ (h ▸ hwV)
          have hwy : w ≠ y := fun h ↦ hyΨ (h ▸ hwV)
          have hnotxy : w ∉ [(x, v₁), (y, v₂)].map Prod.fst := by simp [hwx, hwy]
          apply lookup_weaken_outer hOR'
          by_cases hwθ : w ∈ θ.map Prod.fst
          · rw [lookup_append_of_mem_left hwθ] at hu ⊢; exact hu
          · rw [lookup_append_right hwθ] at hu ⊢
            by_cases hwL : w ∈ ηL.map Prod.fst
            · rw [List.append_assoc, lookup_append_of_mem_left hwL] at hu
              rw [lookup_append_of_mem_left hwL]; exact hu
            · rw [List.append_assoc, lookup_append_right hwL,
                lookup_append_right hnotxy] at hu
              rw [lookup_append_right hwL]; exact hu
      rcases ihe' hθ hη' hρ' with ⟨u, hevu, hu⟩
      have hcongr_e := substEnv_split_mid e (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR)
        hLO' (dom_of_freeVars_subset he hθ hηO hρ.1)
      have hsub := subst_pair_substEnv_insert e' (xs := recVals ρ ++ θ ++ ηL) (ys := ηR)
        (x := x) (y := y) (v₁ := v₁) (v₂ := v₂) hxy
        (by simp [hxnotρ, hxnotθ, hxnotL]) (by simp [hynotρ, hynotθ, hynotL])
      have hcongr_body := substEnv_drop_mid_filter e' (fun z ↦ z == x || z == y)
        (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR) hOR' (by
          intro z hz hp
          have hne : z ≠ x ∧ z ≠ y := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp; exact hp
          have hmem := he'.freeVars_subset z hz
          rw [recFns_recBindFromExpr] at hmem
          simp only [List.map_append, List.mem_append, recVals_dom, hρ.1, hθ.dom_eq,
            hηL.dom_eq, hηR.dom_eq]
          rcases hmem with h1 | h2 | h3
          · exact Or.inl (Or.inr h1)
          · simp only [ctxDom_append, List.mem_append] at h2
            rcases h2 with (h2L | h2mid) | h2R
            · exact Or.inr (Or.inl h2L)
            · simp only [ctxDom_cons, ctxDom_nil, List.mem_cons,
                List.not_mem_nil, or_false] at h2mid
              rcases h2mid with h2x | h2y
              · exact False.elim (hne.1 h2x)
              · exact False.elim (hne.2 h2y)
            · exact Or.inr (Or.inr h2R)
          · exact Or.inl (Or.inl h3))
      refine ⟨u, ?_, hu⟩
      simp only [Expr.substEnv_matchPair, hcongr_e, hcongr_body]
      refine .matchPair hevp ?_
      simp only [← ClosedVal.val_toExpr_eq] at hsub
      rw [hsub]
      simpa [List.append_assoc] using hevu
  | @twistI Ψ Δ Γ Ω_A Ω_B e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨m₂, m₁, η₂, η₁, rfl, rfl, hη₂, hη₁⟩
      have hdisj' : List.Disjoint (η₂.map Prod.fst) (η₁.map Prod.fst) := by
        rw [hη₂.dom_eq, hη₁.dom_eq]; exact hdisj
      have hρ₂ : RecEnvOk sig S Ψ θ η₂ ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρ₁ : RecEnvOk sig S Ψ θ η₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj' hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨v₁, hev₁, hv₁⟩
      rcases ih₂ hθ hη₂ hρ₂ with ⟨v₂, hev₂, hv₂⟩
      have hcongr₁ := substEnv_split_right e₁ (a := recVals ρ ++ θ) (b := η₂) (c := η₁) hdisj'
        (dom_of_freeVars_subset h₁ hθ hη₁ hρ.1)
      have hcongr₂ := substEnv_split_left e₂ (a := recVals ρ ++ θ) (b := η₂) (c := η₁)
        (dom_of_freeVars_subset h₂ hθ hη₂ hρ.1)
      refine ⟨ClosedVal.pair v₁ v₂, ?_, ?_⟩
      · simp only [Expr.substEnv_pair, hcongr₁, hcongr₂]
        exact .pair hev₁ hev₂
      · rw [logVal_twist_iff]
        exact ⟨m₁, m₂, rfl, v₁, v₂, rfl, hv₁, hv₂⟩
  | @twistE Ψ Δ Γ Ω_L Ω Ω_R e e' x y A B C hxy hxΓ hxL hxR hxΨ hyΓ hyL hyR hyΨ
      hLO hLR hOR he he' ihe ihe' =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨mLO, mR, ηLO, ηR, rfl, rfl, hηLO, hηR⟩
      rcases logOrdCtx_append_iff.mp hηLO with ⟨mL, mO, ηL, ηO, rfl, rfl, hηL, hηO⟩
      have hLO' : List.Disjoint (ηL.map Prod.fst) (ηO.map Prod.fst) := by
        rw [hηL.dom_eq, hηO.dom_eq]; exact hLO
      have hOR' : List.Disjoint (ηO.map Prod.fst) (ηR.map Prod.fst) := by
        rw [hηO.dom_eq, hηR.dom_eq]; exact hOR
      have hρO : RecEnvOk sig S Ψ θ ηO ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO' hv
      rcases ihe hθ hηO hρO with ⟨vp, hevp, hvp⟩
      rw [logVal_twist_iff] at hvp
      rcases hvp with ⟨m₁, m₂, hmO, v₁, v₂, rfl, hv₁, hv₂⟩
      subst hmO
      have hη' : LogOrdCtx sig S (Ω_L ++ [(y, B), (x, A)] ++ Ω_R)
          (mL * (m₂ * m₁) * mR) (ηL ++ [(y, v₂), (x, v₁)] ++ ηR) := by
        apply logOrdCtx_append_iff.mpr
        refine ⟨mL * (m₂ * m₁), mR, ηL ++ [(y, v₂), (x, v₁)], ηR, rfl, rfl, ?_, hηR⟩
        apply logOrdCtx_append_iff.mpr
        refine ⟨mL, m₂ * m₁, ηL, [(y, v₂), (x, v₁)], rfl, rfl, hηL, ?_⟩
        simpa [mul_one] using LogOrdCtx.cons hv₂ (LogOrdCtx.cons hv₁ .nil)
      have hxnotθ : x ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hxΓ
      have hynotθ : y ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hyΓ
      have hxnotL : x ∉ ηL.map Prod.fst := by rw [hηL.dom_eq]; exact hxL
      have hynotL : y ∉ ηL.map Prod.fst := by rw [hηL.dom_eq]; exact hyL
      have hxnotρ : x ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hxΨ
      have hynotρ : y ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hyΨ
      have hρ' : RecEnvOk sig S (recBindFromExpr e [x, y] Ψ) θ
          (ηL ++ [(y, v₂), (x, v₁)] ++ ηR) ρ := by
        refine hρ.bind_smaller (v_e := ClosedVal.pair v₁ v₂) ?_ ?_ ?_
        · intro z hz _
          subst hz
          exact lookup_var_of_eval hLO hθ hηL hηO hρ.1 he hevp
        · intro w hw u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with hw' | hw'
          · rw [hw'] at hu
            rw [lookup_append_right hxnotθ, List.append_assoc, lookup_append_right hxnotL] at hu
            have hne : (x == y) = false := beq_false_of_ne hxy
            simp only [List.cons_append, List.lookup, hne, beq_self_eq_true,
              Option.some.injEq] at hu
            subst hu; simp; omega
          · rw [hw'] at hu
            rw [lookup_append_right hynotθ, List.append_assoc, lookup_append_right hynotL] at hu
            simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hu
            subst hu; simp; omega
        · intro w u hwV hu
          have hwx : w ≠ x := fun h ↦ hxΨ (h ▸ hwV)
          have hwy : w ≠ y := fun h ↦ hyΨ (h ▸ hwV)
          have hnotyx : w ∉ [(y, v₂), (x, v₁)].map Prod.fst := by simp [hwx, hwy]
          apply lookup_weaken_outer hOR'
          by_cases hwθ : w ∈ θ.map Prod.fst
          · rw [lookup_append_of_mem_left hwθ] at hu ⊢; exact hu
          · rw [lookup_append_right hwθ] at hu ⊢
            by_cases hwL : w ∈ ηL.map Prod.fst
            · rw [List.append_assoc, lookup_append_of_mem_left hwL] at hu
              rw [lookup_append_of_mem_left hwL]; exact hu
            · rw [List.append_assoc, lookup_append_right hwL,
                lookup_append_right hnotyx] at hu
              rw [lookup_append_right hwL]; exact hu
      rcases ihe' hθ hη' hρ' with ⟨u, hevu, hu⟩
      have hcongr_e := substEnv_split_mid e (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR)
        hLO' (dom_of_freeVars_subset he hθ hηO hρ.1)
      have hsub := subst_pair_substEnv_insert e' (xs := recVals ρ ++ θ ++ ηL) (ys := ηR)
        (x := x) (y := y) (v₁ := v₁) (v₂ := v₂) hxy
        (by simp [hxnotρ, hxnotθ, hxnotL]) (by simp [hynotρ, hynotθ, hynotL])
      have hswap :
          e'.substEnv (envOfList (recVals ρ ++ θ ++ ηL ++ [(x, v₁), (y, v₂)] ++ ηR)) =
          e'.substEnv (envOfList (recVals ρ ++ θ ++ (ηL ++ [(y, v₂), (x, v₁)] ++ ηR))) := by
        apply e'.substEnv_congr
        intro z _
        simp only [envOfList_eq_lookup]
        rw [List.append_assoc (recVals ρ ++ θ ++ ηL),
          List.append_assoc ηL [(y, v₂), (x, v₁)] ηR,
          ← List.append_assoc (recVals ρ ++ θ) ηL]
        by_cases ha : z ∈ (recVals ρ ++ θ ++ ηL).map Prod.fst
        · rw [lookup_append_of_mem_left ha, lookup_append_of_mem_left ha]
        · rw [lookup_append_right ha, lookup_append_right ha]
          by_cases hzx : z = x
          · subst hzx
            have hne : (z == y) = false := beq_false_of_ne hxy
            simp [List.lookup, hne]
          · by_cases hzy : z = y
            · subst hzy
              have hne : (z == x) = false := beq_false_of_ne hzx
              simp [List.lookup, hne]
            · have hbx : (z == x) = false := beq_false_of_ne hzx
              have hby : (z == y) = false := beq_false_of_ne hzy
              simp [List.lookup, hbx, hby]
      have hcongr_body := substEnv_drop_mid_filter e' (fun z ↦ z == x || z == y)
        (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR) hOR' (by
          intro z hz hp
          have hne : z ≠ x ∧ z ≠ y := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp; exact hp
          have hmem := he'.freeVars_subset z hz
          rw [recFns_recBindFromExpr] at hmem
          simp only [List.map_append, List.mem_append, recVals_dom, hρ.1, hθ.dom_eq,
            hηL.dom_eq, hηR.dom_eq]
          rcases hmem with h1 | h2 | h3
          · exact Or.inl (Or.inr h1)
          · simp only [ctxDom_append, List.mem_append] at h2
            rcases h2 with (h2L | h2mid) | h2R
            · exact Or.inr (Or.inl h2L)
            · simp only [ctxDom_cons, ctxDom_nil, List.mem_cons,
                List.not_mem_nil, or_false] at h2mid
              rcases h2mid with h2y | h2x
              · exact False.elim (hne.2 h2y)
              · exact False.elim (hne.1 h2x)
            · exact Or.inr (Or.inr h2R)
          · exact Or.inl (Or.inl h3))
      refine ⟨u, ?_, hu⟩
      simp only [Expr.substEnv_matchPair, hcongr_e, hcongr_body]
      refine .matchPair hevp ?_
      simp only [← ClosedVal.val_toExpr_eq] at hsub
      rw [hsub, hswap]
      exact hevu
  | unitI =>
      intro S m θ η ρ _ hη _
      cases hη
      refine ⟨ClosedVal.unit, .unit, ?_⟩
      rw [logVal_unit_iff]
      exact ⟨rfl, rfl⟩
  | @unitE Ψ Δ Γ Ω_L Ω Ω_R e e' C hLO hLR hOR he he' ihe ihe' =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨mLO, mR, ηLO, ηR, rfl, rfl, hηLO, hηR⟩
      rcases logOrdCtx_append_iff.mp hηLO with ⟨mL, mO, ηL, ηO, rfl, rfl, hηL, hηO⟩
      have hLO' : List.Disjoint (ηL.map Prod.fst) (ηO.map Prod.fst) := by
        rw [hηL.dom_eq, hηO.dom_eq]; exact hLO
      have hOR' : List.Disjoint (ηO.map Prod.fst) (ηR.map Prod.fst) := by
        rw [hηO.dom_eq, hηR.dom_eq]; exact hOR
      have hρO : RecEnvOk sig S Ψ θ ηO ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO' hv
      rcases ihe hθ hηO hρO with ⟨vu, hevu, hvu⟩
      rw [logVal_unit_iff] at hvu
      rcases hvu with ⟨rfl, hval⟩
      rw [hval] at hevu
      have hη' : LogOrdCtx sig S (Ω_L ++ Ω_R) (mL * 1 * mR) (ηL ++ ηR) := by
        rw [mul_one]
        exact logOrdCtx_append_iff.mpr ⟨mL, mR, ηL, ηR, rfl, rfl, hηL, hηR⟩
      have hρ' : RecEnvOk sig S Ψ θ (ηL ++ ηR) ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_outer hOR' hv
      rcases ihe' hθ hη' hρ' with ⟨u, hevu', hu⟩
      have hcongr_e := substEnv_split_mid e (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR)
        hLO' (dom_of_freeVars_subset he hθ hηO hρ.1)
      have hcongr_e' := substEnv_drop_mid_filter e' (fun _ ↦ false)
        (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR) hOR' (by
          intro z hz _
          have hmem := dom_of_freeVars_subset he' hθ hη' hρ.1 z hz
          simp only [List.map_append, List.mem_append] at hmem ⊢
          rcases hmem with h1 | (h2 | h3)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3))
      simp only [Bool.false_eq_true, ↓reduceIte] at hcongr_e'
      refine ⟨u, ?_, hu⟩
      simp only [Expr.substEnv_matchUnit, hcongr_e, hcongr_e']
      exact .matchUnit hevu (by simpa [List.append_assoc] using hevu')
  | @sumI Ψ Δ Γ Ω k e tyBs A_k hlook _ ih =>
      intro S m θ η ρ hθ hη hρ
      rcases ih hθ hη hρ with ⟨v, hev, hv⟩
      refine ⟨ClosedVal.inj k v, .inj hev, ?_⟩
      rw [logVal_sum_iff]
      exact ⟨k, v, A_k, rfl, hlook, hv⟩
  | @sumE Ψ Δ Γ Ω_L Ω Ω_R e tyBs bs C hLO hLR hOR hnod hsub hbr he hbrder ihe ihbr =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_append_iff.mp hη with ⟨mLO, mR, ηLO, ηR, rfl, rfl, hηLO, hηR⟩
      rcases logOrdCtx_append_iff.mp hηLO with ⟨mL, mO, ηL, ηO, rfl, rfl, hηL, hηO⟩
      have hLO' : List.Disjoint (ηL.map Prod.fst) (ηO.map Prod.fst) := by
        rw [hηL.dom_eq, hηO.dom_eq]; exact hLO
      have hOR' : List.Disjoint (ηO.map Prod.fst) (ηR.map Prod.fst) := by
        rw [hηO.dom_eq, hηR.dom_eq]; exact hOR
      have hρO : RecEnvOk sig S Ψ θ ηO ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO' hv
      rcases ihe hθ hηO hρO with ⟨vi, hevi, hvi⟩
      rw [logVal_sum_iff] at hvi
      rcases hvi with ⟨l, v_l, A_l, rfl, htylook, hvl⟩
      rcases hbr l A_l htylook with ⟨x_l, e_l, hbslook, hxΓ, hxL, hxR, hxΨ⟩
      have hη' : LogOrdCtx sig S (Ω_L ++ [(x_l, A_l)] ++ Ω_R)
          (mL * mO * mR) (ηL ++ [(x_l, v_l)] ++ ηR) := by
        apply logOrdCtx_append_iff.mpr
        refine ⟨mL * mO, mR, ηL ++ [(x_l, v_l)], ηR, rfl, rfl, ?_, hηR⟩
        exact logOrdCtx_append_iff.mpr ⟨mL, mO, ηL, [(x_l, v_l)], rfl, rfl, hηL,
          logOrdCtx_singleton_iff.mpr ⟨v_l, rfl, hvl⟩⟩
      have hxnotθ : x_l ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hxΓ
      have hxnotL : x_l ∉ ηL.map Prod.fst := by rw [hηL.dom_eq]; exact hxL
      have hxnotρ : x_l ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hxΨ
      have hρ' : RecEnvOk sig S (recBindFromExpr e [x_l] Ψ) θ (ηL ++ [(x_l, v_l)] ++ ηR) ρ := by
        refine hρ.bind_smaller (v_e := ClosedVal.inj l v_l) ?_ ?_ ?_
        · intro z hz _
          subst hz
          exact lookup_var_of_eval hLO hθ hηL hηO hρ.1 he hevi
        · intro w hw u hu
          simp only [List.mem_singleton] at hw
          subst hw
          rw [lookup_append_right hxnotθ, List.append_assoc, lookup_append_right hxnotL] at hu
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hu
          subst hu; simp
        · intro w u hwV hu
          have hwx : w ≠ x_l := fun h ↦ hxΨ (h ▸ hwV)
          have hnotx : w ∉ [(x_l, v_l)].map Prod.fst := by simp [hwx]
          apply lookup_weaken_outer hOR'
          by_cases hwθ : w ∈ θ.map Prod.fst
          · rw [lookup_append_of_mem_left hwθ] at hu ⊢; exact hu
          · rw [lookup_append_right hwθ] at hu ⊢
            by_cases hwL : w ∈ ηL.map Prod.fst
            · rw [List.append_assoc, lookup_append_of_mem_left hwL] at hu
              rw [lookup_append_of_mem_left hwL]; exact hu
            · rw [List.append_assoc, lookup_append_right hwL,
                lookup_append_right hnotx] at hu
              rw [lookup_append_right hwL]; exact hu
      rcases ihbr l A_l x_l e_l htylook hbslook hθ hη' hρ' with ⟨u, hevu, hu⟩
      have hcongr_e := substEnv_split_mid e (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR)
        hLO' (dom_of_freeVars_subset he hθ hηO hρ.1)
      have hsub := subst_substEnv_insert e_l (xs := recVals ρ ++ θ ++ ηL) (ys := ηR)
        (x := x_l) (w := v_l) (by simp [hxnotρ, hxnotθ, hxnotL])
      have hcongr_el := substEnv_drop_mid_filter e_l (fun z ↦ z == x_l)
        (a := recVals ρ ++ θ) (b := ηL) (c := ηO) (d := ηR) hOR' (by
          intro z hz hp
          have hzx : z ≠ x_l := beq_eq_false_iff_ne.mp hp
          have hmem := (hbrder l A_l x_l e_l htylook hbslook).freeVars_subset z hz
          rw [recFns_recBindFromExpr] at hmem
          simp only [List.map_append, List.mem_append, recVals_dom, hρ.1, hθ.dom_eq,
            hηL.dom_eq, hηR.dom_eq]
          rcases hmem with h1 | h2 | h3
          · exact Or.inl (Or.inr h1)
          · simp only [ctxDom_append, List.mem_append] at h2
            rcases h2 with (h2L | h2mid) | h2R
            · exact Or.inr (Or.inl h2L)
            · simp only [ctxDom_cons, ctxDom_nil, List.mem_cons, List.not_mem_nil,
                or_false] at h2mid
              exact False.elim (hzx h2mid)
            · exact Or.inr (Or.inr h2R)
          · exact Or.inl (Or.inl h3))
      have hbslook' :
          (Expr.substEnvBranches bs (envOfList (recVals ρ ++ θ ++ (ηL ++ ηO ++ ηR)))).lookup l =
          some (x_l, e_l.substEnv fun z ↦ if z == x_l then none else
            envOfList (recVals ρ ++ θ ++ (ηL ++ ηO ++ ηR)) z) := by
        rw [Expr.substEnvBranches_eq_map,
          lookup_map_snd (fun p : Var × Expr ↦ (p.1, p.2.substEnv fun z ↦
            if z == p.1 then none else envOfList (recVals ρ ++ θ ++ (ηL ++ ηO ++ ηR)) z)),
          hbslook]
        rfl
      refine ⟨u, ?_, hu⟩
      simp only [Expr.substEnv_matchSum]
      refine .matchSum (hcongr_e ▸ hevi) hbslook' ?_
      simp only [← ClosedVal.val_toExpr_eq] at hsub
      rw [hcongr_el, hsub]
      simpa [List.append_assoc] using hevu
  | @allI Ψ Δ Γ Ω e A hbody ih =>
      intro S m θ η ρ hθ hη hρ
      have h0 := ih (S := tyEnvCons (fun _ _ ↦ False) S) hθ.shift hη.shift hρ.shift
      rcases h0 with ⟨v, hev, _⟩
      refine ⟨v, hev, ?_⟩
      rw [logVal_all_iff]
      intro R
      rcases ih (S := tyEnvCons R S) hθ.shift hη.shift hρ.shift with ⟨v', hev', hv'⟩
      have heq : v = v' := ClosedVal.ext (hev.deterministic hev')
      subst heq
      exact hv'
  | @allE Ψ Δ Γ Ω e A B hbody _ ih =>
      intro S m θ η ρ hθ hη hρ
      rcases ih hθ hη hρ with ⟨v, hev, hv⟩
      rw [logVal_all_iff] at hv
      refine ⟨v, hev, (compositionality B A S m v).mp (hv (fun k w ↦ LogVal sig B S k w))⟩
  | @conv Ψ Δ Γ Ω e A B _ heq ih =>
      intro S m θ η ρ hθ hη hρ
      exact (heq.logExpr_iff S m _).mp (ih hθ hη hρ)
  | @convOrd Ψ Δ Γ Ω₁ Ω₂ e C _ heq ih =>
      intro S m θ η ρ hθ hη hρ
      exact ih hθ (hη.conv heq.symm) hρ
  | @convUnr Ψ Δ Γ₁ Γ₂ Ω e C _ heq ih =>
      intro S m θ η ρ hθ hη hρ
      exact ih (hθ.conv heq.symm) hη hρ
  | @fix Ψ Δ Γ f x body A B hfx hfΓ hfΨ hxΓ hxΨ hbody ih =>
      intro S m θ η ρ hθ hη hρ
      cases hη
      have hxnotρ : x ∉ (recVals ρ).map Prod.fst := by
        rw [recVals_dom, hρ.1]; exact not_mem_recFns_of_not_mem_recVars hxΨ
      have hxnotθ : x ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hxΓ
      have hcl : ((Expr.fix f x body).substEnv (envOfList (recVals ρ ++ θ ++ []))).IsClosed :=
        isClosed_substEnv_envOfList _ (dom_of_freeVars_subset
          (.fix hfx hfΓ hfΨ hxΓ hxΨ hbody) hθ .nil hρ.1)
      let fixBody :=
        body.substEnv fun z ↦ if z == f || z == x then none else envOfList (recVals ρ ++ θ) z
      let fv : ClosedVal := ⟨.fix f x fixBody, by
        simpa [fixBody, List.append_nil] using hcl⟩
      have hev_fix : Eval ((Expr.fix f x body).substEnv (envOfList (recVals ρ ++ θ ++ [])))
          fv.val := by
        simpa [fv, fixBody, List.append_nil] using Eval.fix f x fixBody
      refine ⟨fv, hev_fix, ?_⟩
      rw [logVal_rarrow_iff]
      intro k w hw
      rw [one_mul]
      suffices ∀ (n : ℕ) (v : ClosedVal) (kv : M), v.size ≤ n → LogVal sig A S kv v →
          LogExpr sig B S kv (.app fv.toExpr v.toExpr) from
        this w.size w k (Nat.le_refl _) hw
      intro n
      induction n with
      | zero =>
          intro v _ hv
          have hpos : 0 < v.size := by
            rcases v with ⟨val, _⟩
            cases val <;> simp <;> omega
          omega
      | succ n ihn =>
          intro v kv hvn hvA
          let ρ' : RecValEnv := (f, fv, v.size) :: ρ
          have hη' : LogOrdCtx sig S [(x, A)] kv [(x, v)] :=
            logOrdCtx_singleton_iff.mpr ⟨v, rfl, hvA⟩
          have hρ' : RecEnvOk sig S (⟨f, A, B, [x], []⟩ :: Ψ) θ [(x, v)] ρ' := by
            refine ⟨by simp [ρ', hρ.1], ?_⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hrtail
            · refine ⟨fv, v.size, by simp [ρ', List.lookup], ?_, ?_, ?_⟩
              · intro w' k' hw' hw'A
                exact ihn w' k' (by omega) hw'A
              · intro y hy u hu
                simp only [List.mem_singleton] at hy
                subst hy
                rw [lookup_append_right hxnotθ] at hu
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hu
                subst hu; exact Nat.le_refl _
              · intro y hy; cases hy
            · rcases hρ.2 r hrtail with ⟨fv', n', hlook', hih', hroots', hsmall'⟩
              have hne : r.fn ≠ f := by
                intro heq
                exact hfΨ (List.mem_flatMap.mpr ⟨r, hrtail, by simp [heq]⟩)
              have hbeq : (r.fn == f) = false := beq_false_of_ne hne
              refine ⟨fv', n', by simp [ρ', List.lookup, hbeq, hlook'], hih', ?_, ?_⟩
              · intro y hy u hu
                have hyV : y ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hrtail, by simp [hy]⟩
                have hyx : y ≠ x := fun h ↦ hxΨ (h ▸ hyV)
                rw [lookup_append_of_not_mem_right (by simp [hyx])] at hu
                exact hroots' y hy u (by simpa [List.append_nil] using hu)
              · intro y hy u hu
                have hyV : y ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hrtail, by simp [hy]⟩
                have hyx : y ≠ x := fun h ↦ hxΨ (h ▸ hyV)
                rw [lookup_append_of_not_mem_right (by simp [hyx])] at hu
                exact hsmall' y hy u (by simpa [List.append_nil] using hu)
          rcases ih hθ hη' hρ' with ⟨u, hevu, hu⟩
          have hsub := subst_pair_substEnv_insert body (xs := []) (ys := recVals ρ ++ θ)
            (x := f) (y := x) (v₁ := fv) (v₂ := v) hfx (by simp) (by simp)
          have hcongr_b :
              body.substEnv (envOfList ([(f, fv), (x, v)] ++ (recVals ρ ++ θ))) =
              body.substEnv (envOfList (recVals ρ' ++ θ ++ [(x, v)])) := by
            apply body.substEnv_congr
            intro z _
            have hρ'_vals : recVals ρ' = (f, fv) :: recVals ρ := rfl
            simp only [envOfList_eq_lookup, hρ'_vals, List.cons_append]
            by_cases hzf : z = f
            · subst hzf; simp [List.lookup]
            · have hbf : (z == f) = false := beq_false_of_ne hzf
              simp only [List.lookup, hbf]
              by_cases hzx : z = x
              · subst hzx
                simp only [beq_self_eq_true, List.append_assoc]
                rw [lookup_append_right hxnotρ, lookup_append_right hxnotθ]
                simp [List.lookup]
              · have hbx : (z == x) = false := beq_false_of_ne hzx
                simp only [hbx]
                rw [lookup_append_of_not_mem_right (xs := recVals ρ ++ θ) (ys := [(x, v)])
                  (by simp [hzx])]
                rfl
          simp only [List.nil_append] at hsub
          rw [← hcongr_b, ← hsub] at hevu
          exact ⟨u, Eval.app_fix_of_subst (by
            simpa [fv, fixBody, ClosedVal.val_toExpr_eq] using hevu), hu⟩
  | @recCall Ψ Δ Γ r y hr hysm hfnΓ hyΓ hyΨ =>
      intro S m θ η ρ hθ hη hρ
      rcases logOrdCtx_singleton_iff.mp hη with ⟨w, rfl, hw⟩
      rcases hρ.2 r hr with ⟨fv, n, hlook, hih, _, hsmall⟩
      have hynotθ : y ∉ θ.map Prod.fst := by rw [hθ.dom_eq]; exact hyΓ
      have hynotρ : y ∉ (recVals ρ).map Prod.fst := by rw [recVals_dom, hρ.1]; exact hyΨ
      have hwsize : w.size < n := by
        apply hsmall y hysm w
        rw [lookup_append_right hynotθ]
        simp [List.lookup]
      have hsub_fn :
          (Expr.var r.fn).substEnv (envOfList (recVals ρ ++ θ ++ [(y, w)])) = fv.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_left (lookup_recVals hlook)]
        rfl
      have hsub_y :
          (Expr.var y).substEnv (envOfList (recVals ρ ++ θ ++ [(y, w)])) = w.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_right hynotρ, lookup_append_right hynotθ]
        simp [List.lookup]
      have hsub_app :
          (Expr.app (.var r.fn) (.var y)).substEnv (envOfList (recVals ρ ++ θ ++ [(y, w)])) =
          .app fv.toExpr w.toExpr := by
        change ((Expr.var r.fn).substEnv (envOfList (recVals ρ ++ θ ++ [(y, w)]))).app
          ((Expr.var y).substEnv (envOfList (recVals ρ ++ θ ++ [(y, w)]))) = _
        rw [hsub_fn, hsub_y]
      rw [hsub_app]
      exact hih w m hwsize hw
  | @exchange Ψ Δ Γ Ω_L Ω_R x y A B C e hmode hxy _ ih =>
      intro S m θ η ρ hθ hη hρ
      rcases hη.exchange_of_comm (hcomm hmode) hxy with ⟨η', hlook_eq, hη'⟩
      have hρ' : RecEnvOk sig S Ψ θ η' ρ := by
        refine hρ.weaken_ord fun z v hv ↦ ?_
        by_cases hθz : z ∈ θ.map Prod.fst
        · rw [lookup_append_of_mem_left hθz] at hv ⊢; exact hv
        · rw [lookup_append_right hθz] at hv ⊢
          rw [hlook_eq] at hv; exact hv
      have hcongr : e.substEnv (envOfList (recVals ρ ++ θ ++ η)) =
          e.substEnv (envOfList (recVals ρ ++ θ ++ η')) := by
        apply e.substEnv_congr
        intro z _
        simp only [envOfList_eq_lookup]
        by_cases ha : z ∈ (recVals ρ ++ θ).map Prod.fst
        · rw [lookup_append_of_mem_left ha, lookup_append_of_mem_left ha]
        · rw [lookup_append_right ha, lookup_append_right ha, hlook_eq]
      rw [hcongr]
      exact ih hθ hη' hρ'

/-- **Fundamental Theorem (extended ordered calculus, Section 6 of `arXiv:2503.03153`,
main.tex:941–946)**: for every monoid `M`, every well-typed term in the extended ordered calculus
belongs to the algebraic logical predicate under closing substitutions `θ ∈ [Γ]` and `η ∈ [Ω]`. -/
public theorem fundamental_ordered {sig : Sig} {M : Type*} [Monoid M]
    {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (hder : HasType .ordered sig Δ Γ Ω e A)
    {S : TyEnv M} {m : M} {θ η : List (Var × ClosedVal)}
    (hθ : LogUnrCtx sig S Γ θ) (hη : LogOrdCtx sig S Ω m η) :
    LogExpr sig A S m (e.substEnv (envOfList (θ ++ η))) := by
  have h := fundamental_hasTypeRec (M := M) (by intro hc; cases hc) hder hθ hη
    (ρ := []) ⟨rfl, by intro _ hr; cases hr⟩
  simpa [recVals] using h

/-- **Fundamental Theorem (linear calculus, Section 9 of `arXiv:2503.03153`,
main.tex:1201–1205)**: for every commutative monoid `M`, every well-typed term in the linear
calculus (with exchange) belongs to the algebraic logical predicate. -/
public theorem fundamental_linear {sig : Sig} {M : Type*} [CommMonoid M]
    {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (hder : HasType .linear sig Δ Γ Ω e A)
    {S : TyEnv M} {m : M} {θ η : List (Var × ClosedVal)}
    (hθ : LogUnrCtx sig S Γ θ) (hη : LogOrdCtx sig S Ω m η) :
    LogExpr sig A S m (e.substEnv (envOfList (θ ++ η))) := by
  have h := fundamental_hasTypeRec (M := M) (fun _ ↦ mul_comm) hder hθ hη
    (ρ := []) ⟨rfl, by intro _ hr; cases hr⟩
  simpa [recVals] using h

/-- Closed-term specialization of the ordered Fundamental Theorem: if `· ⊢ e : A`, then
`ε ⊩ e ∈ ⟦A⟧` for every monoid `M`. -/
public theorem fundamental_ordered_closed {sig : Sig} {M : Type*} [Monoid M]
    {e : Expr} {A : Ty} (hder : HasType .ordered sig 0 [] [] e A) :
    LogExpr sig A (emptyTyEnv M) 1 e := by
  have h := fundamental_ordered (M := M) hder (S := emptyTyEnv M) .nil .nil
  have henv : envOfList [] = (fun _ ↦ none) := rfl
  simpa [henv, Expr.substEnv_empty] using h

/-- Closed-term specialization of the linear Fundamental Theorem: if `· ⊢_L e : A`, then
`ε ⊩ e ∈ ⟦A⟧` for every commutative monoid `M`. -/
public theorem fundamental_linear_closed {sig : Sig} {M : Type*} [CommMonoid M]
    {e : Expr} {A : Ty} (hder : HasType .linear sig 0 [] [] e A) :
    LogExpr sig A (emptyTyEnv M) 1 e := by
  have h := fundamental_linear (M := M) hder (S := emptyTyEnv M) .nil .nil
  have henv : envOfList [] = (fun _ ↦ none) := rfl
  simpa [henv, Expr.substEnv_empty] using h

/-- **Fundamental Theorem (purely ordered minimalist fragment, Section 4 of `arXiv:2503.03153`,
main.tex:582–586)**: if `Δ | Ω ⊢ e : A` and `m ⊩^S η ∈ [Ω]`, then `m ⊩^S η(e) ∈ ⟦A⟧`. -/
public theorem fundamental_purelyOrdered {M : Type*} [Monoid M]
    {Δ : ℕ} {Ω : Ctx} {e : Expr} {A : Ty}
    (hder : MinHasType Δ Ω e A)
    {S : TyEnv M} {m : M} {η : List (Var × ClosedVal)}
    (hη : LogOrdCtx emptySig S Ω m η) :
    LogExpr emptySig A S m (e.substEnv (envOfList η)) := by
  have h := fundamental_ordered (sig := emptySig) (M := M) hder.toMixed.toHasType .nil hη
  simpa using h

/-- **Fundamental Theorem (mixed ordered/unrestricted fragment, Section 5 of `arXiv:2503.03153`,
main.tex:739–744)**: if `Δ | Γ ; Ω ⊢ e : A`, `ε ⊩^S θ ∈ [Γ]`, and `m ⊩^S η ∈ [Ω]`, then
`m ⊩^S (θ ; η)(e) ∈ ⟦A⟧`. -/
public theorem fundamental_mixed {M : Type*} [Monoid M]
    {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (hder : MixedHasType Δ Γ Ω e A)
    {S : TyEnv M} {m : M} {θ η : List (Var × ClosedVal)}
    (hθ : LogUnrCtx emptySig S Γ θ) (hη : LogOrdCtx emptySig S Ω m η) :
    LogExpr emptySig A S m (e.substEnv (envOfList (θ ++ η))) :=
  fundamental_ordered (sig := emptySig) (M := M) hder.toHasType hθ hη

/-- **Theorem (`ex:mustbe` revisited, Section 4 of `arXiv:2503.03153`, main.tex:667–673)**:
if `· ⊢ e : ∀ α. α ↠ (α ↠ (α • α))` in the purely ordered calculus, then `e` is extensionally
equivalent to `λ x. λ y. (x, y)`. -/
public theorem mustbe_ordered_pair_of_typed {e : Expr}
    (hder : MinHasType 0 [] e ordPairTy) :
    ∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (Val.pair v.val w.val) :=
  mustbe_ordered_pair_of_logExpr (sig := emptySig) fun M _ ↦
    fundamental_ordered_closed (M := M) hder.toMixed.toHasType

end Papers.arxiv_2503_03153
