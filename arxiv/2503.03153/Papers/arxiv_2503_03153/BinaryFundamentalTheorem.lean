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

public import Papers.arxiv_2503_03153.BinaryLogicalPredicate
import Papers.arxiv_2503_03153.EnvLemmas

/-!
# Binary Fundamental Theorem

Proves the binary Fundamental Theorem for the ordered and linear calculi (including equirecursive
types and terminating structural recursion) for C. B. Aberlé, Chris Martens, and Frank Pfenning,
*Substructural Parametricity* (`arXiv:2503.03153`).

## Main results

- `Papers.arxiv_2503_03153.bin_fundamental_ordered`, `bin_fundamental_linear`: binary
  Fundamental Theorems for ordered (arbitrary `Monoid`) and linear (`CommMonoid`) calculi.
- `Papers.arxiv_2503_03153.bin_fundamental_ordered_closed`, `bin_fundamental_linear_closed`:
  closed-term specializations.
-/

namespace Papers.arxiv_2503_03153

public section

/-! ### Binary recursion environments and helper lemmas -/

private abbrev BinRecValEnv : Type := List (Var × ClosedVal × ClosedVal × ℕ)

private def binRecVals₁ (ρ : BinRecValEnv) : List (Var × ClosedVal) :=
  ρ.map fun p ↦ (p.1, p.2.1)

private def binRecVals₂ (ρ : BinRecValEnv) : List (Var × ClosedVal) :=
  ρ.map fun p ↦ (p.1, p.2.2.1)

private theorem binRecVals₁_dom (ρ : BinRecValEnv) :
    (binRecVals₁ ρ).map Prod.fst = ρ.map Prod.fst := by
  simp [binRecVals₁]

private theorem binRecVals₂_dom (ρ : BinRecValEnv) :
    (binRecVals₂ ρ).map Prod.fst = ρ.map Prod.fst := by
  simp [binRecVals₂]

private theorem lookup_binRecVals {ρ : BinRecValEnv} {f : Var} {fv₁ fv₂ : ClosedVal} {n : ℕ}
    (h : ρ.lookup f = some (fv₁, fv₂, n)) :
    (binRecVals₁ ρ).lookup f = some fv₁ ∧ (binRecVals₂ ρ).lookup f = some fv₂ := by
  induction ρ with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
      rcases p with ⟨k, a, b, m⟩
      simp only [binRecVals₁, binRecVals₂, List.map_cons, List.lookup] at h ⊢
      cases hbeq : (f == k)
      · rw [hbeq] at h; exact ih h
      · rw [hbeq] at h; cases h; exact ⟨rfl, rfl⟩

/-- Binary semantic invariant for active structurally recursive bindings in `Ψ`, tracking
termination by the left-hand closed value's size. -/
private def BinRecEnvOk (sig : Sig) {M : Type*} [Monoid M] (S : BinTyEnv M)
    (Ψ : RecCtx) (θ₁ η₁ : List (Var × ClosedVal)) (ρ : BinRecValEnv) : Prop :=
  ρ.map Prod.fst = recFns Ψ ∧
  ∀ r ∈ Ψ, ∃ (fv₁ fv₂ : ClosedVal) (n : ℕ),
    ρ.lookup r.fn = some (fv₁, fv₂, n) ∧
    (∀ (w₁ w₂ : ClosedVal) (k : M), w₁.size < n → BinLogVal sig r.argTy S k w₁ w₂ →
      BinLogExpr sig r.retTy S k (.app fv₁.toExpr w₁.toExpr) (.app fv₂.toExpr w₂.toExpr)) ∧
    (∀ y ∈ r.roots, ∀ v : ClosedVal, (θ₁ ++ η₁).lookup y = some v → v.size ≤ n) ∧
    (∀ y ∈ r.smaller, ∀ v : ClosedVal, (θ₁ ++ η₁).lookup y = some v → v.size < n)

private theorem BinRecEnvOk.shift {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {R : BinRel M} {Ψ : RecCtx} {θ₁ η₁ : List (Var × ClosedVal)} {ρ : BinRecValEnv}
    (h : BinRecEnvOk sig S Ψ θ₁ η₁ ρ) :
    BinRecEnvOk sig (binTyEnvCons R S) (recShift Ψ) θ₁ η₁ ρ := by
  refine ⟨by rw [h.1, recFns_recShift], ?_⟩
  intro r' hr'
  simp only [recShift_eq_map, List.mem_map] at hr'
  rcases hr' with ⟨r, hr, rfl⟩
  rcases h.2 r hr with ⟨fv₁, fv₂, n, hlook, hih, hroots, hsmall⟩
  refine ⟨fv₁, fv₂, n, hlook, ?_, hroots, hsmall⟩
  intro w₁ w₂ k hw harg
  have harg' := (binLogVal_shift_iff r.argTy R S k w₁ w₂).mp harg
  rcases hih w₁ w₂ k hw harg' with ⟨u₁, u₂, hev₁, hev₂, hu⟩
  exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_shift_iff r.retTy R S k u₁ u₂).mpr hu⟩

private theorem BinRecEnvOk.weaken_ord {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Ψ : RecCtx} {θ₁ η₁ η₁' : List (Var × ClosedVal)} {ρ : BinRecValEnv}
    (h : BinRecEnvOk sig S Ψ θ₁ η₁ ρ)
    (hsub : ∀ y v, (θ₁ ++ η₁').lookup y = some v → (θ₁ ++ η₁).lookup y = some v) :
    BinRecEnvOk sig S Ψ θ₁ η₁' ρ := by
  refine ⟨h.1, ?_⟩
  intro r hr
  rcases h.2 r hr with ⟨fv₁, fv₂, n, hlook, hih, hroots, hsmall⟩
  exact ⟨fv₁, fv₂, n, hlook, hih, fun y hy v hv ↦ hroots y hy v (hsub y v hv),
    fun y hy v hv ↦ hsmall y hy v (hsub y v hv)⟩

private theorem BinRecEnvOk.add_fresh {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Ψ : RecCtx} {θ₁ η₁ θ₁' η₁' : List (Var × ClosedVal)} {ρ : BinRecValEnv}
    (h : BinRecEnvOk sig S Ψ θ₁ η₁ ρ)
    (hsub : ∀ y v, y ∈ recVars Ψ → (θ₁' ++ η₁').lookup y = some v → (θ₁ ++ η₁).lookup y = some v) :
    BinRecEnvOk sig S Ψ θ₁' η₁' ρ := by
  refine ⟨h.1, ?_⟩
  intro r hr
  rcases h.2 r hr with ⟨fv₁, fv₂, n, hlook, hih, hroots, hsmall⟩
  refine ⟨fv₁, fv₂, n, hlook, hih, ?_, ?_⟩
  · intro y hy v hv
    have hyV : y ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hy]⟩
    exact hroots y hy v (hsub y v hyV hv)
  · intro y hy v hv
    have hyV : y ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hy]⟩
    exact hsmall y hy v (hsub y v hyV hv)

private theorem BinRecEnvOk.bind_smaller {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Ψ : RecCtx} {θ₁ η₁ η₁' : List (Var × ClosedVal)} {ρ : BinRecValEnv}
    {e : Expr} {ys : List Var} {v_e : ClosedVal}
    (h : BinRecEnvOk sig S Ψ θ₁ η₁ ρ)
    (hmatch : ∀ z, e = .var z → z ∈ recVars Ψ → (θ₁ ++ η₁).lookup z = some v_e)
    (hbound : ∀ y ∈ ys, ∀ v, (θ₁ ++ η₁').lookup y = some v → v.size < v_e.size)
    (hkeep : ∀ w v, w ∈ recVars Ψ → (θ₁ ++ η₁').lookup w = some v → (θ₁ ++ η₁).lookup w = some v) :
    BinRecEnvOk sig S (recBindFromExpr e ys Ψ) θ₁ η₁' ρ := by
  cases e with
  | var z =>
      refine ⟨by rw [h.1, recFns_recBindFromExpr], ?_⟩
      intro r' hr'
      simp only [recBindFromExpr_var, recAddSmallerIf_eq_map, List.mem_map] at hr'
      rcases hr' with ⟨r, hr, rfl⟩
      rcases h.2 r hr with ⟨fv₁, fv₂, n, hlook, hih, hroots, hsmall⟩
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
        refine ⟨fv₁, fv₂, n, hlook, hih, ?_, ?_⟩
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
        refine ⟨fv₁, fv₂, n, hlook, hih, ?_, ?_⟩
        · intro w hw v hv
          have hwV : w ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hw]⟩
          exact hroots w hw v (hkeep w v hwV hv)
        · intro w hw v hv
          have hwV : w ∈ recVars Ψ := List.mem_flatMap.mpr ⟨r, hr, by simp [hw]⟩
          exact hsmall w hw v (hkeep w v hwV hv)
  | _ => exact h.add_fresh (fun y v hyV hv ↦ hkeep y v hyV hv)

private theorem bin_dom_of_freeVars_subset {mode : Discipline} {sig : Sig} {Ψ : RecCtx} {Δ : ℕ}
    {Γ Ω : Ctx} {e : Expr} {A : Ty} (h : HasTypeRec mode sig Ψ Δ Γ Ω e A)
    {rs θ η : List (Var × ClosedVal)}
    (hrs : rs.map Prod.fst = recFns Ψ) (hθ : θ.map Prod.fst = ctxDom Γ)
    (hη : η.map Prod.fst = ctxDom Ω) :
    ∀ z ∈ e.freeVars, z ∈ (rs ++ θ ++ η).map Prod.fst := by
  intro z hz
  simp only [List.map_append, List.mem_append, hrs, hθ, hη]
  rcases h.freeVars_subset z hz with hΓ | hΩ | hΨ
  · exact Or.inl (Or.inr hΓ)
  · exact Or.inr hΩ
  · exact Or.inl (Or.inl hΨ)

private theorem bin_not_mem_recFns_of_not_mem_recVars {Ψ : RecCtx} {x : Var} (h : x ∉ recVars Ψ) :
    x ∉ recFns Ψ := by
  intro hm
  rcases List.mem_map.mp hm with ⟨r, hr, rfl⟩
  exact h (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)

private theorem bin_var_not_mem_recFns {mode : Discipline} {sig : Sig} {Ψ : RecCtx} {Δ : ℕ}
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

private theorem bin_lookup_var_of_eval {mode : Discipline} {sig : Sig}
    {Ψ : RecCtx} {Δ : ℕ} {Γ Ω_L Ω_M : Ctx} {A : Ty}
    {rs θ ηL ηM ηR : List (Var × ClosedVal)} {z : Var} {v_e : ClosedVal}
    (hLM : List.Disjoint (ctxDom Ω_L) (ctxDom Ω_M))
    (hrs : rs.map Prod.fst = recFns Ψ) (hθ : θ.map Prod.fst = ctxDom Γ)
    (hηL : ηL.map Prod.fst = ctxDom Ω_L) (hηM : ηM.map Prod.fst = ctxDom Ω_M)
    (he : HasTypeRec mode sig Ψ Δ Γ Ω_M (.var z) A)
    (hev : Eval ((Expr.var z).substEnv (envOfList (rs ++ θ ++ ηM))) v_e.val) :
    (θ ++ (ηL ++ ηM ++ ηR)).lookup z = some v_e := by
  have hznotρ : z ∉ rs.map Prod.fst := by rw [hrs]; exact bin_var_not_mem_recFns he
  have hmem : z ∈ (θ ++ ηM).map Prod.fst := by
    have hfv : z ∈ (Expr.var z).freeVars := by simp
    have hsub := he.freeVars_subset z hfv
    simp only [List.map_append, List.mem_append, hθ, hηM]
    rcases hsub with hΓ | hΩ | hΨ
    · exact Or.inl hΓ
    · exact Or.inr hΩ
    · exact False.elim (bin_var_not_mem_recFns he hΨ)
  rcases exists_lookup_of_mem_map_fst hmem with ⟨u, hu⟩
  have hsub : (Expr.var z).substEnv (envOfList (rs ++ θ ++ ηM)) = u.toExpr := by
    simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
    rw [lookup_append_right hznotρ, hu]
    rfl
  rw [hsub] at hev
  have hueq : v_e = u := ClosedVal.ext (eval_val_iff.mp hev)
  subst hueq
  have hLM' : List.Disjoint (ηL.map Prod.fst) (ηM.map Prod.fst) := by
    rw [hηL, hηM]; exact hLM
  exact lookup_weaken_mid hLM' hu

private theorem bin_ctxEquiv_symm {sig : Sig} {Γ₁ Γ₂ : Ctx} (h : CtxEquiv sig Γ₁ Γ₂) :
    CtxEquiv sig Γ₂ Γ₁ := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact .cons ⟨hp.1.symm, .symm hp.2⟩ ih

/-! ### Master Binary Fundamental Theorem -/

private theorem bin_fundamental_hasTypeRec {mode : Discipline} {sig : Sig} {M : Type*} [Monoid M]
    (hcomm : mode = .linear → ∀ a b : M, a * b = b * a)
    {Ψ : RecCtx} {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (hder : HasTypeRec mode sig Ψ Δ Γ Ω e A) :
    ∀ {S : BinTyEnv M} {m : M} {θ₁ θ₂ η₁ η₂ : List (Var × ClosedVal)} {ρ : BinRecValEnv},
      BinLogUnrCtx sig S Γ θ₁ θ₂ →
      BinLogOrdCtx sig S Ω m η₁ η₂ →
      BinRecEnvOk sig S Ψ θ₁ η₁ ρ →
      BinLogExpr sig A S m
        (e.substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁)))
        (e.substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂))) := by
  induction hder with
  | @hyp Ψ Δ Γ x A hxΓ hxΨ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_singleton_iff.mp hη with ⟨v₁, v₂, rfl, rfl, hv⟩
      have hnotθ₁ : x ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hxΓ
      have hnotθ₂ : x ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hxΓ
      have hnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by rw [binRecVals₁_dom, hρ.1]; exact hxΨ
      have hnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by rw [binRecVals₂_dom, hρ.1]; exact hxΨ
      have hsub₁ : (Expr.var x).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ [(x, v₁)])) =
          v₁.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_right hnotρ₁, lookup_append_right hnotθ₁]; simp [List.lookup]
      have hsub₂ : (Expr.var x).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ [(x, v₂)])) =
          v₂.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_right hnotρ₂, lookup_append_right hnotθ₂]; simp [List.lookup]
      rw [hsub₁, hsub₂]
      exact ⟨v₁, v₂, eval_closedVal v₁, eval_closedVal v₂, hv⟩
  | @uhyp Ψ Δ Γ x A hlook hxΨ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      cases hη
      rcases hθ.lookup_rel hlook with ⟨v₁, v₂, hv₁, hv₂, hv⟩
      have hnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by rw [binRecVals₁_dom, hρ.1]; exact hxΨ
      have hnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by rw [binRecVals₂_dom, hρ.1]; exact hxΨ
      have hsub₁ : (Expr.var x).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ [])) = v₁.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_nil]
        rw [lookup_append_right hnotρ₁, hv₁]; rfl
      have hsub₂ : (Expr.var x).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ [])) = v₂.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_nil]
        rw [lookup_append_right hnotρ₂, hv₂]; rfl
      rw [hsub₁, hsub₂]
      exact ⟨v₁, v₂, eval_closedVal v₁, eval_closedVal v₂, hv⟩
  | @rarrowI Ψ Δ Γ Ω x e A B hxΓ hxΩ hxΨ hbody ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      have hnotθ₁ : x ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hxΓ
      have hnotθ₂ : x ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hxΓ
      have hnotη₁ : x ∉ η₁.map Prod.fst := by rw [hη.dom_eq.1]; exact hxΩ
      have hnotη₂ : x ∉ η₂.map Prod.fst := by rw [hη.dom_eq.2]; exact hxΩ
      have hnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hcl₁ : ((Expr.lam x e).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.rarrowI hxΓ hxΩ hxΨ hbody) (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη.dom_eq.1)
      have hcl₂ : ((Expr.lam x e).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.rarrowI hxΓ hxΩ hxΨ hbody) (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη.dom_eq.2)
      let lam₁ := e.substEnv fun z ↦ if z == x then none else
        envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁) z
      let lam₂ := e.substEnv fun z ↦ if z == x then none else
        envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂) z
      let fv₁ : ClosedVal := ⟨.lam x lam₁, hcl₁⟩
      let fv₂ : ClosedVal := ⟨.lam x lam₂, hcl₂⟩
      refine ⟨fv₁, fv₂, .lam x lam₁, .lam x lam₂, ?_⟩
      rw [binLogVal_rarrow_iff]
      intro k w₁ w₂ hw
      have hη' : BinLogOrdCtx sig S (Ω ++ [(x, A)]) (m * k) (η₁ ++ [(x, w₁)]) (η₂ ++ [(x, w₂)]) :=
        binLogOrdCtx_append_iff.mpr ⟨m, k, η₁, [(x, w₁)], η₂, [(x, w₂)], rfl, rfl, rfl, hη,
          binLogOrdCtx_singleton_iff.mpr ⟨w₁, w₂, rfl, rfl, hw⟩⟩
      have hρ' : BinRecEnvOk sig S Ψ θ₁ (η₁ ++ [(x, w₁)]) ρ := by
        refine hρ.add_fresh fun y v hyV hv ↦ ?_
        have hyx : y ≠ x := fun hxy ↦ hxΨ (hxy ▸ hyV)
        rw [← List.append_assoc, lookup_append_of_not_mem_right (by simp [hyx])] at hv
        exact hv
      rcases ih hθ hη' hρ' with ⟨u₁, u₂, hev₁, hev₂, hu⟩
      have hsub₁ := subst_substEnv_insert e (xs := binRecVals₁ ρ ++ θ₁ ++ η₁) (ys := [])
        (x := x) (w := w₁) (by simp [hnotρ₁, hnotθ₁, hnotη₁])
      have hsub₂ := subst_substEnv_insert e (xs := binRecVals₂ ρ ++ θ₂ ++ η₂) (ys := [])
        (x := x) (w := w₂) (by simp [hnotρ₂, hnotθ₂, hnotη₂])
      simp only [List.append_nil, List.append_assoc] at hsub₁ hsub₂ hev₁ hev₂
      rw [← hsub₁] at hev₁
      rw [← hsub₂] at hev₂
      exact ⟨u₁, u₂,
        .app_lam_of_subst (by simpa [lam₁, ClosedVal.val_toExpr_eq, List.append_assoc] using hev₁),
        .app_lam_of_subst (by
          simpa [lam₂, ClosedVal.val_toExpr_eq, List.append_assoc] using hev₂), hu⟩
  | @rarrowE Ψ Δ Γ Ω Ω_A e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨m₁, mA, η₁₁, η₁A, η₂₁, η₂A, rfl, rfl, rfl, hη₁, hηA⟩
      have hdisj₁ : List.Disjoint (η₁₁.map Prod.fst) (η₁A.map Prod.fst) := by
        rw [hη₁.dom_eq.1, hηA.dom_eq.1]; exact hdisj
      have hdisj₂ : List.Disjoint (η₂₁.map Prod.fst) (η₂A.map Prod.fst) := by
        rw [hη₁.dom_eq.2, hηA.dom_eq.2]; exact hdisj
      have hρ₁ : BinRecEnvOk sig S Ψ θ₁ η₁₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρA : BinRecEnvOk sig S Ψ θ₁ η₁A ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj₁ hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨v₁₁, v₁₂, hev₁₁, hev₁₂, hv₁⟩
      rcases ih₂ hθ hηA hρA with ⟨v₂₁, v₂₂, hev₂₁, hev₂₂, hv₂⟩
      rw [binLogVal_rarrow_iff] at hv₁
      rcases hv₁ mA v₂₁ v₂₂ hv₂ with ⟨u₁, u₂, hevu₁, hevu₂, hu⟩
      have hc₁₁ := substEnv_split_left e₁ (a := binRecVals₁ ρ ++ θ₁) (b := η₁₁) (c := η₁A)
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη₁.dom_eq.1)
      have hc₁₂ := substEnv_split_left e₁ (a := binRecVals₂ ρ ++ θ₂) (b := η₂₁) (c := η₂A)
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη₁.dom_eq.2)
      have hc₂₁ := substEnv_split_right e₂ (a := binRecVals₁ ρ ++ θ₁) (b := η₁₁) (c := η₁A) hdisj₁
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hηA.dom_eq.1)
      have hc₂₂ := substEnv_split_right e₂ (a := binRecVals₂ ρ ++ θ₂) (b := η₂₁) (c := η₂A) hdisj₂
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hηA.dom_eq.2)
      simp only [Expr.substEnv_app, hc₁₁, hc₁₂, hc₂₁, hc₂₂]
      exact ⟨u₁, u₂, Eval.app_of_left hev₁₁ (Eval.app_of_right hev₂₁ hevu₁),
        Eval.app_of_left hev₁₂ (Eval.app_of_right hev₂₂ hevu₂), hu⟩
  | @lunderI Ψ Δ Γ Ω x e A B hxΓ hxΩ hxΨ hbody ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      have hnotθ₁ : x ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hxΓ
      have hnotθ₂ : x ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hxΓ
      have hnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hcl₁ : ((Expr.lam x e).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.lunderI hxΓ hxΩ hxΨ hbody) (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη.dom_eq.1)
      have hcl₂ : ((Expr.lam x e).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.lunderI hxΓ hxΩ hxΨ hbody) (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη.dom_eq.2)
      let lam₁ := e.substEnv fun z ↦ if z == x then none else
        envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁) z
      let lam₂ := e.substEnv fun z ↦ if z == x then none else
        envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂) z
      let fv₁ : ClosedVal := ⟨.lam x lam₁, hcl₁⟩
      let fv₂ : ClosedVal := ⟨.lam x lam₂, hcl₂⟩
      refine ⟨fv₁, fv₂, .lam x lam₁, .lam x lam₂, ?_⟩
      rw [binLogVal_lunder_iff]
      intro k w₁ w₂ hw
      have hη' : BinLogOrdCtx sig S ((x, A) :: Ω) (k * m) ((x, w₁) :: η₁) ((x, w₂) :: η₂) :=
        .cons hw hη
      have hρ' : BinRecEnvOk sig S Ψ θ₁ ((x, w₁) :: η₁) ρ := by
        refine hρ.add_fresh fun y v hyV hv ↦ ?_
        have hyx : y ≠ x := fun hxy ↦ hxΨ (hxy ▸ hyV)
        by_cases hθy : y ∈ θ₁.map Prod.fst
        · rw [lookup_append_of_mem_left hθy] at hv ⊢; exact hv
        · rw [lookup_append_right hθy] at hv ⊢
          have hbeq : (y == x) = false := beq_false_of_ne hyx
          simpa [List.lookup, hbeq] using hv
      rcases ih hθ hη' hρ' with ⟨u₁, u₂, hev₁, hev₂, hu⟩
      have hsub₁ := subst_substEnv_insert e (xs := binRecVals₁ ρ ++ θ₁) (ys := η₁)
        (x := x) (w := w₁) (by simp [hnotρ₁, hnotθ₁])
      have hsub₂ := subst_substEnv_insert e (xs := binRecVals₂ ρ ++ θ₂) (ys := η₂)
        (x := x) (w := w₂) (by simp [hnotρ₂, hnotθ₂])
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hsub₁ hsub₂ hev₁ hev₂
      rw [← hsub₁] at hev₁
      rw [← hsub₂] at hev₂
      exact ⟨u₁, u₂,
        .app_lam_of_subst (by simpa [lam₁, ClosedVal.val_toExpr_eq, List.append_assoc] using hev₁),
        .app_lam_of_subst (by
          simpa [lam₂, ClosedVal.val_toExpr_eq, List.append_assoc] using hev₂), hu⟩
  | @lunderE Ψ Δ Γ Ω Ω_A e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨mA, m₁, η₁A, η₁₁, η₂A, η₂₁, rfl, rfl, rfl, hηA, hη₁⟩
      have hdisj₁ : List.Disjoint (η₁A.map Prod.fst) (η₁₁.map Prod.fst) := by
        rw [hηA.dom_eq.1, hη₁.dom_eq.1]; exact hdisj
      have hdisj₂ : List.Disjoint (η₂A.map Prod.fst) (η₂₁.map Prod.fst) := by
        rw [hηA.dom_eq.2, hη₁.dom_eq.2]; exact hdisj
      have hρA : BinRecEnvOk sig S Ψ θ₁ η₁A ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρ₁ : BinRecEnvOk sig S Ψ θ₁ η₁₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj₁ hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨v₁₁, v₁₂, hev₁₁, hev₁₂, hv₁⟩
      rcases ih₂ hθ hηA hρA with ⟨v₂₁, v₂₂, hev₂₁, hev₂₂, hv₂⟩
      rw [binLogVal_lunder_iff] at hv₁
      rcases hv₁ mA v₂₁ v₂₂ hv₂ with ⟨u₁, u₂, hevu₁, hevu₂, hu⟩
      have hc₁₁ := substEnv_split_right e₁ (a := binRecVals₁ ρ ++ θ₁) (b := η₁A) (c := η₁₁) hdisj₁
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη₁.dom_eq.1)
      have hc₁₂ := substEnv_split_right e₁ (a := binRecVals₂ ρ ++ θ₂) (b := η₂A) (c := η₂₁) hdisj₂
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη₁.dom_eq.2)
      have hc₂₁ := substEnv_split_left e₂ (a := binRecVals₁ ρ ++ θ₁) (b := η₁A) (c := η₁₁)
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hηA.dom_eq.1)
      have hc₂₂ := substEnv_split_left e₂ (a := binRecVals₂ ρ ++ θ₂) (b := η₂A) (c := η₂₁)
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hηA.dom_eq.2)
      simp only [Expr.substEnv_app, hc₁₁, hc₁₂, hc₂₁, hc₂₂]
      exact ⟨u₁, u₂, Eval.app_of_left hev₁₁ (Eval.app_of_right hev₂₁ hevu₁),
        Eval.app_of_left hev₁₂ (Eval.app_of_right hev₂₂ hevu₂), hu⟩
  | @uarrowI Ψ Δ Γ Ω x e A B hxΩ hxΨ hbody ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      have hnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hcl₁ : ((Expr.lam x e).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.uarrowI hxΩ hxΨ hbody) (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη.dom_eq.1)
      have hcl₂ : ((Expr.lam x e).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.uarrowI hxΩ hxΨ hbody) (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη.dom_eq.2)
      let lam₁ := e.substEnv fun z ↦ if z == x then none else
        envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁) z
      let lam₂ := e.substEnv fun z ↦ if z == x then none else
        envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂) z
      let fv₁ : ClosedVal := ⟨.lam x lam₁, hcl₁⟩
      let fv₂ : ClosedVal := ⟨.lam x lam₂, hcl₂⟩
      refine ⟨fv₁, fv₂, .lam x lam₁, .lam x lam₂, ?_⟩
      rw [binLogVal_uarrow_iff]
      intro w₁ w₂ hw
      have hθ' : BinLogUnrCtx sig S ((x, A) :: Γ) ((x, w₁) :: θ₁) ((x, w₂) :: θ₂) := .cons hw hθ
      have hρ' : BinRecEnvOk sig S Ψ ((x, w₁) :: θ₁) η₁ ρ := by
        refine hρ.add_fresh fun y v hyV hv ↦ ?_
        have hyx : y ≠ x := fun hxy ↦ hxΨ (hxy ▸ hyV)
        have hbeq : (y == x) = false := beq_false_of_ne hyx
        simpa [List.cons_append, List.lookup, hbeq] using hv
      rcases ih hθ' hη hρ' with ⟨u₁, u₂, hev₁, hev₂, hu⟩
      have hsub₁ := subst_substEnv_insert e (xs := binRecVals₁ ρ) (ys := θ₁ ++ η₁)
        (x := x) (w := w₁) hnotρ₁
      have hsub₂ := subst_substEnv_insert e (xs := binRecVals₂ ρ) (ys := θ₂ ++ η₂)
        (x := x) (w := w₂) hnotρ₂
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hsub₁ hsub₂ hev₁ hev₂
      rw [← hsub₁] at hev₁
      rw [← hsub₂] at hev₂
      exact ⟨u₁, u₂,
        .app_lam_of_subst (by simpa [lam₁, ClosedVal.val_toExpr_eq, List.append_assoc] using hev₁),
        .app_lam_of_subst (by
          simpa [lam₂, ClosedVal.val_toExpr_eq, List.append_assoc] using hev₂), hu⟩
  | @uarrowE Ψ Δ Γ Ω e₁ e₂ A B h₁ h₂ ih₁ ih₂ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      have hρ₂ : BinRecEnvOk sig S Ψ θ₁ [] ρ :=
        hρ.weaken_ord fun y v hv ↦ by simp only [List.append_nil] at hv; exact lookup_append_left hv
      rcases ih₁ hθ hη hρ with ⟨v₁₁, v₁₂, hev₁₁, hev₁₂, hv₁⟩
      rcases ih₂ hθ .nil hρ₂ with ⟨v₂₁, v₂₂, hev₂₁, hev₂₂, hv₂⟩
      rw [binLogVal_uarrow_iff] at hv₁
      rcases hv₁ v₂₁ v₂₂ hv₂ with ⟨u₁, u₂, hevu₁, hevu₂, hu⟩
      have hc₂₁ : e₂.substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁)) =
          e₂.substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ [])) := by
        have hdom₁ := bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₁_dom, hρ.1])
          hθ.dom_eq.1 (rfl : ([] : List (Var × ClosedVal)).map Prod.fst = ctxDom [])
        simpa using substEnv_split_left e₂ (a := binRecVals₁ ρ ++ θ₁) (b := []) (c := η₁)
          (by simpa using hdom₁)
      have hc₂₂ : e₂.substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂)) =
          e₂.substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ [])) := by
        have hdom₂ := bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₂_dom, hρ.1])
          hθ.dom_eq.2 (rfl : ([] : List (Var × ClosedVal)).map Prod.fst = ctxDom [])
        simpa using substEnv_split_left e₂ (a := binRecVals₂ ρ ++ θ₂) (b := []) (c := η₂)
          (by simpa using hdom₂)
      simp only [Expr.substEnv_app, hc₂₁, hc₂₂]
      exact ⟨u₁, u₂, Eval.app_of_left hev₁₁ (Eval.app_of_right hev₂₁ hevu₁),
        Eval.app_of_left hev₁₂ (Eval.app_of_right hev₂₂ hevu₂), hu⟩
  | @fuseI Ψ Δ Γ Ω_A Ω_B e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨m₁, m₂, η₁₁, η₁₂, η₂₁, η₂₂, rfl, rfl, rfl, hη₁, hη₂⟩
      have hdisj₁ : List.Disjoint (η₁₁.map Prod.fst) (η₁₂.map Prod.fst) := by
        rw [hη₁.dom_eq.1, hη₂.dom_eq.1]; exact hdisj
      have hdisj₂ : List.Disjoint (η₂₁.map Prod.fst) (η₂₂.map Prod.fst) := by
        rw [hη₁.dom_eq.2, hη₂.dom_eq.2]; exact hdisj
      have hρ₁ : BinRecEnvOk sig S Ψ θ₁ η₁₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρ₂ : BinRecEnvOk sig S Ψ θ₁ η₁₂ ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj₁ hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨a₁, a₂, heva₁, heva₂, ha⟩
      rcases ih₂ hθ hη₂ hρ₂ with ⟨b₁, b₂, hevb₁, hevb₂, hb⟩
      have hc₁₁ := substEnv_split_left e₁ (a := binRecVals₁ ρ ++ θ₁) (b := η₁₁) (c := η₁₂)
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη₁.dom_eq.1)
      have hc₁₂ := substEnv_split_left e₁ (a := binRecVals₂ ρ ++ θ₂) (b := η₂₁) (c := η₂₂)
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη₁.dom_eq.2)
      have hc₂₁ := substEnv_split_right e₂ (a := binRecVals₁ ρ ++ θ₁) (b := η₁₁) (c := η₁₂) hdisj₁
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη₂.dom_eq.1)
      have hc₂₂ := substEnv_split_right e₂ (a := binRecVals₂ ρ ++ θ₂) (b := η₂₁) (c := η₂₂) hdisj₂
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη₂.dom_eq.2)
      refine ⟨ClosedVal.pair a₁ b₁, ClosedVal.pair a₂ b₂, ?_, ?_, ?_⟩
      · simp only [Expr.substEnv_pair, hc₁₁, hc₂₁]; exact .pair heva₁ hevb₁
      · simp only [Expr.substEnv_pair, hc₁₂, hc₂₂]; exact .pair heva₂ hevb₂
      · rw [binLogVal_fuse_iff]; exact ⟨m₁, m₂, rfl, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
  | @fuseE Ψ Δ Γ Ω_L Ω Ω_R e e' x y A B C hxy hxΓ hxL hxR hxΨ hyΓ hyL hyR hyΨ
      hLO hLR hOR he he' ihe ihe' =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨mLO, mR, η₁LO, η₁R, η₂LO, η₂R, rfl, rfl, rfl, hηLO, hηR⟩
      rcases binLogOrdCtx_append_iff.mp hηLO with
        ⟨mL, mO, η₁L, η₁O, η₂L, η₂O, rfl, rfl, rfl, hηL, hηO⟩
      have hLO₁ : List.Disjoint (η₁L.map Prod.fst) (η₁O.map Prod.fst) := by
        rw [hηL.dom_eq.1, hηO.dom_eq.1]; exact hLO
      have hLO₂ : List.Disjoint (η₂L.map Prod.fst) (η₂O.map Prod.fst) := by
        rw [hηL.dom_eq.2, hηO.dom_eq.2]; exact hLO
      have hOR₁ : List.Disjoint (η₁O.map Prod.fst) (η₁R.map Prod.fst) := by
        rw [hηO.dom_eq.1, hηR.dom_eq.1]; exact hOR
      have hOR₂ : List.Disjoint (η₂O.map Prod.fst) (η₂R.map Prod.fst) := by
        rw [hηO.dom_eq.2, hηR.dom_eq.2]; exact hOR
      have hρO : BinRecEnvOk sig S Ψ θ₁ η₁O ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO₁ hv
      rcases ihe hθ hηO hρO with ⟨vp₁, vp₂, hevp₁, hevp₂, hvp⟩
      rw [binLogVal_fuse_iff] at hvp
      rcases hvp with ⟨m₁, m₂, rfl, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      have hη' : BinLogOrdCtx sig S (Ω_L ++ [(x, A), (y, B)] ++ Ω_R) (mL * (m₁ * m₂) * mR)
          (η₁L ++ [(x, a₁), (y, b₁)] ++ η₁R) (η₂L ++ [(x, a₂), (y, b₂)] ++ η₂R) := by
        apply binLogOrdCtx_append_iff.mpr
        refine ⟨mL * (m₁ * m₂), mR, η₁L ++ [(x, a₁), (y, b₁)], η₁R,
          η₂L ++ [(x, a₂), (y, b₂)], η₂R, rfl, rfl, rfl, ?_, hηR⟩
        apply binLogOrdCtx_append_iff.mpr
        refine ⟨mL, m₁ * m₂, η₁L, [(x, a₁), (y, b₁)], η₂L, [(x, a₂), (y, b₂)],
          rfl, rfl, rfl, hηL, ?_⟩
        simpa [mul_one] using BinLogOrdCtx.cons ha (BinLogOrdCtx.cons hb .nil)
      have hxnotθ₁ : x ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hxΓ
      have hynotθ₁ : y ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hyΓ
      have hxnotL₁ : x ∉ η₁L.map Prod.fst := by rw [hηL.dom_eq.1]; exact hxL
      have hynotL₁ : y ∉ η₁L.map Prod.fst := by rw [hηL.dom_eq.1]; exact hyL
      have hxnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hynotρ₁ : y ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hyΨ
      have hxnotθ₂ : x ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hxΓ
      have hynotθ₂ : y ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hyΓ
      have hxnotL₂ : x ∉ η₂L.map Prod.fst := by rw [hηL.dom_eq.2]; exact hxL
      have hynotL₂ : y ∉ η₂L.map Prod.fst := by rw [hηL.dom_eq.2]; exact hyL
      have hxnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hynotρ₂ : y ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hyΨ
      have hρ' : BinRecEnvOk sig S (recBindFromExpr e [x, y] Ψ) θ₁
          (η₁L ++ [(x, a₁), (y, b₁)] ++ η₁R) ρ := by
        refine hρ.bind_smaller (v_e := ClosedVal.pair a₁ b₁) ?_ ?_ ?_
        · intro z hz _
          subst hz
          exact bin_lookup_var_of_eval hLO (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1
            hηL.dom_eq.1 hηO.dom_eq.1 he hevp₁
        · intro w hw u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with hw' | hw'
          · rw [hw'] at hu
            rw [lookup_append_right hxnotθ₁, List.append_assoc, lookup_append_right hxnotL₁] at hu
            simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hu
            subst hu; simp; omega
          · rw [hw'] at hu
            rw [lookup_append_right hynotθ₁, List.append_assoc, lookup_append_right hynotL₁] at hu
            have hne : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
            simp only [List.cons_append, List.lookup, hne, beq_self_eq_true,
              Option.some.injEq] at hu
            subst hu; simp; omega
        · intro w u hwV hu
          have hwx : w ≠ x := fun h ↦ hxΨ (h ▸ hwV)
          have hwy : w ≠ y := fun h ↦ hyΨ (h ▸ hwV)
          have hnotxy : w ∉ [(x, a₁), (y, b₁)].map Prod.fst := by simp [hwx, hwy]
          apply lookup_weaken_outer hOR₁
          by_cases hwθ : w ∈ θ₁.map Prod.fst
          · rw [lookup_append_of_mem_left hwθ] at hu ⊢; exact hu
          · rw [lookup_append_right hwθ] at hu ⊢
            by_cases hwL : w ∈ η₁L.map Prod.fst
            · rw [List.append_assoc, lookup_append_of_mem_left hwL] at hu
              rw [lookup_append_of_mem_left hwL]; exact hu
            · rw [List.append_assoc, lookup_append_right hwL, lookup_append_right hnotxy] at hu
              rw [lookup_append_right hwL]; exact hu
      rcases ihe' hθ hη' hρ' with ⟨u₁, u₂, hevu₁, hevu₂, hu⟩
      have hce₁ := substEnv_split_mid e (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R)
        hLO₁ (bin_dom_of_freeVars_subset he (by rw [binRecVals₁_dom, hρ.1])
          hθ.dom_eq.1 hηO.dom_eq.1)
      have hce₂ := substEnv_split_mid e (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R)
        hLO₂ (bin_dom_of_freeVars_subset he (by rw [binRecVals₂_dom, hρ.1])
          hθ.dom_eq.2 hηO.dom_eq.2)
      have hsub₁ := subst_pair_substEnv_insert e' (xs := binRecVals₁ ρ ++ θ₁ ++ η₁L) (ys := η₁R)
        (x := x) (y := y) (v₁ := a₁) (v₂ := b₁) hxy
        (by simp [hxnotρ₁, hxnotθ₁, hxnotL₁]) (by simp [hynotρ₁, hynotθ₁, hynotL₁])
      have hsub₂ := subst_pair_substEnv_insert e' (xs := binRecVals₂ ρ ++ θ₂ ++ η₂L) (ys := η₂R)
        (x := x) (y := y) (v₁ := a₂) (v₂ := b₂) hxy
        (by simp [hxnotρ₂, hxnotθ₂, hxnotL₂]) (by simp [hynotρ₂, hynotθ₂, hynotL₂])
      have hfv_body : ∀ z ∈ e'.freeVars, (z == x || z == y) = false →
          z ∈ recFns Ψ ∨ z ∈ ctxDom Γ ∨ z ∈ ctxDom Ω_L ∨ z ∈ ctxDom Ω_R := by
        intro z hz hp
        have hne : z ≠ x ∧ z ≠ y := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp; exact hp
        have hmem := he'.freeVars_subset z hz
        rw [recFns_recBindFromExpr] at hmem
        rcases hmem with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · simp only [ctxDom_append, List.mem_append] at h2
          rcases h2 with (h2L | h2mid) | h2R
          · exact Or.inr (Or.inr (Or.inl h2L))
          · simp only [ctxDom_cons, ctxDom_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h2mid
            rcases h2mid with h2x | h2y
            · exact False.elim (hne.1 h2x)
            · exact False.elim (hne.2 h2y)
          · exact Or.inr (Or.inr (Or.inr h2R))
        · exact Or.inl h3
      have hcb₁ := substEnv_drop_mid_filter e' (fun z ↦ z == x || z == y)
        (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R) hOR₁ (by
          intro z hz hp
          simp only [List.map_append, List.mem_append, binRecVals₁_dom, hρ.1,
            hθ.dom_eq.1, hηL.dom_eq.1, hηR.dom_eq.1]
          rcases hfv_body z hz hp with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4))
      have hcb₂ := substEnv_drop_mid_filter e' (fun z ↦ z == x || z == y)
        (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R) hOR₂ (by
          intro z hz hp
          simp only [List.map_append, List.mem_append, binRecVals₂_dom, hρ.1,
            hθ.dom_eq.2, hηL.dom_eq.2, hηR.dom_eq.2]
          rcases hfv_body z hz hp with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4))
      refine ⟨u₁, u₂, ?_, ?_, hu⟩
      · simp only [Expr.substEnv_matchPair, hce₁, hcb₁]
        refine .matchPair hevp₁ ?_
        simp only [← ClosedVal.val_toExpr_eq] at hsub₁
        rw [hsub₁]; simpa [List.append_assoc] using hevu₁
      · simp only [Expr.substEnv_matchPair, hce₂, hcb₂]
        refine .matchPair hevp₂ ?_
        simp only [← ClosedVal.val_toExpr_eq] at hsub₂
        rw [hsub₂]; simpa [List.append_assoc] using hevu₂
  | @twistI Ψ Δ Γ Ω_A Ω_B e₁ e₂ A B hdisj h₁ h₂ ih₁ ih₂ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨m₂, m₁, η₁₂, η₁₁, η₂₂, η₂₁, rfl, rfl, rfl, hη₂, hη₁⟩
      have hdisj₁ : List.Disjoint (η₁₂.map Prod.fst) (η₁₁.map Prod.fst) := by
        rw [hη₂.dom_eq.1, hη₁.dom_eq.1]; exact hdisj
      have hdisj₂ : List.Disjoint (η₂₂.map Prod.fst) (η₂₁.map Prod.fst) := by
        rw [hη₂.dom_eq.2, hη₁.dom_eq.2]; exact hdisj
      have hρ₂ : BinRecEnvOk sig S Ψ θ₁ η₁₂ ρ :=
        hρ.weaken_ord fun y v hv ↦ by rw [← List.append_assoc]; exact lookup_append_left hv
      have hρ₁ : BinRecEnvOk sig S Ψ θ₁ η₁₁ ρ :=
        hρ.weaken_ord fun y v hv ↦ lookup_weaken_right hdisj₁ hv
      rcases ih₁ hθ hη₁ hρ₁ with ⟨a₁, a₂, heva₁, heva₂, ha⟩
      rcases ih₂ hθ hη₂ hρ₂ with ⟨b₁, b₂, hevb₁, hevb₂, hb⟩
      have hc₁₁ := substEnv_split_right e₁ (a := binRecVals₁ ρ ++ θ₁) (b := η₁₂) (c := η₁₁) hdisj₁
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη₁.dom_eq.1)
      have hc₁₂ := substEnv_split_right e₁ (a := binRecVals₂ ρ ++ θ₂) (b := η₂₂) (c := η₂₁) hdisj₂
        (bin_dom_of_freeVars_subset h₁ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη₁.dom_eq.2)
      have hc₂₁ := substEnv_split_left e₂ (a := binRecVals₁ ρ ++ θ₁) (b := η₁₂) (c := η₁₁)
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 hη₂.dom_eq.1)
      have hc₂₂ := substEnv_split_left e₂ (a := binRecVals₂ ρ ++ θ₂) (b := η₂₂) (c := η₂₁)
        (bin_dom_of_freeVars_subset h₂ (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 hη₂.dom_eq.2)
      refine ⟨ClosedVal.pair a₁ b₁, ClosedVal.pair a₂ b₂, ?_, ?_, ?_⟩
      · simp only [Expr.substEnv_pair, hc₁₁, hc₂₁]; exact .pair heva₁ hevb₁
      · simp only [Expr.substEnv_pair, hc₁₂, hc₂₂]; exact .pair heva₂ hevb₂
      · rw [binLogVal_twist_iff]; exact ⟨m₁, m₂, rfl, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
  | @twistE Ψ Δ Γ Ω_L Ω Ω_R e e' x y A B C hxy hxΓ hxL hxR hxΨ hyΓ hyL hyR hyΨ
      hLO hLR hOR he he' ihe ihe' =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨mLO, mR, η₁LO, η₁R, η₂LO, η₂R, rfl, rfl, rfl, hηLO, hηR⟩
      rcases binLogOrdCtx_append_iff.mp hηLO with
        ⟨mL, mO, η₁L, η₁O, η₂L, η₂O, rfl, rfl, rfl, hηL, hηO⟩
      have hLO₁ : List.Disjoint (η₁L.map Prod.fst) (η₁O.map Prod.fst) := by
        rw [hηL.dom_eq.1, hηO.dom_eq.1]; exact hLO
      have hLO₂ : List.Disjoint (η₂L.map Prod.fst) (η₂O.map Prod.fst) := by
        rw [hηL.dom_eq.2, hηO.dom_eq.2]; exact hLO
      have hOR₁ : List.Disjoint (η₁O.map Prod.fst) (η₁R.map Prod.fst) := by
        rw [hηO.dom_eq.1, hηR.dom_eq.1]; exact hOR
      have hOR₂ : List.Disjoint (η₂O.map Prod.fst) (η₂R.map Prod.fst) := by
        rw [hηO.dom_eq.2, hηR.dom_eq.2]; exact hOR
      have hρO : BinRecEnvOk sig S Ψ θ₁ η₁O ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO₁ hv
      rcases ihe hθ hηO hρO with ⟨vp₁, vp₂, hevp₁, hevp₂, hvp⟩
      rw [binLogVal_twist_iff] at hvp
      rcases hvp with ⟨m₁, m₂, rfl, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      have hη' : BinLogOrdCtx sig S (Ω_L ++ [(y, B), (x, A)] ++ Ω_R) (mL * (m₂ * m₁) * mR)
          (η₁L ++ [(y, b₁), (x, a₁)] ++ η₁R) (η₂L ++ [(y, b₂), (x, a₂)] ++ η₂R) := by
        apply binLogOrdCtx_append_iff.mpr
        refine ⟨mL * (m₂ * m₁), mR, η₁L ++ [(y, b₁), (x, a₁)], η₁R,
          η₂L ++ [(y, b₂), (x, a₂)], η₂R, rfl, rfl, rfl, ?_, hηR⟩
        apply binLogOrdCtx_append_iff.mpr
        refine ⟨mL, m₂ * m₁, η₁L, [(y, b₁), (x, a₁)], η₂L, [(y, b₂), (x, a₂)],
          rfl, rfl, rfl, hηL, ?_⟩
        simpa [mul_one] using BinLogOrdCtx.cons hb (BinLogOrdCtx.cons ha .nil)
      have hxnotθ₁ : x ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hxΓ
      have hynotθ₁ : y ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hyΓ
      have hxnotL₁ : x ∉ η₁L.map Prod.fst := by rw [hηL.dom_eq.1]; exact hxL
      have hynotL₁ : y ∉ η₁L.map Prod.fst := by rw [hηL.dom_eq.1]; exact hyL
      have hxnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hynotρ₁ : y ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hyΨ
      have hxnotθ₂ : x ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hxΓ
      have hynotθ₂ : y ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hyΓ
      have hxnotL₂ : x ∉ η₂L.map Prod.fst := by rw [hηL.dom_eq.2]; exact hxL
      have hynotL₂ : y ∉ η₂L.map Prod.fst := by rw [hηL.dom_eq.2]; exact hyL
      have hxnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hynotρ₂ : y ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hyΨ
      have hρ' : BinRecEnvOk sig S (recBindFromExpr e [x, y] Ψ) θ₁
          (η₁L ++ [(y, b₁), (x, a₁)] ++ η₁R) ρ := by
        refine hρ.bind_smaller (v_e := ClosedVal.pair a₁ b₁) ?_ ?_ ?_
        · intro z hz _
          subst hz
          exact bin_lookup_var_of_eval hLO (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1
            hηL.dom_eq.1 hηO.dom_eq.1 he hevp₁
        · intro w hw u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with hw' | hw'
          · rw [hw'] at hu
            rw [lookup_append_right hxnotθ₁, List.append_assoc, lookup_append_right hxnotL₁] at hu
            have hne : (x == y) = false := beq_false_of_ne hxy
            simp only [List.cons_append, List.lookup, hne, beq_self_eq_true,
              Option.some.injEq] at hu
            subst hu; simp; omega
          · rw [hw'] at hu
            rw [lookup_append_right hynotθ₁, List.append_assoc, lookup_append_right hynotL₁] at hu
            simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hu
            subst hu; simp; omega
        · intro w u hwV hu
          have hwx : w ≠ x := fun h ↦ hxΨ (h ▸ hwV)
          have hwy : w ≠ y := fun h ↦ hyΨ (h ▸ hwV)
          have hnotyx : w ∉ [(y, b₁), (x, a₁)].map Prod.fst := by simp [hwx, hwy]
          apply lookup_weaken_outer hOR₁
          by_cases hwθ : w ∈ θ₁.map Prod.fst
          · rw [lookup_append_of_mem_left hwθ] at hu ⊢; exact hu
          · rw [lookup_append_right hwθ] at hu ⊢
            by_cases hwL : w ∈ η₁L.map Prod.fst
            · rw [List.append_assoc, lookup_append_of_mem_left hwL] at hu
              rw [lookup_append_of_mem_left hwL]; exact hu
            · rw [List.append_assoc, lookup_append_right hwL, lookup_append_right hnotyx] at hu
              rw [lookup_append_right hwL]; exact hu
      rcases ihe' hθ hη' hρ' with ⟨u₁, u₂, hevu₁, hevu₂, hu⟩
      have hce₁ := substEnv_split_mid e (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R)
        hLO₁ (bin_dom_of_freeVars_subset he (by rw [binRecVals₁_dom, hρ.1])
          hθ.dom_eq.1 hηO.dom_eq.1)
      have hce₂ := substEnv_split_mid e (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R)
        hLO₂ (bin_dom_of_freeVars_subset he (by rw [binRecVals₂_dom, hρ.1])
          hθ.dom_eq.2 hηO.dom_eq.2)
      have hsub₁ := subst_pair_substEnv_insert e' (xs := binRecVals₁ ρ ++ θ₁ ++ η₁L) (ys := η₁R)
        (x := x) (y := y) (v₁ := a₁) (v₂ := b₁) hxy
        (by simp [hxnotρ₁, hxnotθ₁, hxnotL₁]) (by simp [hynotρ₁, hynotθ₁, hynotL₁])
      have hsub₂ := subst_pair_substEnv_insert e' (xs := binRecVals₂ ρ ++ θ₂ ++ η₂L) (ys := η₂R)
        (x := x) (y := y) (v₁ := a₂) (v₂ := b₂) hxy
        (by simp [hxnotρ₂, hxnotθ₂, hxnotL₂]) (by simp [hynotρ₂, hynotθ₂, hynotL₂])
      have hswap_gen : ∀ (pre post : List (Var × ClosedVal)) (va vb : ClosedVal),
          e'.substEnv (envOfList (pre ++ [(x, va), (y, vb)] ++ post)) =
          e'.substEnv (envOfList (pre ++ [(y, vb), (x, va)] ++ post)) := by
        intro pre post va vb
        apply e'.substEnv_congr
        intro z _
        simp only [envOfList_eq_lookup, List.append_assoc]
        by_cases ha' : z ∈ pre.map Prod.fst
        · rw [lookup_append_of_mem_left ha', lookup_append_of_mem_left ha']
        · rw [lookup_append_right ha', lookup_append_right ha']
          by_cases hzx : z = x
          · subst hzx; have hne : (z == y) = false := beq_false_of_ne hxy; simp [List.lookup, hne]
          · by_cases hzy : z = y
            · subst hzy
              have hne : (z == x) = false := beq_false_of_ne hzx
              simp [List.lookup, hne]
            · have hbx : (z == x) = false := beq_false_of_ne hzx
              have hby : (z == y) = false := beq_false_of_ne hzy
              simp [List.lookup, hbx, hby]
      have hfv_body : ∀ z ∈ e'.freeVars, (z == x || z == y) = false →
          z ∈ recFns Ψ ∨ z ∈ ctxDom Γ ∨ z ∈ ctxDom Ω_L ∨ z ∈ ctxDom Ω_R := by
        intro z hz hp
        have hne : z ≠ x ∧ z ≠ y := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp; exact hp
        have hmem := he'.freeVars_subset z hz
        rw [recFns_recBindFromExpr] at hmem
        rcases hmem with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · simp only [ctxDom_append, List.mem_append] at h2
          rcases h2 with (h2L | h2mid) | h2R
          · exact Or.inr (Or.inr (Or.inl h2L))
          · simp only [ctxDom_cons, ctxDom_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h2mid
            rcases h2mid with h2y | h2x
            · exact False.elim (hne.2 h2y)
            · exact False.elim (hne.1 h2x)
          · exact Or.inr (Or.inr (Or.inr h2R))
        · exact Or.inl h3
      have hcb₁ := substEnv_drop_mid_filter e' (fun z ↦ z == x || z == y)
        (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R) hOR₁ (by
          intro z hz hp
          simp only [List.map_append, List.mem_append, binRecVals₁_dom, hρ.1,
            hθ.dom_eq.1, hηL.dom_eq.1, hηR.dom_eq.1]
          rcases hfv_body z hz hp with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4))
      have hcb₂ := substEnv_drop_mid_filter e' (fun z ↦ z == x || z == y)
        (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R) hOR₂ (by
          intro z hz hp
          simp only [List.map_append, List.mem_append, binRecVals₂_dom, hρ.1,
            hθ.dom_eq.2, hηL.dom_eq.2, hηR.dom_eq.2]
          rcases hfv_body z hz hp with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4))
      refine ⟨u₁, u₂, ?_, ?_, hu⟩
      · simp only [Expr.substEnv_matchPair, hce₁, hcb₁]
        refine .matchPair hevp₁ ?_
        simp only [← ClosedVal.val_toExpr_eq] at hsub₁
        rw [hsub₁, hswap_gen (binRecVals₁ ρ ++ θ₁ ++ η₁L) η₁R a₁ b₁]
        simpa [List.append_assoc] using hevu₁
      · simp only [Expr.substEnv_matchPair, hce₂, hcb₂]
        refine .matchPair hevp₂ ?_
        simp only [← ClosedVal.val_toExpr_eq] at hsub₂
        rw [hsub₂, hswap_gen (binRecVals₂ ρ ++ θ₂ ++ η₂L) η₂R a₂ b₂]
        simpa [List.append_assoc] using hevu₂
  | unitI =>
      intro S m θ₁ θ₂ η₁ η₂ ρ _ hη _
      cases hη
      refine ⟨ClosedVal.unit, ClosedVal.unit, .unit, .unit, ?_⟩
      rw [binLogVal_unit_iff]; exact ⟨rfl, rfl, rfl⟩
  | @unitE Ψ Δ Γ Ω_L Ω Ω_R e e' C hLO hLR hOR he he' ihe ihe' =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨mLO, mR, η₁LO, η₁R, η₂LO, η₂R, rfl, rfl, rfl, hηLO, hηR⟩
      rcases binLogOrdCtx_append_iff.mp hηLO with
        ⟨mL, mO, η₁L, η₁O, η₂L, η₂O, rfl, rfl, rfl, hηL, hηO⟩
      have hLO₁ : List.Disjoint (η₁L.map Prod.fst) (η₁O.map Prod.fst) := by
        rw [hηL.dom_eq.1, hηO.dom_eq.1]; exact hLO
      have hLO₂ : List.Disjoint (η₂L.map Prod.fst) (η₂O.map Prod.fst) := by
        rw [hηL.dom_eq.2, hηO.dom_eq.2]; exact hLO
      have hOR₁ : List.Disjoint (η₁O.map Prod.fst) (η₁R.map Prod.fst) := by
        rw [hηO.dom_eq.1, hηR.dom_eq.1]; exact hOR
      have hOR₂ : List.Disjoint (η₂O.map Prod.fst) (η₂R.map Prod.fst) := by
        rw [hηO.dom_eq.2, hηR.dom_eq.2]; exact hOR
      have hρO : BinRecEnvOk sig S Ψ θ₁ η₁O ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO₁ hv
      rcases ihe hθ hηO hρO with ⟨vu₁, vu₂, hevu₁, hevu₂, hvu⟩
      rw [binLogVal_unit_iff] at hvu
      rcases hvu with ⟨rfl, hval₁, hval₂⟩
      rw [hval₁] at hevu₁
      rw [hval₂] at hevu₂
      have hη' : BinLogOrdCtx sig S (Ω_L ++ Ω_R) (mL * 1 * mR) (η₁L ++ η₁R) (η₂L ++ η₂R) := by
        rw [mul_one]
        exact binLogOrdCtx_append_iff.mpr ⟨mL, mR, η₁L, η₁R, η₂L, η₂R, rfl, rfl, rfl, hηL, hηR⟩
      have hρ' : BinRecEnvOk sig S Ψ θ₁ (η₁L ++ η₁R) ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_outer hOR₁ hv
      rcases ihe' hθ hη' hρ' with ⟨u₁, u₂, hevu₁', hevu₂', hu⟩
      have hce₁ := substEnv_split_mid e (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R)
        hLO₁ (bin_dom_of_freeVars_subset he (by rw [binRecVals₁_dom, hρ.1])
          hθ.dom_eq.1 hηO.dom_eq.1)
      have hce₂ := substEnv_split_mid e (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R)
        hLO₂ (bin_dom_of_freeVars_subset he (by rw [binRecVals₂_dom, hρ.1])
          hθ.dom_eq.2 hηO.dom_eq.2)
      have hce'₁ := substEnv_drop_mid_filter e' (fun _ ↦ false)
        (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R) hOR₁ (by
          intro z hz _
          have hmem := bin_dom_of_freeVars_subset he' (by rw [binRecVals₁_dom, hρ.1])
            hθ.dom_eq.1 hη'.dom_eq.1 z hz
          simp only [List.map_append, List.mem_append] at hmem ⊢
          rcases hmem with h1 | (h2 | h3)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3))
      have hce'₂ := substEnv_drop_mid_filter e' (fun _ ↦ false)
        (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R) hOR₂ (by
          intro z hz _
          have hmem := bin_dom_of_freeVars_subset he' (by rw [binRecVals₂_dom, hρ.1])
            hθ.dom_eq.2 hη'.dom_eq.2 z hz
          simp only [List.map_append, List.mem_append] at hmem ⊢
          rcases hmem with h1 | (h2 | h3)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3))
      simp only [Bool.false_eq_true, ↓reduceIte] at hce'₁ hce'₂
      refine ⟨u₁, u₂, ?_, ?_, hu⟩
      · simp only [Expr.substEnv_matchUnit, hce₁, hce'₁]
        exact .matchUnit hevu₁ (by simpa [List.append_assoc] using hevu₁')
      · simp only [Expr.substEnv_matchUnit, hce₂, hce'₂]
        exact .matchUnit hevu₂ (by simpa [List.append_assoc] using hevu₂')
  | @sumI Ψ Δ Γ Ω k e tyBs A_k hlook _ ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases ih hθ hη hρ with ⟨v₁, v₂, hev₁, hev₂, hv⟩
      refine ⟨ClosedVal.inj k v₁, ClosedVal.inj k v₂, .inj hev₁, .inj hev₂, ?_⟩
      rw [binLogVal_sum_iff]
      exact ⟨k, v₁, v₂, A_k, rfl, rfl, hlook, hv⟩
  | @sumE Ψ Δ Γ Ω_L Ω Ω_R e tyBs bs C hLO hLR hOR hnod hsub hbr he hbrder ihe ihbr =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_append_iff.mp hη with
        ⟨mLO, mR, η₁LO, η₁R, η₂LO, η₂R, rfl, rfl, rfl, hηLO, hηR⟩
      rcases binLogOrdCtx_append_iff.mp hηLO with
        ⟨mL, mO, η₁L, η₁O, η₂L, η₂O, rfl, rfl, rfl, hηL, hηO⟩
      have hLO₁ : List.Disjoint (η₁L.map Prod.fst) (η₁O.map Prod.fst) := by
        rw [hηL.dom_eq.1, hηO.dom_eq.1]; exact hLO
      have hLO₂ : List.Disjoint (η₂L.map Prod.fst) (η₂O.map Prod.fst) := by
        rw [hηL.dom_eq.2, hηO.dom_eq.2]; exact hLO
      have hOR₁ : List.Disjoint (η₁O.map Prod.fst) (η₁R.map Prod.fst) := by
        rw [hηO.dom_eq.1, hηR.dom_eq.1]; exact hOR
      have hOR₂ : List.Disjoint (η₂O.map Prod.fst) (η₂R.map Prod.fst) := by
        rw [hηO.dom_eq.2, hηR.dom_eq.2]; exact hOR
      have hρO : BinRecEnvOk sig S Ψ θ₁ η₁O ρ :=
        hρ.weaken_ord fun w v hv ↦ lookup_weaken_mid hLO₁ hv
      rcases ihe hθ hηO hρO with ⟨vi₁, vi₂, hevi₁, hevi₂, hvi⟩
      rw [binLogVal_sum_iff] at hvi
      rcases hvi with ⟨l, vl₁, vl₂, A_l, rfl, rfl, htylook, hvl⟩
      rcases hbr l A_l htylook with ⟨x_l, e_l, hbslook, hxΓ, hxL, hxR, hxΨ⟩
      have hη' : BinLogOrdCtx sig S (Ω_L ++ [(x_l, A_l)] ++ Ω_R) (mL * mO * mR)
          (η₁L ++ [(x_l, vl₁)] ++ η₁R) (η₂L ++ [(x_l, vl₂)] ++ η₂R) := by
        apply binLogOrdCtx_append_iff.mpr
        refine ⟨mL * mO, mR, η₁L ++ [(x_l, vl₁)], η₁R, η₂L ++ [(x_l, vl₂)], η₂R,
          rfl, rfl, rfl, ?_, hηR⟩
        exact binLogOrdCtx_append_iff.mpr ⟨mL, mO, η₁L, [(x_l, vl₁)], η₂L, [(x_l, vl₂)],
          rfl, rfl, rfl, hηL, binLogOrdCtx_singleton_iff.mpr ⟨vl₁, vl₂, rfl, rfl, hvl⟩⟩
      have hxnotθ₁ : x_l ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hxΓ
      have hxnotL₁ : x_l ∉ η₁L.map Prod.fst := by rw [hηL.dom_eq.1]; exact hxL
      have hxnotρ₁ : x_l ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hxnotθ₂ : x_l ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hxΓ
      have hxnotL₂ : x_l ∉ η₂L.map Prod.fst := by rw [hηL.dom_eq.2]; exact hxL
      have hxnotρ₂ : x_l ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hρ' : BinRecEnvOk sig S (recBindFromExpr e [x_l] Ψ) θ₁
          (η₁L ++ [(x_l, vl₁)] ++ η₁R) ρ := by
        refine hρ.bind_smaller (v_e := ClosedVal.inj l vl₁) ?_ ?_ ?_
        · intro z hz _
          subst hz
          exact bin_lookup_var_of_eval hLO (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1
            hηL.dom_eq.1 hηO.dom_eq.1 he hevi₁
        · intro w hw u hu
          simp only [List.mem_singleton] at hw
          rw [hw] at hu
          rw [lookup_append_right hxnotθ₁, List.append_assoc, lookup_append_right hxnotL₁] at hu
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hu
          subst hu; simp
        · intro w u hwV hu
          have hwx : w ≠ x_l := fun h ↦ hxΨ (h ▸ hwV)
          apply lookup_weaken_outer hOR₁
          by_cases hwθ : w ∈ θ₁.map Prod.fst
          · rw [lookup_append_of_mem_left hwθ] at hu ⊢; exact hu
          · rw [lookup_append_right hwθ] at hu ⊢
            by_cases hwL : w ∈ η₁L.map Prod.fst
            · rw [List.append_assoc, lookup_append_of_mem_left hwL] at hu
              rw [lookup_append_of_mem_left hwL]; exact hu
            · rw [List.append_assoc, lookup_append_right hwL,
                lookup_append_right (by simp [hwx])] at hu
              rw [lookup_append_right hwL]; exact hu
      rcases ihbr l A_l x_l e_l htylook hbslook hθ hη' hρ' with ⟨u₁, u₂, hevu₁, hevu₂, hu⟩
      have hce₁ := substEnv_split_mid e (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R)
        hLO₁ (bin_dom_of_freeVars_subset he (by rw [binRecVals₁_dom, hρ.1])
          hθ.dom_eq.1 hηO.dom_eq.1)
      have hce₂ := substEnv_split_mid e (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R)
        hLO₂ (bin_dom_of_freeVars_subset he (by rw [binRecVals₂_dom, hρ.1])
          hθ.dom_eq.2 hηO.dom_eq.2)
      have hsub₁ := subst_substEnv_insert e_l (xs := binRecVals₁ ρ ++ θ₁ ++ η₁L) (ys := η₁R)
        (x := x_l) (w := vl₁) (by simp [hxnotρ₁, hxnotθ₁, hxnotL₁])
      have hsub₂ := subst_substEnv_insert e_l (xs := binRecVals₂ ρ ++ θ₂ ++ η₂L) (ys := η₂R)
        (x := x_l) (w := vl₂) (by simp [hxnotρ₂, hxnotθ₂, hxnotL₂])
      have hfv_el : ∀ z ∈ e_l.freeVars, (z == x_l) = false →
          z ∈ recFns Ψ ∨ z ∈ ctxDom Γ ∨ z ∈ ctxDom Ω_L ∨ z ∈ ctxDom Ω_R := by
        intro z hz hp
        have hzx : z ≠ x_l := beq_eq_false_iff_ne.mp hp
        have hmem := (hbrder l A_l x_l e_l htylook hbslook).freeVars_subset z hz
        rw [recFns_recBindFromExpr] at hmem
        rcases hmem with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · simp only [ctxDom_append, List.mem_append] at h2
          rcases h2 with (h2L | h2mid) | h2R
          · exact Or.inr (Or.inr (Or.inl h2L))
          · simp only [ctxDom_cons, ctxDom_nil, List.mem_cons, List.not_mem_nil, or_false] at h2mid
            exact False.elim (hzx h2mid)
          · exact Or.inr (Or.inr (Or.inr h2R))
        · exact Or.inl h3
      have hcel₁ := substEnv_drop_mid_filter e_l (fun z ↦ z == x_l)
        (a := binRecVals₁ ρ ++ θ₁) (b := η₁L) (c := η₁O) (d := η₁R) hOR₁ (by
          intro z hz hp
          simp only [List.map_append, List.mem_append, binRecVals₁_dom, hρ.1,
            hθ.dom_eq.1, hηL.dom_eq.1, hηR.dom_eq.1]
          rcases hfv_el z hz hp with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4))
      have hcel₂ := substEnv_drop_mid_filter e_l (fun z ↦ z == x_l)
        (a := binRecVals₂ ρ ++ θ₂) (b := η₂L) (c := η₂O) (d := η₂R) hOR₂ (by
          intro z hz hp
          simp only [List.map_append, List.mem_append, binRecVals₂_dom, hρ.1,
            hθ.dom_eq.2, hηL.dom_eq.2, hηR.dom_eq.2]
          rcases hfv_el z hz hp with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4))
      have hbs₁ :
          (Expr.substEnvBranches bs (envOfList (binRecVals₁ ρ ++ θ₁ ++ (η₁L ++ η₁O ++ η₁R)))).lookup
            l = some (x_l, e_l.substEnv fun z ↦ if z == x_l then none else
              envOfList (binRecVals₁ ρ ++ θ₁ ++ (η₁L ++ η₁O ++ η₁R)) z) := by
        rw [Expr.substEnvBranches_eq_map,
          lookup_map_snd (fun p : Var × Expr ↦ (p.1, p.2.substEnv fun z ↦
            if z == p.1 then none else
              envOfList (binRecVals₁ ρ ++ θ₁ ++ (η₁L ++ η₁O ++ η₁R)) z)), hbslook]; rfl
      have hbs₂ :
          (Expr.substEnvBranches bs (envOfList (binRecVals₂ ρ ++ θ₂ ++ (η₂L ++ η₂O ++ η₂R)))).lookup
            l = some (x_l, e_l.substEnv fun z ↦ if z == x_l then none else
              envOfList (binRecVals₂ ρ ++ θ₂ ++ (η₂L ++ η₂O ++ η₂R)) z) := by
        rw [Expr.substEnvBranches_eq_map,
          lookup_map_snd (fun p : Var × Expr ↦ (p.1, p.2.substEnv fun z ↦
            if z == p.1 then none else
              envOfList (binRecVals₂ ρ ++ θ₂ ++ (η₂L ++ η₂O ++ η₂R)) z)), hbslook]; rfl
      refine ⟨u₁, u₂, ?_, ?_, hu⟩
      · simp only [Expr.substEnv_matchSum]
        refine .matchSum (hce₁ ▸ hevi₁) hbs₁ ?_
        simp only [← ClosedVal.val_toExpr_eq] at hsub₁
        rw [hcel₁, hsub₁]; simpa [List.append_assoc] using hevu₁
      · simp only [Expr.substEnv_matchSum]
        refine .matchSum (hce₂ ▸ hevi₂) hbs₂ ?_
        simp only [← ClosedVal.val_toExpr_eq] at hsub₂
        rw [hcel₂, hsub₂]; simpa [List.append_assoc] using hevu₂
  | @allI Ψ Δ Γ Ω e A hbody ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases ih (S := binTyEnvCons (fun _ _ _ ↦ False) S) hθ.shift hη.shift hρ.shift with
        ⟨v₁, v₂, hev₁, hev₂, _⟩
      refine ⟨v₁, v₂, hev₁, hev₂, ?_⟩
      rw [binLogVal_all_iff]
      intro R
      rcases ih (S := binTyEnvCons R S) hθ.shift hη.shift hρ.shift with
        ⟨v₁', v₂', hev₁', hev₂', hv'⟩
      have heq₁ : v₁ = v₁' := ClosedVal.ext (hev₁.deterministic hev₁')
      have heq₂ : v₂ = v₂' := ClosedVal.ext (hev₂.deterministic hev₂')
      subst heq₁; subst heq₂
      exact hv'
  | @allE Ψ Δ Γ Ω e A B hbody _ ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases ih hθ hη hρ with ⟨v₁, v₂, hev₁, hev₂, hv⟩
      rw [binLogVal_all_iff] at hv
      exact ⟨v₁, v₂, hev₁, hev₂,
        (binCompositionality B A S m v₁ v₂).mp (hv (fun k w₁ w₂ ↦ BinLogVal sig B S k w₁ w₂))⟩
  | @conv Ψ Δ Γ Ω e A B _ heq ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      exact (heq.binLogExpr_iff S m _ _).mp (ih hθ hη hρ)
  | @convOrd Ψ Δ Γ Ω₁ Ω₂ e C _ heq ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      exact ih hθ (hη.conv (bin_ctxEquiv_symm heq)) hρ
  | @convUnr Ψ Δ Γ₁ Γ₂ Ω e C _ heq ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      exact ih (hθ.conv (bin_ctxEquiv_symm heq)) hη hρ
  | @fix Ψ Δ Γ f x body A B hfx hfΓ hfΨ hxΓ hxΨ hbody ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      cases hη
      have hxnotρ₁ : x ∉ (binRecVals₁ ρ).map Prod.fst := by
        rw [binRecVals₁_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hxnotρ₂ : x ∉ (binRecVals₂ ρ).map Prod.fst := by
        rw [binRecVals₂_dom, hρ.1]; exact bin_not_mem_recFns_of_not_mem_recVars hxΨ
      have hxnotθ₁ : x ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hxΓ
      have hxnotθ₂ : x ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hxΓ
      have hcl₁ : ((Expr.fix f x body).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ []))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.fix hfx hfΓ hfΨ hxΓ hxΨ hbody) (by rw [binRecVals₁_dom, hρ.1]) hθ.dom_eq.1 rfl)
      have hcl₂ : ((Expr.fix f x body).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ []))).IsClosed :=
        isClosed_substEnv_envOfList _ (bin_dom_of_freeVars_subset
          (.fix hfx hfΓ hfΨ hxΓ hxΨ hbody) (by rw [binRecVals₂_dom, hρ.1]) hθ.dom_eq.2 rfl)
      let fixB₁ := body.substEnv fun z ↦ if z == f || z == x then none else
        envOfList (binRecVals₁ ρ ++ θ₁) z
      let fixB₂ := body.substEnv fun z ↦ if z == f || z == x then none else
        envOfList (binRecVals₂ ρ ++ θ₂) z
      let fv₁ : ClosedVal := ⟨.fix f x fixB₁, by
        simpa [fixB₁, List.append_nil] using hcl₁⟩
      let fv₂ : ClosedVal := ⟨.fix f x fixB₂, by
        simpa [fixB₂, List.append_nil] using hcl₂⟩
      have hev₁ : Eval ((Expr.fix f x body).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ [])))
          fv₁.val := by
        simpa [fv₁, fixB₁, List.append_nil] using Eval.fix f x fixB₁
      have hev₂ : Eval ((Expr.fix f x body).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ [])))
          fv₂.val := by
        simpa [fv₂, fixB₂, List.append_nil] using Eval.fix f x fixB₂
      refine ⟨fv₁, fv₂, hev₁, hev₂, ?_⟩
      rw [binLogVal_rarrow_iff]
      intro k w₁ w₂ hw
      rw [one_mul]
      suffices ∀ (n : ℕ) (v₁ v₂ : ClosedVal) (kv : M), v₁.size ≤ n → BinLogVal sig A S kv v₁ v₂ →
          BinLogExpr sig B S kv (.app fv₁.toExpr v₁.toExpr) (.app fv₂.toExpr v₂.toExpr) from
        this w₁.size w₁ w₂ k (Nat.le_refl _) hw
      intro n
      induction n with
      | zero =>
          intro v₁ _ _ hv₁
          have hpos : 0 < v₁.size := by
            rcases v₁ with ⟨val, _⟩
            cases val <;> simp <;> omega
          omega
      | succ n ihn =>
          intro v₁ v₂ kv hvn hvA
          let ρ' : BinRecValEnv := (f, fv₁, fv₂, v₁.size) :: ρ
          have hη' : BinLogOrdCtx sig S [(x, A)] kv [(x, v₁)] [(x, v₂)] :=
            binLogOrdCtx_singleton_iff.mpr ⟨v₁, v₂, rfl, rfl, hvA⟩
          have hρ' : BinRecEnvOk sig S (⟨f, A, B, [x], []⟩ :: Ψ) θ₁ [(x, v₁)] ρ' := by
            refine ⟨by simp [ρ', hρ.1], ?_⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hrtail
            · refine ⟨fv₁, fv₂, v₁.size, by simp [ρ', List.lookup], ?_, ?_, ?_⟩
              · intro w₁' w₂' k' hw' hw'A
                exact ihn w₁' w₂' k' (by omega) hw'A
              · intro y hy u hu
                simp only [List.mem_singleton] at hy
                subst hy
                rw [lookup_append_right hxnotθ₁] at hu
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hu
                subst hu; exact Nat.le_refl _
              · intro y hy; cases hy
            · rcases hρ.2 r hrtail with ⟨fv₁', fv₂', n', hlook', hih', hroots', hsmall'⟩
              have hne : r.fn ≠ f := by
                intro heq
                exact hfΨ (List.mem_flatMap.mpr ⟨r, hrtail, by simp [heq]⟩)
              have hbeq : (r.fn == f) = false := beq_false_of_ne hne
              refine ⟨fv₁', fv₂', n', by simp [ρ', List.lookup, hbeq, hlook'], hih', ?_, ?_⟩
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
          rcases ih hθ hη' hρ' with ⟨u₁, u₂, hevu₁, hevu₂, hu⟩
          have hsub₁ := subst_pair_substEnv_insert body (xs := []) (ys := binRecVals₁ ρ ++ θ₁)
            (x := f) (y := x) (v₁ := fv₁) (v₂ := v₁) hfx (by simp) (by simp)
          have hsub₂ := subst_pair_substEnv_insert body (xs := []) (ys := binRecVals₂ ρ ++ θ₂)
            (x := f) (y := x) (v₁ := fv₂) (v₂ := v₂) hfx (by simp) (by simp)
          have hcongr_gen : ∀ (rs θ : List (Var × ClosedVal)) (fv v : ClosedVal),
              x ∉ rs.map Prod.fst → x ∉ θ.map Prod.fst →
              body.substEnv (envOfList ([(f, fv), (x, v)] ++ (rs ++ θ))) =
              body.substEnv (envOfList (((f, fv) :: rs) ++ θ ++ [(x, v)])) := by
            intro rs θ fv v hxrs hxθ
            apply body.substEnv_congr
            intro z _
            simp only [envOfList_eq_lookup, List.cons_append]
            by_cases hzf : z = f
            · subst hzf; simp [List.lookup]
            · have hbf : (z == f) = false := beq_false_of_ne hzf
              simp only [List.lookup, hbf]
              by_cases hzx : z = x
              · subst hzx
                simp only [beq_self_eq_true, List.append_assoc]
                rw [lookup_append_right hxrs, lookup_append_right hxθ]
                simp [List.lookup]
              · have hbx : (z == x) = false := beq_false_of_ne hzx
                simp only [hbx]
                rw [lookup_append_of_not_mem_right (xs := rs ++ θ) (ys := [(x, v)])
                  (by simp [hzx])]
                rfl
          simp only [List.nil_append] at hsub₁ hsub₂
          have hcb₁ : body.substEnv (envOfList ([(f, fv₁), (x, v₁)] ++ (binRecVals₁ ρ ++ θ₁))) =
              body.substEnv (envOfList (binRecVals₁ ρ' ++ θ₁ ++ [(x, v₁)])) :=
            hcongr_gen (binRecVals₁ ρ) θ₁ fv₁ v₁ hxnotρ₁ hxnotθ₁
          have hcb₂ : body.substEnv (envOfList ([(f, fv₂), (x, v₂)] ++ (binRecVals₂ ρ ++ θ₂))) =
              body.substEnv (envOfList (binRecVals₂ ρ' ++ θ₂ ++ [(x, v₂)])) :=
            hcongr_gen (binRecVals₂ ρ) θ₂ fv₂ v₂ hxnotρ₂ hxnotθ₂
          rw [← hcb₁, ← hsub₁] at hevu₁
          rw [← hcb₂, ← hsub₂] at hevu₂
          exact ⟨u₁, u₂,
            Eval.app_fix_of_subst (by simpa [fv₁, fixB₁, ClosedVal.val_toExpr_eq] using hevu₁),
            Eval.app_fix_of_subst (by simpa [fv₂, fixB₂, ClosedVal.val_toExpr_eq] using hevu₂), hu⟩
  | @recCall Ψ Δ Γ r y hr hysm hfnΓ hyΓ hyΨ =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases binLogOrdCtx_singleton_iff.mp hη with ⟨w₁, w₂, rfl, rfl, hw⟩
      rcases hρ.2 r hr with ⟨fv₁, fv₂, n, hlook, hih, _, hsmall⟩
      have hynotθ₁ : y ∉ θ₁.map Prod.fst := by rw [hθ.dom_eq.1]; exact hyΓ
      have hynotρ₁ : y ∉ (binRecVals₁ ρ).map Prod.fst := by rw [binRecVals₁_dom, hρ.1]; exact hyΨ
      have hynotθ₂ : y ∉ θ₂.map Prod.fst := by rw [hθ.dom_eq.2]; exact hyΓ
      have hynotρ₂ : y ∉ (binRecVals₂ ρ).map Prod.fst := by rw [binRecVals₂_dom, hρ.1]; exact hyΨ
      have hwsize : w₁.size < n := by
        apply hsmall y hysm w₁
        rw [lookup_append_right hynotθ₁]; simp [List.lookup]
      have hlook_pair := lookup_binRecVals hlook
      have hsub_fn₁ : (Expr.var r.fn).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ [(y, w₁)])) =
          fv₁.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_left hlook_pair.1]; rfl
      have hsub_fn₂ : (Expr.var r.fn).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ [(y, w₂)])) =
          fv₂.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_left hlook_pair.2]; rfl
      have hsub_y₁ : (Expr.var y).substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ [(y, w₁)])) =
          w₁.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_right hynotρ₁, lookup_append_right hynotθ₁]; simp [List.lookup]
      have hsub_y₂ : (Expr.var y).substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ [(y, w₂)])) =
          w₂.toExpr := by
        simp only [Expr.substEnv_var, envOfList_eq_lookup, List.append_assoc]
        rw [lookup_append_right hynotρ₂, lookup_append_right hynotθ₂]; simp [List.lookup]
      have happ₁ : (Expr.app (.var r.fn) (.var y)).substEnv
            (envOfList (binRecVals₁ ρ ++ θ₁ ++ [(y, w₁)])) = .app fv₁.toExpr w₁.toExpr := by
        change ((Expr.var r.fn).substEnv _).app ((Expr.var y).substEnv _) = _
        rw [hsub_fn₁, hsub_y₁]
      have happ₂ : (Expr.app (.var r.fn) (.var y)).substEnv
            (envOfList (binRecVals₂ ρ ++ θ₂ ++ [(y, w₂)])) = .app fv₂.toExpr w₂.toExpr := by
        change ((Expr.var r.fn).substEnv _).app ((Expr.var y).substEnv _) = _
        rw [hsub_fn₂, hsub_y₂]
      rw [happ₁, happ₂]
      exact hih w₁ w₂ m hwsize hw
  | @exchange Ψ Δ Γ Ω_L Ω_R x y A B C e hmode hxy _ ih =>
      intro S m θ₁ θ₂ η₁ η₂ ρ hθ hη hρ
      rcases hη.exchange_of_comm (hcomm hmode) hxy with ⟨η₁', η₂', hlook₁, hlook₂, hη'⟩
      have hρ' : BinRecEnvOk sig S Ψ θ₁ η₁' ρ := by
        refine hρ.weaken_ord fun z v hv ↦ ?_
        by_cases hθz : z ∈ θ₁.map Prod.fst
        · rw [lookup_append_of_mem_left hθz] at hv ⊢; exact hv
        · rw [lookup_append_right hθz] at hv ⊢; rw [hlook₁] at hv; exact hv
      have hc₁ : e.substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁)) =
          e.substEnv (envOfList (binRecVals₁ ρ ++ θ₁ ++ η₁')) := by
        apply e.substEnv_congr; intro z _; simp only [envOfList_eq_lookup]
        by_cases ha : z ∈ (binRecVals₁ ρ ++ θ₁).map Prod.fst
        · rw [lookup_append_of_mem_left ha, lookup_append_of_mem_left ha]
        · rw [lookup_append_right ha, lookup_append_right ha, hlook₁]
      have hc₂ : e.substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂)) =
          e.substEnv (envOfList (binRecVals₂ ρ ++ θ₂ ++ η₂')) := by
        apply e.substEnv_congr; intro z _; simp only [envOfList_eq_lookup]
        by_cases ha : z ∈ (binRecVals₂ ρ ++ θ₂).map Prod.fst
        · rw [lookup_append_of_mem_left ha, lookup_append_of_mem_left ha]
        · rw [lookup_append_right ha, lookup_append_right ha, hlook₂]
      rw [hc₁, hc₂]
      exact ih hθ hη' hρ'

/-- **Binary Fundamental Theorem (ordered calculus)**: every well-typed term in the extended
ordered calculus is related to itself in the binary logical relation for any monoid `M`. -/
public theorem bin_fundamental_ordered {sig : Sig} {M : Type*} [Monoid M]
    {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (hder : HasType .ordered sig Δ Γ Ω e A)
    {S : BinTyEnv M} {m : M} {θ₁ θ₂ η₁ η₂ : List (Var × ClosedVal)}
    (hθ : BinLogUnrCtx sig S Γ θ₁ θ₂) (hη : BinLogOrdCtx sig S Ω m η₁ η₂) :
    BinLogExpr sig A S m (e.substEnv (envOfList (θ₁ ++ η₁)))
      (e.substEnv (envOfList (θ₂ ++ η₂))) := by
  have h := bin_fundamental_hasTypeRec (M := M) (by intro hc; cases hc) hder hθ hη
    (ρ := []) ⟨rfl, by intro _ hr; cases hr⟩
  simpa [binRecVals₁, binRecVals₂] using h

/-- **Binary Fundamental Theorem (linear calculus)**: every well-typed term in the linear calculus
is related to itself in the binary logical relation for any commutative monoid `M`. -/
public theorem bin_fundamental_linear {sig : Sig} {M : Type*} [CommMonoid M]
    {Δ : ℕ} {Γ Ω : Ctx} {e : Expr} {A : Ty}
    (hder : HasType .linear sig Δ Γ Ω e A)
    {S : BinTyEnv M} {m : M} {θ₁ θ₂ η₁ η₂ : List (Var × ClosedVal)}
    (hθ : BinLogUnrCtx sig S Γ θ₁ θ₂) (hη : BinLogOrdCtx sig S Ω m η₁ η₂) :
    BinLogExpr sig A S m (e.substEnv (envOfList (θ₁ ++ η₁)))
      (e.substEnv (envOfList (θ₂ ++ η₂))) := by
  have h := bin_fundamental_hasTypeRec (M := M) (fun _ ↦ mul_comm) hder hθ hη
    (ρ := []) ⟨rfl, by intro _ hr; cases hr⟩
  simpa [binRecVals₁, binRecVals₂] using h

/-- Closed-term binary Fundamental Theorem for the ordered calculus. -/
public theorem bin_fundamental_ordered_closed {sig : Sig} {M : Type*} [Monoid M]
    {e : Expr} {A : Ty} (hder : HasType .ordered sig 0 [] [] e A) :
    BinLogExpr sig A (emptyBinTyEnv M) 1 e e := by
  have h := bin_fundamental_ordered (M := M) hder (S := emptyBinTyEnv M) .nil .nil
  have henv : envOfList [] = (fun _ ↦ none) := rfl
  simpa [henv, Expr.substEnv_empty] using h

/-- Closed-term binary Fundamental Theorem for the linear calculus. -/
public theorem bin_fundamental_linear_closed {sig : Sig} {M : Type*} [CommMonoid M]
    {e : Expr} {A : Ty} (hder : HasType .linear sig 0 [] [] e A) :
    BinLogExpr sig A (emptyBinTyEnv M) 1 e e := by
  have h := bin_fundamental_linear (M := M) hder (S := emptyBinTyEnv M) .nil .nil
  have henv : envOfList [] = (fun _ ↦ none) := rfl
  simpa [henv, Expr.substEnv_empty] using h

end

end Papers.arxiv_2503_03153
