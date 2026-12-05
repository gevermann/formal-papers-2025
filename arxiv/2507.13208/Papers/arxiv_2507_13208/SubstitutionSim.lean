module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.FuzzySimilarity

/-!
# Substitution Commutation with Eta-Long Beta-Normalization

This module proves that $\eta$-long $\beta$-normalization commutes with well-typed substitutions
(`etaLongBetaNorm_subst_etaLongBetaNorm`) and that capture-avoiding substitution preserves
$\alpha\beta\eta$-equivalence (`etaLongBetaNorm_subst_congr`).

## Main declarations

- `etaLongBetaNorm_subst_etaLongBetaNorm`: normalizing before or after applying a well-typed
  substitution yields the exact same $\eta$-long $\beta$-normal form.
- `etaLongBetaNorm_subst_congr`: substitution preserves $\alpha\beta\eta$-equivalence.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2: $\alpha\beta\eta$-congruence and normalization under
  well-typed substitutions.

## Formalization notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section SubstitutionNormalization

variable {B : Type u} {F : Type v} {V : Type w}

/-! ### Parameterized Semantic Evaluation (`evalWith`) -/

private inductive EvalWithRel {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X)) :
    {Γ : List (SimpleType B)} → (t : Term B F V) → {τ : SimpleType B} →
    SemEnv B F V Γ → Sem B F V τ → Prop
  | bvar {Γ i τ} (hi : Γ[i]? = some τ) (ρ : SemEnv B F V Γ) :
      EvalWithRel φ (.bvar i) ρ (ρ i τ hi)
  | fvar {Γ X} (ρ : SemEnv B F V Γ) :
      EvalWithRel φ (.fvar X) ρ (φ X)
  | const {Γ c} (ρ : SemEnv B F V Γ) :
      EvalWithRel φ (.const c) ρ
        (reflect B F V (sig.constType c) (fun _ ↦ .neutral (.const c) []))
  | lam {Γ τ₁ τ₂ body} {ρ : SemEnv B F V Γ} {f : Sem B F V (τ₁ ⟹ τ₂)}
      (h : ∀ a : Sem B F V τ₁, EvalWithRel φ body (SemEnv.cons a ρ) (f a)) :
      EvalWithRel φ (.lam τ₁ body) ρ f
  | app {Γ t₁ t₂ τ₁ τ₂} {ρ : SemEnv B F V Γ}
      {f : Sem B F V (τ₁ ⟹ τ₂)} {a : Sem B F V τ₁}
      (hf : EvalWithRel φ t₁ ρ f) (ha : EvalWithRel φ t₂ ρ a) :
      EvalWithRel φ (.app t₁ t₂) ρ (f a)

private theorem EvalWithRel.hasType {sig : Signature B F V}
    {φ : ∀ X : V, Sem B F V (sig.varType X)}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    {ρ : SemEnv B F V Γ} {v : Sem B F V τ}
    (h : EvalWithRel φ t ρ v) : HasType sig Γ t τ := by
  induction h with
  | bvar hi _ => exact HasType.bvar hi
  | fvar _ => exact HasType.fvar
  | const _ => exact HasType.const
  | lam _ ih => exact HasType.lam (ih (Sem.default B F V _))
  | app _ _ ihf iha => exact HasType.app ihf iha

private theorem EvalWithRel.unique {sig : Signature B F V}
    {φ : ∀ X : V, Sem B F V (sig.varType X)}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    {ρ : SemEnv B F V Γ} {v₁ v₂ : Sem B F V τ}
    (h₁ : EvalWithRel φ t ρ v₁) (h₂ : EvalWithRel φ t ρ v₂) : v₁ = v₂ := by
  induction h₁ with
  | bvar _ _ =>
    cases h₂ with
    | bvar _ _ => rfl
  | fvar _ => cases h₂; rfl
  | const _ => cases h₂; rfl
  | lam _ ih =>
    cases h₂ with
    | lam h₂' =>
      funext a
      exact ih a (h₂' a)
  | @app _ _ _ _ τ₁ _ f₁ a₁ hf₁ ha₁ ihf iha =>
    cases h₂ with
    | @app _ _ _ _ τ₁' _ f₂ a₂ hf₂ ha₂ =>
      have hτ := (SimpleType.arrow_inj.mp (hf₁.hasType.unique hf₂.hasType)).1
      subst hτ
      rw [ihf hf₂, iha ha₂]

private theorem exists_evalWithRel {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (ρ : SemEnv B F V Γ) :
    ∃ v : Sem B F V τ, EvalWithRel φ t ρ v := by
  induction ht with
  | bvar hi => exact ⟨ρ _ _ hi, EvalWithRel.bvar hi ρ⟩
  | fvar => exact ⟨φ _, EvalWithRel.fvar ρ⟩
  | @const _ c =>
    exact ⟨reflect B F V (sig.constType c) (fun _ ↦ .neutral (.const c) []),
      EvalWithRel.const ρ⟩
  | lam _ ih =>
    exact ⟨fun a ↦ Classical.choose (ih (SemEnv.cons a ρ)),
      EvalWithRel.lam fun a ↦ Classical.choose_spec (ih (SemEnv.cons a ρ))⟩
  | app _ _ ih₁ ih₂ =>
    exact ⟨(Classical.choose (ih₁ ρ)) (Classical.choose (ih₂ ρ)),
      EvalWithRel.app (Classical.choose_spec (ih₁ ρ)) (Classical.choose_spec (ih₂ ρ))⟩

private noncomputable def evalWith {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (ρ : SemEnv B F V Γ) : Sem B F V τ :=
  Classical.choose (exists_evalWithRel φ ht ρ)

private lemma evalWith_spec {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (ρ : SemEnv B F V Γ) :
    EvalWithRel φ t ρ (evalWith φ ht ρ) :=
  Classical.choose_spec (exists_evalWithRel φ ht ρ)

private lemma evalWith_bvar {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {i : ℕ} {τ : SimpleType B}
    (hi : Γ[i]? = some τ) (ρ : SemEnv B F V Γ) :
    evalWith φ (HasType.bvar (sig := sig) hi) ρ = ρ i τ hi :=
  (evalWith_spec φ _ ρ).unique (EvalWithRel.bvar hi ρ)

private lemma evalWith_fvar {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {X : V} (ρ : SemEnv B F V Γ) :
    evalWith φ (HasType.fvar (sig := sig) (Γ := Γ) (X := X)) ρ = φ X :=
  (evalWith_spec φ _ ρ).unique (EvalWithRel.fvar ρ)

private lemma evalWith_const {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {c : F} (ρ : SemEnv B F V Γ) :
    evalWith φ (HasType.const (sig := sig) (Γ := Γ) (c := c)) ρ =
      reflect B F V (sig.constType c) (fun _ ↦ .neutral (.const c) []) :=
  (evalWith_spec φ _ ρ).unique (EvalWithRel.const ρ)

private lemma evalWith_lam {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {τ₁ τ₂ : SimpleType B} {body : Term B F V}
    (hbody : HasType sig (τ₁ :: Γ) body τ₂) (ρ : SemEnv B F V Γ) :
    evalWith φ (HasType.lam hbody) ρ = fun a ↦ evalWith φ hbody (SemEnv.cons a ρ) :=
  (evalWith_spec φ _ ρ).unique (EvalWithRel.lam fun a ↦ evalWith_spec φ hbody (SemEnv.cons a ρ))

private lemma evalWith_app {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (hfun : HasType sig Γ t₁ (τ₁ ⟹ τ₂)) (harg : HasType sig Γ t₂ τ₁) (ρ : SemEnv B F V Γ) :
    evalWith φ (HasType.app hfun harg) ρ = (evalWith φ hfun ρ) (evalWith φ harg ρ) :=
  (evalWith_spec φ _ ρ).unique (EvalWithRel.app (evalWith_spec φ hfun ρ) (evalWith_spec φ harg ρ))

private lemma eval_irrel {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ : SimpleType B}
    (ht : t₁ = t₂) (h₁ : HasType sig Γ t₁ τ) (h₂ : HasType sig Γ t₂ τ)
    (ρ : SemEnv B F V Γ) :
    eval h₁ ρ = eval h₂ ρ := by
  subst ht
  rw [Subsingleton.elim h₁ h₂]

private lemma evalWith_irrel {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ : SimpleType B}
    (ht : t₁ = t₂) (h₁ : HasType sig Γ t₁ τ) (h₂ : HasType sig Γ t₂ τ)
    (ρ : SemEnv B F V Γ) :
    evalWith φ h₁ ρ = evalWith φ h₂ ρ := by
  subst ht
  rw [Subsingleton.elim h₁ h₂]

private lemma evalWith_relSem {sig : Signature B F V}
    {φ : ∀ X : V, Sem B F V (sig.varType X)}
    (hφ : ∀ X : V, RelSem B F V (sig.varType X) (φ X) (φ X))
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {ρ₁ ρ₂ : SemEnv B F V Γ}
    (hρ : RelSemEnv B F V Γ ρ₁ ρ₂) :
    RelSem B F V τ (evalWith φ ht ρ₁) (evalWith φ ht ρ₂) := by
  induction ht with
  | bvar hi =>
    rw [evalWith_bvar, evalWith_bvar]
    exact hρ _ _ hi
  | fvar =>
    rw [evalWith_fvar, evalWith_fvar]
    exact hφ _
  | const =>
    rw [evalWith_const, evalWith_const]
    exact relSem_reflect (fun _ ↦ rfl)
  | lam _ ih =>
    rw [evalWith_lam, evalWith_lam]
    exact fun _ _ ha ↦ ih (hρ.cons ha)
  | app h₁ h₂ ih₁ ih₂ =>
    rw [evalWith_app φ h₁ h₂, evalWith_app φ h₁ h₂]
    exact ih₁ hρ _ _ (ih₂ hρ)

private lemma relSem_symm {τ : SimpleType B} {x y : Sem B F V τ}
    (hxy : RelSem B F V τ x y) : RelSem B F V τ y x := by
  induction τ with
  | base _ => intro lvl; exact (hxy lvl).symm
  | arrow _ _ ih₁ ih₂ => intro a₁ a₂ ha; exact ih₂ (hxy a₂ a₁ (ih₁ ha))

private lemma relSem_trans {τ : SimpleType B} {x y z : Sem B F V τ}
    (hxy : RelSem B F V τ x y) (hyz : RelSem B F V τ y z) :
    RelSem B F V τ x z := by
  induction τ with
  | base _ => intro lvl; exact (hxy lvl).trans (hyz lvl)
  | arrow _ _ ih₁ ih₂ =>
    intro a₁ a₂ ha
    have ha_refl := ih₁ (relSem_symm ha) ha
    exact ih₂ (hxy a₁ a₂ ha) (hyz a₂ a₂ ha_refl)

private lemma eval_weaken {sig : Signature B F V} {Δ Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B}
    (h₀ : HasType sig Δ t τ) (h₁ : HasType sig (Δ ++ Γ) t τ)
    {ρ₀ : SemEnv B F V Δ} {ρ₁ : SemEnv B F V (Δ ++ Γ)}
    (hρ : ∀ (i : ℕ) (σ : SimpleType B) (hi₀ : Δ[i]? = some σ) (hi₁ : (Δ ++ Γ)[i]? = some σ),
      RelSem B F V σ (ρ₀ i σ hi₀) (ρ₁ i σ hi₁)) :
    RelSem B F V τ (eval h₀ ρ₀) (eval h₁ ρ₁) := by
  induction h₀ with
  | bvar hi₀ =>
    cases h₁ with
    | bvar hi₁ =>
      rw [eval_bvar, eval_bvar]
      exact hρ _ _ hi₀ hi₁
  | fvar =>
    cases h₁
    rw [eval_fvar, eval_fvar]
    exact relSem_reflect (fun _ ↦ rfl)
  | const =>
    cases h₁
    rw [eval_const, eval_const]
    exact relSem_reflect (fun _ ↦ rfl)
  | lam hbody₀ ih =>
    cases h₁ with
    | @lam _ _ _ body hbody₁ =>
      rw [eval_lam hbody₀ ρ₀, eval_lam hbody₁ ρ₁]
      intro a₀ a₁ ha
      refine ih hbody₁ (ρ₁ := SemEnv.cons a₁ ρ₁) ?_
      intro i σ hi₀ hi₁
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi₀ hi₁
        cases hi₀
        exact ha
      | succ k =>
        exact hρ k σ (by simpa using hi₀) (by simpa using hi₁)
  | @app Δ f arg τ₁ τ₂ hf₀ ha₀ ihf iha =>
    cases h₁ with
    | @app _ _ _ τ₁' _ hf₁ ha₁ =>
      have hτ : τ₁ = τ₁' := (SimpleType.arrow_inj.mp ((hf₀.weaken (Δ := Γ)).unique hf₁)).1
      subst hτ
      rw [eval_app hf₀ ha₀, eval_app hf₁ ha₁]
      exact ihf hf₁ hρ _ _ (iha ha₁ hρ)

private lemma eval_subst_rel_evalWith {sig : Signature B F V}
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ)
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {ρ₁ ρ₂ : SemEnv B F V Γ}
    (hρ : RelSemEnv B F V Γ ρ₁ ρ₂) :
    RelSem B F V τ
      (eval (hasType_subst hσ ht) ρ₁)
      (evalWith (fun X ↦ eval (hσ X) (SemEnv.empty B F V)) ht ρ₂) := by
  induction ht with
  | @bvar Γ i τ hi =>
    rw [eval_irrel (subst_bvar σ i) (hasType_subst hσ (HasType.bvar hi)) (HasType.bvar hi) ρ₁,
      eval_bvar, evalWith_bvar]
    exact hρ _ _ hi
  | @fvar Γ X =>
    have hweaken : HasType sig Γ ((Term.fvar X).subst σ) (sig.varType X) :=
      HasType.weaken (Δ := Γ) (hσ X)
    rw [eval_irrel rfl (hasType_subst hσ HasType.fvar) hweaken ρ₁, evalWith_fvar]
    exact relSem_symm (eval_weaken (hσ X) hweaken (fun _ _ hi₀ _ ↦ by simp at hi₀))
  | @const Γ c =>
    rw [eval_irrel (subst_const σ c) (hasType_subst hσ HasType.const) HasType.const ρ₁,
      eval_const, evalWith_const]
    exact relSem_reflect (fun _ ↦ rfl)
  | @lam Γ τ₁ τ₂ body hbody ih =>
    rw [eval_irrel (subst_lam σ τ₁ body) (hasType_subst hσ (HasType.lam hbody))
        (HasType.lam (hasType_subst hσ hbody)) ρ₁,
      eval_lam, evalWith_lam]
    exact fun _ _ ha ↦ ih (hρ.cons ha)
  | @app Γ t₁ t₂ τ₁ τ₂ h₁ h₂ ih₁ ih₂ =>
    rw [eval_irrel (subst_app σ t₁ t₂) (hasType_subst hσ (HasType.app h₁ h₂))
        (HasType.app (hasType_subst hσ h₁) (hasType_subst hσ h₂)) ρ₁,
      eval_app (hasType_subst hσ h₁) (hasType_subst hσ h₂), evalWith_app _ h₁ h₂]
    exact ih₁ hρ _ _ (ih₂ hρ)

/-! ### Kripke Logical Relation for Substitution Normalization -/

private lemma semEnv_apply_congr {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ)
    {i j : ℕ} (hij : i = j) {σ : SimpleType B}
    (hi : Γ[i]? = some σ) (hj : Γ[j]? = some σ) :
    ρ i σ hi = ρ j σ hj := by
  subst hij
  rfl

private structure SemEnvExt (Γ₀ : List (SimpleType B)) (ρ₀ : SemEnv B F V Γ₀)
    (Γ₁ : List (SimpleType B)) (ρ₁ : SemEnv B F V Γ₁) : Prop where
  exists_delta : ∃ Δ : List (SimpleType B), Γ₁ = Δ ++ Γ₀
  env_rel : RelSemEnv B F V Γ₁ ρ₁ ρ₁
  agree : ∀ (i : ℕ) (σ : SimpleType B) (hi₀ : Γ₀[i]? = some σ)
      (hi₁ : Γ₁[Γ₁.length - Γ₀.length + i]? = some σ),
    RelSem B F V σ (ρ₁ (Γ₁.length - Γ₀.length + i) σ hi₁) (ρ₀ i σ hi₀)

private lemma SemEnvExt.le_len {Γ₀ Γ₁ : List (SimpleType B)}
    {ρ₀ : SemEnv B F V Γ₀} {ρ₁ : SemEnv B F V Γ₁}
    (hext : SemEnvExt Γ₀ ρ₀ Γ₁ ρ₁) : Γ₀.length ≤ Γ₁.length := by
  rcases hext.exists_delta with ⟨Δ, hΔ⟩
  rw [hΔ, List.length_append]
  omega

private lemma SemEnvExt.refl {Γ₀ : List (SimpleType B)} {ρ₀ : SemEnv B F V Γ₀}
    (hρ₀ : RelSemEnv B F V Γ₀ ρ₀ ρ₀) :
    SemEnvExt Γ₀ ρ₀ Γ₀ ρ₀ where
  exists_delta := ⟨[], rfl⟩
  env_rel := hρ₀
  agree i σ hi₀ hi₁ := by
    rw [semEnv_apply_congr ρ₀ (by omega) hi₁ hi₀]
    exact hρ₀ i σ hi₀

private lemma SemEnvExt.trans {Γ₀ Γ₁ Γ₂ : List (SimpleType B)}
    {ρ₀ : SemEnv B F V Γ₀} {ρ₁ : SemEnv B F V Γ₁} {ρ₂ : SemEnv B F V Γ₂}
    (h01 : SemEnvExt Γ₀ ρ₀ Γ₁ ρ₁) (h12 : SemEnvExt Γ₁ ρ₁ Γ₂ ρ₂) :
    SemEnvExt Γ₀ ρ₀ Γ₂ ρ₂ where
  exists_delta := by
    rcases h01.exists_delta with ⟨Δ₁, rfl⟩
    rcases h12.exists_delta with ⟨Δ₂, rfl⟩
    exact ⟨Δ₂ ++ Δ₁, by simp [List.append_assoc]⟩
  env_rel := h12.env_rel
  agree i σ hi₀ hi₂ := by
    have hlen01 := h01.le_len
    have hlen12 := h12.le_len
    have hi₁ : Γ₁[Γ₁.length - Γ₀.length + i]? = some σ := by
      rcases h01.exists_delta with ⟨Δ₁, hΔ₁⟩
      rw [hΔ₁, List.length_append, List.getElem?_append_right (by omega)]
      have hsub : Δ₁.length + Γ₀.length - Γ₀.length + i - Δ₁.length = i := by omega
      rwa [hsub]
    have hidx : Γ₂.length - Γ₀.length + i =
        (Γ₂.length - Γ₁.length) + (Γ₁.length - Γ₀.length + i) := by omega
    have hi₂' : Γ₂[(Γ₂.length - Γ₁.length) + (Γ₁.length - Γ₀.length + i)]? = some σ :=
      hidx ▸ hi₂
    have ha := h12.agree (Γ₁.length - Γ₀.length + i) σ hi₁ hi₂'
    have hb := h01.agree i σ hi₀ hi₁
    rw [semEnv_apply_congr ρ₂ hidx hi₂ hi₂']
    exact relSem_trans ha hb

private lemma SemEnvExt.cons_one {Γ₀ : List (SimpleType B)} {ρ₀ : SemEnv B F V Γ₀}
    (hρ₀ : RelSemEnv B F V Γ₀ ρ₀ ρ₀) {τ₁ : SimpleType B}
    {a : Sem B F V τ₁} (ha : RelSem B F V τ₁ a a) :
    SemEnvExt Γ₀ ρ₀ (τ₁ :: Γ₀) (SemEnv.cons a ρ₀) where
  exists_delta := ⟨[τ₁], rfl⟩
  env_rel := hρ₀.cons ha
  agree i σ hi₀ hi₁ := by
    have hidx : (τ₁ :: Γ₀).length - Γ₀.length + i = i + 1 := by
      simp only [List.length_cons]; omega
    have hi₁' : (τ₁ :: Γ₀)[i + 1]? = some σ := hidx ▸ hi₁
    rw [semEnv_apply_congr (SemEnv.cons a ρ₀) hidx hi₁ hi₁']
    exact hρ₀ i σ hi₀

private def SubstRel {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    (Γ₀ : List (SimpleType B)) (ρ₀ : SemEnv B F V Γ₀) :
    (τ : SimpleType B) → Sem B F V τ → Sem B F V τ → Prop
  | .base δ, v, w =>
      RelSem B F V (.base δ) w w ∧
      ∀ (Γ₁ : List (SimpleType B)) (ρ₁ : SemEnv B F V Γ₁),
        SemEnvExt Γ₀ ρ₀ Γ₁ ρ₁ →
        ∀ hnt : NormalTerm.WellTyped sig Γ₁ (v Γ₁.length) (.base δ),
          RelSem B F V (.base δ) (evalWith φ hnt.toTerm_hasType ρ₁) w
  | .arrow τ₁ τ₂, f, g =>
      RelSem B F V (τ₁ ⟹ τ₂) g g ∧
      ∀ (Γ₁ : List (SimpleType B)) (ρ₁ : SemEnv B F V Γ₁),
        SemEnvExt Γ₀ ρ₀ Γ₁ ρ₁ →
        ∀ (a₁ a₂ : Sem B F V τ₁),
          ValidSemAt sig Γ₁ τ₁ a₁ →
          SubstRel φ Γ₁ ρ₁ τ₁ a₁ a₂ →
          SubstRel φ Γ₁ ρ₁ τ₂ (f a₁) (g a₂)

private lemma SubstRel.rel_right {sig : Signature B F V}
    {φ : ∀ X : V, Sem B F V (sig.varType X)}
    {Γ₀ : List (SimpleType B)} {ρ₀ : SemEnv B F V Γ₀}
    {τ : SimpleType B} {v w : Sem B F V τ}
    (h : SubstRel φ Γ₀ ρ₀ τ v w) : RelSem B F V τ w w := by
  cases τ with
  | base _ => exact h.1
  | arrow _ _ => exact h.1

private lemma SubstRel.weaken {sig : Signature B F V}
    {φ : ∀ X : V, Sem B F V (sig.varType X)}
    {Γ₀ Γ₁ : List (SimpleType B)} {ρ₀ : SemEnv B F V Γ₀} {ρ₁ : SemEnv B F V Γ₁}
    (hext : SemEnvExt Γ₀ ρ₀ Γ₁ ρ₁) {τ : SimpleType B} {v w : Sem B F V τ}
    (h : SubstRel φ Γ₀ ρ₀ τ v w) : SubstRel φ Γ₁ ρ₁ τ v w := by
  cases τ with
  | base _ =>
    exact ⟨h.1, fun Γ₂ ρ₂ hext' hnt ↦ h.2 Γ₂ ρ₂ (hext.trans hext') hnt⟩
  | arrow _ _ =>
    exact ⟨h.1, fun Γ₂ ρ₂ hext' a₁ a₂ ha₁ hasub ↦
      h.2 Γ₂ ρ₂ (hext.trans hext') a₁ a₂ ha₁ hasub⟩

private def RelNeutral {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    (Γ₀ : List (SimpleType B)) (ρ₀ : SemEnv B F V Γ₀)
    (τ : SimpleType B) (ne : ℕ → NormalTerm B F V) (w : Sem B F V τ) : Prop :=
  RelSem B F V τ w w ∧
  ∀ (Γ₁ : List (SimpleType B)) (ρ₁ : SemEnv B F V Γ₁),
    SemEnvExt Γ₀ ρ₀ Γ₁ ρ₁ →
    ∃ (h : HeadAtom F V) (args : List (NormalTerm B F V))
      (hne : HasType sig Γ₁ (ne Γ₁.length).toTerm τ),
      ne Γ₁.length = .neutral h args ∧
      RelSem B F V τ (evalWith φ hne ρ₁) w

private theorem substRel_reify_and_reflect {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    (τ : SimpleType B) :
    (∀ Γ₀ ρ₀ v w, RelSemEnv B F V Γ₀ ρ₀ ρ₀ →
      (hv : ValidSemAt sig Γ₀ τ v) → SubstRel φ Γ₀ ρ₀ τ v w →
      RelSem B F V τ
        (evalWith φ ((validSemAt_reify_and_reflect sig τ).1 Γ₀ v hv).toTerm_hasType ρ₀) w) ∧
    (∀ Γ₀ ρ₀ ne w,
      RelNeutral φ Γ₀ ρ₀ τ ne w →
      SubstRel φ Γ₀ ρ₀ τ (reflect B F V τ ne) w) := by
  induction τ with
  | base δ =>
    refine ⟨?_, ?_⟩
    · intro Γ₀ ρ₀ v w hρ₀ hv hsub
      exact hsub.2 Γ₀ ρ₀ (SemEnvExt.refl hρ₀)
        ((validSemAt_reify_and_reflect sig (.base δ)).1 Γ₀ v hv)
    · intro Γ₀ ρ₀ ne w hrel
      refine ⟨hrel.1, fun Γ₁ ρ₁ hext hnt ↦ ?_⟩
      obtain ⟨_, _, hne, _, hw⟩ := hrel.2 Γ₁ ρ₁ hext
      rw [evalWith_irrel φ rfl hnt.toTerm_hasType hne ρ₁]
      exact hw
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro Γ₀ ρ₀ f g hρ₀ hf hsub
      let hlam_wt := (validSemAt_reify_and_reflect sig (τ₁ ⟹ τ₂)).1 Γ₀ f hf
      let var1 : Sem B F V τ₁ :=
        reflect B F V τ₁ (fun lvl' ↦ NormalTerm.neutral (.bvar (lvl' - 1 - Γ₀.length)) [])
      have hvar1_valid : ValidSemAt sig (τ₁ :: Γ₀) τ₁ var1 := by
        apply (validSemAt_reify_and_reflect sig τ₁).2
        intro Δ
        refine ⟨.bvar Δ.length, [], [], rfl, ?_, ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
        · simp
        · simp
      have hfvar1_valid : ValidSemAt sig (τ₁ :: Γ₀) τ₂ (f var1) := hf [τ₁] var1 hvar1_valid
      let hbody_wt := (validSemAt_reify_and_reflect sig τ₂).1 (τ₁ :: Γ₀) (f var1) hfvar1_valid
      have hlam_eq :
          (reify B F V (τ₁ ⟹ τ₂) f Γ₀.length).toTerm =
          .lam τ₁ (reify B F V τ₂ (f var1) (τ₁ :: Γ₀).length).toTerm := by
        simp [reify_arrow, NormalTerm.toTerm_lam, var1]
      have heval_lam :
          evalWith φ hlam_wt.toTerm_hasType ρ₀ =
          fun a ↦ evalWith φ hbody_wt.toTerm_hasType (SemEnv.cons a ρ₀) := by
        have hcongr := evalWith_irrel φ hlam_eq hlam_wt.toTerm_hasType
          (HasType.lam hbody_wt.toTerm_hasType) ρ₀
        rw [hcongr, evalWith_lam]
      rw [heval_lam]
      intro a₂ a₂' ha₂
      have ha₂_refl : RelSem B F V τ₁ a₂ a₂ := relSem_trans ha₂ (relSem_symm ha₂)
      have hga : RelSem B F V τ₂ (g a₂) (g a₂') := hsub.1 a₂ a₂' ha₂
      refine relSem_trans ?_ hga
      have hext : SemEnvExt Γ₀ ρ₀ (τ₁ :: Γ₀) (SemEnv.cons a₂ ρ₀) :=
        SemEnvExt.cons_one hρ₀ ha₂_refl
      have hvar1_sub : SubstRel φ (τ₁ :: Γ₀) (SemEnv.cons a₂ ρ₀) τ₁ var1 a₂ := by
        apply ih₁.2
        refine ⟨ha₂_refl, fun Γ₂ ρ₂ hext₂ ↦ ?_⟩
        have hlen2 : Γ₀.length + 1 ≤ Γ₂.length := by simpa using hext₂.le_len
        have hidx_eq : Γ₂.length - 1 - Γ₀.length = Γ₂.length - (τ₁ :: Γ₀).length := by
          simp only [List.length_cons]; omega
        have hi₀ : (τ₁ :: Γ₀)[0]? = some τ₁ := rfl
        have hi₂ : Γ₂[Γ₂.length - (τ₁ :: Γ₀).length]? = some τ₁ := by
          rcases hext₂.exists_delta with ⟨Δ, hΔ⟩
          rw [hΔ, List.length_append, List.getElem?_append_right (by omega)]
          have hsub0 : Δ.length + (τ₁ :: Γ₀).length - (τ₁ :: Γ₀).length - Δ.length = 0 := by
            omega
          rw [hsub0]
          exact hi₀
        have hbvar_eq :
            (NormalTerm.neutral (B := B) (F := F) (V := V)
              (.bvar (Γ₂.length - 1 - Γ₀.length)) []).toTerm =
            .bvar (Γ₂.length - (τ₁ :: Γ₀).length) := by
          simp only [NormalTerm.toTerm_neutral, List.map_nil, Term.apps_nil, hidx_eq]
          rfl
        have hbvar_wt : HasType sig Γ₂
            (NormalTerm.neutral (.bvar (Γ₂.length - 1 - Γ₀.length)) []).toTerm τ₁ := by
          rw [hbvar_eq]
          exact HasType.bvar hi₂
        have hi₂' : Γ₂[Γ₂.length - (τ₁ :: Γ₀).length + 0]? = some τ₁ := by simpa using hi₂
        refine ⟨.bvar (Γ₂.length - 1 - Γ₀.length), [], hbvar_wt, rfl, ?_⟩
        rw [evalWith_irrel φ hbvar_eq hbvar_wt (HasType.bvar (sig := sig) hi₂) ρ₂,
          evalWith_bvar φ hi₂ ρ₂]
        rw [semEnv_apply_congr ρ₂ (by omega) hi₂ hi₂']
        exact hext₂.agree 0 τ₁ hi₀ hi₂'
      have hsub2 := hsub.2 (τ₁ :: Γ₀) (SemEnv.cons a₂ ρ₀) hext var1 a₂ hvar1_valid hvar1_sub
      exact ih₂.1 (τ₁ :: Γ₀) (SemEnv.cons a₂ ρ₀) (f var1) (g a₂)
        (hρ₀.cons ha₂_refl) hfvar1_valid hsub2
    · intro Γ₀ ρ₀ ne w hrel
      refine ⟨hrel.1, fun Γ₁ ρ₁ hext a₁ a₂ ha₁_valid ha₁_sub ↦ ?_⟩
      apply ih₂.2
      refine ⟨hrel.1 a₂ a₂ ha₁_sub.rel_right, fun Γ₂ ρ₂ hext₂ ↦ ?_⟩
      obtain ⟨h, args, hne, hne_eq, hrel_w⟩ := hrel.2 Γ₂ ρ₂ (hext.trans hext₂)
      have ha₁_valid2 : ValidSemAt sig Γ₂ τ₁ a₁ := by
        rcases hext₂.exists_delta with ⟨Δ, hΔ⟩
        rw [hΔ]
        exact ha₁_valid.weaken
      have ha₁_sub2 : SubstRel φ Γ₂ ρ₂ τ₁ a₁ a₂ := ha₁_sub.weaken hext₂
      have ha_norm_rel := ih₁.1 Γ₂ ρ₂ a₁ a₂ hext₂.env_rel ha₁_valid2 ha₁_sub2
      let aNorm := reify B F V τ₁ a₁ Γ₂.length
      have ha_norm_wt : HasType sig Γ₂ aNorm.toTerm τ₁ :=
        ((validSemAt_reify_and_reflect sig τ₁).1 Γ₂ a₁ ha₁_valid2).toTerm_hasType
      have hterm_eq :
          ((ne Γ₂.length).appendArg aNorm).toTerm =
          .app (ne Γ₂.length).toTerm aNorm.toTerm := by
        have happ_eq : (ne Γ₂.length).appendArg aNorm = .neutral h (args ++ [aNorm]) := by
          rw [hne_eq]; rfl
        rw [happ_eq, hne_eq, NormalTerm.toTerm_neutral, NormalTerm.toTerm_neutral,
          List.map_append, List.map_singleton, Term.apps_concat]
      have hne_app : HasType sig Γ₂ ((ne Γ₂.length).appendArg aNorm).toTerm τ₂ := by
        rw [hterm_eq]
        exact HasType.app hne ha_norm_wt
      refine ⟨h, args ++ [aNorm], hne_app, ?_, ?_⟩
      · dsimp only; rw [hne_eq]; rfl
      · have heval_app :
            evalWith φ hne_app ρ₂ =
            (evalWith φ hne ρ₂) (evalWith φ ha_norm_wt ρ₂) := by
          rw [evalWith_irrel φ hterm_eq hne_app (HasType.app hne ha_norm_wt) ρ₂, evalWith_app]
        rw [heval_app]
        exact hrel_w _ _ ha_norm_rel

private theorem eval_substRel {sig : Signature B F V}
    {φ : ∀ X : V, Sem B F V (sig.varType X)}
    (hφ : ∀ X : V, RelSem B F V (sig.varType X) (φ X) (φ X))
    {Γ Γ₀ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ)
    {ρ_syn ρ_sem : SemEnv B F V Γ} {ρ₀ : SemEnv B F V Γ₀}
    (hρ_syn : ∀ i σ hi, ValidSemAt sig Γ₀ σ (ρ_syn i σ hi))
    (hρ_sub : ∀ i σ hi, SubstRel φ Γ₀ ρ₀ σ (ρ_syn i σ hi) (ρ_sem i σ hi))
    (hρ_rel : RelSemEnv B F V Γ ρ_sem ρ_sem)
    (hρ₀_rel : RelSemEnv B F V Γ₀ ρ₀ ρ₀) :
    SubstRel φ Γ₀ ρ₀ τ (eval ht ρ_syn) (evalWith φ ht ρ_sem) := by
  induction ht generalizing Γ₀ with
  | bvar hi =>
    rw [eval_bvar, evalWith_bvar]
    exact hρ_sub _ _ hi
  | @fvar Γ X =>
    rw [eval_fvar, evalWith_fvar]
    apply (substRel_reify_and_reflect φ (sig.varType X)).2
    refine ⟨hφ X, fun Γ₁ ρ₁ _ ↦ ?_⟩
    have hfvar_eq :
        (NormalTerm.neutral (B := B) (F := F) (V := V) (.fvar X) []).toTerm = .fvar X := by
      simp
    have hfvar_wt : HasType sig Γ₁ (NormalTerm.neutral (.fvar X) []).toTerm (sig.varType X) := by
      rw [hfvar_eq]
      exact HasType.fvar
    refine ⟨.fvar X, [], hfvar_wt, rfl, ?_⟩
    rw [evalWith_irrel φ hfvar_eq hfvar_wt HasType.fvar ρ₁, evalWith_fvar]
    exact hφ X
  | @const Γ c =>
    rw [eval_const, evalWith_const]
    apply (substRel_reify_and_reflect φ (sig.constType c)).2
    refine ⟨relSem_reflect (fun _ ↦ rfl), fun Γ₁ ρ₁ _ ↦ ?_⟩
    have hconst_eq :
        (NormalTerm.neutral (B := B) (F := F) (V := V) (.const c) []).toTerm = .const c := by
      simp
    have hconst_wt :
        HasType sig Γ₁ (NormalTerm.neutral (.const c) []).toTerm (sig.constType c) := by
      rw [hconst_eq]
      exact HasType.const
    refine ⟨.const c, [], hconst_wt, rfl, ?_⟩
    rw [evalWith_irrel φ hconst_eq hconst_wt HasType.const ρ₁, evalWith_const]
    exact relSem_reflect (fun _ ↦ rfl)
  | @lam Γ τ₁ τ₂ body hbody ih =>
    rw [eval_lam hbody, evalWith_lam φ hbody]
    constructor
    · intro a b hab
      have hrel := evalWith_relSem hφ (HasType.lam hbody) hρ_rel
      rw [evalWith_lam] at hrel
      exact hrel a b hab
    · intro Γ₁ ρ₁ hext a₁ a₂ ha₁ hasub
      refine ih (ρ_syn := SemEnv.cons a₁ ρ_syn) (ρ_sem := SemEnv.cons a₂ ρ_sem)
        (ρ₀ := ρ₁) ?_ ?_ (hρ_rel.cons hasub.rel_right) hext.env_rel
      · intro i σ hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ha₁
        | succ k =>
          rcases hext.exists_delta with ⟨Δ, hΔ⟩
          rw [hΔ]
          exact (hρ_syn k σ (by simpa using hi)).weaken
      · intro i σ hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact hasub
        | succ k =>
          exact (hρ_sub k σ (by simpa using hi)).weaken hext
  | @app Γ t₁ t₂ τ₁ τ₂ h₁ h₂ ih₁ ih₂ =>
    rw [eval_app h₁ h₂, evalWith_app φ h₁ h₂]
    have hf := ih₁ hρ_syn hρ_sub hρ_rel hρ₀_rel
    have ha := ih₂ hρ_syn hρ_sub hρ_rel hρ₀_rel
    have ha_valid := eval_validSemAt h₂ hρ_syn
    exact hf.2 Γ₀ ρ₀ (SemEnvExt.refl hρ₀_rel) _ _ ha_valid ha

private lemma relSemEnv_idSemEnv (Γ : List (SimpleType B)) :
    RelSemEnv B F V Γ (idSemEnv B F V Γ) (idSemEnv B F V Γ) :=
  fun _ _ _ ↦ relSem_reflect (fun _ ↦ rfl)

private lemma validSemAt_idSemEnv (sig : Signature B F V) (Γ : List (SimpleType B)) :
    ∀ i σ (hi : Γ[i]? = some σ), ValidSemAt sig Γ σ (idSemEnv B F V Γ i σ hi) := by
  intro i σ hi
  apply (validSemAt_reify_and_reflect sig σ).2
  intro Δ
  have hilt : i < Γ.length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    rw [List.getElem?_eq_none hge] at hi
    cases hi
  refine ⟨.bvar (Δ.length + i), [], [], rfl, ?_, ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  · simp only [List.length_append]
    congr 2
    omega
  · simp only [List.nil_append, mkArrow_argTypes_target, HeadAtom.hasType_bvar]
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa using hi

private lemma substRel_idSemEnv {sig : Signature B F V}
    (φ : ∀ X : V, Sem B F V (sig.varType X))
    (Γ : List (SimpleType B)) :
    ∀ i σ (hi : Γ[i]? = some σ),
      SubstRel φ Γ (idSemEnv B F V Γ) σ (idSemEnv B F V Γ i σ hi) (idSemEnv B F V Γ i σ hi) := by
  intro i σ hi
  apply (substRel_reify_and_reflect φ σ).2
  refine ⟨relSem_reflect (fun _ ↦ rfl), fun Γ₁ ρ₁ hext ↦ ?_⟩
  have hlen01 := hext.le_len
  have hilt : i < Γ.length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    rw [List.getElem?_eq_none hge] at hi
    cases hi
  have hi₁ : Γ₁[Γ₁.length - Γ.length + i]? = some σ := by
    rcases hext.exists_delta with ⟨Δ, hΔ⟩
    rw [hΔ, List.length_append, List.getElem?_append_right (by omega)]
    have hsub : Δ.length + Γ.length - Γ.length + i - Δ.length = i := by omega
    rwa [hsub]
  have hidx_eq : Γ₁.length - 1 - (Γ.length - 1 - i) = Γ₁.length - Γ.length + i := by omega
  have hbvar_eq :
      (NormalTerm.neutral (B := B) (F := F) (V := V)
        (.bvar (Γ₁.length - 1 - (Γ.length - 1 - i))) []).toTerm =
      .bvar (Γ₁.length - Γ.length + i) := by
    simp only [NormalTerm.toTerm_neutral, List.map_nil, Term.apps_nil, hidx_eq]
    rfl
  have hbvar_wt : HasType sig Γ₁
      (NormalTerm.neutral (.bvar (Γ₁.length - 1 - (Γ.length - 1 - i))) []).toTerm σ := by
    rw [hbvar_eq]
    exact HasType.bvar hi₁
  refine ⟨.bvar (Γ₁.length - 1 - (Γ.length - 1 - i)), [], hbvar_wt, rfl, ?_⟩
  rw [evalWith_irrel φ hbvar_eq hbvar_wt (HasType.bvar hi₁) ρ₁, evalWith_bvar]
  exact hext.agree i σ hi hi₁

/-- Normalizing a well-typed term before or after applying a well-typed substitution yields the
exact same $\eta$-long $\beta$-normal form:
`(t.subst σ)↓ = ((t↓).toTerm.subst σ)↓`. -/
theorem etaLongBetaNorm_subst_etaLongBetaNorm {sig : Signature B F V}
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ)
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) :
    etaLongBetaNorm (hasType_subst hσ ht) =
      etaLongBetaNorm (hasType_subst hσ (etaLongBetaNorm_wellTyped ht).toTerm_hasType) := by
  let φ : ∀ X : V, Sem B F V (sig.varType X) := fun X ↦ eval (hσ X) (SemEnv.empty B F V)
  have hφ : ∀ X : V, RelSem B F V (sig.varType X) (φ X) (φ X) :=
    fun X ↦ eval_relSem (hσ X) (fun _ _ h ↦ by simp at h)
  have hid : RelSemEnv B F V Γ (idSemEnv B F V Γ) (idSemEnv B F V Γ) :=
    relSemEnv_idSemEnv Γ
  have h1 := eval_subst_rel_evalWith hσ ht hid
  have h2 := eval_subst_rel_evalWith hσ (etaLongBetaNorm_wellTyped ht).toTerm_hasType hid
  have hsub := eval_substRel hφ ht (validSemAt_idSemEnv sig Γ) (substRel_idSemEnv φ Γ) hid hid
  have hreify := (substRel_reify_and_reflect φ τ).1 Γ (idSemEnv B F V Γ)
    (eval ht (idSemEnv B F V Γ)) (evalWith φ ht (idSemEnv B F V Γ))
    hid (eval_validSemAt ht (validSemAt_idSemEnv sig Γ)) hsub
  have hirrel :
      ((validSemAt_reify_and_reflect sig τ).1 Γ (eval ht (idSemEnv B F V Γ))
        (eval_validSemAt ht (validSemAt_idSemEnv sig Γ))).toTerm_hasType =
      (etaLongBetaNorm_wellTyped ht).toTerm_hasType :=
    Subsingleton.elim _ _
  rw [hirrel] at hreify
  have hrel_final := relSem_trans (relSem_trans h1 (relSem_symm hreify)) (relSem_symm h2)
  exact hrel_final.reify_eq Γ.length

/-- Applying a well-typed substitution preserves $\alpha\beta\eta$-equivalence: if `t₁↓ = t₂↓`,
then `(t₁.subst σ)↓ = (t₂.subst σ)↓`. -/
theorem etaLongBetaNorm_subst_congr {sig : Signature B F V}
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ)
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ) (ht₂ : HasType sig Γ t₂ τ)
    (heq : etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂) :
    etaLongBetaNorm (hasType_subst hσ ht₁) = etaLongBetaNorm (hasType_subst hσ ht₂) := by
  rw [etaLongBetaNorm_subst_etaLongBetaNorm hσ ht₁, etaLongBetaNorm_subst_etaLongBetaNorm hσ ht₂]
  exact etaLongBetaNorm_congr_term (congrArg (fun nt : NormalTerm B F V ↦ nt.toTerm.subst σ)
    (congrArg id heq)) _ _

private lemma evalWith_relSem_fv [DecidableEq V] {sig : Signature B F V}
    {φ₁ φ₂ : ∀ X : V, Sem B F V (sig.varType X)}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ)
    (hφ : ∀ X ∈ t.fv, RelSem B F V (sig.varType X) (φ₁ X) (φ₂ X))
    {ρ₁ ρ₂ : SemEnv B F V Γ} (hρ : RelSemEnv B F V Γ ρ₁ ρ₂) :
    RelSem B F V τ (evalWith φ₁ ht ρ₁) (evalWith φ₂ ht ρ₂) := by
  induction ht with
  | bvar hi =>
    rw [evalWith_bvar, evalWith_bvar]
    exact hρ _ _ hi
  | @fvar _ X =>
    rw [evalWith_fvar, evalWith_fvar]
    exact hφ X (Finset.mem_singleton_self X)
  | const =>
    rw [evalWith_const, evalWith_const]
    exact relSem_reflect (fun _ ↦ rfl)
  | lam hbody ih =>
    rw [evalWith_lam φ₁ hbody, evalWith_lam φ₂ hbody]
    exact fun _ _ ha ↦ ih hφ (hρ.cons ha)
  | @app _ t₁ t₂ _ _ h₁ h₂ ih₁ ih₂ =>
    rw [evalWith_app φ₁ h₁ h₂, evalWith_app φ₂ h₁ h₂]
    exact ih₁ (fun X hX ↦ hφ X (Finset.mem_union_left _ hX)) hρ _ _
      (ih₂ (fun X hX ↦ hφ X (Finset.mem_union_right _ hX)) hρ)

/-- Evaluating a closed well-typed term in the empty environment is `RelSem`-equivalent to
evaluating its $\eta$-long $\beta$-normal form in the empty environment. -/
theorem eval_relSem_etaLongBetaNorm {sig : Signature B F V}
    {t : Term B F V} {τ : SimpleType B} (ht : HasType sig [] t τ) :
    RelSem B F V τ (eval ht (SemEnv.empty B F V))
      (eval (etaLongBetaNorm_wellTyped ht).toTerm_hasType (SemEnv.empty B F V)) := by
  let φ₀ : ∀ X : V, Sem B F V (sig.varType X) :=
    fun X ↦ eval (HasType.fvar : HasType sig [] (.fvar X) (sig.varType X)) (SemEnv.empty B F V)
  have hφ₀ : ∀ X : V, RelSem B F V (sig.varType X) (φ₀ X) (φ₀ X) :=
    fun X ↦ eval_relSem HasType.fvar (fun _ _ h ↦ by simp at h)
  have hrel_emp_id : RelSemEnv B F V [] (SemEnv.empty B F V) (idSemEnv B F V []) :=
    fun _ _ h ↦ by simp at h
  have hid := relSemEnv_idSemEnv (B := B) (F := F) (V := V) []
  have h1 := eval_subst_rel_evalWith (isWellTypedSubst_id sig) ht hrel_emp_id
  rw [eval_irrel (subst_id t) (hasType_subst (isWellTypedSubst_id sig) ht) ht
    (SemEnv.empty B F V)] at h1
  have hsub := eval_substRel hφ₀ ht (validSemAt_idSemEnv sig []) (substRel_idSemEnv φ₀ []) hid hid
  have hreify := (substRel_reify_and_reflect φ₀ τ).1 [] (idSemEnv B F V [])
    (eval ht (idSemEnv B F V [])) (evalWith φ₀ ht (idSemEnv B F V []))
    hid (eval_validSemAt ht (validSemAt_idSemEnv sig [])) hsub
  have hirrel :
      ((validSemAt_reify_and_reflect sig τ).1 [] (eval ht (idSemEnv B F V []))
        (eval_validSemAt ht (validSemAt_idSemEnv sig []))).toTerm_hasType =
      (etaLongBetaNorm_wellTyped ht).toTerm_hasType :=
    Subsingleton.elim _ _
  rw [hirrel] at hreify
  have h2 := eval_subst_rel_evalWith (isWellTypedSubst_id sig)
    (etaLongBetaNorm_wellTyped ht).toTerm_hasType hrel_emp_id
  rw [eval_irrel (subst_id _)
    (hasType_subst (isWellTypedSubst_id sig) (etaLongBetaNorm_wellTyped ht).toTerm_hasType)
    (etaLongBetaNorm_wellTyped ht).toTerm_hasType (SemEnv.empty B F V)] at h2
  exact relSem_trans (relSem_trans h1 (relSem_symm hreify)) (relSem_symm h2)

/-- Two well-typed substitutions whose $\eta$-long $\beta$-normal forms agree on `fv(t)` yield
equal $\eta$-long $\beta$-normal forms after substituting into `t`. -/
theorem etaLongBetaNorm_subst_congr_fv [DecidableEq V] {sig : Signature B F V}
    {σ₁ σ₂ : Subst B F V} (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂)
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ)
    (heq : ∀ X ∈ t.fv, etaLongBetaNorm (hσ₁ X) = etaLongBetaNorm (hσ₂ X)) :
    etaLongBetaNorm (hasType_subst hσ₁ ht) = etaLongBetaNorm (hasType_subst hσ₂ ht) := by
  let φ₁ : ∀ X : V, Sem B F V (sig.varType X) := fun X ↦ eval (hσ₁ X) (SemEnv.empty B F V)
  let φ₂ : ∀ X : V, Sem B F V (sig.varType X) := fun X ↦ eval (hσ₂ X) (SemEnv.empty B F V)
  have hφ : ∀ X ∈ t.fv, RelSem B F V (sig.varType X) (φ₁ X) (φ₂ X) := by
    intro X hX
    have he₁ := eval_relSem_etaLongBetaNorm (hσ₁ X)
    have he₂ := eval_relSem_etaLongBetaNorm (hσ₂ X)
    have hnt :
        eval (etaLongBetaNorm_wellTyped (hσ₁ X)).toTerm_hasType (SemEnv.empty B F V) =
        eval (etaLongBetaNorm_wellTyped (hσ₂ X)).toTerm_hasType (SemEnv.empty B F V) :=
      eval_irrel (congrArg NormalTerm.toTerm (heq X hX))
        (etaLongBetaNorm_wellTyped (hσ₁ X)).toTerm_hasType
        (etaLongBetaNorm_wellTyped (hσ₂ X)).toTerm_hasType (SemEnv.empty B F V)
    rw [hnt] at he₁
    exact relSem_trans he₁ (relSem_symm he₂)
  have hid := relSemEnv_idSemEnv (B := B) (F := F) (V := V) Γ
  have h1 := eval_subst_rel_evalWith hσ₁ ht hid
  have h2 := eval_subst_rel_evalWith hσ₂ ht hid
  have hmid := evalWith_relSem_fv ht hφ hid
  exact (relSem_trans (relSem_trans h1 hmid) (relSem_symm h2)).reify_eq Γ.length

end SubstitutionNormalization

end Papers.arxiv_2507_13208
