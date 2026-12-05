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

public import Papers.arxiv_2507_13208.Section2Examples
public import Papers.arxiv_2507_13208.SubstitutionSim

/-!
# Example 1: Most General Unifiers and Degree-Maximality

This module completes the formalization of **Example 1** (`\label{exmp:unif1}`,
`TR-DK-Fuzzy-hopu.tex`, lines 357–375) from Dundua and Kutsia (`arXiv:2507.13208v1`):

- `ex1_max_degree`: every $(\mathcal{R}, 0.4)$-unifier of `ex1Prob` has unification degree at most
  `0.6` (`ex1SimAB`).
- `ex1_isMGU_1`, `ex1_isMGU_2`, `ex1_isMGU_3`: $\sigma_1, \sigma_2, \sigma_3$ are all most general
  $(\mathcal{R}, 0.4)$-unifiers (`IsMGU`) of `ex1Prob`.
- `ex1_half_lt_max_degree`: $\sigma_3$ and $\sigma_5$ have degree `0.5 < 0.6` (`halfUnitInterval <
  ex1SimAB`), confirming that MGUs need not be degree-maximal while $\sigma_4$ is degree-maximal
  without being an MGU.

## Main declarations

- `ex1_max_degree`: global degree upper bound `0.6` for `ex1Prob`.
- `ex1_isMGU_1`, `ex1_isMGU_2`, `ex1_isMGU_3`: `IsMGU` proofs for $\sigma_1, \sigma_2, \sigma_3$.
- `ex1_half_lt_max_degree`: strict inequality `0.5 < 0.6`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2, Example 1 (`\label{exmp:unif1}`, lines 372–375): `ex1_max_degree`, `ex1_isMGU_1`,
  `ex1_isMGU_2`, `ex1_isMGU_3`, `ex1_half_lt_max_degree`.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section Example1MGU

private lemma etaLongBetaNorm_of_evalRel_e1m {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {v : Sem B F V τ} {nt : NormalTerm B F V}
    (hv : EvalRel sig t (idSemEnv B F V Γ) v)
    (hreify : reify B F V τ v Γ.length = nt) :
    etaLongBetaNorm ht = nt := by
  change reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length = nt
  rw [(eval_spec ht (idSemEnv B F V Γ)).unique hv]
  exact hreify

private lemma relSem_eval_weaken_e1m {B F V : Type*} {sig : Signature B F V}
    {Δ Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (h₀ : HasType sig Δ t τ) (h₁ : HasType sig (Δ ++ Γ) t τ)
    {ρ₀ : SemEnv B F V Δ} {ρ₁ : SemEnv B F V (Δ ++ Γ)}
    (hρ : ∀ (i : ℕ) (σ : SimpleType B) (hi₀ : Δ[i]? = some σ) (hi₁ : (Δ ++ Γ)[i]? = some σ),
      RelSem B F V σ (ρ₀ i σ hi₀) (ρ₁ i σ hi₁)) :
    RelSem B F V τ (eval h₀ ρ₀) (eval h₁ ρ₁) := by
  induction h₀ with
  | bvar hi₀ =>
    cases h₁ with
    | bvar hi₁ => rw [eval_bvar, eval_bvar]; exact hρ _ _ hi₀ hi₁
  | fvar =>
    cases h₁; rw [eval_fvar, eval_fvar]; exact relSem_reflect (fun _ ↦ rfl)
  | const =>
    cases h₁; rw [eval_const, eval_const]; exact relSem_reflect (fun _ ↦ rfl)
  | lam hbody₀ ih =>
    cases h₁ with
    | lam hbody₁ =>
      rw [eval_lam hbody₀ ρ₀, eval_lam hbody₁ ρ₁]
      intro a₀ a₁ ha
      refine ih hbody₁ ?_
      intro i σ hi₀ hi₁
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi₀ hi₁
        cases hi₀; exact ha
      | succ k => exact hρ k σ (by simpa using hi₀) (by simpa using hi₁)
  | @app Δ f arg τ₁ τ₂ hf₀ ha₀ ihf iha =>
    cases h₁ with
    | @app _ _ _ τ₁' _ hf₁ ha₁ =>
      have hτ : τ₁ = τ₁' := (SimpleType.arrow_inj.mp ((hf₀.weaken (Δ := Γ)).unique hf₁)).1
      subst hτ
      rw [eval_app hf₀ ha₀, eval_app hf₁ ha₁]
      exact ihf hf₁ hρ _ _ (iha ha₁ hρ)

private lemma normalTermSim_neutral_le_head_e1m {B F V : Type*} [DecidableEq B]
    {R_A : FuzzyRel (HeadAtom F V)} (h₁ h₂ : HeadAtom F V)
    (args₁ args₂ : List (NormalTerm B F V)) :
    normalTermSim TNorm.godel R_A (.neutral h₁ args₁) (.neutral h₂ args₂) ≤ R_A h₁ h₂ := by
  rw [normalTermSim_neutral_neutral]
  split_ifs
  · rw [TNorm.godel_apply]; exact min_le_left _ _
  · exact bot_le

private lemma ex1_app_lam_unary_eval
    (Γ : List (SimpleType Unit)) (i : ℕ) (hi : Γ[i]? = some (.base ()))
    {body : Term Unit Ex1Const Ex1Var} (hbody : HasType ex1Sig [.base ()] body (.base ()))
    (happ : HasType ex1Sig Γ (.app (.lam (.base ()) body) (.bvar i)) (.base ())) :
    etaLongBetaNorm happ = reify Unit Ex1Const Ex1Var (.base ())
      (eval hbody (SemEnv.cons (idSemEnv Unit Ex1Const Ex1Var Γ i (.base ()) hi)
        (SemEnv.empty _ _ _))) Γ.length := by
  have hweak : HasType ex1Sig ([] ++ Γ) (.lam (.base ()) body) (.base () ⟹ .base ()) :=
    (HasType.lam hbody).weaken (Δ := Γ)
  have happ' : HasType ex1Sig Γ (.app (.lam (.base ()) body) (.bvar i)) (.base ()) :=
    .app hweak (.bvar hi)
  have hirr := etaLongBetaNorm_irrel happ happ'
  have hw := relSem_eval_weaken_e1m (HasType.lam hbody) hweak
    (ρ₀ := SemEnv.empty _ _ _) (ρ₁ := idSemEnv Unit Ex1Const Ex1Var Γ)
    (fun _ _ h _ ↦ by simp at h)
  have harg := eval_relSem (HasType.bvar hi : HasType ex1Sig Γ (.bvar i) (.base ()))
    (ρ₁ := idSemEnv Unit Ex1Const Ex1Var Γ) (ρ₂ := idSemEnv Unit Ex1Const Ex1Var Γ)
    (fun _ _ _ ↦ relSem_reflect (fun (_ : ℕ) ↦ rfl))
  have hrel := hw _ _ harg
  rw [eval_lam, eval_bvar] at hrel
  have heq : etaLongBetaNorm happ' = reify Unit Ex1Const Ex1Var (.base ())
      (eval hbody (SemEnv.cons (idSemEnv Unit Ex1Const Ex1Var Γ i (.base ()) hi)
        (SemEnv.empty _ _ _))) Γ.length := by
    change reify Unit Ex1Const Ex1Var (.base ())
      (eval happ' (idSemEnv Unit Ex1Const Ex1Var Γ)) Γ.length = _
    rw [eval_app hweak (.bvar hi), eval_bvar]
    exact (RelSem.reify_eq hrel Γ.length).symm
  exact hirr.trans heq

private lemma ex1_eval_head_sem {ha : HeadAtom Ex1Const Ex1Var} {τ : SimpleType Unit}
    (hh : ha.hasType ex1Sig [.base ()] τ) (hnb : ∀ j, ha ≠ .bvar j)
    (hh' : HasType ex1Sig [.base ()] ha.toTerm τ)
    (ρ : SemEnv Unit Ex1Const Ex1Var [.base ()]) :
    eval hh' ρ = reflect Unit Ex1Const Ex1Var τ (fun _ ↦ .neutral ha []) := by
  cases ha with
  | bvar j => exact absurd rfl (hnb j)
  | fvar X =>
    simp only [HeadAtom.toTerm_fvar] at hh' ⊢
    have hτ : ex1Sig.varType X = τ := hh
    subst hτ
    have hirr : hh' = HasType.fvar := Subsingleton.elim _ _
    rw [hirr, eval_fvar]
  | const cst =>
    simp only [HeadAtom.toTerm_const] at hh' ⊢
    have hτ : ex1Sig.constType cst = τ := hh
    subst hτ
    have hirr : hh' = HasType.const := Subsingleton.elim _ _
    rw [hirr, eval_const]

private lemma ex1_eval_unary_body {τ' : Subst Unit Ex1Const Ex1Var}
    {ha : HeadAtom Ex1Const Ex1Var} {a₀ : NormalTerm Unit Ex1Const Ex1Var}
    (hh : ha.hasType ex1Sig [.base ()] (.base () ⟹ .base ()))
    (ha₀ : NormalTerm.WellTyped ex1Sig [.base ()] a₀ (.base ()))
    (hτ'F : τ' .F = .lam (.base ()) (.app ha.toTerm a₀.toTerm))
    {Γ : List (SimpleType Unit)} {i : ℕ} (hi : Γ[i]? = some (.base ()))
    (hFi : HasType ex1Sig Γ (.app (.fvar .F) (.bvar i)) (.base ()))
    (hτ' : IsWellTypedSubst ex1Sig τ') :
    etaLongBetaNorm (hasType_subst hτ' hFi) =
      .neutral ha [reify Unit Ex1Const Ex1Var (.base ())
        (eval ha₀.toTerm_hasType (SemEnv.cons (idSemEnv Unit Ex1Const Ex1Var Γ i (.base ()) hi)
          (SemEnv.empty _ _ _))) Γ.length] := by
  have hnb : ∀ j, ha ≠ .bvar j := by
    rintro j rfl; cases j <;> simp [HeadAtom.hasType_bvar] at hh
  have hhead_wt := HeadAtom.hasType_toTerm hh
  have hbody : HasType ex1Sig [.base ()] (.app ha.toTerm a₀.toTerm) (.base ()) :=
    .app hhead_wt ha₀.toTerm_hasType
  have hweak : HasType ex1Sig ([] ++ Γ)
      (.lam (.base ()) (.app ha.toTerm a₀.toTerm)) (.base () ⟹ .base ()) :=
    (HasType.lam hbody).weaken (Δ := Γ)
  have ht' : HasType ex1Sig Γ (.app (.lam (.base ()) (.app ha.toTerm a₀.toTerm)) (.bvar i))
      (.base ()) := .app hweak (.bvar hi)
  have hcongr := etaLongBetaNorm_congr_term (by simp [hτ'F]) (hasType_subst hτ' hFi) ht'
  have hu := ex1_app_lam_unary_eval Γ i hi hbody ht'
  rw [eval_app hhead_wt ha₀.toTerm_hasType, ex1_eval_head_sem hh hnb hhead_wt] at hu
  exact hcongr.trans hu

private lemma ex1_eval_binary_body {τ' : Subst Unit Ex1Const Ex1Var}
    {ha : HeadAtom Ex1Const Ex1Var} {a₀ a₁ : NormalTerm Unit Ex1Const Ex1Var}
    (hh : ha.hasType ex1Sig [.base ()] (.base () ⟹ .base () ⟹ .base ()))
    (ha₀ : NormalTerm.WellTyped ex1Sig [.base ()] a₀ (.base ()))
    (ha₁ : NormalTerm.WellTyped ex1Sig [.base ()] a₁ (.base ()))
    (hτ'F : τ' .F = .lam (.base ()) (.app (.app ha.toTerm a₀.toTerm) a₁.toTerm))
    {Γ : List (SimpleType Unit)} {i : ℕ} (hi : Γ[i]? = some (.base ()))
    (hFi : HasType ex1Sig Γ (.app (.fvar .F) (.bvar i)) (.base ()))
    (hτ' : IsWellTypedSubst ex1Sig τ') :
    ∃ r₀ r₁, etaLongBetaNorm (hasType_subst hτ' hFi) = .neutral ha [r₀, r₁] := by
  have hnb : ∀ j, ha ≠ .bvar j := by
    rintro j rfl; cases j <;> simp [HeadAtom.hasType_bvar] at hh
  have hhead_wt := HeadAtom.hasType_toTerm hh
  have hbody : HasType ex1Sig [.base ()] (.app (.app ha.toTerm a₀.toTerm) a₁.toTerm) (.base ()) :=
    .app (.app hhead_wt ha₀.toTerm_hasType) ha₁.toTerm_hasType
  have hweak : HasType ex1Sig ([] ++ Γ)
      (.lam (.base ()) (.app (.app ha.toTerm a₀.toTerm) a₁.toTerm)) (.base () ⟹ .base ()) :=
    (HasType.lam hbody).weaken (Δ := Γ)
  have ht' : HasType ex1Sig Γ
      (.app (.lam (.base ()) (.app (.app ha.toTerm a₀.toTerm) a₁.toTerm)) (.bvar i)) (.base ()) :=
    .app hweak (.bvar hi)
  have hcongr := etaLongBetaNorm_congr_term (by simp [hτ'F]) (hasType_subst hτ' hFi) ht'
  have hu := ex1_app_lam_unary_eval Γ i hi hbody ht'
  rw [eval_app (.app hhead_wt ha₀.toTerm_hasType) ha₁.toTerm_hasType,
    eval_app hhead_wt ha₀.toTerm_hasType, ex1_eval_head_sem hh hnb hhead_wt] at hu
  exact ⟨_, _, hcongr.trans hu⟩

private lemma etaLongBetaNorm_cast_eq_e1m {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ₁ τ₂ : SimpleType B} (hτ : τ₁ = τ₂)
    (ht₁ : HasType sig Γ t τ₁) (ht₂ : HasType sig Γ t τ₂) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst hτ
  exact etaLongBetaNorm_irrel ht₁ ht₂

private lemma etaLongBetaNorm_eq_cast_e1m {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ₁ τ₂ : SimpleType B} (hτ : τ₁ = τ₂)
    (ht : HasType sig Γ t τ₁) :
    etaLongBetaNorm (hτ ▸ ht) = etaLongBetaNorm ht := by
  subst hτ; rfl

private lemma relSem_symm_e1m {B F V : Type*} {τ : SimpleType B} {x y : Sem B F V τ}
    (h : RelSem B F V τ x y) : RelSem B F V τ y x := by
  induction τ with
  | base _ => intro lvl; exact (h lvl).symm
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    intro a₁ a₂ ha
    exact ih₂ (h a₂ a₁ (ih₁ ha))

private lemma ex1_unifier_inversion {τ : Subst Unit Ex1Const Ex1Var} {deg : unitInterval}
    (huni : IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob τ deg) :
    ∃ (cst : Ex1Const) (argF : NormalTerm Unit Ex1Const Ex1Var)
      (bodyG : NormalTerm Unit Ex1Const Ex1Var)
      (hargF : NormalTerm.WellTyped ex1Sig [.base ()] argF (.base ())),
      (cst = .a ∨ cst = .b ∨ cst = .c) ∧
      etaLongBetaNorm (huni.1 .F) = .lam (.base ()) (.neutral (.const cst) [argF]) ∧
      etaLongBetaNorm (huni.1 .G) = .lam (.base ()) (.lam (.base ()) bodyG) ∧
      deg ≤ ex1SimAB ∧
      ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
        (reify Unit Ex1Const Ex1Var (.base ())
          (eval hargF.toTerm_hasType
            (SemEnv.cons (idSemEnv Unit Ex1Const Ex1Var [.base (), .base ()] 0 (.base ()) rfl)
              (SemEnv.empty _ _ _))) 2)
        bodyG := by
  obtain ⟨hτ, hdeg, hμ⟩ := huni
  have hntF : NormalTerm.WellTyped ex1Sig [] (etaLongBetaNorm (hτ .F)) (.base () ⟹ .base ()) :=
    ex1Sig_varType_F ▸ etaLongBetaNorm_wellTyped (hτ .F)
  have hntG : NormalTerm.WellTyped ex1Sig [] (etaLongBetaNorm (hτ .G))
      (.base () ⟹ .base () ⟹ .base ()) :=
    ex1Sig_varType_G ▸ etaLongBetaNorm_wellTyped (hτ .G)
  generalize hntF_eq : etaLongBetaNorm (hτ .F) = ntF at hntF
  generalize hntG_eq : etaLongBetaNorm (hτ .G) = ntG at hntG
  cases hntF with
  | @lam _ _ _ bodyF hbodyF =>
    cases hntG with
    | @lam _ _ _ lamG hlamG =>
      cases hlamG with
      | @lam _ _ _ bodyG hbodyG =>
        let τ' : Subst Unit Ex1Const Ex1Var
          | .F => (NormalTerm.lam (.base ()) bodyF).toTerm
          | .G => (NormalTerm.lam (.base ()) (.lam (.base ()) bodyG)).toTerm
          | .H => .fvar .H
        have hτ' : IsWellTypedSubst ex1Sig τ'
          | .F => ex1Sig_varType_F ▸ NormalTerm.WellTyped.toTerm_hasType (.lam hbodyF)
          | .G => ex1Sig_varType_G ▸ NormalTerm.WellTyped.toTerm_hasType (.lam (.lam hbodyG))
          | .H => ex1Sig_varType_H ▸ HasType.fvar (sig := ex1Sig) (Γ := []) (X := .H)
        have hT_eq := etaLongBetaNorm_subst_congr_fv hτ hτ' ex1TermT_hasType fun X hX ↦ by
          rw [ex1TermT_fv, Finset.mem_singleton] at hX
          subst hX
          rw [hntF_eq]
          exact (etaLongBetaNorm_eq_self (.lam hbodyF)).symm.trans
            (etaLongBetaNorm_cast_eq_e1m ex1Sig_varType_F.symm
              (NormalTerm.WellTyped.lam hbodyF).toTerm_hasType (hτ' .F))
        have hS_eq := etaLongBetaNorm_subst_congr_fv hτ hτ' ex1TermS_hasType fun X hX ↦ by
          rw [ex1TermS_fv, Finset.mem_singleton] at hX
          subst hX
          rw [hntG_eq]
          exact (etaLongBetaNorm_eq_self (.lam (.lam hbodyG))).symm.trans
            (etaLongBetaNorm_cast_eq_e1m ex1Sig_varType_G.symm
              (NormalTerm.WellTyped.lam (.lam hbodyG)).toTerm_hasType (hτ' .G))
        let Γ₂ : List (SimpleType Unit) := [.base (), .base ()]
        let ρ₂ := idSemEnv Unit Ex1Const Ex1Var Γ₂
        have hF1 : HasType ex1Sig Γ₂ (.app (.fvar .F) (.bvar 1)) (.base ()) :=
          .app (ex1Sig_varType_F ▸ .fvar) (.bvar rfl)
        have hF0 : HasType ex1Sig Γ₂ (.app (.fvar .F) (.bvar 0)) (.base ()) :=
          .app (ex1Sig_varType_F ▸ .fvar) (.bvar rfl)
        have hG01 : HasType ex1Sig Γ₂ (.app (.app (.fvar .G) (.bvar 0)) (.bvar 1)) (.base ()) :=
          .app (.app (ex1Sig_varType_G ▸ .fvar) (.bvar rfl)) (.bvar rfl)
        have hG10 : HasType ex1Sig Γ₂ (.app (.app (.fvar .G) (.bvar 1)) (.bvar 0)) (.base ()) :=
          .app (.app (ex1Sig_varType_G ▸ .fvar) (.bvar rfl)) (.bvar rfl)
        let u₁ := etaLongBetaNorm (hasType_subst hτ' hF1)
        let u₂ := etaLongBetaNorm (hasType_subst hτ' hF0)
        let v₁ := etaLongBetaNorm (hasType_subst hτ' hG01)
        let v₂ := etaLongBetaNorm (hasType_subst hτ' hG10)
        have hT_form : etaLongBetaNorm (hasType_subst hτ' ex1TermT_hasType) =
            .lam (.base ()) (.lam (.base ()) (.neutral (.const .f) [u₁, u₂])) := by
          have htBody : HasType ex1Sig Γ₂
              (.app (.app (.const .f) (.app (.fvar .F) (.bvar 1)))
                (.app (.fvar .F) (.bvar 0))) (.base ()) :=
            .app (.app (ex1Sig_constType_f ▸ .const) hF1) hF0
          have htBody_apps : HasType ex1Sig Γ₂
              ((Term.const .f).apps [.app (.fvar .F) (.bvar 1), .app (.fvar .F) (.bvar 0)])
              (.base ()) :=
            HasType.apps
              (show HasType ex1Sig Γ₂ (.const .f) (mkArrow [.base (), .base ()] (.base ())) from by
                rw [mkArrow_cons, mkArrow_cons, mkArrow_nil]
                exact ex1Sig_constType_f ▸ HasType.const)
              (List.Forall₂.cons hF1 (List.Forall₂.cons hF0 List.Forall₂.nil))
          have hlam : etaLongBetaNorm (hasType_subst hτ' ex1TermT_hasType) =
              .lam (.base ()) (.lam (.base ()) (etaLongBetaNorm (hasType_subst hτ' htBody))) :=
            (etaLongBetaNorm_congr_term (by rw [ex1TermT_def]) _
              (hasType_subst hτ' (.lam (.lam htBody)))).trans
              ((etaLongBetaNorm_subst_lam hτ' (.lam htBody)).trans
                (by rw [etaLongBetaNorm_subst_lam hτ' htBody]))
          obtain ⟨argsT, happsT, hrelT⟩ := etaLongBetaNorm_subst_const_apps hτ'
            (ex1Sig_constType_f : ex1Sig.constType .f = mkArrow [.base (), .base ()] (.base ()))
            (List.Forall₂.cons hF1 (List.Forall₂.cons hF0 List.Forall₂.nil))
          rcases hrelT with _ | ⟨⟨τ₁, w₁, hu₁⟩, _ | ⟨⟨τ₂, w₂, hu₂⟩, _ | _⟩⟩
          have hτ₁ : τ₁ = .base () := w₁.unique hF1
          subst hτ₁
          have hτ₂ : τ₂ = .base () := w₂.unique hF0
          subst hτ₂
          have hu₁' :=
            hu₁.trans (etaLongBetaNorm_irrel (hasType_subst hτ' w₁) (hasType_subst hτ' hF1))
          have hu₂' :=
            hu₂.trans (etaLongBetaNorm_irrel (hasType_subst hτ' w₂) (hasType_subst hτ' hF0))
          rw [hlam, etaLongBetaNorm_congr_term (by simp only [Term.apps_cons, Term.apps_nil])
            (hasType_subst hτ' htBody) (hasType_subst hτ' htBody_apps), happsT, hu₁', hu₂']
        have hS_form : etaLongBetaNorm (hasType_subst hτ' ex1TermS_hasType) =
            .lam (.base ()) (.lam (.base ())
              (.neutral (.const .g)
                [.neutral (.const .a) [v₁], .neutral (.const .b) [v₂]])) := by
          have hsA : HasType ex1Sig Γ₂
              (.app (.const .a) (.app (.app (.fvar .G) (.bvar 0)) (.bvar 1))) (.base ()) :=
            .app (ex1Sig_constType_a ▸ .const) hG01
          have hsB : HasType ex1Sig Γ₂
              (.app (.const .b) (.app (.app (.fvar .G) (.bvar 1)) (.bvar 0))) (.base ()) :=
            .app (ex1Sig_constType_b ▸ .const) hG10
          have hsBody : HasType ex1Sig Γ₂
              (.app (.app (.const .g)
                  (.app (.const .a) (.app (.app (.fvar .G) (.bvar 0)) (.bvar 1))))
                (.app (.const .b) (.app (.app (.fvar .G) (.bvar 1)) (.bvar 0)))) (.base ()) :=
            .app (.app (ex1Sig_constType_g ▸ .const) hsA) hsB
          have hsBody_apps : HasType ex1Sig Γ₂
              ((Term.const .g).apps
                [.app (.const .a) (.app (.app (.fvar .G) (.bvar 0)) (.bvar 1)),
                 .app (.const .b) (.app (.app (.fvar .G) (.bvar 1)) (.bvar 0))]) (.base ()) :=
            HasType.apps
              (show HasType ex1Sig Γ₂ (.const .g) (mkArrow [.base (), .base ()] (.base ())) from by
                rw [mkArrow_cons, mkArrow_cons, mkArrow_nil]
                exact ex1Sig_constType_g ▸ HasType.const)
              (List.Forall₂.cons hsA (List.Forall₂.cons hsB List.Forall₂.nil))
          have hsA_apps : HasType ex1Sig Γ₂
              ((Term.const .a).apps [.app (.app (.fvar .G) (.bvar 0)) (.bvar 1)]) (.base ()) :=
            HasType.apps
              (show HasType ex1Sig Γ₂ (.const .a) (mkArrow [.base ()] (.base ())) from by
                rw [mkArrow_cons, mkArrow_nil]; exact ex1Sig_constType_a ▸ HasType.const)
              (List.Forall₂.cons hG01 List.Forall₂.nil)
          have hsB_apps : HasType ex1Sig Γ₂
              ((Term.const .b).apps [.app (.app (.fvar .G) (.bvar 1)) (.bvar 0)]) (.base ()) :=
            HasType.apps
              (show HasType ex1Sig Γ₂ (.const .b) (mkArrow [.base ()] (.base ())) from by
                rw [mkArrow_cons, mkArrow_nil]; exact ex1Sig_constType_b ▸ HasType.const)
              (List.Forall₂.cons hG10 List.Forall₂.nil)
          have hlam : etaLongBetaNorm (hasType_subst hτ' ex1TermS_hasType) =
              .lam (.base ()) (.lam (.base ()) (etaLongBetaNorm (hasType_subst hτ' hsBody))) :=
            (etaLongBetaNorm_congr_term (by rw [ex1TermS_def]) _
              (hasType_subst hτ' (.lam (.lam hsBody)))).trans
              ((etaLongBetaNorm_subst_lam hτ' (.lam hsBody)).trans
                (by rw [etaLongBetaNorm_subst_lam hτ' hsBody]))
          obtain ⟨argsG, happsG, hrelG⟩ := etaLongBetaNorm_subst_const_apps hτ'
            (ex1Sig_constType_g : ex1Sig.constType .g = mkArrow [.base (), .base ()] (.base ()))
            (List.Forall₂.cons hsA (List.Forall₂.cons hsB List.Forall₂.nil))
          rcases hrelG with _ | ⟨⟨τ₁, w₁, ha⟩, _ | ⟨⟨τ₂, w₂, hb⟩, _ | _⟩⟩
          have hτ₁ : τ₁ = .base () := w₁.unique hsA
          subst hτ₁
          have hτ₂ : τ₂ = .base () := w₂.unique hsB
          subst hτ₂
          obtain ⟨_, happsA, hrelA⟩ := etaLongBetaNorm_subst_const_apps hτ'
            (ex1Sig_constType_a : ex1Sig.constType .a = mkArrow [.base ()] (.base ()))
            (List.Forall₂.cons hG01 List.Forall₂.nil)
          rcases hrelA with _ | ⟨⟨τA, wA, hv₁⟩, _ | _⟩
          have hτA : τA = .base () := wA.unique hG01
          subst hτA
          obtain ⟨_, happsB, hrelB⟩ := etaLongBetaNorm_subst_const_apps hτ'
            (ex1Sig_constType_b : ex1Sig.constType .b = mkArrow [.base ()] (.base ()))
            (List.Forall₂.cons hG10 List.Forall₂.nil)
          rcases hrelB with _ | ⟨⟨τB, wB, hv₂⟩, _ | _⟩
          have hτB : τB = .base () := wB.unique hG10
          subst hτB
          have hv₁' :=
            hv₁.trans (etaLongBetaNorm_irrel (hasType_subst hτ' wA) (hasType_subst hτ' hG01))
          have hv₂' :=
            hv₂.trans (etaLongBetaNorm_irrel (hasType_subst hτ' wB) (hasType_subst hτ' hG10))
          have ha' : _ = NormalTerm.neutral (.const .a) [v₁] :=
            ha.trans ((etaLongBetaNorm_congr_term (by simp only [Term.apps_cons, Term.apps_nil])
              (hasType_subst hτ' w₁) (hasType_subst hτ' hsA_apps)).trans
              (happsA.trans (by rw [hv₁'])))
          have hb' : _ = NormalTerm.neutral (.const .b) [v₂] :=
            hb.trans ((etaLongBetaNorm_congr_term (by simp only [Term.apps_cons, Term.apps_nil])
              (hasType_subst hτ' w₂) (hasType_subst hτ' hsB_apps)).trans
              (happsB.trans (by rw [hv₂'])))
          rw [hlam, etaLongBetaNorm_congr_term (by simp only [Term.apps_cons, Term.apps_nil])
            (hasType_subst hτ' hsBody) (hasType_subst hτ' hsBody_apps), happsG, ha', hb']
        have hv₂_eq : v₂ = bodyG := by
          have hweakG : HasType ex1Sig ([] ++ Γ₂)
              (.lam (.base ()) (.lam (.base ()) bodyG.toTerm))
              (.base () ⟹ .base () ⟹ .base ()) :=
            .lam (.lam (HasType.weaken (Δ := Γ₂) hbodyG.toTerm_hasType))
          have htG10 : HasType ex1Sig Γ₂
              (.app (.app (.lam (.base ()) (.lam (.base ()) bodyG.toTerm)) (.bvar 1)) (.bvar 0))
              (.base ()) := .app (.app hweakG (.bvar rfl)) (.bvar rfl)
          have hcongr : v₂ = etaLongBetaNorm htG10 :=
            etaLongBetaNorm_congr_term (by simp [τ']) _ _
          have hw := relSem_eval_weaken_e1m (HasType.lam (.lam hbodyG.toTerm_hasType)) hweakG
            (ρ₀ := SemEnv.empty _ _ _) (ρ₁ := ρ₂) (fun _ _ h _ ↦ by simp at h)
          have hb1 : HasType ex1Sig Γ₂ (.bvar 1) (.base ()) := HasType.bvar rfl
          have hb0 : HasType ex1Sig Γ₂ (.bvar 0) (.base ()) := HasType.bvar rfl
          have ha1 := eval_relSem hb1 (ρ₁ := ρ₂) (ρ₂ := ρ₂)
            (fun _ _ _ ↦ relSem_reflect (fun (_ : ℕ) ↦ rfl))
          have ha0 := eval_relSem hb0 (ρ₁ := ρ₂) (ρ₂ := ρ₂)
            (fun _ _ _ ↦ relSem_reflect (fun (_ : ℕ) ↦ rfl))
          have hrel1 := hw _ _ ha1 _ _ ha0
          rw [eval_lam (.lam hbodyG.toTerm_hasType)] at hrel1
          dsimp only at hrel1
          rw [eval_lam hbodyG.toTerm_hasType, eval_bvar rfl, eval_bvar rfl] at hrel1
          have hrel_env : RelSemEnv Unit Ex1Const Ex1Var Γ₂
              (SemEnv.cons (ρ₂ 0 (.base ()) rfl)
                (SemEnv.cons (ρ₂ 1 (.base ()) rfl) (SemEnv.empty _ _ _))) ρ₂ := by
            intro i σ hi
            rcases i with _ | _ | _
            · cases hi; exact relSem_reflect (fun _ ↦ rfl)
            · cases hi; exact relSem_reflect (fun _ ↦ rfl)
            · cases hi
          have hrel2 := eval_relSem hbodyG.toTerm_hasType hrel_env
          have heval_eq : etaLongBetaNorm htG10 = etaLongBetaNorm hbodyG.toTerm_hasType := by
            change reify Unit Ex1Const Ex1Var (.base ()) (eval htG10 ρ₂) Γ₂.length =
              reify Unit Ex1Const Ex1Var (.base ()) (eval hbodyG.toTerm_hasType ρ₂) Γ₂.length
            rw [eval_app (.app hweakG hb1) hb0, eval_app hweakG hb1, eval_bvar rfl, eval_bvar rfl]
            exact (RelSem.reify_eq (relSem_symm_e1m hrel1) 2).trans (RelSem.reify_eq hrel2 2)
          exact hcongr.trans (heval_eq.trans (etaLongBetaNorm_eq_self hbodyG))
        have hdeg_eq : deg = min ex1SimFG
            (min (normalTermSim TNorm.godel ex1Rel u₁ (.neutral (.const .a) [v₁]))
              (normalTermSim TNorm.godel ex1Rel u₂ (.neutral (.const .b) [bodyG]))) := by
          rw [← hdeg, unifDegree_ex1Prob hτ]
          change normalTermSim TNorm.godel ex1Rel
            (etaLongBetaNorm (hasType_subst hτ ex1TermT_hasType))
            (etaLongBetaNorm (hasType_subst hτ ex1TermS_hasType)) = _
          rw [hT_eq, hS_eq, hT_form, hS_form, hv₂_eq]
          simp only [normalTermSim_lam_lam, ↓reduceIte, normalTermSim_neutral_neutral,
            List.length_cons, List.length_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
            foldTNorm_cons, foldTNorm_nil, TNorm.one_right, TNorm.godel_apply, ex1Rel_def]
        have hpos_u₁ : 0 < normalTermSim TNorm.godel ex1Rel u₁ (.neutral (.const .a) [v₁]) :=
          lt_of_lt_of_le (Subtype.mk_lt_mk.mpr (by rw [coe_ex1Cut]; norm_num))
            (hμ.trans (by rw [hdeg_eq]; exact (min_le_right _ _).trans (min_le_left _ _)))
        cases hbodyF with
        | neutral hhF hlenF hargsF =>
          rename_i haF τsF _ argsF
          cases haF with
          | bvar i =>
            have hzero : i = 0 ∧ τsF = [] := by
              rcases i with _ | _ <;> simp [HeadAtom.hasType_bvar] at hhF
              cases τsF <;> simp at hhF ⊢
            rcases hzero with ⟨rfl, rfl⟩
            have hnil : argsF = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenF)
            subst hnil
            have ht' : HasType ex1Sig Γ₂ (.app (.lam (.base ()) (.bvar 0)) (.bvar 1)) (.base ()) :=
              .app (.lam (.bvar rfl)) (.bvar rfl)
            have hu₁_eq : u₁ = .neutral (.bvar 1) [] :=
              (etaLongBetaNorm_congr_term (by simp [τ']) _ ht').trans
                (etaLongBetaNorm_of_evalRel_e1m ht'
                  (.app (.lam fun _ ↦ .bvar rfl _) (.bvar rfl _)) rfl)
            rw [hu₁_eq, normalTermSim_neutral_neutral] at hpos_u₁
            simp at hpos_u₁
          | fvar X =>
            have hX_ty : ex1Sig.varType X = mkArrow τsF (.base ()) := hhF
            have hu₁_fvar : ∃ args₁, u₁ = .neutral (.fvar X) args₁ := by
              cases X with
              | F =>
                rw [ex1Sig_varType_F] at hX_ty
                have hτsF : τsF = [.base ()] :=
                  (mkArrow_base_inj (τs₁ := [.base ()]) (τs₂ := τsF) hX_ty).1.symm
                subst hτsF
                rcases argsF with _ | ⟨a₀, _ | _⟩ <;> simp at hlenF
                exact ⟨[_], ex1_eval_unary_body hhF (hargsF 0 (by simp))
                  (by simp [τ']) rfl hF1 hτ'⟩
              | H =>
                rw [ex1Sig_varType_H] at hX_ty
                have hτsF : τsF = [.base ()] :=
                  (mkArrow_base_inj (τs₁ := [.base ()]) (τs₂ := τsF) hX_ty).1.symm
                subst hτsF
                rcases argsF with _ | ⟨a₀, _ | _⟩ <;> simp at hlenF
                exact ⟨[_], ex1_eval_unary_body hhF (hargsF 0 (by simp))
                  (by simp [τ']) rfl hF1 hτ'⟩
              | G =>
                rw [ex1Sig_varType_G] at hX_ty
                have hτsF : τsF = [.base (), .base ()] :=
                  (mkArrow_base_inj (τs₁ := [.base (), .base ()]) (τs₂ := τsF) hX_ty).1.symm
                subst hτsF
                rcases argsF with _ | ⟨a₀, _ | ⟨a₁, _ | _⟩⟩ <;> simp at hlenF
                obtain ⟨r₀, r₁, hu₁⟩ := ex1_eval_binary_body hhF (hargsF 0 (by simp))
                  (hargsF 1 (by simp)) (by simp [τ']) rfl hF1 hτ'
                exact ⟨[r₀, r₁], hu₁⟩
            obtain ⟨args₁, hu₁_eq⟩ := hu₁_fvar
            rw [hu₁_eq] at hpos_u₁
            have hle := lt_of_lt_of_le hpos_u₁
              (normalTermSim_neutral_le_head_e1m (.fvar X) (.const Ex1Const.a) _ _)
            simp [ex1Rel_def] at hle
          | const cst =>
            have hc_ty : ex1Sig.constType cst = mkArrow τsF (.base ()) := hhF
            cases cst with
            | f =>
              rw [ex1Sig_constType_f] at hc_ty
              have hτsF : τsF = [.base (), .base ()] :=
                (mkArrow_base_inj (τs₁ := [.base (), .base ()]) (τs₂ := τsF) hc_ty).1.symm
              subst hτsF
              rcases argsF with _ | ⟨a₀, _ | ⟨a₁, _ | _⟩⟩ <;> simp at hlenF
              obtain ⟨r₀, r₁, hu₁_eq⟩ := ex1_eval_binary_body hhF (hargsF 0 (by simp))
                (hargsF 1 (by simp)) (by simp [τ']) rfl hF1 hτ'
              change u₁ = _ at hu₁_eq
              rw [hu₁_eq, normalTermSim_neutral_neutral] at hpos_u₁
              simp at hpos_u₁
            | g =>
              rw [ex1Sig_constType_g] at hc_ty
              have hτsF : τsF = [.base (), .base ()] :=
                (mkArrow_base_inj (τs₁ := [.base (), .base ()]) (τs₂ := τsF) hc_ty).1.symm
              subst hτsF
              rcases argsF with _ | ⟨a₀, _ | ⟨a₁, _ | _⟩⟩ <;> simp at hlenF
              obtain ⟨r₀, r₁, hu₁_eq⟩ := ex1_eval_binary_body hhF (hargsF 0 (by simp))
                (hargsF 1 (by simp)) (by simp [τ']) rfl hF1 hτ'
              change u₁ = _ at hu₁_eq
              rw [hu₁_eq, normalTermSim_neutral_neutral] at hpos_u₁
              simp at hpos_u₁
            | a | b | c =>
              have hunary : ∃ c₀ : Ex1Const,
                  (c₀ = .a ∨ c₀ = .b ∨ c₀ = .c) ∧
                  ex1Sig.constType c₀ = (.base () ⟹ .base ()) ∧
                  HeadAtom.hasType ex1Sig [.base ()] (.const c₀) (mkArrow τsF (.base ())) ∧
                  ex1Sig.constType c₀ = mkArrow τsF (.base ()) ∧
                  etaLongBetaNorm (hτ .F) = .lam (.base ()) (.neutral (.const c₀) argsF) ∧
                  τ' .F = (NormalTerm.lam (.base ()) (.neutral (.const c₀) argsF)).toTerm := by
                first
                | exact ⟨.a, Or.inl rfl, ex1Sig_constType_a, hhF, hc_ty, hntF_eq, by simp [τ']⟩
                | exact ⟨.b, Or.inr (Or.inl rfl), ex1Sig_constType_b, hhF, hc_ty,
                    hntF_eq, by simp [τ']⟩
                | exact ⟨.c, Or.inr (Or.inr rfl), ex1Sig_constType_c, hhF, hc_ty,
                    hntF_eq, by simp [τ']⟩
              rcases hunary with ⟨c₀, hc₀, hc_unary, hhF', hc_ty', hntF_eq', hτ'F'⟩
              have hτsF : τsF = [.base ()] := by
                rw [hc_unary] at hc_ty'
                exact (mkArrow_base_inj (τs₁ := [.base ()]) (τs₂ := τsF) hc_ty').1.symm
              subst hτsF
              rcases argsF with _ | ⟨argF, _ | _⟩ <;> simp at hlenF
              have hargF : NormalTerm.WellTyped ex1Sig [.base ()] argF (.base ()) :=
                hargsF 0 (by simp)
              have hτ'F'_term :
                  τ' .F = .lam (.base ()) (.app (HeadAtom.const c₀).toTerm argF.toTerm) := by
                simpa [NormalTerm.toTerm_lam, NormalTerm.toTerm_neutral,
                  Term.apps_cons, Term.apps_nil] using hτ'F'
              have hu₁_eq := ex1_eval_unary_body hhF' hargF hτ'F'_term rfl hF1 hτ'
              have hu₂_eq := ex1_eval_unary_body hhF' hargF hτ'F'_term (i := 0) rfl hF0 hτ'
              have hle_a : ex1Rel (.const c₀) (.const .a) ≤ ex1SimAB ∨
                  ex1Rel (.const c₀) (.const .b) ≤ ex1SimAB := by
                rcases hc₀ with rfl | rfl | rfl
                · exact Or.inr (by rw [ex1Rel_def])
                · exact Or.inl (by rw [ex1Rel_def])
                · exact Or.inl (by
                    rw [← Subtype.coe_le_coe, ex1Rel_def, coe_ex1SimAB, coe_halfUnitInterval]
                    norm_num)
              have hdeg_le : deg ≤ ex1SimAB := by
                have hda : deg ≤ ex1Rel (.const c₀) (.const .a) := by
                  have h1 : deg ≤ normalTermSim TNorm.godel ex1Rel u₁ (.neutral (.const .a) [v₁]) :=
                    by rw [hdeg_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
                  dsimp only [u₁] at h1
                  rw [hu₁_eq] at h1
                  exact h1.trans (normalTermSim_neutral_le_head_e1m _ (.const Ex1Const.a) _ _)
                have hdb : deg ≤ ex1Rel (.const c₀) (.const .b) := by
                  have h2 :
                      deg ≤ normalTermSim TNorm.godel ex1Rel u₂ (.neutral (.const .b) [bodyG]) :=
                    by rw [hdeg_eq]; exact (min_le_right _ _).trans (min_le_right _ _)
                  dsimp only [u₂] at h2
                  rw [hu₂_eq] at h2
                  exact h2.trans (normalTermSim_neutral_le_head_e1m _ (.const Ex1Const.b) _ _)
                rcases hle_a with h | h <;> first | exact hda.trans h | exact hdb.trans h
              have hcut_u₂ : ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
                  (reify Unit Ex1Const Ex1Var (.base ())
                    (eval hargF.toTerm_hasType (SemEnv.cons (ρ₂ 0 (.base ()) rfl)
                      (SemEnv.empty _ _ _))) 2) bodyG := by
                have h2 :
                    ex1Cut ≤ normalTermSim TNorm.godel ex1Rel u₂ (.neutral (.const .b) [bodyG]) :=
                  hμ.trans (by rw [hdeg_eq]; exact (min_le_right _ _).trans (min_le_right _ _))
                dsimp only [u₂] at h2
                rw [hu₂_eq, normalTermSim_neutral_neutral] at h2
                simp only [List.length_singleton, ↓reduceIte, List.zipWith_cons_cons,
                  List.zipWith_nil_left, foldTNorm_cons, foldTNorm_nil, TNorm.one_right,
                  TNorm.godel_apply] at h2
                exact h2.trans (min_le_right _ _)
              exact ⟨c₀, argF, bodyG, hargF, hc₀, hntF_eq.symm.trans hntF_eq', rfl,
                hdeg_le, hcut_u₂⟩

private lemma ex1Subst_moreGeneral_const_unifier (c₀ : Ex1Const)
    (hc₀ : c₀ = .a ∨ c₀ = .b ∨ c₀ = .c) (σ₀ : Subst Unit Ex1Const Ex1Var)
    (hσ₀_wt : IsWellTypedSubst ex1Sig σ₀)
    (hσ₀_F : σ₀ .F = .lam (.base ()) (.app (.const c₀) (.app (.fvar .H) (.bvar 0))))
    (hσ₀_G : σ₀ .G = .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0))))
    {τ : Subst Unit Ex1Const Ex1Var} {deg : unitInterval}
    (huni : IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob τ deg) :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars σ₀ τ := by
  obtain ⟨cst, argF, bodyG, hargF, hc, hnormF, hnormG, _, hsim_arg⟩ := ex1_unifier_inversion huni
  let ψ : Subst Unit Ex1Const Ex1Var
    | .F => .fvar .F
    | .G => .fvar .G
    | .H => .lam (.base ()) argF.toTerm
  have hψ : IsWellTypedSubst ex1Sig ψ
    | .F => .fvar
    | .G => .fvar
    | .H => ex1Sig_varType_H ▸ .lam hargF.toTerm_hasType
  have hc_unary : ex1Sig.constType c₀ = (.base () ⟹ .base ()) := by
    rcases hc₀ with rfl | rfl | rfl
    · exact ex1Sig_constType_a
    · exact ex1Sig_constType_b
    · exact ex1Sig_constType_c
  refine ⟨ψ, hψ, fun X hX ↦ ?_⟩
  simp only [ex1Vars_def, Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl
  · refine ⟨hasType_subst hψ (hσ₀_wt .F), huni.1 .F, ?_⟩
    change ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst hψ (hσ₀_wt .F))) (etaLongBetaNorm (huni.1 .F))
    have hF_term : (σ₀ .F).subst ψ =
        .lam (.base ()) (.app (.const c₀) (.app (.lam (.base ()) argF.toTerm) (.bvar 0))) := by
      simp [hσ₀_F, ψ]
    have hlam_weak₁ : HasType ex1Sig ([] ++ [.base ()])
        (.lam (.base ()) argF.toTerm) (.base () ⟹ .base ()) :=
      (HasType.lam hargF.toTerm_hasType).weaken (Δ := [.base ()])
    have htF_lam : HasType ex1Sig []
        (.lam (.base ()) (.app (.const c₀) (.app (.lam (.base ()) argF.toTerm) (.bvar 0))))
        (.base () ⟹ .base ()) :=
      .lam (.app (hc_unary ▸ HasType.const) (.app hlam_weak₁ (.bvar rfl)))
    have htF_body : HasType ex1Sig [.base ()]
        (.app (.const c₀) (.app (.lam (.base ()) argF.toTerm) (.bvar 0))) (.base ()) :=
      .app (hc_unary ▸ HasType.const) (.app hlam_weak₁ (.bvar rfl))
    have hconst_app :
        etaLongBetaNorm (HasType.app hlam_weak₁
          (HasType.bvar (rfl : ([SimpleType.base ()])[0]? = some (.base ())))) = argF := by
      have hu := ex1_app_lam_unary_eval [.base ()] 0 rfl hargF.toTerm_hasType
        (.app hlam_weak₁ (.bvar rfl))
      have hrel_env : RelSemEnv Unit Ex1Const Ex1Var [.base ()]
          (SemEnv.cons (idSemEnv Unit Ex1Const Ex1Var [.base ()] 0 (.base ()) rfl)
            (SemEnv.empty _ _ _))
          (idSemEnv Unit Ex1Const Ex1Var [.base ()]) := by
        intro i σ hi
        rcases i with _ | _
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          exact relSem_reflect (fun _ ↦ rfl)
        · simp at hi
      exact hu.trans
        ((RelSem.reify_eq (eval_relSem hargF.toTerm_hasType hrel_env) 1).trans
          (etaLongBetaNorm_eq_self hargF))
    have hF_sub : etaLongBetaNorm (hasType_subst hψ (hσ₀_wt .F)) =
        .lam (.base ()) (.neutral (.const c₀) [argF]) := by
      have ht_arg : HasType ex1Sig [.base ()]
          (.app (.lam (.base ()) argF.toTerm) (.bvar 0)) (.base ()) :=
        HasType.app hlam_weak₁ (HasType.bvar (Γ := [.base ()]) (i := 0) rfl)
      have htF_apps : HasType ex1Sig [.base ()]
          ((Term.const c₀).apps [.app (.lam (.base ()) argF.toTerm) (.bvar 0)]) (.base ()) :=
        HasType.apps
          (show HasType ex1Sig [.base ()] (.const c₀) (mkArrow [.base ()] (.base ())) from by
            rw [mkArrow_cons, mkArrow_nil]; exact hc_unary ▸ HasType.const)
          (List.Forall₂.cons ht_arg List.Forall₂.nil)
      obtain ⟨argsF, happsF, hrelF⟩ := etaLongBetaNorm_subst_const_apps (isWellTypedSubst_id ex1Sig)
        (hc_unary : ex1Sig.constType c₀ = mkArrow [.base ()] (.base ()))
        (List.Forall₂.cons ht_arg List.Forall₂.nil)
      rcases hrelF with _ | ⟨⟨τF, wF, harg⟩, _ | _⟩
      have hτF : τF = .base () := wF.unique ht_arg
      subst hτF
      have hbody_eq : etaLongBetaNorm htF_body = .neutral (.const c₀) [argF] := by
        have hcongr_id := etaLongBetaNorm_congr_term
          (by simp [Term.apps_cons, Term.apps_nil, subst_id]) htF_body
          (hasType_subst (isWellTypedSubst_id ex1Sig) htF_apps)
        have harg'' : _ = argF :=
          harg.trans ((etaLongBetaNorm_congr_term
            (subst_id ((Term.lam (.base ()) argF.toTerm).app (.bvar 0)))
            (hasType_subst (isWellTypedSubst_id ex1Sig) wF) ht_arg).trans hconst_app)
        rw [hcongr_id, happsF, harg'']
      have hlam_id : etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) htF_lam) =
          .lam (.base ()) (etaLongBetaNorm htF_body) := by
        have h1 := etaLongBetaNorm_subst_lam (isWellTypedSubst_id ex1Sig) htF_body
        exact h1.trans (by rw [etaLongBetaNorm_congr_term (subst_id _) _ htF_body])
      have hcast :
          etaLongBetaNorm (hasType_subst hψ (hσ₀_wt .F)) =
          etaLongBetaNorm (ex1Sig_varType_F ▸
            hasType_subst (isWellTypedSubst_id ex1Sig) htF_lam) :=
        etaLongBetaNorm_congr_term (hF_term.trans (subst_id _).symm)
          (hasType_subst hψ (hσ₀_wt .F))
          (ex1Sig_varType_F ▸ hasType_subst (isWellTypedSubst_id ex1Sig) htF_lam)
      exact hcast.trans ((etaLongBetaNorm_eq_cast_e1m ex1Sig_varType_F.symm _).trans
        (hlam_id.trans (by rw [hbody_eq])))
    rw [hF_sub, hnormF]
    simp only [normalTermSim_lam_lam, ↓reduceIte, normalTermSim_neutral_neutral,
      List.length_singleton, List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons,
      foldTNorm_nil, TNorm.one_right,
      (normalTermSim_proximity TNorm.godel ex1Rel_isSimilarityRel.isProximityRel).refl argF]
    rw [← Subtype.coe_le_coe]
    rcases hc₀ with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      simp [ex1Rel_def, coe_ex1Cut, coe_ex1SimAB, coe_halfUnitInterval] <;> norm_num
  · refine ⟨hasType_subst hψ (hσ₀_wt .G), huni.1 .G, ?_⟩
    change ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst hψ (hσ₀_wt .G))) (etaLongBetaNorm (huni.1 .G))
    have hG_term : (σ₀ .G).subst ψ =
        .lam (.base ()) (.lam (.base ()) (.app (.lam (.base ()) argF.toTerm) (.bvar 0))) := by
      simp [hσ₀_G, ψ]
    let Γ₂ : List (SimpleType Unit) := [.base (), .base ()]
    have hlam_weak₂ : HasType ex1Sig ([] ++ Γ₂)
        (.lam (.base ()) argF.toTerm) (.base () ⟹ .base ()) :=
      (HasType.lam hargF.toTerm_hasType).weaken (Δ := Γ₂)
    have htG_lam : HasType ex1Sig []
        (.lam (.base ()) (.lam (.base ()) (.app (.lam (.base ()) argF.toTerm) (.bvar 0))))
        (.base () ⟹ .base () ⟹ .base ()) :=
      .lam (.lam (.app hlam_weak₂ (.bvar rfl)))
    have htG_body : HasType ex1Sig Γ₂
        (.app (.lam (.base ()) argF.toTerm) (.bvar 0)) (.base ()) :=
      .app hlam_weak₂ (.bvar rfl)
    have hG_sub : etaLongBetaNorm (hasType_subst hψ (hσ₀_wt .G)) =
        .lam (.base ()) (.lam (.base ())
          (reify Unit Ex1Const Ex1Var (.base ())
            (eval hargF.toTerm_hasType
              (SemEnv.cons (idSemEnv Unit Ex1Const Ex1Var Γ₂ 0 (.base ()) rfl)
                (SemEnv.empty _ _ _))) 2)) := by
      have hlam_id : etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) htG_lam) =
          .lam (.base ()) (.lam (.base ()) (etaLongBetaNorm htG_body)) := by
        have h1 := etaLongBetaNorm_subst_lam (isWellTypedSubst_id ex1Sig) (.lam htG_body)
        have h2 := etaLongBetaNorm_subst_lam (isWellTypedSubst_id ex1Sig) htG_body
        exact h1.trans (by rw [h2, etaLongBetaNorm_congr_term (subst_id _) _ htG_body])
      have hcast :
          etaLongBetaNorm (hasType_subst hψ (hσ₀_wt .G)) =
          etaLongBetaNorm (ex1Sig_varType_G ▸
            hasType_subst (isWellTypedSubst_id ex1Sig) htG_lam) :=
        etaLongBetaNorm_congr_term (hG_term.trans (subst_id _).symm)
          (hasType_subst hψ (hσ₀_wt .G))
          (ex1Sig_varType_G ▸ hasType_subst (isWellTypedSubst_id ex1Sig) htG_lam)
      exact hcast.trans ((etaLongBetaNorm_eq_cast_e1m ex1Sig_varType_G.symm _).trans
        (hlam_id.trans (by
          rw [ex1_app_lam_unary_eval Γ₂ 0 rfl hargF.toTerm_hasType htG_body]; rfl)))
    rw [hG_sub, hnormG]
    simpa only [normalTermSim_lam_lam, ↓reduceIte] using hsim_arg

/-- The maximum unification degree over all `(R, 0.4)`-unifiers of Example 1 is `0.6` (`ex1SimAB`)
(`TR-DK-Fuzzy-hopu.tex`, lines 372–375). -/
theorem ex1_max_degree :
    ∀ (τ' : Subst Unit Ex1Const Ex1Var) (deg' : unitInterval),
      IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob τ' deg' → deg' ≤ ex1SimAB := by
  intro τ' deg' huni
  obtain ⟨_, _, _, _, _, _, _, hdeg_le, _⟩ := ex1_unifier_inversion huni
  exact hdeg_le

/-- `σ₁ = {F ↦ λ x. a(H(x)), G ↦ λ y. λ x. H(x)}` is a most general `(R, 0.4)`-unifier (`IsMGU`)
of Example 1 (`TR-DK-Fuzzy-hopu.tex`, line 372). -/
theorem ex1_isMGU_1 :
    IsMGU TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst1 := by
  refine ⟨⟨ex1SimAB, ex1_isUnifier_1⟩, fun ϑ deg' huni ↦ ?_⟩
  rw [ex1Prob_fv]
  exact ex1Subst_moreGeneral_const_unifier .a (Or.inl rfl) ex1Subst1 ex1Subst1_wellTyped
    ex1Subst1_F ex1Subst1_G huni

/-- `σ₂ = {F ↦ λ x. b(H(x)), G ↦ λ y. λ x. H(x)}` is a most general `(R, 0.4)`-unifier (`IsMGU`)
of Example 1 (`TR-DK-Fuzzy-hopu.tex`, line 372). -/
theorem ex1_isMGU_2 :
    IsMGU TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst2 := by
  refine ⟨⟨ex1SimAB, ex1_isUnifier_2⟩, fun ϑ deg' huni ↦ ?_⟩
  rw [ex1Prob_fv]
  exact ex1Subst_moreGeneral_const_unifier .b (Or.inr (Or.inl rfl)) ex1Subst2 ex1Subst2_wellTyped
    ex1Subst2_F ex1Subst2_G huni

/-- `σ₃ = {F ↦ λ x. c(H(x)), G ↦ λ y. λ x. H(x)}` is a most general `(R, 0.4)`-unifier (`IsMGU`)
of Example 1 despite its sub-maximal degree `0.5` (`TR-DK-Fuzzy-hopu.tex`, lines 372–375). -/
theorem ex1_isMGU_3 :
    IsMGU TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst3 := by
  refine ⟨⟨halfUnitInterval, ex1_isUnifier_3⟩, fun ϑ deg' huni ↦ ?_⟩
  rw [ex1Prob_fv]
  exact ex1Subst_moreGeneral_const_unifier .c (Or.inr (Or.inr rfl)) ex1Subst3 ex1Subst3_wellTyped
    ex1Subst3_F ex1Subst3_G huni

/-- Strict non-maximality of degree `0.5` (`σ₃`, `σ₅`) relative to the maximum unification degree
`0.6` (`ex1SimAB`) in Example 1 (`TR-DK-Fuzzy-hopu.tex`, lines 373–375). -/
theorem ex1_half_lt_max_degree : halfUnitInterval < ex1SimAB := by
  rw [← Subtype.coe_lt_coe]
  simp only [coe_halfUnitInterval, coe_ex1SimAB]
  norm_num

end Example1MGU

end Papers.arxiv_2507_13208
