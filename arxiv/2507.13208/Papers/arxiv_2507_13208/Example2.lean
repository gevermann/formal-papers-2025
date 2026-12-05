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

public import Papers.arxiv_2507_13208.Example2Setup

import Mathlib.Tactic

/-!
# Worked Unification Example 2 (Section 3)

This module formalizes **Example 2** (`\label{exmp:unif}`, `TR-DK-Fuzzy-hopu.tex`, lines 473–498)
from Dundua and Kutsia (`arXiv:2507.13208v1`), tracing `hopsu` step-by-step on the problem
`λ x. λ y. f(F(x), F(y)) ≃^? λ x. λ y. g(a(G(y, x)), b(G(x, y)))` from Example 1:

1. `ex2_hopsu_cut_04`: at cut $\mu = 0.4$, `hopsu` steps `Abs → Abs → Dec(0.8) → LF → Dec(0.6) →
   SV` and computes an answer $(\sigma, 0.6)$ that is an `IsMGU` of `ex2Eq` achieving the maximal
   unification degree $0.6$, is $(\mathcal{R}, 1)$-equivalent on $\{F, G\}$ to $\sigma_1$
   (`ex2Subst1 (.inl .H)`, i.e., exact $\alpha\beta\eta$-equivalence up to renaming of $H$), and
   is separated from the second selection branch ($\sigma \npreceq_{\mathcal{R}, 1}^{\{F, G\}}
   \sigma_2$).
2. `ex2_hopsu_second_branch`: selecting the second subequation $F(y) \simeq^? b(G(x, y))$ first
   after decomposition yields an answer $(\sigma, 0.6)$ that is also a degree-maximal `IsMGU` of
   `ex2Eq`, is $(\mathcal{R}, 1)$-equivalent on $\{F, G\}$ to $\sigma_2$ (`ex2Subst2 (.inl .H)`,
   exact $\alpha\beta\eta$-equivalence up to renaming of $H$), and is separated from the first
   selection branch ($\sigma \npreceq_{\mathcal{R}, 1}^{\{F, G\}} \sigma_1$).
3. `ex2_hopsu_cut_07_fail`: at cut $\mu = 0.7$, `hopsu` steps `Abs → Abs → Dec(0.8) → LF` to
   $\{a(H_2(y)) \simeq^? b(H_2(y))\}$ and then fails (`0.8 ∧ 0.6 = 0.6 < 0.7`).
4. `ex2_hopsu_cut_1_fail`: at crisp cut $\mu = 1$, `hopsu` steps `Abs → Abs → Fail` due to the
   mismatch between $f$ and $g$ (`1 ∧ 0.8 = 0.8 < 1`).

## Main declarations

- `ex2_hopsu_cut_04`, `ex2_hopsu_second_branch`, `ex2_hopsu_cut_07_fail`, `ex2_hopsu_cut_1_fail`:
  exact `hopsu` traces, computed answers, crisp MGU equivalence and branch separation, and
  degree-maximality for Example 2.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3, Example 2 (`\label{exmp:unif}`, lines 473–498): `ex2_hopsu_cut_04`,
  `ex2_hopsu_second_branch`, `ex2_hopsu_cut_07_fail`, `ex2_hopsu_cut_1_fail`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section LocalHelpers

private lemma evalRel_const_cast {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {c : F} {τ : SimpleType B} (hc : sig.constType c = τ)
    (ρ : SemEnv B F V Γ) :
    EvalRel sig (.const c) ρ (reflect B F V τ (fun _ ↦ .neutral (.const c) [])) := by
  subst hc; exact .const ρ

private lemma evalRel_fvar_cast {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {X : V} {τ : SimpleType B} (hX : sig.varType X = τ)
    (ρ : SemEnv B F V Γ) :
    EvalRel sig (.fvar X) ρ (reflect B F V τ (fun _ ↦ .neutral (.fvar X) [])) := by
  subst hX; exact .fvar ρ

private lemma etaLongBetaNorm_congr_e2 {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht : t₁ = t₂) (hτ : τ₁ = τ₂) (h₁ : HasType sig Γ t₁ τ₁) (h₂ : HasType sig Γ t₂ τ₂) :
    etaLongBetaNorm h₁ = etaLongBetaNorm h₂ := by
  subst ht; subst hτ; exact etaLongBetaNorm_irrel h₁ h₂

private lemma hasType_ex2Const {Γ : List (SimpleType Unit)} {c₀ : Ex1Const} {τ : SimpleType Unit}
    (hc : ex2Sig.constType c₀ = τ) : HasType ex2Sig Γ (.const c₀) τ :=
  hc ▸ HasType.const

private lemma hasType_ex2FVar {Γ : List (SimpleType Unit)} {X : Ex2Var} {τ : SimpleType Unit}
    (hX : ex2Sig.varType X = τ) : HasType ex2Sig Γ (.fvar X) τ :=
  hX ▸ HasType.fvar

private lemma etaLongBetaNorm_of_evalRel_e2 {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {v : Sem B F V τ} {nt : NormalTerm B F V}
    (hv : EvalRel sig t (idSemEnv B F V Γ) v)
    (hreify : reify B F V τ v Γ.length = nt) :
    etaLongBetaNorm ht = nt := by
  change reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length = nt
  rw [(eval_spec ht (idSemEnv B F V Γ)).unique hv]
  exact hreify

private lemma patternUnifEq_ext_e2 {B F V : Type*} {sig : Signature B F V}
    {e₁ e₂ : PatternUnifEq sig}
    (hc : e₁.ctx = e₂.ctx) (hl : e₁.lhs = e₂.lhs) (hr : e₁.rhs = e₂.rhs) (ht : e₁.ty = e₂.ty) :
    e₁ = e₂ := by
  cases e₁; cases e₂; dsimp at hc hl hr ht; subst hc hl hr ht; rfl

private lemma projFlexTerm_def_e2 {B : Type*} {V : Type*} (F : Type*) (xs : List ℕ)
    (τs : List (SimpleType B)) (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma posInBoundVars_def_e2 (xs zs : List ℕ) :
    posInBoundVars xs zs = zs.map (fun z ↦ xs.length - 1 - xs.idxOf z) := rfl

private lemma decSubEqs_def_e2 {B F V : Type*} {sig : Signature B F V}
    (ctx : List (SimpleType B)) (ts ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
    (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig ctx (σs[k]'(hlen_t ▸ hk)))
    (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig ctx (σs[k]'(hlen_s ▸ hk)))
    (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
    decSubEqs ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat =
      List.ofFn fun k : Fin σs.length ↦
        { ctx := ctx
          lhs := ts[k.1]'(by omega)
          rhs := ss[k.1]'(by omega)
          ty := σs[k.1]
          lhs_wt := hts_wt k.1 (by omega)
          rhs_wt := hss_wt k.1 (by omega)
          lhs_pat := hts_pat (ts[k.1]'(by omega)) (List.getElem_mem (by omega))
          rhs_pat := hss_pat (ss[k.1]'(by omega)) (List.getElem_mem (by omega)) } :=
  rfl

private lemma stepsu_sound_rtc {B F V : Type*} [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)} (hR : IsProximityRel R_A)
    {μ : unitInterval} {hfresh : HasFreshVars sig} :
    ∀ {C₁ C₂ : UnifConfig sig},
      Relation.ReflTransGen (StepSU sig TNorm.godel R_A μ hfresh) C₁ C₂ →
      ∀ {P₁ P₂ : PatternUnifProb sig} {σ₁ σ₂ : Subst B F V} {deg₁ deg₂ : unitInterval}
        {used₁ used₂ : Finset V},
        C₁ = .running P₁ σ₁ deg₁ used₁ →
        C₂ = .running P₂ σ₂ deg₂ used₂ →
        ∀ {τ₂ : Subst B F V} {deg₂_P : unitInterval},
          IsUnifier TNorm.godel R_A μ P₂.toUnifProb τ₂ deg₂_P →
          ∃ (ϑ : Subst B F V) (deg_step : unitInterval),
            σ₂ = compSubst σ₁ ϑ ∧
            deg₂ = TNorm.godel deg₁ deg_step ∧
            IsUnifier TNorm.godel R_A μ P₁.toUnifProb
              (compSubst ϑ τ₂) (TNorm.godel deg_step deg₂_P) := by
  intro C₁ C₂ hrtc
  induction hrtc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro P₁ P₂ σ₁ σ₂ deg₁ deg₂ used₁ used₂ hC₁ hC₂ τ₂ deg₂_P huni₂
    subst hC₁; cases hC₂
    refine ⟨idSubst, 1, (comp_idSubst σ₁).symm, (TNorm.godel.one_right deg₁).symm, ?_⟩
    simpa [idSubst_comp, TNorm.godel.one_left] using huni₂
  | @head C₁ C_mid hstep hrest ih =>
    intro P₁ P₂ σ₁ σ₂ deg₁ deg₂ used₁ used₂ hC₁ hC₂ τ₂ deg₂_P huni₂
    subst hC₁
    cases C_mid with
    | fail =>
      exfalso
      have hnf : Relation.IsNormalForm (StepSU sig TNorm.godel R_A μ hfresh) .fail :=
        (isNormalForm_stepSU_iff sig TNorm.godel R_A μ hfresh .fail).mpr (Or.inl rfl)
      rcases Relation.ReflTransGen.cases_head hrest with h | ⟨C', h, _⟩
      · cases h; cases hC₂
      · exact hnf C' h
    | running P_mid σ_mid deg_mid used_mid =>
      obtain ⟨ϑ₁, deg_s₁, _, hσ_mid, hdeg_mid, hsound₁⟩ := stepsu_sound hR hstep
      obtain ⟨ϑ₂, deg_s₂, hσ₂, hdeg₂, huni_mid⟩ := ih rfl hC₂ huni₂
      refine ⟨compSubst ϑ₁ ϑ₂, TNorm.godel deg_s₁ deg_s₂, ?_, ?_, ?_⟩
      · rw [hσ₂, hσ_mid, compSubst_assoc]
      · rw [hdeg₂, hdeg_mid, TNorm.godel.assoc]
      · rw [compSubst_assoc, TNorm.godel.assoc]
        exact hsound₁ huni_mid

private lemma stepsu_complete_prefix {B F V : Type*} [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ d : unitInterval} (hd_pos : 0 < d) {hfresh : HasFreshVars sig} {V_init : Finset V} :
    ∀ {C₁ C₂ : UnifConfig sig},
      Relation.ReflTransGen (StepSU sig TNorm.godel R_A μ hfresh) C₁ C₂ →
      ∀ {P₁ P₂ : PatternUnifProb sig} {σ₁ σ₂ : Subst B F V} {deg₁ deg₂ : unitInterval}
        {used₁ used₂ : Finset V} {τ₁ : Subst B F V} (hτ₁ : IsWellTypedSubst sig τ₁),
        C₁ = .running P₁ σ₁ deg₁ used₁ →
        C₂ = .running P₂ σ₂ deg₂ used₂ →
        StepSUConfigInv sig V_init C₁ →
        d ≤ deg₁ →
        d ≤ unifDegree TNorm.godel R_A P₁.toUnifProb hτ₁ →
        (∀ X ∉ used₁, τ₁ X = .fvar X) →
        ∃ (τ₂ : Subst B F V) (hτ₂ : IsWellTypedSubst sig τ₂)
          (θ : Subst B F V) (hθ : IsWellTypedSubst sig θ),
          σ₂ = compSubst σ₁ θ ∧
          d ≤ deg₂ ∧
          d ≤ unifDegree TNorm.godel R_A P₂.toUnifProb hτ₂ ∧
          (∀ X ∉ used₂, τ₂ X = .fvar X) ∧
          ∀ X ∈ used₁, d ≤ termSim TNorm.godel R_A (hasType_subst hτ₂ (hθ X)) (hτ₁ X) := by
  intro C₁ C₂ hrtc
  induction hrtc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro P₁ P₂ σ₁ σ₂ deg₁ deg₂ used₁ used₂ τ₁ hτ₁ hC₁ hC₂ _ hd₁ hd_P₁ hτ₁_none
    subst hC₁; cases hC₂
    refine ⟨τ₁, hτ₁, idSubst, isWellTypedSubst_id sig, (comp_idSubst σ₁).symm, hd₁, hd_P₁,
      hτ₁_none, fun X _ ↦ ?_⟩
    rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
      (etaLongBetaNorm_congr_term (by simp) _ _)]
    exact le_top
  | @head C₁ C_mid hstep hrest ih =>
    intro P₁ P₂ σ₁ σ₂ deg₁ deg₂ used₁ used₂ τ₁ hτ₁ hC₁ hC₂ hinv hd₁ hd_P₁ hτ₁_none
    subst hC₁
    cases P₁ with
    | nil => cases hstep
    | cons eq₁ P₀ =>
      cases C_mid with
      | fail =>
        exfalso
        have hnf : Relation.IsNormalForm (StepSU sig TNorm.godel R_A μ hfresh) .fail :=
          (isNormalForm_stepSU_iff sig TNorm.godel R_A μ hfresh .fail).mpr (Or.inl rfl)
        rcases Relation.ReflTransGen.cases_head hrest with h | ⟨C', h, _⟩
        · cases h; cases hC₂
        · exact hnf C' h
      | running P_mid σ_mid deg_mid used_mid =>
        have hinv_mid := stepSU_preserves_inv hinv hstep
        obtain ⟨ϑ, deg_step, τ_mid, hϑ, hτ_mid, hσ_mid, hdeg_mid, hd_step, hϑ_fv, _, _, hd_P_mid,
          hτ_mid_none, _, _, hsim_used⟩ :=
          stepsu_complete_step hA hR hinv hstep hd_pos hτ₁ hd_P₁ hτ₁_none
        have hd_mid : d ≤ deg_mid := by
          rw [hdeg_mid, TNorm.godel_apply]
          exact le_min hd₁ hd_step
        obtain ⟨τ₂, hτ₂, θ₂, hθ₂, hσ₂, hd₂, hd_P₂, hτ₂_none, hsim₂⟩ :=
          ih hτ_mid rfl hC₂ hinv_mid hd_mid hd_P_mid hτ_mid_none
        refine ⟨τ₂, hτ₂, compSubst ϑ θ₂, hϑ.comp hθ₂, ?_, hd₂, hd_P₂, hτ₂_none, fun X hX ↦ ?_⟩
        · rw [hσ₂, hσ_mid, compSubst_assoc]
        · have hL : d ≤ termSim TNorm.godel R_A
              (hasType_subst (hθ₂.comp hτ₂) (hϑ X)) (hasType_subst hτ_mid (hϑ X)) := by
            refine termSim_subst_congr_fv hA hR.isProximityRel (hθ₂.comp hτ₂) hτ_mid (hϑ X)
              fun Y hY ↦ ?_
            have hsimY := hsim₂ Y (hϑ_fv X hX hY)
            have hcongr := termSim_congr_eta TNorm.godel R_A
              (hasType_subst hτ₂ (hθ₂ Y)) (hτ_mid Y) ((hθ₂.comp hτ₂) Y) (hτ_mid Y)
              (etaLongBetaNorm_irrel _ _) rfl
            exact hsimY.trans_eq hcongr
          have hR' := hsim_used X hX
          have htr := (termSim_similarity TNorm.godel hR
            (hasType_subst (hθ₂.comp hτ₂) (hϑ X)) (hasType_subst hτ_mid (hϑ X)) (hτ₁ X)).2.2
          rw [TNorm.godel_apply] at htr
          have hmid := (le_min hL hR').trans htr
          have hcomp_eq :
              etaLongBetaNorm (hasType_subst hτ₂ ((hϑ.comp hθ₂) X)) =
              etaLongBetaNorm (hasType_subst (hθ₂.comp hτ₂) (hϑ X)) :=
            etaLongBetaNorm_congr_term (by simp [compSubst_apply, subst_comp]) _ _
          exact hmid.trans_eq (termSim_congr_eta TNorm.godel R_A _ _ _ _ hcomp_eq.symm rfl)

private lemma ex2Eq_unifDegree_restrict {τ' : Subst Unit Ex1Const Ex2Var}
    (hτ' : IsWellTypedSubst ex2Sig τ') :
    unifDegree TNorm.godel ex2Rel (PatternUnifProb.toUnifProb [ex2Eq])
        (hτ'.restrict (V₀ := {.inl .F, .inl .G})) =
      unifDegree TNorm.godel ex2Rel (PatternUnifProb.toUnifProb [ex2Eq]) hτ' := by
  rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil,
    unifDegree_cons, unifDegree_cons,
    unifDegree_nil TNorm.godel ex2Rel (hτ'.restrict (V₀ := {.inl .F, .inl .G})),
    unifDegree_nil TNorm.godel ex2Rel hτ',
    TNorm.godel.one_right, TNorm.godel.one_right]
  have hagree : ∀ X ∈ ({.inl .F, .inl .G} : Finset Ex2Var),
      restrictSubst {.inl .F, .inl .G} τ' X = τ' X := fun X hX ↦ by
    simp [restrictSubst_apply, hX]
  have hL : ex2Eq.toUnifEq.lhs.subst (restrictSubst {.inl .F, .inl .G} τ') =
      ex2Eq.toUnifEq.lhs.subst τ' :=
    subst_eq_of_eqOn_fv fun X hX ↦ hagree X (by
      rw [← ex2Eq_fv_eq, PatternUnifEq.fv_apply]; exact Finset.mem_union_left _ hX)
  have hR : ex2Eq.toUnifEq.rhs.subst (restrictSubst {.inl .F, .inl .G} τ') =
      ex2Eq.toUnifEq.rhs.subst τ' :=
    subst_eq_of_eqOn_fv fun X hX ↦ hagree X (by
      rw [← ex2Eq_fv_eq, PatternUnifEq.fv_apply]; exact Finset.mem_union_right _ hX)
  exact termSim_congr_eta TNorm.godel ex2Rel _ _ _ _
    (etaLongBetaNorm_congr_term hL _ _) (etaLongBetaNorm_congr_term hR _ _)

end LocalHelpers

/-! ### Example 2 Main Theorems (`\label{exmp:unif}`, Lines 473–498) -/

section Example2

private lemma ex2_dec_sv_trace
    {c₁ c₂ : Ex1Const} (hc : (c₁ = .a ∧ c₂ = .b) ∨ (c₁ = .b ∧ c₂ = .a))
    {idx : ℕ} (hidx : idx = 0 ∨ idx = 1)
    {H₂ : Ex2Var} (hH₂_ty : ex2Sig.varType H₂ = (.base () ⟹ .base ()))
    (eq_dec : PatternUnifEq ex2Sig)
    (hctx : eq_dec.ctx = [.base (), .base ()])
    (hlhs : eq_dec.lhs = .rigid (.const c₁) [.flex H₂ [idx]])
    (hrhs : eq_dec.rhs = .rigid (.const c₂) [.flex H₂ [idx]])
    (hty : eq_dec.ty = .base ())
    (σ₁ : Subst Unit Ex1Const Ex2Var) (used₁ : Finset Ex2Var) :
    ∃ (H : Ex2Var) (σ_final : Subst Unit Ex1Const Ex2Var) (used_final : Finset Ex2Var),
      ex2Sig.varType H = (.base () ⟹ .base ()) ∧
      Relation.ReflTransGen (StepSU ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars)
        (.running [eq_dec] σ₁ ex2SimFG used₁)
        (.running [] σ_final ex2SimAB used_final) ∧
      σ_final = compSubst σ₁ (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst := by
  have hc₁_ty : ex2Sig.constType c₁ = (.base () ⟹ .base ()) :=
    ex2Sig_constType_ab (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
  have hc₂_ty : ex2Sig.constType c₂ = (.base () ⟹ .base ()) :=
    ex2Sig_constType_ab (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
  have hrel : ex2Rel (.const c₁) (.const c₂) = ex2SimAB := ex2Rel_ab hc
  have hdeg_dec : TNorm.godel ex2SimFG (ex2Rel (.const c₁) (.const c₂)) = ex2SimAB := by
    rw [hrel, godel_ex2SimFG_ex2SimAB]
  have hcut_dec : ex2Cut04 ≤ TNorm.godel ex2SimFG (ex2Rel (.const c₁) (.const c₂)) := by
    rw [hdeg_dec]; exact ex2Cut04_le_simAB
  have hidx_wt : eq_dec.ctx[idx]? = some (.base ()) := by
    rw [hctx]; rcases hidx with rfl | rfl <;> rfl
  have hflex_wt : (NipkowTerm.flex (B := Unit) (F := Ex1Const) H₂ [idx]).WellTyped
      ex2Sig eq_dec.ctx (.base ()) :=
    .flex (τs := [.base ()]) hH₂_ty rfl fun k hk ↦ by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact hidx_wt
  have hflex_pat : IsNipkowPattern (NipkowTerm.flex (B := Unit) (F := Ex1Const) H₂ [idx]) := by
    rw [isNipkowPattern_flex]; exact List.nodup_singleton idx
  let eq_sv : PatternUnifEq ex2Sig :=
    { ctx := eq_dec.ctx
      lhs := .flex H₂ [idx]
      rhs := .flex H₂ [idx]
      ty := .base ()
      lhs_wt := hflex_wt
      rhs_wt := hflex_wt
      lhs_pat := hflex_pat
      rhs_pat := hflex_pat }
  have hts_wt : ∀ (k : ℕ) (hk : k < ([NipkowTerm.flex H₂ [idx]] :
      List (NipkowTerm Unit Ex1Const Ex2Var)).length),
      ([NipkowTerm.flex H₂ [idx]][k]).WellTyped ex2Sig eq_dec.ctx
        (([SimpleType.base ()] : List (SimpleType Unit))[k]'hk) := by
    intro k hk; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hflex_wt
  have hts_pat : ∀ u ∈ ([NipkowTerm.flex (B := Unit) (F := Ex1Const) H₂ [idx]] :
      List (NipkowTerm Unit Ex1Const Ex2Var)), IsNipkowPattern u := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hflex_pat
  have hstep_dec := StepSU.dec (T := TNorm.godel) (R_A := ex2Rel) (μ := ex2Cut04)
    (hfresh := ex2Sig_hasFreshVars) (eq := eq_dec) (P := []) (σ := σ₁) (deg := ex2SimFG)
    (used := used₁) (h₁ := .const c₁) (h₂ := .const c₂)
    (ts := [.flex H₂ [idx]]) (ss := [.flex H₂ [idx]]) (σs := [.base ()]) (δ := ())
    (isRigid_const c₁) (isRigid_const c₂) hlhs hrhs hty rfl rfl
    (by simp [HeadAtom.hasType_const, hc₁_ty]) (by simp [HeadAtom.hasType_const, hc₂_ty])
    hcut_dec hts_wt hts_wt hts_pat hts_pat
  have hdec_eq : decSubEqs eq_dec.ctx [.flex H₂ [idx]] [.flex H₂ [idx]] [.base ()]
      rfl rfl hts_wt hts_wt hts_pat hts_pat ++ [] = [eq_sv] := by
    simp only [decSubEqs_def_e2, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.val_zero,
      List.append_nil, List.getElem_cons_zero, List.cons.injEq, and_true]
    exact patternUnifEq_ext_e2 rfl rfl rfl rfl
  rw [hdec_eq, hdeg_dec] at hstep_dec
  let zs := commonPosVars [idx] [idx]
  have hzs_eq : zs = [idx] := by
    have hmem : ∀ z, z ∈ zs ↔ z = idx := fun z ↦ by
      rw [commonPosVars_mem_iff]; simp [eq_comm]
    have hnodup : zs.Nodup := commonPosVars_nodup (List.nodup_singleton idx)
    have hidx_mem : idx ∈ zs := (hmem idx).mpr rfl
    cases hzs_c : zs with
    | nil => simp [hzs_c] at hidx_mem
    | cons z₀ zs' =>
      rw [hzs_c] at hmem hnodup
      have hz₀ : z₀ = idx := (hmem z₀).mp List.mem_cons_self
      cases zs' with
      | nil => rw [hz₀]
      | cons z₁ _ =>
        exfalso
        have hz₁ : z₁ = idx := (hmem z₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
        exact (List.nodup_cons.mp hnodup).1 (hz₁.trans hz₀.symm ▸ List.mem_cons_self)
  have hpos_eq : posInBoundVars [idx] zs = [0] := by simp [hzs_eq, posInBoundVars_def_e2]
  have hxs_sv : ∀ (k : ℕ) (hk : k < ([idx] : List ℕ).length),
      eq_sv.ctx[[idx][k]]? = some (([SimpleType.base ()] : List (SimpleType Unit))[k]'hk) := by
    intro k hk; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hidx_wt
  let pH := ex2Sig_hasFreshVars.freshVar
    (mkArrow (svTargetTypes () [idx] [.base ()] rfl zs) (.base ()))
    (used₁ ∪ PatternUnifProb.fv [eq_sv])
  let H := pH.1
  have hH_ty_sv : ex2Sig.varType H =
      mkArrow (svTargetTypes () [idx] [.base ()] rfl zs) (.base ()) := pH.2.2
  have hH_ty : ex2Sig.varType H = (.base () ⟹ .base ()) := by
    have hlen_sv : (svTargetTypes () [idx] [.base ()] rfl zs).length = 1 := by
      rw [svTargetTypes_length, hzs_eq]; rfl
    obtain ⟨τ₀, hτ₀⟩ := List.length_eq_one_iff.mp hlen_sv
    have hlook := svTargetTypes_lookup (Γ := eq_sv.ctx) (δ := ()) (xs := [idx])
      (τs := [.base ()]) rfl hxs_sv zs (fun z hz ↦ commonPosVars_mem_left hz) 0
      (by rw [hzs_eq]; simp)
    have hidx_eq : zs[0]'(by rw [hzs_eq]; simp) = idx := by simp [hzs_eq]
    rw [hidx_eq] at hlook
    change eq_dec.ctx[idx]? = some ((svTargetTypes () [idx] [.base ()] rfl zs)[0]'(by
      rw [svTargetTypes_length, hzs_eq]; simp)) at hlook
    rw [hidx_wt, Option.some.injEq] at hlook
    have hτ₀_eq : τ₀ = .base () := by
      have : (svTargetTypes () [idx] [.base ()] rfl zs)[0]'(by rw [hτ₀]; simp) = τ₀ := by
        simp [hτ₀]
      exact this.symm.trans hlook.symm
    have hsv_eq : svTargetTypes () [idx] [.base ()] rfl zs = [.base ()] := hτ₀_eq ▸ hτ₀
    rw [hH_ty_sv, hsv_eq]; rfl
  let ϑ := singlePatternSubst H₂ (projFlexTerm Ex1Const [idx] [.base ()] H zs)
  have hwt_ϑ : IsWellTypedPatternSubst ex2Sig ϑ := by
    intro X t ht; simp only [ϑ, singlePatternSubst_apply] at ht
    split_ifs at ht with hX; subst hX; cases ht; rw [hH₂_ty]
    exact projFlexTerm_wellTyped hH_ty_sv rfl hxs_sv
      (svTargetTypes_length () [idx] [.base ()] rfl zs).symm
      (fun z hz ↦ commonPosVars_mem_left hz)
      (svTargetTypes_lookup rfl hxs_sv zs fun z hz ↦ commonPosVars_mem_left hz)
  have hpat_ϑ : IsPatternPatternSubst ϑ := by
    intro X t ht; simp only [ϑ, singlePatternSubst_apply] at ht
    split_ifs at ht with hX; subst hX; cases ht
    exact projFlexTerm_isNipkowPattern [idx] [.base ()] H
      (commonPosVars_nodup (List.nodup_singleton _)) fun z hz ↦ commonPosVars_mem_left hz
  have hstep_sv := StepSU.sv (T := TNorm.godel) (R_A := ex2Rel) (μ := ex2Cut04)
    (hfresh := ex2Sig_hasFreshVars) (eq := eq_sv) (P := []) (σ := σ₁) (deg := ex2SimAB)
    (used := used₁) (F₀ := H₂) (xs := [idx]) (ys := [idx]) (τs := [.base ()]) (δ := ())
    rfl rfl rfl hH₂_ty rfl rfl hxs_sv hwt_ϑ hpat_ϑ rfl
  have hϑ_eq : ϑ = singlePatternSubst H₂ (.lam (.base ()) (.flex H [0])) := by
    dsimp only [ϑ]; rw [projFlexTerm_def_e2, hpos_eq]; rfl
  refine ⟨H, compSubst σ₁ ϑ.toSubst, _, hH_ty,
    Relation.ReflTransGen.head hstep_dec (Relation.ReflTransGen.single hstep_sv), ?_⟩
  rw [hϑ_eq]

private lemma ex2_comp_F_norm
    {cF : Ex1Const} (hcF : cF = .a ∨ cF = .b)
    {H₂ H : Ex2Var} (hH_ty : ex2Sig.varType H = (.base () ⟹ .base ()))
    {σ_comp : Subst Unit Ex1Const Ex2Var}
    (hF_comp : σ_comp (.inl .F) =
      (NipkowTerm.lam (.base ()) (.rigid (.const cF) [.flex H₂ [0]])).toTerm.subst
        (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst)
    (hcomp_F_wt : HasType ex2Sig [] (σ_comp (.inl .F)) (ex2Sig.varType (.inl .F))) :
    etaLongBetaNorm hcomp_F_wt =
      .lam (.base ()) (.neutral (.const cF) [.neutral (.fvar H) [.neutral (.bvar 0) []]]) := by
  have hcF_ty : ex2Sig.constType cF = (.base () ⟹ .base ()) := ex2Sig_constType_ab hcF
  have hcomp_F_eq : σ_comp (.inl .F) =
      .lam (.base ()) (.app (.const cF)
        (.app (.lam (.base ()) (.app (.fvar H) (.bvar 0))) (.bvar 0))) := by
    rw [hF_comp]
    simp [singlePatternSubst_apply, HeadAtom.toTerm_const]
  have hwt' : HasType ex2Sig []
      (.lam (.base ()) (.app (.const cF)
        (.app (.lam (.base ()) (.app (.fvar H) (.bvar 0))) (.bvar 0))))
      (.base () ⟹ .base ()) :=
    .lam (.app (hasType_ex2Const hcF_ty)
      (.app (.lam (.app (hasType_ex2FVar hH_ty) (.bvar rfl))) (.bvar rfl)))
  refine (etaLongBetaNorm_congr_e2 hcomp_F_eq ex2Sig_varType_inlF _ hwt').trans ?_
  exact etaLongBetaNorm_of_evalRel_e2 hwt'
    (.lam fun _ ↦ .app (evalRel_const_cast hcF_ty _)
      (.app (.lam fun _ ↦ .app (evalRel_fvar_cast hH_ty _) (.bvar rfl _)) (.bvar rfl _))) rfl

private lemma ex2_tgt_F_norm
    {cF : Ex1Const} (hcF : cF = .a ∨ cF = .b)
    {σ_target : Subst Unit Ex1Const Ex2Var}
    (hF_tgt : σ_target (.inl .F) =
      .lam (.base ()) (.app (.const cF) (.app (.fvar (.inl .H)) (.bvar 0))))
    (htgt_F_wt : HasType ex2Sig [] (σ_target (.inl .F)) (ex2Sig.varType (.inl .F))) :
    etaLongBetaNorm htgt_F_wt =
      .lam (.base ()) (.neutral (.const cF)
        [.neutral (.fvar (.inl .H)) [.neutral (.bvar 0) []]]) := by
  have hcF_ty : ex2Sig.constType cF = (.base () ⟹ .base ()) := ex2Sig_constType_ab hcF
  have hwt' : HasType ex2Sig []
      (.lam (.base ()) (.app (.const cF) (.app (.fvar (.inl .H)) (.bvar 0))))
      (.base () ⟹ .base ()) :=
    .lam (.app (hasType_ex2Const hcF_ty)
      (.app (hasType_ex2FVar ex2Sig_varType_inlH) (.bvar rfl)))
  refine (etaLongBetaNorm_congr_e2 hF_tgt ex2Sig_varType_inlF _ hwt').trans ?_
  exact etaLongBetaNorm_of_evalRel_e2 hwt'
    (.lam fun _ ↦ .app (evalRel_const_cast hcF_ty _)
      (.app (evalRel_fvar_cast ex2Sig_varType_inlH _) (.bvar rfl _))) rfl

private lemma ex2_branch_equiv_and_mgu
    {cF : Ex1Const} (hcF : cF = .a ∨ cF = .b)
    {H₂ H : Ex2Var} (hH_ty : ex2Sig.varType H = (.base () ⟹ .base ()))
    {σ_comp σ_target : Subst Unit Ex1Const Ex2Var}
    (hF_comp : σ_comp (.inl .F) =
      (NipkowTerm.lam (.base ()) (.rigid (.const cF) [.flex H₂ [0]])).toTerm.subst
        (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst)
    (hG_comp : σ_comp (.inl .G) =
      (NipkowTerm.lams [.base (), .base ()] (.flex H₂ [0])).toTerm.subst
        (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst)
    (hF_tgt : σ_target (.inl .F) =
      .lam (.base ()) (.app (.const cF) (.app (.fvar (.inl .H)) (.bvar 0))))
    (hG_tgt : σ_target (.inl .G) =
      .lam (.base ()) (.lam (.base ()) (.app (.fvar (.inl .H)) (.bvar 0))))
    (hcomp_wt : IsWellTypedSubst ex2Sig σ_comp)
    (htgt_wt : IsWellTypedSubst ex2Sig σ_target) :
    MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G} σ_comp σ_target ∧
    MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G} σ_target σ_comp := by
  have hcF_ty : ex2Sig.constType cF = (.base () ⟹ .base ()) := ex2Sig_constType_ab hcF
  let τ₁ : Subst Unit Ex1Const Ex2Var := singleSubst H (.fvar (.inl .H))
  have hτ₁_wt : IsWellTypedSubst ex2Sig τ₁ :=
    IsWellTypedSubst.single (show HasType ex2Sig [] (.fvar (.inl .H)) (ex2Sig.varType H) from by
      rw [hH_ty, ← ex2Sig_varType_inlH]; exact .fvar)
  let τ₂ : Subst Unit Ex1Const Ex2Var := singleSubst (.inl .H) (.fvar H)
  have hτ₂_wt : IsWellTypedSubst ex2Sig τ₂ :=
    IsWellTypedSubst.single (show HasType ex2Sig [] (.fvar H) (ex2Sig.varType (.inl .H)) from by
      rw [ex2Sig_varType_inlH, ← hH_ty]; exact .fvar)
  have hcomp_F_eq : σ_comp (.inl .F) =
      .lam (.base ()) (.app (.const cF)
        (.app (.lam (.base ()) (.app (.fvar H) (.bvar 0))) (.bvar 0))) := by
    rw [hF_comp]
    simp [singlePatternSubst_apply, HeadAtom.toTerm_const]
  have hcomp_G_eq : σ_comp (.inl .G) =
      .lam (.base ()) (.lam (.base ())
        (.app (.lam (.base ()) (.app (.fvar H) (.bvar 0))) (.bvar 0))) := by
    rw [hG_comp]
    simp [singlePatternSubst_apply]
  have hnorm_comp_τ₁_F :
      etaLongBetaNorm (hasType_subst hτ₁_wt (hcomp_wt (.inl .F))) =
        .lam (.base ()) (.neutral (.const cF)
          [.neutral (.fvar (.inl .H)) [.neutral (.bvar 0) []]]) := by
    have htm : (σ_comp (.inl .F)).subst τ₁ =
        .lam (.base ()) (.app (.const cF)
          (.app (.lam (.base ()) (.app (.fvar (.inl .H)) (.bvar 0))) (.bvar 0))) := by
      rw [hcomp_F_eq]
      simp [τ₁, singleSubst_apply]
    have hwt' : HasType ex2Sig []
        (.lam (.base ()) (.app (.const cF)
          (.app (.lam (.base ()) (.app (.fvar (.inl .H)) (.bvar 0))) (.bvar 0))))
        (.base () ⟹ .base ()) :=
      .lam (.app (hasType_ex2Const hcF_ty)
        (.app (.lam (.app (hasType_ex2FVar ex2Sig_varType_inlH) (.bvar rfl))) (.bvar rfl)))
    refine (etaLongBetaNorm_congr_e2 htm ex2Sig_varType_inlF _ hwt').trans ?_
    exact etaLongBetaNorm_of_evalRel_e2 hwt'
      (.lam fun _ ↦ .app (evalRel_const_cast hcF_ty _)
        (.app (.lam fun _ ↦ .app (evalRel_fvar_cast ex2Sig_varType_inlH _) (.bvar rfl _))
          (.bvar rfl _))) rfl
  have hnorm_comp_τ₁_G :
      etaLongBetaNorm (hasType_subst hτ₁_wt (hcomp_wt (.inl .G))) =
        .lam (.base ()) (.lam (.base ())
          (.neutral (.fvar (.inl .H)) [.neutral (.bvar 0) []])) := by
    have htm : (σ_comp (.inl .G)).subst τ₁ =
        .lam (.base ()) (.lam (.base ())
          (.app (.lam (.base ()) (.app (.fvar (.inl .H)) (.bvar 0))) (.bvar 0))) := by
      rw [hcomp_G_eq]
      simp [τ₁, singleSubst_apply]
    have hwt' : HasType ex2Sig []
        (.lam (.base ()) (.lam (.base ())
          (.app (.lam (.base ()) (.app (.fvar (.inl .H)) (.bvar 0))) (.bvar 0))))
        (.base () ⟹ .base () ⟹ .base ()) :=
      .lam (.lam (.app (.lam (.app (hasType_ex2FVar ex2Sig_varType_inlH) (.bvar rfl))) (.bvar rfl)))
    refine (etaLongBetaNorm_congr_e2 htm ex2Sig_varType_inlG _ hwt').trans ?_
    exact etaLongBetaNorm_of_evalRel_e2 hwt'
      (.lam fun _ ↦ .lam fun _ ↦
        .app (.lam fun _ ↦ .app (evalRel_fvar_cast ex2Sig_varType_inlH _) (.bvar rfl _))
          (.bvar rfl _)) rfl
  have hnorm_tgt_F := ex2_tgt_F_norm hcF hF_tgt (htgt_wt (.inl .F))
  have hnorm_tgt_G :
      etaLongBetaNorm (htgt_wt (.inl .G)) =
        .lam (.base ()) (.lam (.base ())
          (.neutral (.fvar (.inl .H)) [.neutral (.bvar 0) []])) := by
    have hwt' : HasType ex2Sig []
        (.lam (.base ()) (.lam (.base ()) (.app (.fvar (.inl .H)) (.bvar 0))))
        (.base () ⟹ .base () ⟹ .base ()) :=
      .lam (.lam (.app (hasType_ex2FVar ex2Sig_varType_inlH) (.bvar rfl)))
    refine (etaLongBetaNorm_congr_e2 hG_tgt ex2Sig_varType_inlG _ hwt').trans ?_
    exact etaLongBetaNorm_of_evalRel_e2 hwt'
      (.lam fun _ ↦ .lam fun _ ↦ .app (evalRel_fvar_cast ex2Sig_varType_inlH _) (.bvar rfl _)) rfl
  have hnorm_tgt_τ₂_F :
      etaLongBetaNorm (hasType_subst hτ₂_wt (htgt_wt (.inl .F))) =
        .lam (.base ()) (.neutral (.const cF) [.neutral (.fvar H) [.neutral (.bvar 0) []]]) := by
    have htm : (σ_target (.inl .F)).subst τ₂ =
        .lam (.base ()) (.app (.const cF) (.app (.fvar H) (.bvar 0))) := by
      rw [hF_tgt]
      simp [τ₂, singleSubst_apply]
    have hwt' : HasType ex2Sig []
        (.lam (.base ()) (.app (.const cF) (.app (.fvar H) (.bvar 0))))
        (.base () ⟹ .base ()) :=
      .lam (.app (hasType_ex2Const hcF_ty) (.app (hasType_ex2FVar hH_ty) (.bvar rfl)))
    refine (etaLongBetaNorm_congr_e2 htm ex2Sig_varType_inlF _ hwt').trans ?_
    exact etaLongBetaNorm_of_evalRel_e2 hwt'
      (.lam fun _ ↦ .app (evalRel_const_cast hcF_ty _)
        (.app (evalRel_fvar_cast hH_ty _) (.bvar rfl _))) rfl
  have hnorm_tgt_τ₂_G :
      etaLongBetaNorm (hasType_subst hτ₂_wt (htgt_wt (.inl .G))) =
        .lam (.base ()) (.lam (.base ()) (.neutral (.fvar H) [.neutral (.bvar 0) []])) := by
    have htm : (σ_target (.inl .G)).subst τ₂ =
        .lam (.base ()) (.lam (.base ()) (.app (.fvar H) (.bvar 0))) := by
      rw [hG_tgt]
      simp [τ₂, singleSubst_apply]
    have hwt' : HasType ex2Sig []
        (.lam (.base ()) (.lam (.base ()) (.app (.fvar H) (.bvar 0))))
        (.base () ⟹ .base () ⟹ .base ()) :=
      .lam (.lam (.app (hasType_ex2FVar hH_ty) (.bvar rfl)))
    refine (etaLongBetaNorm_congr_e2 htm ex2Sig_varType_inlG _ hwt').trans ?_
    exact etaLongBetaNorm_of_evalRel_e2 hwt'
      (.lam fun _ ↦ .lam fun _ ↦ .app (evalRel_fvar_cast hH_ty _) (.bvar rfl _)) rfl
  have hnorm_comp_F := ex2_comp_F_norm hcF hH_ty hF_comp (hcomp_wt (.inl .F))
  have hnorm_comp_G :
      etaLongBetaNorm (hcomp_wt (.inl .G)) =
        .lam (.base ()) (.lam (.base ()) (.neutral (.fvar H) [.neutral (.bvar 0) []])) := by
    have hwt' : HasType ex2Sig []
        (.lam (.base ()) (.lam (.base ())
          (.app (.lam (.base ()) (.app (.fvar H) (.bvar 0))) (.bvar 0))))
        (.base () ⟹ .base () ⟹ .base ()) :=
      .lam (.lam (.app (.lam (.app (hasType_ex2FVar hH_ty) (.bvar rfl))) (.bvar rfl)))
    refine (etaLongBetaNorm_congr_e2 hcomp_G_eq ex2Sig_varType_inlG _ hwt').trans ?_
    exact etaLongBetaNorm_of_evalRel_e2 hwt'
      (.lam fun _ ↦ .lam fun _ ↦
        .app (.lam fun _ ↦ .app (evalRel_fvar_cast hH_ty _) (.bvar rfl _)) (.bvar rfl _)) rfl
  refine ⟨⟨τ₁, hτ₁_wt, fun X hX ↦ ?_⟩, ⟨τ₂, hτ₂_wt, fun X hX ↦ ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · refine ⟨hasType_subst hτ₁_wt (hcomp_wt (.inl .F)), htgt_wt (.inl .F), ?_⟩
      change (1 : unitInterval) ≤ termSim TNorm.godel ex2Rel _ _
      rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel ex2Rel_isSimilarityRel.isProximityRel
        _ _ (hnorm_comp_τ₁_F.trans hnorm_tgt_F.symm)]
    · refine ⟨hasType_subst hτ₁_wt (hcomp_wt (.inl .G)), htgt_wt (.inl .G), ?_⟩
      change (1 : unitInterval) ≤ termSim TNorm.godel ex2Rel _ _
      rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel ex2Rel_isSimilarityRel.isProximityRel
        _ _ (hnorm_comp_τ₁_G.trans hnorm_tgt_G.symm)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · refine ⟨hasType_subst hτ₂_wt (htgt_wt (.inl .F)), hcomp_wt (.inl .F), ?_⟩
      change (1 : unitInterval) ≤ termSim TNorm.godel ex2Rel _ _
      rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel ex2Rel_isSimilarityRel.isProximityRel
        _ _ (hnorm_tgt_τ₂_F.trans hnorm_comp_F.symm)]
    · refine ⟨hasType_subst hτ₂_wt (htgt_wt (.inl .G)), hcomp_wt (.inl .G), ?_⟩
      change (1 : unitInterval) ≤ termSim TNorm.godel ex2Rel _ _
      rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel ex2Rel_isSimilarityRel.isProximityRel
        _ _ (hnorm_tgt_τ₂_G.trans hnorm_comp_G.symm)]

private lemma ex2_not_moreGeneral_one_of_const_ne
    {c₁ c₂ : Ex1Const} (hc₁ : c₁ = .a ∨ c₁ = .b) (hc₂ : c₂ = .a ∨ c₂ = .b) (hne : c₁ ≠ c₂)
    {H : Ex2Var} (hH : ex2Sig.varType H = (.base () ⟹ .base ()))
    {σ_comp σ_other : Subst Unit Ex1Const Ex2Var}
    (hcomp_wt : IsWellTypedSubst ex2Sig σ_comp)
    (hother_wt : IsWellTypedSubst ex2Sig σ_other)
    (hcomp_norm : etaLongBetaNorm (hcomp_wt (.inl .F)) =
      .lam (.base ()) (.neutral (.const c₁) [.neutral (.fvar H) [.neutral (.bvar 0) []]]))
    (hother_norm : etaLongBetaNorm (hother_wt (.inl .F)) =
      .lam (.base ()) (.neutral (.const c₂)
        [.neutral (.fvar (.inl .H)) [.neutral (.bvar 0) []]])) :
    ¬ MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G} σ_comp σ_other := by
  rintro ⟨τ, hτ, hmg⟩
  obtain ⟨h1, h2, hsim⟩ := hmg (.inl .F) (by simp)
  have hc₁_ty : ex2Sig.constType c₁ = mkArrow [.base ()] (.base ()) := ex2Sig_constType_ab hc₁
  have harg_wt : HasType ex2Sig [.base ()] (.app (.fvar H) (.bvar 0)) (.base ()) :=
    .app (hasType_ex2FVar hH) (.bvar rfl)
  have hts : List.Forall₂ (HasType ex2Sig [.base ()]) [.app (.fvar H) (.bvar 0)] [.base ()] :=
    .cons harg_wt .nil
  let hbody : HasType ex2Sig [.base ()]
      ((Term.const c₁).apps [.app (.fvar H) (.bvar 0)]) (.base ()) :=
    HasType.apps (hc₁_ty ▸ HasType.const) hts
  obtain ⟨args', hargs_eq, hfor⟩ := etaLongBetaNorm_subst_const_apps hτ hc₁_ty hts
  obtain ⟨arg, rfl⟩ : ∃ arg, args' = [arg] := by
    have hlen : args'.length = 1 := hfor.length_eq.symm
    rcases args' with _ | ⟨arg, _ | ⟨_, _⟩⟩
    · simp at hlen
    · exact ⟨arg, rfl⟩
    · simp at hlen
  have h1_eq : etaLongBetaNorm h1 = .lam (.base ()) (.neutral (.const c₁) [arg]) := by
    have hsub : etaLongBetaNorm h1 =
        etaLongBetaNorm (hasType_subst hτ (HasType.lam hbody)) := by
      rw [etaLongBetaNorm_irrel h1 (hasType_subst hτ (hcomp_wt (.inl .F))),
        etaLongBetaNorm_subst_etaLongBetaNorm hτ (hcomp_wt (.inl .F))]
      refine etaLongBetaNorm_congr_e2 ?_ ex2Sig_varType_inlF _ _
      rw [hcomp_norm]
      simp only [NormalTerm.toTerm_lam, NormalTerm.toTerm_neutral, HeadAtom.toTerm_const,
        HeadAtom.toTerm_fvar, HeadAtom.toTerm_bvar, List.map_cons, List.map_nil,
        Term.apps_nil, Term.apps_cons]
    rw [hsub, etaLongBetaNorm_subst_lam hτ hbody, hargs_eq]
  have h2_eq : etaLongBetaNorm h2 =
      .lam (.base ()) (.neutral (.const c₂)
        [.neutral (.fvar (.inl .H)) [.neutral (.bvar 0) []]]) :=
    (etaLongBetaNorm_irrel h2 (hother_wt (.inl .F))).trans hother_norm
  have hle : (1 : unitInterval) ≤ ex2Rel (.const c₁) (.const c₂) := by
    have hsim' : (1 : unitInterval) ≤ termSim TNorm.godel ex2Rel h1 h2 := hsim
    change (1 : unitInterval) ≤ normalTermSim TNorm.godel ex2Rel
      (etaLongBetaNorm h1) (etaLongBetaNorm h2) at hsim'
    rw [h1_eq, h2_eq] at hsim'
    simp only [normalTermSim_lam_lam, normalTermSim_neutral_neutral, List.length_singleton,
      ↓reduceIte] at hsim'
    exact hsim'.trans (TNorm.godel.le_left _ _)
  have hrel_ab : ex2Rel (.const c₁) (.const c₂) = ex2SimAB := by
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · exact absurd rfl hne
    · exact ex2Rel_ab (Or.inl ⟨rfl, rfl⟩)
    · exact ex2Rel_ab (Or.inr ⟨rfl, rfl⟩)
    · exact absurd rfl hne
  rw [hrel_ab, ← Subtype.coe_le_coe, coe_ex2SimAB] at hle
  change (1 : ℝ) ≤ 3 / 5 at hle
  norm_num at hle

/-- **Example 2, Cut `μ = 0.4`** (`\label{exmp:unif}`, lines 476–492): on `ex2Eq`, `hopsu`
terminates in six steps (`Abs → Abs → Dec(0.8) → LF → Dec(0.6) → SV`) returning `.running [] σ
0.6 used`, where `σ` is a degree-maximal `(R, 0.4)`-MGU (`IsMGU`, degree `0.6`) of `ex2Eq`, is
`(R, 1)`-equivalent on `{F, G}` to `ex2Subst1 (.inl .H)` (exact $\alpha\beta\eta$-equivalence up to
renaming of `H`), and is separated from `ex2Subst2 (.inl .H)` at crisp cut `1`. -/
theorem ex2_hopsu_cut_04 :
    ∃ (σ : Subst Unit Ex1Const Ex2Var) (used : Finset Ex2Var),
      hopsu ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars (UnifConfig.init ex2Eq) =
        .running [] σ ex2SimAB used ∧
      IsMGU TNorm.godel ex2Rel ex2Cut04 (PatternUnifProb.toUnifProb [ex2Eq]) σ ∧
      (∀ τ' deg', IsUnifier TNorm.godel ex2Rel ex2Cut04 (PatternUnifProb.toUnifProb [ex2Eq])
        τ' deg' → deg' ≤ ex2SimAB) ∧
      MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G} σ
        (ex2Subst1 (.inl .H)) ∧
      MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G}
        (ex2Subst1 (.inl .H)) σ ∧
      ¬ MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G} σ
        (ex2Subst2 (.inl .H)) := by
  obtain ⟨H₂, eq_after, σ₁, used₁, hH₂_ty, hctx, hlhs, hrhs, hty, hF₁, hG₁, hpref⟩ :=
    ex2_lf_prefix_cut ex2Cut04_le_simFG
  obtain ⟨H, σ_final, used_final, hH_ty, htail, hσ_eq⟩ :=
    ex2_dec_sv_trace (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) hH₂_ty eq_after hctx hlhs hrhs hty σ₁ used₁
  have hnf : Relation.IsNormalForm (StepSU ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars)
      (.running [] σ_final ex2SimAB used_final) :=
    (isNormalForm_stepSU_iff ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars _).mpr
      (Or.inr ⟨σ_final, ex2SimAB, used_final, rfl⟩)
  have hres : hopsu ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars (UnifConfig.init ex2Eq) =
      .running [] σ_final ex2SimAB used_final :=
    (stepSU_eq_hopsu_of_hasNormalForm (hpref.trans htail) hnf).symm
  obtain ⟨_, _, hσ_final_wt, _⟩ := hopsu_sound ex2Rel_isSimilarityRel.isProximityRel hres
  have hmgu_max := hopsu_degree_maximal ex2Rel_isAlphabetFuzzyRel ex2Rel_isSimilarityRel
    ex2Cut04_pos ex2Sig_hasFreshVars hres
  have hF_comp : σ_final (.inl .F) =
      (NipkowTerm.lam (.base ()) (.rigid (.const .a) [.flex H₂ [0]])).toTerm.subst
        (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst := by
    rw [hσ_eq, compSubst_apply, hF₁]
  have hG_comp : σ_final (.inl .G) =
      (NipkowTerm.lams [.base (), .base ()] (.flex H₂ [0])).toTerm.subst
        (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst := by
    rw [hσ_eq, compSubst_apply, hG₁]
  obtain ⟨hm1, hm2⟩ := ex2_branch_equiv_and_mgu (Or.inl rfl) hH_ty hF_comp hG_comp
    (ex2Subst1_F (.inl .H)) (ex2Subst1_G (.inl .H)) hσ_final_wt (ex2Subst1_wt ex2Sig_varType_inlH)
  have hcomp_norm := ex2_comp_F_norm (Or.inl rfl) hH_ty hF_comp (hσ_final_wt (.inl .F))
  have hother_norm := ex2_tgt_F_norm (Or.inr rfl) (ex2Subst2_F (.inl .H))
    ((ex2Subst2_wt ex2Sig_varType_inlH) (.inl .F))
  have hsep := ex2_not_moreGeneral_one_of_const_ne (Or.inl rfl) (Or.inr rfl) (by decide)
    hH_ty hσ_final_wt (ex2Subst2_wt ex2Sig_varType_inlH) hcomp_norm hother_norm
  exact ⟨σ_final, used_final, hres, hmgu_max.1, hmgu_max.2, hm1, hm2, hsep⟩

/-- **Example 2, Second Selection Branch** (`\label{exmp:unif}`, line 493): applying `LF` to the
second decomposed equation `F(y) ≃^? b(G(x, y))` first (`[ex2EqSecond, ex2EqLF]`) causes
`hopsu` to compute `.running [] σ 0.6 used`, where `σ` is a degree-maximal `(R, 0.4)`-MGU of
`ex2Eq`, is `(R, 1)`-equivalent on `{F, G}` to `ex2Subst2 (.inl .H)` (exact
$\alpha\beta\eta$-equivalence up to renaming of `H`), and is separated from `ex2Subst1 (.inl .H)`
at crisp cut `1`. -/
theorem ex2_hopsu_second_branch :
    ∃ (σ : Subst Unit Ex1Const Ex2Var) (used : Finset Ex2Var),
      hopsu ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars
        (.running [ex2EqSecond, ex2EqLF] idSubst ex2SimFG {.inl .F, .inl .G}) =
          .running [] σ ex2SimAB used ∧
      IsMGU TNorm.godel ex2Rel ex2Cut04 (PatternUnifProb.toUnifProb [ex2Eq]) σ ∧
      (∀ τ' deg', IsUnifier TNorm.godel ex2Rel ex2Cut04 (PatternUnifProb.toUnifProb [ex2Eq])
        τ' deg' → deg' ≤ ex2SimAB) ∧
      MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G} σ
        (ex2Subst2 (.inl .H)) ∧
      MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G}
        (ex2Subst2 (.inl .H)) σ ∧
      ¬ MoreGeneral ex2Sig TNorm.godel ex2Rel 1 {.inl .F, .inl .G} σ
        (ex2Subst1 (.inl .H)) := by
  obtain ⟨H₂, eq_after, σ₁, used₁, hH₂_ty, hctx, hlhs, hrhs, hty, hF₁, hG₁, hstep_lf⟩ :=
    ex2_lf_step_pair (μ := ex2Cut04) (Or.inr rfl) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) rfl rfl
      ex2EqSecond ex2EqLF ex2EqSecond_lhs ex2EqSecond_rhs ex2EqSecond_ctx ex2EqSecond_ty
      ex2EqLF_lhs ex2EqLF_rhs
  obtain ⟨H, σ_final, used_final, hH_ty, htail, hσ_eq⟩ :=
    ex2_dec_sv_trace (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) hH₂_ty eq_after
      (hctx.trans ex2EqLF_ctx) hlhs hrhs (hty.trans ex2EqLF_ty) σ₁ used₁
  have hnf : Relation.IsNormalForm (StepSU ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars)
      (.running [] σ_final ex2SimAB used_final) :=
    (isNormalForm_stepSU_iff ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars _).mpr
      (Or.inr ⟨σ_final, ex2SimAB, used_final, rfl⟩)
  have hrtc_init : Relation.ReflTransGen
      (StepSU ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars)
      (.running [ex2EqSecond, ex2EqLF] idSubst ex2SimFG {.inl .F, .inl .G})
      (.running [] σ_final ex2SimAB used_final) :=
    Relation.ReflTransGen.head hstep_lf htail
  have hres : hopsu ex2Sig TNorm.godel ex2Rel ex2Cut04 ex2Sig_hasFreshVars
      (.running [ex2EqSecond, ex2EqLF] idSubst ex2SimFG {.inl .F, .inl .G}) =
        .running [] σ_final ex2SimAB used_final :=
    (stepSU_eq_hopsu_of_hasNormalForm hrtc_init hnf).symm
  obtain ⟨ϑ_p, deg_p, hσ_p, hdeg_p, huni_p⟩ :=
    stepsu_sound_rtc ex2Rel_isSimilarityRel.isProximityRel hrtc_init rfl rfl
      (τ₂ := idSubst) (deg₂_P := 1) ⟨isWellTypedSubst_id ex2Sig, rfl, le_top⟩
  have hdeg_p_eq : deg_p = ex2SimAB := by
    have hmin : min (ex2SimFG : ℝ) (deg_p : ℝ) = (ex2SimAB : ℝ) := by
      have := congrArg Subtype.val hdeg_p
      simpa [TNorm.godel_apply] using this.symm
    have hlt : (ex2SimAB : ℝ) < (ex2SimFG : ℝ) := Subtype.coe_lt_coe.mpr ex2SimAB_lt_simFG
    ext
    rcases min_cases (ex2SimFG : ℝ) (deg_p : ℝ) with ⟨_, hm⟩ | ⟨_, hm⟩
    · linarith
    · linarith
  have hσ_p_eq : σ_final = ϑ_p := by simpa [idSubst_comp] using hσ_p
  have huni_pair : IsUnifier TNorm.godel ex2Rel ex2Cut04
      (PatternUnifProb.toUnifProb [ex2EqSecond, ex2EqLF]) σ_final ex2SimAB := by
    simpa [comp_idSubst, ← hσ_p_eq, TNorm.godel.one_right, hdeg_p_eq] using huni_p
  obtain ⟨hσ_wt, hdeg_pair, _⟩ := huni_pair
  have huni_swap : IsUnifier TNorm.godel ex2Rel ex2Cut04
      (PatternUnifProb.toUnifProb [ex2EqLF, ex2EqSecond]) σ_final ex2SimAB := by
    refine ⟨hσ_wt, ?_, ex2Cut04_le_simAB⟩
    rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_cons,
      PatternUnifProb.toUnifProb_nil, unifDegree_cons, unifDegree_cons, unifDegree_nil,
      TNorm.godel.one_right]
    rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_cons,
      PatternUnifProb.toUnifProb_nil, unifDegree_cons, unifDegree_cons, unifDegree_nil,
      TNorm.godel.one_right] at hdeg_pair
    rw [← hdeg_pair]; exact TNorm.godel.comm _ _
  obtain ⟨ϑ_i, deg_i, hσ_i, hdeg_i, huni_i⟩ :=
    stepsu_sound_rtc ex2Rel_isSimilarityRel.isProximityRel
      (ex2_abs_dec_trace ex2Cut04_le_simFG) rfl rfl huni_swap
  have hϑ_i_eq : ϑ_i = idSubst := by simpa [idSubst_comp] using hσ_i.symm
  have hdeg_i_eq : deg_i = ex2SimFG := by
    simpa [TNorm.godel.one_left] using hdeg_i.symm
  have huni_ex2 : IsUnifier TNorm.godel ex2Rel ex2Cut04
      (PatternUnifProb.toUnifProb [ex2Eq]) σ_final ex2SimAB := by
    rw [hϑ_i_eq, idSubst_comp, hdeg_i_eq, godel_ex2SimFG_ex2SimAB] at huni_i
    exact huni_i
  have hF_comp : σ_final (.inl .F) =
      (NipkowTerm.lam (.base ()) (.rigid (.const .b) [.flex H₂ [0]])).toTerm.subst
        (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst := by
    rw [hσ_eq, compSubst_apply, hF₁]
  have hG_comp : σ_final (.inl .G) =
      (NipkowTerm.lams [.base (), .base ()] (.flex H₂ [0])).toTerm.subst
        (singlePatternSubst H₂ (.lam (.base ()) (.flex H [0]))).toSubst := by
    rw [hσ_eq, compSubst_apply, hG₁]
  obtain ⟨hm1, hm2⟩ := ex2_branch_equiv_and_mgu (Or.inr rfl) hH_ty hF_comp hG_comp
    (ex2Subst2_F (.inl .H)) (ex2Subst2_G (.inl .H)) hσ_wt (ex2Subst2_wt ex2Sig_varType_inlH)
  have hfv_ex2 : (PatternUnifProb.toUnifProb [ex2Eq]).fv = {.inl .F, .inl .G} := by
    simpa [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, ex2Eq_fv_eq] using
      PatternUnifProb.toUnifProb_fv_eq [ex2Eq]
  have hcomp_all : ∀ τ' deg',
      IsUnifier TNorm.godel ex2Rel ex2Cut04 (PatternUnifProb.toUnifProb [ex2Eq]) τ' deg' →
      MoreGeneral ex2Sig TNorm.godel ex2Rel ex2Cut04 {.inl .F, .inl .G} σ_final τ' ∧
        deg' ≤ ex2SimAB := by
    rintro τ' deg' ⟨hτ', hdeg', hμ'⟩
    have hd_pos : 0 < deg' := lt_of_lt_of_le ex2Cut04_pos hμ'
    let τ₀ : Subst Unit Ex1Const Ex2Var := restrictSubst {.inl .F, .inl .G} τ'
    have hτ₀ : IsWellTypedSubst ex2Sig τ₀ := hτ'.restrict (V₀ := {.inl .F, .inl .G})
    have hdeg_τ₀ : deg' ≤ unifDegree TNorm.godel ex2Rel
        (PatternUnifProb.toUnifProb [ex2Eq]) hτ₀ := by
      rw [ex2Eq_unifDegree_restrict hτ', hdeg']
    have hτ₀_none : ∀ X ∉ ({.inl .F, .inl .G} : Finset Ex2Var), τ₀ X = .fvar X := fun X hX ↦ by
      simp [τ₀, restrictSubst_apply, hX]
    have hinv_init : StepSUConfigInv ex2Sig {.inl .F, .inl .G} (UnifConfig.init ex2Eq) :=
      stepSUConfigInv_init ex2Eq (by rw [ex2Eq_fv_eq])
    obtain ⟨τ₂, hτ₂, θ₁, hθ₁_wt, hθ₁, hd_fg, hd_swap, hτ₂_none, hsim₁⟩ :=
      stepsu_complete_prefix ex2Rel_isAlphabetFuzzyRel ex2Rel_isSimilarityRel hd_pos
        (ex2_abs_dec_trace ex2Cut04_le_simFG) hτ₀ rfl rfl hinv_init le_top hdeg_τ₀
        (fun X hX ↦ hτ₀_none X (by rwa [← ex2Eq_fv_eq]))
    have hθ₁_id : θ₁ = idSubst := by simpa [idSubst_comp] using hθ₁.symm
    have hd_pair : deg' ≤ unifDegree TNorm.godel ex2Rel
        (PatternUnifProb.toUnifProb [ex2EqSecond, ex2EqLF]) hτ₂ := by
      rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_cons,
        PatternUnifProb.toUnifProb_nil, unifDegree_cons, unifDegree_cons, unifDegree_nil,
        TNorm.godel.one_right]
      rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_cons,
        PatternUnifProb.toUnifProb_nil, unifDegree_cons, unifDegree_cons, unifDegree_nil,
        TNorm.godel.one_right] at hd_swap
      exact hd_swap.trans_eq (TNorm.godel.comm _ _)
    have hinv_pair : StepSUConfigInv ex2Sig {.inl .F, .inl .G}
        (.running [ex2EqSecond, ex2EqLF] idSubst ex2SimFG {.inl .F, .inl .G}) := by
      refine ⟨isWellTypedSubst_id ex2Sig, Finset.Subset.rfl, ?_, fun _ _ ↦ rfl, fun X hX ↦ ?_⟩
      · intro Y hY
        simp only [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, PatternUnifEq.fv_apply,
          ex2EqSecond_lhs, ex2EqSecond_rhs, ex2EqLF_lhs, ex2EqLF_rhs,
          nipkowTerm_toTerm_fv_flex, nipkowTerm_toTerm_fv_rigid, headAtom_fv_const,
          List.foldr_cons, List.foldr_nil] at hY
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, Finset.empty_union, or_false] at hY ⊢
        tauto
      · simpa [idSubst_apply, Term.fv_fvar, Finset.singleton_subset_iff] using hX
    obtain ⟨σ_res, deg_res, used_res, θ₂, ψ, hθ₂, hψ, hres_eq, hσ_res, hd_res, hsim₂⟩ :=
      stepsu_chain_complete ex2Rel_isAlphabetFuzzyRel ex2Rel_isSimilarityRel hd_pos hμ'
        hrtc_init hnf hτ₂ rfl hinv_pair hd_fg hd_pair hτ₂_none
    cases hres_eq
    have hθ₂_eq : σ_final = θ₂ := by simpa [idSubst_comp] using hσ_res
    refine ⟨⟨ψ, hψ, fun X hX ↦ ?_⟩, hd_res⟩
    refine ⟨hasType_subst hψ (hσ_wt X), hτ' X, ?_⟩
    have h1 : deg' ≤ termSim TNorm.godel ex2Rel
        (hasType_subst hψ (hσ_wt X)) (hτ₂ X) := by
      have hc := termSim_congr_eta TNorm.godel ex2Rel
        (hasType_subst hψ (hθ₂ X)) (hτ₂ X) (hasType_subst hψ (hσ_wt X)) (hτ₂ X)
        (etaLongBetaNorm_congr_term (by rw [hθ₂_eq]) _ _) rfl
      exact (hsim₂ X hX).trans_eq hc
    have h2 : deg' ≤ termSim TNorm.godel ex2Rel (hτ₂ X) (hτ' X) := by
      have hc := termSim_congr_eta TNorm.godel ex2Rel
        (hasType_subst hτ₂ (isWellTypedSubst_id ex2Sig X)) (hτ₀ X) (hτ₂ X) (hτ' X)
        (etaLongBetaNorm_congr_term (by simp) _ _)
        (etaLongBetaNorm_congr_term (by simp [τ₀, restrictSubst_apply, hX]) _ _)
      have h1' := hsim₁ X (ex2Eq_fv_eq.symm ▸ hX)
      have hcongr' := termSim_congr_eta TNorm.godel ex2Rel
        (hasType_subst hτ₂ (hθ₁_wt X)) (hτ₀ X)
        (hasType_subst hτ₂ (isWellTypedSubst_id ex2Sig X)) (hτ₀ X)
        (etaLongBetaNorm_congr_term (by rw [hθ₁_id]) _ _) rfl
      exact (h1'.trans_eq hcongr').trans_eq hc
    have htr := (termSim_similarity TNorm.godel ex2Rel_isSimilarityRel
      (hasType_subst hψ (hσ_wt X)) (hτ₂ X) (hτ' X)).2.2
    rw [TNorm.godel_apply] at htr
    exact hμ'.trans ((le_min h1 h2).trans htr)
  have hmgu_final : IsMGU TNorm.godel ex2Rel ex2Cut04 (PatternUnifProb.toUnifProb [ex2Eq])
      σ_final :=
    ⟨⟨ex2SimAB, huni_ex2⟩, fun τ' deg' huni' ↦ by
      rw [hfv_ex2]; exact (hcomp_all τ' deg' huni').1⟩
  have hcomp_norm := ex2_comp_F_norm (Or.inr rfl) hH_ty hF_comp (hσ_wt (.inl .F))
  have hother_norm := ex2_tgt_F_norm (Or.inl rfl) (ex2Subst1_F (.inl .H))
    ((ex2Subst1_wt ex2Sig_varType_inlH) (.inl .F))
  have hsep := ex2_not_moreGeneral_one_of_const_ne (Or.inr rfl) (Or.inl rfl) (by decide)
    hH_ty hσ_wt (ex2Subst1_wt ex2Sig_varType_inlH) hcomp_norm hother_norm
  exact ⟨σ_final, used_final, hres, hmgu_final, fun τ' deg' huni' ↦ (hcomp_all τ' deg' huni').2,
    hm1, hm2, hsep⟩

/-- **Example 2, Cut `μ = 0.7`** (`\label{exmp:unif}`, lines 494–496): `hopsu` steps `Abs → Abs →
Dec(0.8) → LF` to `[a(H₂(y)) ≃^? b(H₂(y))]` with degree `0.8`, then fails since `0.8 ∧ 0.6 = 0.6
< 0.7`. -/
theorem ex2_hopsu_cut_07_fail :
    ∃ (H₂ : Ex2Var) (eq_after : PatternUnifEq ex2Sig)
      (σ₁ : Subst Unit Ex1Const Ex2Var) (used₁ : Finset Ex2Var),
      eq_after.lhs = .rigid (.const .a) [.flex H₂ [0]] ∧
      eq_after.rhs = .rigid (.const .b) [.flex H₂ [0]] ∧
      Relation.ReflTransGen (StepSU ex2Sig TNorm.godel ex2Rel ex2Cut07 ex2Sig_hasFreshVars)
        (UnifConfig.init ex2Eq) (.running [eq_after] σ₁ ex2SimFG used₁) ∧
      StepSU ex2Sig TNorm.godel ex2Rel ex2Cut07 ex2Sig_hasFreshVars
        (.running [eq_after] σ₁ ex2SimFG used₁) .fail ∧
      hopsu ex2Sig TNorm.godel ex2Rel ex2Cut07 ex2Sig_hasFreshVars (UnifConfig.init ex2Eq) =
        .fail := by
  obtain ⟨H₂, eq_after, σ₁, used₁, _, _, hlhs, hrhs, _, _, _, hpref⟩ :=
    ex2_lf_prefix_cut ex2Cut07_le_simFG
  have hfail_cond : CanFail ex2Sig TNorm.godel ex2Rel ex2Cut07 ex2SimFG
      (used₁ ∪ PatternUnifProb.fv [eq_after]) eq_after := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, _, _, hl, _⟩; rw [hlhs] at hl; cases hl
    · rintro ⟨h₁, h₂, _, _, _, _, _, _, hl, hr, _, _, _, _, _, hcut⟩
      rw [hlhs] at hl; rw [hrhs] at hr; cases hl; cases hr
      rw [ex2Rel_ab (Or.inl ⟨rfl, rfl⟩), godel_ex2SimFG_ex2SimAB] at hcut
      exact ex2Cut07_not_le_simAB hcut
    · rintro ⟨_, _, _, hl, _⟩; rw [hlhs] at hl; cases hl
    · rintro ⟨_, _, _, _, _, _, hr⟩; rw [hrhs] at hr; cases hr
    · rintro ⟨_, _, hl, _⟩; rw [hlhs] at hl; cases hl
  have hstep_fail := StepSU.fail (T := TNorm.godel) (R_A := ex2Rel) (μ := ex2Cut07)
    (hfresh := ex2Sig_hasFreshVars) (P := []) (σ := σ₁) (deg := ex2SimFG) (used := used₁)
    hfail_cond
  have hnf : Relation.IsNormalForm (StepSU ex2Sig TNorm.godel ex2Rel ex2Cut07 ex2Sig_hasFreshVars)
      (.fail : UnifConfig ex2Sig) :=
    (isNormalForm_stepSU_iff ex2Sig TNorm.godel ex2Rel ex2Cut07 ex2Sig_hasFreshVars .fail).mpr
      (Or.inl rfl)
  exact ⟨H₂, eq_after, σ₁, used₁, hlhs, hrhs, hpref, hstep_fail,
    (stepSU_eq_hopsu_of_hasNormalForm (hpref.tail hstep_fail) hnf).symm⟩

/-- **Example 2, Crisp Cut `μ = 1`** (`\label{exmp:unif}`, lines 497–498): `hopsu` strips the two
outer abstractions (`Abs → Abs`) and immediately fails (`Fail`) on the mismatch `f ≠ g` since
`R_A(f, g) = 0.8 < 1`. -/
theorem ex2_hopsu_cut_1_fail :
    Relation.ReflTransGen (StepSU ex2Sig TNorm.godel ex2Rel 1 ex2Sig_hasFreshVars)
      (UnifConfig.init ex2Eq) (.running [ex2EqAbs2] idSubst 1 {.inl .F, .inl .G}) ∧
    StepSU ex2Sig TNorm.godel ex2Rel 1 ex2Sig_hasFreshVars
      (.running [ex2EqAbs2] idSubst 1 {.inl .F, .inl .G}) .fail ∧
    hopsu ex2Sig TNorm.godel ex2Rel 1 ex2Sig_hasFreshVars (UnifConfig.init ex2Eq) = .fail := by
  have hpref := ex2_abs_trace 1
  have hfail_cond : CanFail ex2Sig TNorm.godel ex2Rel 1 1
      ({.inl .F, .inl .G} ∪ PatternUnifProb.fv [ex2EqAbs2]) ex2EqAbs2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, _, _, hl, _⟩; rw [ex2EqAbs2_lhs] at hl; cases hl
    · rintro ⟨h₁, h₂, _, _, _, _, _, _, hl, hr, _, _, _, _, _, hcut⟩
      rw [ex2EqAbs2_lhs] at hl; rw [ex2EqAbs2_rhs] at hr; cases hl; cases hr
      rw [TNorm.one_left, ex2Rel_fg] at hcut
      exact one_not_le_simFG hcut
    · rintro ⟨_, _, _, hl, _⟩; rw [ex2EqAbs2_lhs] at hl; cases hl
    · rintro ⟨_, _, _, _, _, _, hr⟩; rw [ex2EqAbs2_rhs] at hr; cases hr
    · rintro ⟨_, _, hl, _⟩; rw [ex2EqAbs2_lhs] at hl; cases hl
  have hstep_fail := StepSU.fail (T := TNorm.godel) (R_A := ex2Rel) (μ := 1)
    (hfresh := ex2Sig_hasFreshVars) (P := []) (σ := idSubst) (deg := 1)
    (used := {.inl .F, .inl .G}) hfail_cond
  have hnf : Relation.IsNormalForm (StepSU ex2Sig TNorm.godel ex2Rel 1 ex2Sig_hasFreshVars)
      (.fail : UnifConfig ex2Sig) :=
    (isNormalForm_stepSU_iff ex2Sig TNorm.godel ex2Rel 1 ex2Sig_hasFreshVars .fail).mpr
      (Or.inl rfl)
  exact ⟨hpref, hstep_fail,
    (stepSU_eq_hopsu_of_hasNormalForm (hpref.tail hstep_fail) hnf).symm⟩

end Example2

end Papers.arxiv_2507_13208
