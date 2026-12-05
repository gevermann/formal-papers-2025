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

public import Papers.arxiv_2507_13208.CompletenessStep

import Mathlib.Tactic

/-!
# Counterexamples and Witnesses for Lemma 2 Defects

This module formalizes two compiling counterexamples/witnesses documenting the literal defects in
the informal statement and proof of **Lemma 2** (`\label{lem:completeness:stepsu}`,
`TR-DK-Fuzzy-hopu.tex`, lines 610–750) of Dundua and Kutsia (`arXiv:2507.13208v1`), under all
standing assumptions of the paper (`cexSig` with countably infinite constant and variable
alphabets, `HasFreshVars`, `IsAlphabetFuzzyRel cexSig cexRel`, `IsSimilarityRel TNorm.godel
cexRel`, and any cut `0 < μ ≤ 1`):

1. **`lemma2_nonidem_counterexample`**: refutes the informal proof step
   *"Assume without loss of generality that $\tau$ is idempotent"* (`TR-DK-Fuzzy-hopu.tex`,
   line 627). Taking $P_0 = \{F_0(x_1) \simeq^? F_0(x_0),\, F_0(x_1) \simeq^? G_0(x_0)\}$ and
   non-idempotent unifier $\tau = \{F_0 \mapsto \lambda x.\, X_0,\, G_0 \mapsto \lambda x.\, X_0,\,
   X_0 \mapsto b\}$, `StepSU.sv` produces $P_1 = \{H \simeq^? G_0(x_0)\}$, and **no**
   substitution $\varphi_1$ supported on $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0) = \{H\}$
   (equivalently $\mathrm{used}_1 \setminus \mathrm{used}$) with
   $\mathrm{fv}(\mathrm{ran}(\varphi_1)) \cap \mathrm{dom}(\tau) = \emptyset$ makes $\varphi_1\tau$
   an $(\mathcal{R}, \mu)$-unifier of $P_1$.
2. **`lemma2_dom_empty_prob_witness`**: witnesses the failure of the literal domain claim
   $\mathrm{dom}(\varphi_1) = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$ (`TR-DK-Fuzzy-hopu.tex`,
   lines 619, 651, 705) even when $\tau$ **is** idempotent and `StepSUIdemInv` holds. On
   $P_0 = \{F_0 \simeq^? F_0\}$ with $\tau = \{F_0 \mapsto X_0\}$ ($X_0 \neq F_0$), `StepSU.sv`
   steps to $P_1 = \emptyset$ so $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0) = \emptyset$, forcing
   any $\varphi'$ with $\mathrm{dom}(\varphi') \subseteq \mathrm{fv}(P_1) \setminus
   \mathrm{fv}(P_0)$ to be `idSubst`, which fails
   $\sigma_1 \preceq_{\mathcal{R},\mu}^{\mathrm{used}_1} \varphi'\tau$; whereas $\varphi_1 = \{H
   \mapsto X_0\}$ supported on $\mathrm{used}_1 \setminus \mathrm{used}$ ($H \notin \mathrm{fv}(P_1)
   \setminus \mathrm{fv}(P_0)$) witnesses repaired Lemma 2 (`stepsu_complete_idem`).

## Main declarations

- `cexSig_hasFreshVars`, `cexRel_isAlphabetFuzzyRel`, `cexRel_isSimilarityRel`: verification of
  all standing assumptions on `(cexSig, cexRel)`.
- `lemma2_nonidem_counterexample`: refutation of WLOG idempotence of $\tau$ in Lemma 2.
- `lemma2_dom_empty_prob_witness`: counterexample/witness for
  $\mathrm{dom}(\varphi_1) = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$ in Lemma 2.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{lem:completeness:stepsu}`, lines 610–750): `lemma2_nonidem_counterexample`,
  `lemma2_dom_empty_prob_witness`.

## Formalization Notes

- Lemma 2 (`TR-DK-Fuzzy-hopu.tex`, lines 611–627, 651, 692, 705, 745): both the WLOG idempotence
  reduction and $\mathrm{dom}(\varphi_1) = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$ fail on
  `(cexSig, cexRel)`, as proved here.
-/

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section CexInfrastructure

private lemma etaLongBetaNorm_of_evalRel_l2 {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {v : Sem B F V τ} {nt : NormalTerm B F V}
    (hv : EvalRel sig t (idSemEnv B F V Γ) v)
    (hreify : reify B F V τ v Γ.length = nt) :
    etaLongBetaNorm ht = nt := by
  change reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length = nt
  rw [(eval_spec ht (idSemEnv B F V Γ)).unique hv]
  exact hreify

/-- `cexSig` provides infinitely many fresh variables of every simple type (`HasFreshVars`). -/
theorem cexSig_hasFreshVars : HasFreshVars cexSig := fun τ ↦
  (Equiv.infinite_iff (α := ℕ)
    { toFun := fun n ↦ ⟨(τ, n), rfl⟩
      invFun := fun x ↦ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨τ', n⟩, h⟩ ↦ by cases h; rfl }).mp inferInstance

private lemma cexSig_constType_def_l2 (c : CexConst ⊕ ℕ) :
    cexSig.constType c = .base () := rfl

private lemma cexRel_def_l2 (h₁ h₂ : HeadAtom (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)) :
    cexRel h₁ h₂ =
      match h₁, h₂ with
      | .const (.inl .a), .const (.inl .b) => halfUnitInterval
      | .const (.inl .b), .const (.inl .a) => halfUnitInterval
      | _, _ => if h₁ = h₂ then 1 else 0 := by
  cases h₁ with
  | bvar _ =>
    cases h₂ with
    | bvar _ | fvar _ => rfl
    | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl
  | fvar _ =>
    cases h₂ with
    | bvar _ | fvar _ => rfl
    | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl
  | const c₁ =>
    cases c₁ with
    | inr _ =>
      cases h₂ with
      | bvar _ | fvar _ => rfl
      | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl
    | inl c₁ =>
      cases c₁ <;> cases h₂ with
      | bvar _ | fvar _ => rfl
      | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl

private lemma projFlexTerm_eq_l2 {B : Type*} {V : Type*} (F : Type*) (xs : List ℕ)
    (τs : List (SimpleType B)) (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma posInBoundVars_nil_l2 (xs : List ℕ) : posInBoundVars xs [] = [] := rfl

/-- `cexRel` satisfies all alphabet fuzzy relation conditions for `cexSig`. -/
theorem cexRel_isAlphabetFuzzyRel : IsAlphabetFuzzyRel cexSig cexRel where
  bvar_ne _ _ h := by simp [cexRel_def_l2, h]
  fvar_ne _ _ h := by simp [cexRel_def_l2, h]
  const_type _ _ h := by simp [cexSig_constType_def_l2] at h
  bvar_fvar _ _ := by simp [cexRel_def_l2]
  fvar_bvar _ _ := by simp [cexRel_def_l2]
  bvar_const _ _ := by simp [cexRel_def_l2]
  const_bvar _ _ := by simp [cexRel_def_l2]
  fvar_const _ _ := by simp [cexRel_def_l2]
  const_fvar _ _ := by simp [cexRel_def_l2]

/-- `cexRel` is a Gödel similarity relation on head atoms. -/
theorem cexRel_isSimilarityRel : IsSimilarityRel TNorm.godel cexRel := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h; cases h with
    | bvar _ | fvar _ => simp [cexRel_def_l2]
    | const c₀ => cases c₀ with
      | inl c₀ => cases c₀ <;> simp [cexRel_def_l2]
      | inr _ => simp [cexRel_def_l2]
  · intro h₁ h₂
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => simp only [cexRel_def_l2]; by_cases h : i = j <;> simp [h, eq_comm]
      | fvar _ | const _ => simp [cexRel_def_l2]
    | fvar x => cases h₂ with
      | fvar y => simp only [cexRel_def_l2]; by_cases h : x = y <;> simp [h, eq_comm]
      | bvar _ | const _ => simp [cexRel_def_l2]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [cexRel_def_l2]
      | const c₂ =>
        cases c₁ with
        | inr n₁ => cases c₂ with
          | inl _ => simp [cexRel_def_l2]
          | inr n₂ =>
            simp only [cexRel_def_l2]; by_cases h : n₁ = n₂ <;> simp [h, eq_comm]
        | inl c₁ => cases c₂ with
          | inr _ => simp [cexRel_def_l2]
          | inl c₂ => cases c₁ <;> cases c₂ <;> simp [cexRel_def_l2]
  · intro h₁ h₂ h₃
    rw [TNorm.godel_apply]
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => cases h₃ with
        | bvar k =>
          simp only [cexRel_def_l2]
          by_cases hij : i = j
          · subst hij; by_cases hjk : i = k <;> simp [hjk]
          · simp [hij]
        | fvar _ | const _ => simp [cexRel_def_l2]
      | fvar _ | const _ => simp [cexRel_def_l2]
    | fvar x => cases h₂ with
      | fvar y => cases h₃ with
        | fvar z =>
          simp only [cexRel_def_l2]
          by_cases hxy : x = y
          · subst hxy; by_cases hyz : x = z <;> simp [hyz]
          · simp [hxy]
        | bvar _ | const _ => simp [cexRel_def_l2]
      | bvar _ | const _ => simp [cexRel_def_l2]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [cexRel_def_l2]
      | const c₂ => cases h₃ with
        | bvar _ | fvar _ => simp [cexRel_def_l2]
        | const c₃ =>
          cases c₁ with
          | inr n₁ => cases c₂ with
            | inl _ => simp [cexRel_def_l2]
            | inr n₂ => cases c₃ with
              | inl _ => simp [cexRel_def_l2]
              | inr n₃ =>
                simp only [cexRel_def_l2]
                by_cases h12 : n₁ = n₂
                · subst h12; by_cases h23 : n₁ = n₃ <;> simp [h23]
                · simp [h12]
          | inl c₁ => cases c₂ with
            | inr _ => simp [cexRel_def_l2]
            | inl c₂ => cases c₃ with
              | inr _ => simp [cexRel_def_l2]
              | inl c₃ =>
                cases c₁ <;> cases c₂ <;> cases c₃ <;>
                  simp only [cexRel_def_l2, HeadAtom.const.injEq, Sum.inl.injEq, reduceCtorEq,
                    ↓reduceIte, min_self, min_le_iff, le_refl, true_or, or_true]
                all_goals first | exact bot_le | exact le_top

private lemma cexSig_termSim_subst_lam_fvar
    {σ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)}
    (hσ : IsWellTypedSubst cexSig σ)
    (F₁ F₂ X₀ : SimpleType Unit × ℕ) (i₁ i₂ : ℕ)
    (hi₁ : ([SimpleType.base (), .base ()] : List (SimpleType Unit))[i₁]? = some (.base ()))
    (hi₂ : ([SimpleType.base (), .base ()] : List (SimpleType Unit))[i₂]? = some (.base ()))
    (hX₀ : cexSig.varType X₀ = .base ())
    (hσ₁ : σ F₁ = .lam (.base ()) (.fvar X₀))
    (hσ₂ : σ F₂ = .lam (.base ()) (.fvar X₀))
    {Γ : List (SimpleType Unit)} {lhs rhs : Term Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)}
    {ty : SimpleType Unit}
    (hwt₁ : HasType cexSig Γ lhs ty) (hwt₂ : HasType cexSig Γ rhs ty)
    (hΓ : Γ = [.base (), .base ()]) (hty : ty = .base ())
    (hlhs : lhs = .app (.fvar F₁) (.bvar i₁))
    (hrhs : rhs = .app (.fvar F₂) (.bvar i₂)) :
    termSim TNorm.godel cexRel (hasType_subst hσ hwt₁) (hasType_subst hσ hwt₂) = 1 := by
  subst hΓ; subst hty; subst hlhs; subst hrhs
  rcases X₀ with ⟨τX, nX⟩
  change τX = .base () at hX₀
  subst hX₀
  have h1 : etaLongBetaNorm (hasType_subst hσ hwt₁) = .neutral (.fvar (.base (), nX)) [] := by
    have ht' : HasType cexSig [.base (), .base ()]
        (.app (.lam (.base ()) (.fvar (.base (), nX))) (.bvar i₁)) (.base ()) :=
      .app (.lam HasType.fvar) (.bvar hi₁)
    have hcongr := etaLongBetaNorm_congr_term
      (by simp [Term.subst_app, Term.subst_fvar, hσ₁]) (hasType_subst hσ hwt₁) ht'
    have heval : EvalRel cexSig (.app (.lam (.base ()) (.fvar (.base (), nX))) (.bvar i₁))
        (idSemEnv Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) [.base (), .base ()])
        (reflect Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) (.base ())
          (fun _ ↦ .neutral (.fvar (.base (), nX)) [])) :=
      .app (.lam fun _ ↦ EvalRel.fvar _) (.bvar hi₁ _)
    exact hcongr.trans (etaLongBetaNorm_of_evalRel_l2 ht' heval rfl)
  have h2 : etaLongBetaNorm (hasType_subst hσ hwt₂) = .neutral (.fvar (.base (), nX)) [] := by
    have ht' : HasType cexSig [.base (), .base ()]
        (.app (.lam (.base ()) (.fvar (.base (), nX))) (.bvar i₂)) (.base ()) :=
      .app (.lam HasType.fvar) (.bvar hi₂)
    have hcongr := etaLongBetaNorm_congr_term
      (by simp [Term.subst_app, Term.subst_fvar, hσ₂]) (hasType_subst hσ hwt₂) ht'
    have heval : EvalRel cexSig (.app (.lam (.base ()) (.fvar (.base (), nX))) (.bvar i₂))
        (idSemEnv Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) [.base (), .base ()])
        (reflect Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) (.base ())
          (fun _ ↦ .neutral (.fvar (.base (), nX)) [])) :=
      .app (.lam fun _ ↦ EvalRel.fvar _) (.bvar hi₂ _)
    exact hcongr.trans (etaLongBetaNorm_of_evalRel_l2 ht' heval rfl)
  change normalTermSim TNorm.godel cexRel _ _ = 1
  rw [h1, h2, (normalTermSim_proximity TNorm.godel cexRel_isSimilarityRel.isProximityRel).refl]

end CexInfrastructure

/-! ### Counterexample 1: Non-Idempotent `τ` Refutes WLOG Idempotence in Lemma 2 -/

section NonIdemCounterexample

private def l2CexF : SimpleType Unit × ℕ := (.base () ⟹ .base (), 0)
private def l2CexG : SimpleType Unit × ℕ := (.base () ⟹ .base (), 1)
private def l2CexX : SimpleType Unit × ℕ := (.base (), 2)

private lemma l2Cex_vars_ne : l2CexF ≠ l2CexG ∧ l2CexF ≠ l2CexX ∧ l2CexG ≠ l2CexX := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [l2CexF, l2CexG, l2CexX]

private def l2NonIdemEq1 : PatternUnifEq cexSig where
  ctx := [.base (), .base ()]
  lhs := .flex l2CexF [1]
  rhs := .flex l2CexF [0]
  ty := .base ()
  lhs_wt := NipkowTerm.WellTyped.flex (τs := [.base ()]) rfl rfl (fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl)
  rhs_wt := NipkowTerm.WellTyped.flex (τs := [.base ()]) rfl rfl (fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl)
  lhs_pat := by simp [isNipkowPattern_flex]
  rhs_pat := by simp [isNipkowPattern_flex]

private def l2NonIdemEq2 : PatternUnifEq cexSig where
  ctx := [.base (), .base ()]
  lhs := .flex l2CexF [1]
  rhs := .flex l2CexG [0]
  ty := .base ()
  lhs_wt := NipkowTerm.WellTyped.flex (τs := [.base ()]) rfl rfl (fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl)
  rhs_wt := NipkowTerm.WellTyped.flex (τs := [.base ()]) rfl rfl (fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl)
  lhs_pat := by simp [isNipkowPattern_flex]
  rhs_pat := by simp [isNipkowPattern_flex]

private def l2NonIdemTau : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)
  | X =>
    if X = l2CexF then .lam (.base ()) (.fvar l2CexX)
    else if X = l2CexG then .lam (.base ()) (.fvar l2CexX)
    else if X = l2CexX then .const (.inl .b)
    else .fvar X

private lemma l2NonIdemTau_wt : IsWellTypedSubst cexSig l2NonIdemTau := fun X ↦ by
  dsimp only [l2NonIdemTau]
  split_ifs with h1 h2 h3
  · subst h1; exact .lam (show HasType cexSig [.base ()] (.fvar l2CexX) (.base ()) from .fvar)
  · subst h2; exact .lam (show HasType cexSig [.base ()] (.fvar l2CexX) (.base ()) from .fvar)
  · subst h3; exact .const
  · exact .fvar

/-- Counterexample refuting the informal WLOG idempotence assumption in **Lemma 2**
(`TR-DK-Fuzzy-hopu.tex`, line 627) under all standing paper assumptions on `(cexSig, cexRel)`:
on `P₀ = [F₀(1) ≃^? F₀(0), F₀(1) ≃^? G₀(0)]` with `used = {F₀, G₀, X₀}` and non-idempotent
unifier `τ = {F₀ ↦ λx. X₀, G₀ ↦ λz. X₀, X₀ ↦ b}`, all hypotheses of Lemma 2 except idempotence
of `τ` hold (`StepSUConfigInv`, `StepSUIdemInv`, `IsUnifier ... P₀ τ 1`, `MoreGeneral`), `StepSU`
deterministically applies `SV` to reach `P₁ = [H ≃^? G₀(0)]`, yet **no** substitution `φ₁`
supported on `fv(P₁) \ fv(P₀)` (here equal to `used₁ \ used = {H}`) with
`fv(ran(φ₁)) ∩ dom(τ) = ∅` makes `compSubst φ₁ τ` an `(R, μ)`-unifier of `P₁`. -/
theorem lemma2_nonidem_counterexample
    (hfresh : HasFreshVars cexSig) {μ : unitInterval} (hμ_pos : 0 < μ) :
    ∃ (eq₁ : PatternUnifEq cexSig) (P : PatternUnifProb cexSig)
      (used : Finset (SimpleType Unit × ℕ))
      (τ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)),
      let P₀ : PatternUnifProb cexSig := eq₁ :: P
      StepSUConfigInv cexSig P₀.fv (.running P₀ idSubst 1 used) ∧
      StepSUIdemInv (.running P₀ idSubst 1 used) ∧
      IsUnifier TNorm.godel cexRel μ P₀.toUnifProb τ 1 ∧
      (∀ X ∉ used, τ X = .fvar X) ∧
      MoreGeneral cexSig TNorm.godel cexRel μ used idSubst τ ∧
      ¬ (∀ X Z, Z ∈ (τ X).fv → τ Z = .fvar Z) ∧
      ∃ P₁ σ₁ deg₁ used₁,
        StepSU cexSig TNorm.godel cexRel μ hfresh
          (.running P₀ idSubst 1 used) (.running P₁ σ₁ deg₁ used₁) ∧
        (∀ C', StepSU cexSig TNorm.godel cexRel μ hfresh
          (.running P₀ idSubst 1 used) C' → C' = .running P₁ σ₁ deg₁ used₁) ∧
        PatternUnifProb.fv P₁ \ PatternUnifProb.fv P₀ = used₁ \ used ∧
        ∀ (φ₁ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)) (deg_φ : unitInterval),
          IsWellTypedSubst cexSig φ₁ →
          (∀ Y, φ₁ Y ≠ .fvar Y → Y ∈ used₁ \ used) →
          (∀ Y, φ₁ Y ≠ .fvar Y → ∀ Z ∈ (φ₁ Y).fv, τ Z = .fvar Z) →
          ¬ IsUnifier TNorm.godel cexRel μ P₁.toUnifProb (compSubst φ₁ τ) deg_φ := by
  let used : Finset (SimpleType Unit × ℕ) := {l2CexF, l2CexG, l2CexX}
  let P₀ : PatternUnifProb cexSig := [l2NonIdemEq1, l2NonIdemEq2]
  have hP₀_fv : PatternUnifProb.fv P₀ = {l2CexF, l2CexG} := by
    simp only [P₀, PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, PatternUnifEq.fv_apply,
      l2NonIdemEq1, l2NonIdemEq2, nipkowTerm_toTerm_fv_flex]
    ext X
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      or_false]
    tauto
  have hP₀_sub_used : PatternUnifProb.fv P₀ ⊆ used := by
    intro X hX
    rw [hP₀_fv] at hX
    simp only [used, Finset.mem_insert, Finset.mem_singleton] at hX ⊢
    tauto
  have hinv : StepSUConfigInv cexSig P₀.fv (.running P₀ idSubst 1 used) := by
    refine ⟨isWellTypedSubst_id cexSig, hP₀_sub_used, hP₀_sub_used, fun _ _ ↦ rfl,
      fun X hX ↦ ?_⟩
    simpa [idSubst_apply, Term.fv_fvar, Finset.singleton_subset_iff] using hX
  have hidem : StepSUIdemInv (.running P₀ idSubst 1 used) :=
    (stepSUIdemInv_iff _ _ _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hτF : l2NonIdemTau l2CexF = .lam (.base ()) (.fvar l2CexX) := by
    simp [l2NonIdemTau]
  have hτG : l2NonIdemTau l2CexG = .lam (.base ()) (.fvar l2CexX) := by
    simp [l2NonIdemTau, l2Cex_vars_ne.1.symm]
  have hτX : l2NonIdemTau l2CexX = .const (.inl .b) := by
    simp [l2NonIdemTau, l2Cex_vars_ne.2.1.symm, l2Cex_vars_ne.2.2.symm]
  have huni_P₀ : IsUnifier TNorm.godel cexRel μ P₀.toUnifProb l2NonIdemTau 1 := by
    refine ⟨l2NonIdemTau_wt, ?_, le_top⟩
    rw [show P₀ = [l2NonIdemEq1, l2NonIdemEq2] from rfl, PatternUnifProb.toUnifProb_cons,
      PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil,
      unifDegree_cons, unifDegree_cons, unifDegree_nil, TNorm.godel.one_right]
    have hsim1 :
        termSim TNorm.godel cexRel
          (hasType_subst l2NonIdemTau_wt l2NonIdemEq1.toUnifEq.lhs_wt)
          (hasType_subst l2NonIdemTau_wt l2NonIdemEq1.toUnifEq.rhs_wt) = 1 :=
      cexSig_termSim_subst_lam_fvar l2NonIdemTau_wt l2CexF l2CexF l2CexX 1 0
        rfl rfl rfl hτF hτF
        l2NonIdemEq1.toUnifEq.lhs_wt l2NonIdemEq1.toUnifEq.rhs_wt (by rfl) (by rfl)
        (by change l2NonIdemEq1.lhs.toTerm = _; simp [l2NonIdemEq1, NipkowTerm.toTerm_flex])
        (by change l2NonIdemEq1.rhs.toTerm = _; simp [l2NonIdemEq1, NipkowTerm.toTerm_flex])
    have hsim2 :
        termSim TNorm.godel cexRel
          (hasType_subst l2NonIdemTau_wt l2NonIdemEq2.toUnifEq.lhs_wt)
          (hasType_subst l2NonIdemTau_wt l2NonIdemEq2.toUnifEq.rhs_wt) = 1 :=
      cexSig_termSim_subst_lam_fvar l2NonIdemTau_wt l2CexF l2CexG l2CexX 1 0
        rfl rfl rfl hτF hτG
        l2NonIdemEq2.toUnifEq.lhs_wt l2NonIdemEq2.toUnifEq.rhs_wt (by rfl) (by rfl)
        (by change l2NonIdemEq2.lhs.toTerm = _; simp [l2NonIdemEq2, NipkowTerm.toTerm_flex])
        (by change l2NonIdemEq2.rhs.toTerm = _; simp [l2NonIdemEq2, NipkowTerm.toTerm_flex])
    rw [hsim1, hsim2, TNorm.godel.one_left]
  have hτ_none : ∀ X ∉ used, l2NonIdemTau X = .fvar X := fun X hX ↦ by
    simp only [used, Finset.mem_insert, Finset.mem_singleton, not_or] at hX
    simp [l2NonIdemTau, hX.1, hX.2.1, hX.2.2]
  have hmg : MoreGeneral cexSig TNorm.godel cexRel μ used idSubst l2NonIdemTau := by
    refine ⟨l2NonIdemTau, l2NonIdemTau_wt, fun X _ ↦
      ⟨hasType_subst l2NonIdemTau_wt (isWellTypedSubst_id cexSig X), l2NonIdemTau_wt X, ?_⟩⟩
    change μ ≤ termSim TNorm.godel cexRel _ _
    rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel cexRel_isSimilarityRel.isProximityRel _ _
      (etaLongBetaNorm_congr_term (by simp [idSubst_apply, subst_fvar]) _ _)]
    exact le_top
  have hnot_idem : ¬ ∀ X Z, Z ∈ (l2NonIdemTau X).fv → l2NonIdemTau Z = .fvar Z := by
    intro hid
    have hmem : l2CexX ∈ (l2NonIdemTau l2CexF).fv := by simp [hτF]
    have hZ := hid l2CexF l2CexX hmem
    rw [hτX] at hZ
    cases hZ
  let zs := commonPosVars [1] [0]
  have hzs_eq : zs = [] := rfl
  let H := (hfresh.freshVar (mkArrow (svTargetTypes () [1] [.base ()] rfl zs) (.base ()))
    (used ∪ PatternUnifProb.fv P₀)).1
  have hH_fresh : H ∉ used ∪ PatternUnifProb.fv P₀ := (hfresh.freshVar _ _).2.1
  have hH_ty : cexSig.varType H =
      mkArrow (svTargetTypes () [1] [.base ()] rfl zs) (.base ()) :=
    (hfresh.freshVar _ _).2.2
  have hH_not_used : H ∉ used := fun h ↦ hH_fresh (Finset.mem_union_left _ h)
  have hH_ne_F : H ≠ l2CexF := fun h ↦ hH_not_used (by simp [used, h])
  have hH_ne_G : H ≠ l2CexG := fun h ↦ hH_not_used (by simp [used, h])
  have hH_ne_X : H ≠ l2CexX := fun h ↦ hH_not_used (by simp [used, h])
  let proj := projFlexTerm (CexConst ⊕ ℕ) [1] [.base ()] H zs
  let ϑ := singlePatternSubst l2CexF proj
  have hxs : ∀ (k : ℕ) (hk : k < ([1] : List ℕ).length),
      l2NonIdemEq1.ctx[[1][k]]? = some (([SimpleType.base ()] : List (SimpleType Unit))[k]'hk) := by
    intro k hk; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  have hwt_ϑ : IsWellTypedPatternSubst cexSig ϑ := by
    intro X t ht
    simp only [ϑ, singlePatternSubst_apply] at ht
    split_ifs at ht with hX
    subst hX; cases ht
    exact projFlexTerm_wellTyped hH_ty rfl hxs
      (svTargetTypes_length () [1] [.base ()] rfl zs).symm
      (fun z hz ↦ commonPosVars_mem_left hz)
      (svTargetTypes_lookup rfl hxs zs fun z hz ↦ commonPosVars_mem_left hz)
  have hpat_ϑ : IsPatternPatternSubst ϑ := by
    intro X t ht
    simp only [ϑ, singlePatternSubst_apply] at ht
    split_ifs at ht with hX
    subst hX; cases ht
    exact projFlexTerm_isNipkowPattern [1] [.base ()] H
      (commonPosVars_nodup (by decide)) fun z hz ↦ commonPosVars_mem_left hz
  let P₁ := PatternUnifProb.subst hwt_ϑ hpat_ϑ [l2NonIdemEq2]
  let σ₁ := compSubst idSubst ϑ.toSubst
  let used₁ := insert H (used ∪ PatternUnifProb.fv P₀)
  have hstep : StepSU cexSig TNorm.godel cexRel μ hfresh
      (.running P₀ idSubst 1 used) (.running P₁ σ₁ 1 used₁) :=
    StepSU.sv (eq := l2NonIdemEq1) (P := [l2NonIdemEq2]) (σ := idSubst) (deg := 1) (used := used)
      (F₀ := l2CexF) (xs := [1]) (ys := [0]) (τs := [.base ()]) (δ := ())
      rfl rfl rfl rfl rfl rfl hxs hwt_ϑ hpat_ϑ rfl
  have hdet : ∀ C', StepSU cexSig TNorm.godel cexRel μ hfresh
      (.running P₀ idSubst 1 used) C' → C' = .running P₁ σ₁ 1 used₁ := fun C' h' ↦
    stepsu_det_unique h' hstep
  have hused₁_eq : used₁ = insert H used := by
    dsimp only [used₁]; rw [Finset.union_eq_left.mpr hP₀_sub_used]
  have hused_sdiff : used₁ \ used = {H} := by
    ext Z; simp [hused₁_eq, hH_not_used]
  have hP₁_eq2_lhs : (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).lhs = .flex H [] := by
    rw [PatternUnifEq.subst_lhs]
    change (NipkowTerm.flex l2CexF [1]).subst ϑ = .flex H []
    rw [NipkowTerm.subst_flex, show ϑ l2CexF = some proj from by simp [ϑ, singlePatternSubst_apply]]
    dsimp only [proj]
    rw [hzs_eq, projFlexTerm_eq_l2, posInBoundVars_nil_l2]
    simp [NipkowTerm.stripLams_succ_lam]
  have hP₁_eq2_rhs : (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).rhs = .flex l2CexG [0] := by
    rw [PatternUnifEq.subst_rhs]
    change (NipkowTerm.flex l2CexG [0]).subst ϑ = .flex l2CexG [0]
    rw [NipkowTerm.subst_flex, show ϑ l2CexG = none from by
      simp [ϑ, singlePatternSubst_apply, l2Cex_vars_ne.1.symm]]
  have hP₁_fv : PatternUnifProb.fv P₁ = {H, l2CexG} := by
    simp only [P₁, PatternUnifProb.subst_def, List.map_cons, List.map_nil,
      PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, PatternUnifEq.fv_apply,
      hP₁_eq2_lhs, hP₁_eq2_rhs, nipkowTerm_toTerm_fv_flex]
    ext X; simp
  have hfv_sdiff : PatternUnifProb.fv P₁ \ PatternUnifProb.fv P₀ = used₁ \ used := by
    rw [hP₁_fv, hP₀_fv, hused_sdiff]
    ext X
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · exact rfl
      · exact absurd (Or.inr rfl) hnot
    · rintro rfl
      exact ⟨Or.inl rfl, by push Not; exact ⟨hH_ne_F, hH_ne_G⟩⟩
  refine ⟨l2NonIdemEq1, [l2NonIdemEq2], used, l2NonIdemTau, hinv, hidem, huni_P₀, hτ_none, hmg,
    hnot_idem, P₁, σ₁, 1, used₁, hstep, hdet, hfv_sdiff, ?_⟩
  intro φ₁ deg_φ hφ₁ hφ₁_dom hφ₁_ran ⟨hcomp_wt, hdeg_eq, hμ_deg⟩
  rw [show P₁ = [l2NonIdemEq2.subst hwt_ϑ hpat_ϑ] from rfl,
    PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil,
    unifDegree_cons, unifDegree_nil, TNorm.godel.one_right] at hdeg_eq
  have hpos : 0 < normalTermSim TNorm.godel cexRel
      (etaLongBetaNorm (hasType_subst hcomp_wt (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.lhs_wt))
      (etaLongBetaNorm
        (hasType_subst hcomp_wt (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.rhs_wt)) :=
    lt_of_lt_of_le hμ_pos (hμ_deg.trans_eq hdeg_eq.symm)
  have hfv_eq := normalTermSim_pos_fv_eq cexRel_isAlphabetFuzzyRel TNorm.godel _ _ hpos
  have hG_not_new : l2CexG ∉ used₁ \ used := by
    rw [hused_sdiff, Finset.mem_singleton]; exact hH_ne_G.symm
  have hφ₁_G : φ₁ l2CexG = .fvar l2CexG := by
    by_contra hne; exact hG_not_new (hφ₁_dom l2CexG hne)
  have hcomp_G : compSubst φ₁ l2NonIdemTau l2CexG = .lam (.base ()) (.fvar l2CexX) := by
    rw [compSubst_apply, hφ₁_G, subst_fvar, hτG]
  have hrhs_norm :
      etaLongBetaNorm (hasType_subst hcomp_wt (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.rhs_wt) =
      .neutral (.fvar l2CexX) [] := by
    have hrhs_term :
        (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.rhs.subst (compSubst φ₁ l2NonIdemTau) =
        .app (.lam (.base ()) (.fvar l2CexX)) (.bvar 0) := by
      change (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).rhs.toTerm.subst (compSubst φ₁ l2NonIdemTau) = _
      rw [hP₁_eq2_rhs, NipkowTerm.toTerm_flex, List.map_singleton, Term.apps_cons, Term.apps_nil,
        Term.subst_app, Term.subst_fvar, hcomp_G]
      rfl
    have ht' : HasType cexSig [.base (), .base ()]
        (.app (.lam (.base ()) (.fvar l2CexX)) (.bvar 0)) (.base ()) :=
      .app (.lam (show HasType cexSig [.base (), .base (), .base ()] (.fvar l2CexX) (.base ())
        from .fvar)) (.bvar rfl)
    have hcongr := etaLongBetaNorm_congr_term hrhs_term
      (hasType_subst hcomp_wt (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.rhs_wt) ht'
    have heval : EvalRel cexSig (.app (.lam (.base ()) (.fvar l2CexX)) (.bvar 0))
        (idSemEnv Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) [.base (), .base ()])
        (reflect Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) (.base ())
          (fun _ ↦ .neutral (.fvar l2CexX) [])) :=
      .app (.lam fun _ ↦ EvalRel.fvar _) (.bvar rfl _)
    exact hcongr.trans (etaLongBetaNorm_of_evalRel_l2 ht' heval rfl)
  have hX_in_lhs : l2CexX ∈
      (etaLongBetaNorm
        (hasType_subst hcomp_wt (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.lhs_wt)).fv := by
    rw [hfv_eq, hrhs_norm]
    simp
  have hX_in_sub : l2CexX ∈ ((φ₁ H).subst l2NonIdemTau).fv := by
    have hsub := etaLongBetaNorm_fv_subset
      (hasType_subst hcomp_wt (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.lhs_wt) hX_in_lhs
    have hlhs_eq :
        (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).toUnifEq.lhs.subst (compSubst φ₁ l2NonIdemTau) =
        (φ₁ H).subst l2NonIdemTau := by
      change (l2NonIdemEq2.subst hwt_ϑ hpat_ϑ).lhs.toTerm.subst (compSubst φ₁ l2NonIdemTau) = _
      rw [hP₁_eq2_lhs]
      simp [compSubst_apply]
    rwa [hlhs_eq] at hsub
  by_cases hφ₁_H : φ₁ H = .fvar H
  · rw [hφ₁_H, subst_fvar, show l2NonIdemTau H = .fvar H from hτ_none H hH_not_used] at hX_in_sub
    simp only [Term.fv_fvar, Finset.mem_singleton] at hX_in_sub
    exact hH_ne_X hX_in_sub.symm
  · have hτ_fix : ∀ Z ∈ (φ₁ H).fv, l2NonIdemTau Z = .fvar Z := hφ₁_ran H hφ₁_H
    have heq_φ₁ : (φ₁ H).subst l2NonIdemTau = φ₁ H :=
      (subst_eq_of_eqOn_fv (σ₂ := idSubst) hτ_fix).trans (subst_id _)
    rw [heq_φ₁] at hX_in_sub
    have hX_fix := hτ_fix l2CexX hX_in_sub
    rw [hτX] at hX_fix
    cases hX_fix

end NonIdemCounterexample

/-! ### Counterexample 2: Empty `fv(P₁) \ fv(P₀)` Witness for Lemma 2 -/

section DomEmptyProbWitness

private def l2DomF : SimpleType Unit × ℕ := (.base (), 0)
private def l2DomX : SimpleType Unit × ℕ := (.base (), 1)

private lemma l2Dom_F_ne_X : l2DomF ≠ l2DomX := by
  simp [l2DomF, l2DomX]

private def l2DomEq : PatternUnifEq cexSig where
  ctx := []
  lhs := .flex l2DomF []
  rhs := .flex l2DomF []
  ty := .base ()
  lhs_wt := NipkowTerm.WellTyped.flex (τs := []) rfl rfl (fun _ hk ↦ by simp at hk)
  rhs_wt := NipkowTerm.WellTyped.flex (τs := []) rfl rfl (fun _ hk ↦ by simp at hk)
  lhs_pat := by simp [isNipkowPattern_flex]
  rhs_pat := by simp [isNipkowPattern_flex]

private def l2DomTau : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) :=
  singleSubst l2DomF (.fvar l2DomX)

private lemma l2DomTau_wt : IsWellTypedSubst cexSig l2DomTau :=
  IsWellTypedSubst.single HasType.fvar

/-- Counterexample and witness for the literal domain equation
`dom(φ₁) = fv(P₁) \ fv(P₀)` in **Lemma 2** (`TR-DK-Fuzzy-hopu.tex`, lines 619, 651, 705):
even when `τ = {F₀ ↦ X₀}` (`X₀ ≠ F₀`) is **idempotent** and `StepSUIdemInv` holds, on
`P₀ = [F₀ ≃^? F₀]` with `used = {F₀, X₀}` the deterministic `StepSU.sv` step yields `P₁ = []`,
so `fv(P₁) \ fv(P₀) = ∅` while `H ∈ used₁ \ used`. Consequently:
- every `φ'` satisfying the literal paper domain condition
  `∀ Y, φ' Y ≠ .fvar Y → Y ∈ fv(P₁) \ fv(P₀)` equals `idSubst` and fails
  `MoreGeneral cexSig TNorm.godel cexRel μ used₁ σ₁ (compSubst φ' τ)`;
- the repaired witness `φ₁ = singleSubst H (.fvar X₀)` satisfies `H ∈ used₁ \ used` (while
  `H ∉ fv(P₁) \ fv(P₀)`), `fv(ran(φ₁)) ∩ dom(τ) = ∅`, `IsUnifier`, and
  `MoreGeneral cexSig TNorm.godel cexRel μ used₁ σ₁ (compSubst φ₁ τ)`. -/
theorem lemma2_dom_empty_prob_witness
    (hfresh : HasFreshVars cexSig) {μ : unitInterval} (hμ_pos : 0 < μ) :
    ∃ (eq₁ : PatternUnifEq cexSig) (used : Finset (SimpleType Unit × ℕ))
      (τ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)),
      let P₀ : PatternUnifProb cexSig := [eq₁]
      StepSUConfigInv cexSig P₀.fv (.running P₀ idSubst 1 used) ∧
      StepSUIdemInv (.running P₀ idSubst 1 used) ∧
      IsUnifier TNorm.godel cexRel μ P₀.toUnifProb τ 1 ∧
      (∀ X Z, Z ∈ (τ X).fv → τ Z = .fvar Z) ∧
      (∀ X ∉ used, τ X = .fvar X) ∧
      MoreGeneral cexSig TNorm.godel cexRel μ used idSubst τ ∧
      ∃ P₁ σ₁ deg₁ used₁ H,
        StepSU cexSig TNorm.godel cexRel μ hfresh
          (.running P₀ idSubst 1 used) (.running P₁ σ₁ deg₁ used₁) ∧
        (∀ C', StepSU cexSig TNorm.godel cexRel μ hfresh
          (.running P₀ idSubst 1 used) C' → C' = .running P₁ σ₁ deg₁ used₁) ∧
        PatternUnifProb.fv P₁ \ PatternUnifProb.fv P₀ = ∅ ∧
        H ∈ used₁ \ used ∧
        H ∉ PatternUnifProb.fv P₁ \ PatternUnifProb.fv P₀ ∧
        (∀ φ' : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ),
          (∀ Y, φ' Y ≠ .fvar Y → Y ∈ PatternUnifProb.fv P₁ \ PatternUnifProb.fv P₀) →
          φ' = idSubst ∧ ¬ MoreGeneral cexSig TNorm.godel cexRel μ used₁ σ₁ (compSubst φ' τ)) ∧
        ∃ φ₁ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ),
          IsWellTypedSubst cexSig φ₁ ∧
          φ₁ H ≠ .fvar H ∧
          (∀ Y, φ₁ Y ≠ .fvar Y → Y ∈ used₁ \ used) ∧
          (∀ Y, φ₁ Y ≠ .fvar Y → ∀ Z ∈ (φ₁ Y).fv, τ Z = .fvar Z) ∧
          IsUnifier TNorm.godel cexRel μ P₁.toUnifProb (compSubst φ₁ τ) 1 ∧
          MoreGeneral cexSig TNorm.godel cexRel μ used₁ σ₁ (compSubst φ₁ τ) := by
  let used : Finset (SimpleType Unit × ℕ) := {l2DomF, l2DomX}
  let P₀ : PatternUnifProb cexSig := [l2DomEq]
  have hP₀_fv : PatternUnifProb.fv P₀ = {l2DomF} := by
    simp [P₀, PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, PatternUnifEq.fv_apply, l2DomEq]
  have hP₀_sub_used : PatternUnifProb.fv P₀ ⊆ used := by
    rw [hP₀_fv]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hinv : StepSUConfigInv cexSig P₀.fv (.running P₀ idSubst 1 used) := by
    refine ⟨isWellTypedSubst_id cexSig, hP₀_sub_used, hP₀_sub_used, fun _ _ ↦ rfl,
      fun X hX ↦ ?_⟩
    simpa [idSubst_apply, Term.fv_fvar, Finset.singleton_subset_iff] using hX
  have hidem : StepSUIdemInv (.running P₀ idSubst 1 used) :=
    (stepSUIdemInv_iff _ _ _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have huni_P₀ : IsUnifier TNorm.godel cexRel μ P₀.toUnifProb l2DomTau 1 := by
    refine ⟨l2DomTau_wt, ?_, le_top⟩
    rw [show P₀ = [l2DomEq] from rfl, PatternUnifProb.toUnifProb_cons,
      PatternUnifProb.toUnifProb_nil, unifDegree_cons, unifDegree_nil, TNorm.godel.one_right]
    exact termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel cexRel_isSimilarityRel.isProximityRel
      _ _ (etaLongBetaNorm_congr_term rfl _ _)
  have hτ_idem : ∀ X Z, Z ∈ (l2DomTau X).fv → l2DomTau Z = .fvar Z := by
    intro X Z hZ
    simp only [l2DomTau, singleSubst_apply] at hZ ⊢
    split_ifs at hZ with hX
    · simp only [Term.fv_fvar, Finset.mem_singleton] at hZ
      subst hZ
      rw [ite_eq_right l2Dom_F_ne_X.symm]
    · simp only [Term.fv_fvar, Finset.mem_singleton] at hZ
      subst hZ
      rw [ite_eq_right hX]
  have hτ_none : ∀ X ∉ used, l2DomTau X = .fvar X := fun X hX ↦ by
    have hXF : X ≠ l2DomF := fun h ↦ hX (h ▸ Finset.mem_insert_self _ _)
    simp [l2DomTau, singleSubst_apply, hXF]
  have hmg₀ : MoreGeneral cexSig TNorm.godel cexRel μ used idSubst l2DomTau := by
    refine ⟨l2DomTau, l2DomTau_wt, fun X _ ↦
      ⟨hasType_subst l2DomTau_wt (isWellTypedSubst_id cexSig X), l2DomTau_wt X, ?_⟩⟩
    change μ ≤ termSim TNorm.godel cexRel _ _
    rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel cexRel_isSimilarityRel.isProximityRel _ _
      (etaLongBetaNorm_congr_term (by simp [idSubst_apply, subst_fvar]) _ _)]
    exact le_top
  let zs := commonPosVars ([] : List ℕ) ([] : List ℕ)
  have hzs_eq : zs = [] := rfl
  let H := (hfresh.freshVar (mkArrow (svTargetTypes () [] [] rfl zs) (.base ()))
    (used ∪ PatternUnifProb.fv P₀)).1
  have hH_fresh : H ∉ used ∪ PatternUnifProb.fv P₀ := (hfresh.freshVar _ _).2.1
  have hH_ty : cexSig.varType H =
      mkArrow (svTargetTypes () [] [] rfl zs) (.base ()) :=
    (hfresh.freshVar _ _).2.2
  have hH_not_used : H ∉ used := fun h ↦ hH_fresh (Finset.mem_union_left _ h)
  have hH_ne_F : H ≠ l2DomF := fun h ↦ hH_not_used (by simp [used, h])
  have hH_ne_X : H ≠ l2DomX := fun h ↦ hH_not_used (by simp [used, h])
  let proj := projFlexTerm (CexConst ⊕ ℕ) [] ([] : List (SimpleType Unit)) H zs
  let ϑ := singlePatternSubst l2DomF proj
  have hxs : ∀ (k : ℕ) (hk : k < ([] : List ℕ).length),
      l2DomEq.ctx[[][k]]? = some (([] : List (SimpleType Unit))[k]'hk) := fun _ hk ↦ by simp at hk
  have hwt_ϑ : IsWellTypedPatternSubst cexSig ϑ := by
    intro X t ht
    simp only [ϑ, singlePatternSubst_apply] at ht
    split_ifs at ht with hX
    subst hX; cases ht
    exact projFlexTerm_wellTyped hH_ty rfl hxs
      (svTargetTypes_length () [] [] rfl zs).symm
      (fun z hz ↦ commonPosVars_mem_left hz)
      (svTargetTypes_lookup rfl hxs zs fun z hz ↦ commonPosVars_mem_left hz)
  have hpat_ϑ : IsPatternPatternSubst ϑ := by
    intro X t ht
    simp only [ϑ, singlePatternSubst_apply] at ht
    split_ifs at ht with hX
    subst hX; cases ht
    exact projFlexTerm_isNipkowPattern [] [] H List.nodup_nil
      fun z hz ↦ commonPosVars_mem_left hz
  let P₁ : PatternUnifProb cexSig := PatternUnifProb.subst hwt_ϑ hpat_ϑ []
  let σ₁ := compSubst idSubst ϑ.toSubst
  let used₁ := insert H (used ∪ PatternUnifProb.fv P₀)
  have hstep : StepSU cexSig TNorm.godel cexRel μ hfresh
      (.running P₀ idSubst 1 used) (.running P₁ σ₁ 1 used₁) :=
    StepSU.sv (eq := l2DomEq) (P := []) (σ := idSubst) (deg := 1) (used := used)
      (F₀ := l2DomF) (xs := []) (ys := []) (τs := []) (δ := ())
      rfl rfl rfl rfl rfl rfl hxs hwt_ϑ hpat_ϑ rfl
  have hdet : ∀ C', StepSU cexSig TNorm.godel cexRel μ hfresh
      (.running P₀ idSubst 1 used) C' → C' = .running P₁ σ₁ 1 used₁ := fun C' h' ↦
    stepsu_det_unique h' hstep
  have hP₁_nil : P₁ = [] := rfl
  have hfv_empty : PatternUnifProb.fv P₁ \ PatternUnifProb.fv P₀ = ∅ := by
    simp [hP₁_nil, PatternUnifProb.fv_nil]
  have hused₁_eq : used₁ = insert H used := by
    dsimp only [used₁]; rw [Finset.union_eq_left.mpr hP₀_sub_used]
  have hused_sdiff : used₁ \ used = {H} := by
    ext Z; simp [hused₁_eq, hH_not_used]
  have hH_in_diff : H ∈ used₁ \ used := by rw [hused_sdiff]; exact Finset.mem_singleton_self _
  have hH_not_fv_diff : H ∉ PatternUnifProb.fv P₁ \ PatternUnifProb.fv P₀ := by
    rw [hfv_empty]; exact Finset.notMem_empty H
  have hσ₁_eq : σ₁ = singleSubst l2DomF (.fvar H) := by
    funext Y
    simp only [σ₁, idSubst_comp, PatternSubst.toSubst_apply, ϑ, singlePatternSubst_apply,
      singleSubst_apply]
    dsimp only [proj]
    rw [hzs_eq, projFlexTerm_eq_l2, posInBoundVars_nil_l2]
    split_ifs <;> simp
  have hH_base : cexSig.varType H = .base () := hH_ty
  refine ⟨l2DomEq, used, l2DomTau, hinv, hidem, huni_P₀, hτ_idem, hτ_none, hmg₀,
    P₁, σ₁, 1, used₁, H, hstep, hdet, hfv_empty, hH_in_diff, hH_not_fv_diff, ?_, ?_⟩
  · intro φ' hφ'
    have hφ'_id : φ' = idSubst := by
      funext Y
      by_contra hne
      have hmem := hφ' Y hne
      rw [hfv_empty] at hmem
      exact Finset.notMem_empty Y hmem
    refine ⟨hφ'_id, ?_⟩
    subst hφ'_id
    rw [idSubst_comp]
    rintro ⟨ψ, hψ, hmg⟩
    have hF_mem : l2DomF ∈ used₁ := by rw [hused₁_eq]; simp [used]
    have hH_mem : H ∈ used₁ := by rw [hused₁_eq]; exact Finset.mem_insert_self _ _
    obtain ⟨h1F, h2F, hsimF⟩ := hmg l2DomF hF_mem
    obtain ⟨h1H, h2H, hsimH⟩ := hmg H hH_mem
    have hposF :
        0 < normalTermSim TNorm.godel cexRel (etaLongBetaNorm h1F) (etaLongBetaNorm h2F) :=
      lt_of_lt_of_le hμ_pos hsimF
    have hposH :
        0 < normalTermSim TNorm.godel cexRel (etaLongBetaNorm h1H) (etaLongBetaNorm h2H) :=
      lt_of_lt_of_le hμ_pos hsimH
    have hfvF := normalTermSim_pos_fv_eq cexRel_isAlphabetFuzzyRel TNorm.godel _ _ hposF
    have hfvH := normalTermSim_pos_fv_eq cexRel_isAlphabetFuzzyRel TNorm.godel _ _ hposH
    have hcast :
        ∀ {t : Term Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)} {τ₁ τ₂ : SimpleType Unit}
          (he : τ₁ = τ₂) (ht : HasType cexSig [] t τ₁),
          etaLongBetaNorm ht = etaLongBetaNorm (he ▸ ht) := fun he ht ↦ by subst he; rfl
    have hψH_wt : HasType cexSig [] (ψ H) (.base ()) := hH_base ▸ hψ H
    have h1F_eq : etaLongBetaNorm h1F = etaLongBetaNorm hψH_wt :=
      etaLongBetaNorm_congr_term (by simp [hσ₁_eq, singleSubst_apply]) h1F hψH_wt
    have h1H_eq : etaLongBetaNorm h1H = etaLongBetaNorm hψH_wt :=
      (etaLongBetaNorm_congr_term
        (by simp [hσ₁_eq, singleSubst_apply, hH_ne_F]) h1H (hψ H)).trans (hcast hH_base (hψ H))
    have h2F_eq : etaLongBetaNorm h2F = .neutral (.fvar l2DomX) [] := by
      have ht2 : HasType cexSig [] (.fvar l2DomX) (.base ()) := .fvar
      have hc := etaLongBetaNorm_congr_term (by simp [l2DomTau, singleSubst_apply]) h2F ht2
      exact hc.trans (etaLongBetaNorm_of_evalRel_l2 ht2 (EvalRel.fvar _) rfl)
    have h2H_eq : etaLongBetaNorm h2H = .neutral (.fvar H) [] := by
      have ht2 : HasType cexSig [] (.fvar H) (cexSig.varType H) := HasType.fvar
      have hc := etaLongBetaNorm_congr_term (by simp [hτ_none H hH_not_used]) h2H ht2
      have hr : ∀ {τ : SimpleType Unit}, τ = .base () →
          reify Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) τ
            (reflect Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) τ
              (fun _ ↦ .neutral (.fvar H) [])) 0 =
          .neutral (.fvar H) [] := fun hτ ↦ by subst hτ; rfl
      exact hc.trans (etaLongBetaNorm_of_evalRel_l2 ht2 (EvalRel.fvar _) (hr hH_base))
    rw [h1F_eq, h2F_eq] at hfvF
    rw [h1H_eq, h2H_eq] at hfvH
    have hHX : ({H} : Finset (SimpleType Unit × ℕ)) = {l2DomX} := by
      simpa using hfvH.symm.trans hfvF
    have hmem : H ∈ ({l2DomX} : Finset (SimpleType Unit × ℕ)) := by
      rw [← hHX]; exact Finset.mem_singleton_self _
    simp only [Finset.mem_singleton] at hmem
    exact hH_ne_X hmem
  · let φ₁ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) := singleSubst H (.fvar l2DomX)
    have hφ₁ : IsWellTypedSubst cexSig φ₁ := by
      refine IsWellTypedSubst.single
        (show HasType cexSig [] (.fvar l2DomX) (cexSig.varType H) from ?_)
      rw [hH_base]; exact HasType.fvar
    refine ⟨φ₁, hφ₁, ?_, ?_, ?_, ?_, ?_⟩
    · simp [φ₁, singleSubst_apply, hH_ne_X.symm]
    · intro Y hY
      rw [hused_sdiff, Finset.mem_singleton]
      by_contra hne
      exact hY (by simp [φ₁, singleSubst_apply, hne])
    · intro Y hY Z hZ
      have hYH : Y = H := by
        by_contra hne; exact hY (by simp [φ₁, singleSubst_apply, hne])
      subst hYH
      simp only [φ₁, singleSubst_apply, ↓reduceIte, Term.fv_fvar, Finset.mem_singleton] at hZ
      subst hZ
      simp [l2DomTau, singleSubst_apply, l2Dom_F_ne_X.symm]
    · refine ⟨hφ₁.comp l2DomTau_wt, ?_, le_top⟩
      rw [hP₁_nil, PatternUnifProb.toUnifProb_nil, unifDegree_nil]
    · have hσ₁_wt : IsWellTypedSubst cexSig σ₁ := by
        rw [hσ₁_eq]
        refine IsWellTypedSubst.single ?_
        rw [show cexSig.varType l2DomF = .base () from rfl, ← hH_base]
        exact HasType.fvar
      refine ⟨φ₁, hφ₁, fun X _ ↦ ?_⟩
      refine ⟨hasType_subst hφ₁ (hσ₁_wt X), (hφ₁.comp l2DomTau_wt) X, ?_⟩
      change μ ≤ termSim TNorm.godel cexRel _ _
      have hcompX : (σ₁ X).subst φ₁ = compSubst φ₁ l2DomTau X := by
        rw [hσ₁_eq, singleSubst_apply, compSubst_apply]
        by_cases hXF : X = l2DomF
        · subst hXF
          simp [φ₁, singleSubst_apply, hH_ne_F.symm, l2DomTau]
        · by_cases hXH : X = H
          · subst hXH
            simp [φ₁, singleSubst_apply, hH_ne_F, l2DomTau, l2Dom_F_ne_X.symm]
          · simp [φ₁, singleSubst_apply, hXF, hXH, l2DomTau]
      rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel cexRel_isSimilarityRel.isProximityRel
        _ _ (etaLongBetaNorm_congr_term hcompX _ _)]
      exact le_top

end DomEmptyProbWitness

end Papers.arxiv_2507_13208
