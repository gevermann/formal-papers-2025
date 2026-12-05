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

public import Papers.arxiv_2507_13208.Completeness

import Mathlib.Tactic

/-!
# Section 4 Non-Idempotent Product T-Norm Counterexample

This module formalizes the Section 4 (`\label{sect:discussion}`, `TR-DK-Fuzzy-hopu.tex`,
lines 803–818) non-idempotent product T-norm counterexample from Dundua and Kutsia
(`arXiv:2507.13208v1`):

Under `TNorm.product` with $\mathcal{R}_A(a, b) = 0.5$ on
$f(X, X, X) \simeq_{\mathcal{R}, \mu}^? f(a, b, b)$:

- Formalizing multiset unification configurations `MultisetUnifConfig`, free variables
  `multisetProbFV`, and the transition relation `MultisetStepSU`.
- At $\mu = 0.3$, both `MultisetStepSU` (following lines 807–812) and deterministic `hopsu` fail
  even though $\{X \mapsto b\}$ is a valid $(\mathcal{R}, 0.3)$-unifier with degree $0.5$
  (`sec4_prod_hopsu_03_fail`).
- At $\mu = 0.1$, both `MultisetStepSU` and `hopsu` compute $\{X \mapsto a\}$ with degree
  $0.25 < 0.5$, missing the strictly better unifier $\{X \mapsto b\}$ whose actual degree is
  $0.5$ (not $0.3$ as printed on line 817; `sec4_prod_hopsu_01_suboptimal`).

## Main declarations

- `Sec4ProdConst`, `Sec4ProdVar`, `sec4ProdSig`, `sec4ProdSig_hasFreshVars`, `sec4ProdRel`,
  `sec4ProdRel_isSimilarityRel`, `sec4ProdRel_isAlphabetFuzzyRel`: signature and product-similarity
  relation.
- `sec4Cut03`, `sec4Cut01`, `sec4ProdEq`, `sec4ProdSubstA`, `sec4ProdSubstB`: cut thresholds,
  unification problem, and candidate unifiers $\{X \mapsto a\}$ and $\{X \mapsto b\}$.
- `MultisetUnifConfig`, `multisetProbFV`, `MultisetStepSU`: multiset higher-order pattern
  unification configurations and single-step rules.
- `sec4_prod_substB_isUnifier_03`, `sec4_prod_substA_degree`, `sec4_prod_hopsu_03_fail`,
  `sec4_prod_hopsu_01_suboptimal`: non-idempotent incompleteness and suboptimality theorems.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 4 (`\label{sect:discussion}`, lines 803–818): `MultisetUnifConfig`, `MultisetStepSU`,
  `sec4_prod_substB_isUnifier_03`, `sec4_prod_substA_degree`, `sec4_prod_hopsu_03_fail`,
  `sec4_prod_hopsu_01_suboptimal`.

## Formalization Notes

- Section 4 (`TR-DK-Fuzzy-hopu.tex`, line 817) states that at $\mu = 0.1$, $\{X \mapsto b\}$ has
  degree $0.3$, whereas its actual unification degree is $0.5$ (as stated on line 805:
  $\mathcal{R}(f(b,b,b), f(a,b,b)) = 0.5$); proved in `sec4_prod_hopsu_01_suboptimal`.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section LocalHelpers

private lemma etaLongBetaNorm_of_evalRel_de {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {v : Sem B F V τ} {nt : NormalTerm B F V}
    (hv : EvalRel sig t (idSemEnv B F V Γ) v)
    (hreify : reify B F V τ v Γ.length = nt) :
    etaLongBetaNorm ht = nt := by
  change reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length = nt
  rw [(eval_spec ht (idSemEnv B F V Γ)).unique hv]
  exact hreify

private lemma etaLongBetaNorm_cast_de {B F V : Type*} {sig : Signature B F V}
    {Γ₁ Γ₂ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (hτ : τ₁ = τ₂)
    (h₁ : HasType sig Γ₁ t₁ τ₁) (h₂ : HasType sig Γ₂ t₂ τ₂) :
    etaLongBetaNorm h₁ = etaLongBetaNorm h₂ := by
  subst hΓ; subst ht; subst hτ; exact etaLongBetaNorm_irrel h₁ h₂

private lemma ve1Term_def_de {B F V : Type*} (xs : List ℕ) (τs : List (SimpleType B))
    (a : HeadAtom F V) (σs : List (SimpleType B)) (Hs : List V)
    (hHs_len : Hs.length = σs.length) :
    ve1Term xs τs a σs Hs hHs_len =
      NipkowTerm.lams τs (.rigid (a.liftInLams xs τs)
        (List.ofFn fun k : Fin σs.length ↦
          NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega))
            (List.range τs.length).reverse σs[k.1])) :=
  rfl

private lemma ve1SubEqs_def_de {B F V : Type*} {sig : Signature B F V}
    (eq : PatternUnifEq sig) (xs : List ℕ) (hxs_nodup : xs.Nodup)
    {τs : List (SimpleType B)} (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_ss ▸ hk)))
    (hss_pat : ∀ u ∈ ss, IsNipkowPattern u)
    (Hs : List V) (hHs_len : Hs.length = σs.length)
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?) :
    ve1SubEqs eq xs hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty =
      List.ofFn fun k : Fin ss.length ↦
        { ctx := eq.ctx
          lhs := NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) xs (σs[k.1]'(by omega))
          rhs := ss[k.1]
          ty := σs[k.1]'(by omega)
          lhs_wt := by
            have htyk := hHs_ty k.1 (by omega)
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq]
              at htyk
            exact NipkowTerm.WellTyped.etaExpandFlex htyk hlen_xs hxs
          rhs_wt := hss k.1 k.2
          lhs_pat := IsNipkowPattern.etaExpandFlex _ hxs_nodup _
          rhs_pat := hss_pat ss[k.1] (List.getElem_mem k.2) } :=
  rfl

private lemma liftInLams_const_de {B F V : Type*} (xs : List ℕ) (τs : List (SimpleType B))
    (c : F) :
    (HeadAtom.const c : HeadAtom F V).liftInLams xs τs = .const c := rfl

private lemma decSubEqs_def_de {B F V : Type*} {sig : Signature B F V}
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

private lemma patternUnifEq_ext_de {B F V : Type*} {sig : Signature B F V}
    {e₁ e₂ : PatternUnifEq sig}
    (hc : e₁.ctx = e₂.ctx) (hl : e₁.lhs = e₂.lhs) (hr : e₁.rhs = e₂.rhs) (ht : e₁.ty = e₂.ty) :
    e₁ = e₂ := by
  cases e₁; cases e₂; dsimp at hc hl hr ht; subst hc hl hr ht; rfl

private lemma unifConfig_init_def_de {B F V : Type*} [DecidableEq V] {sig : Signature B F V}
    (eq : PatternUnifEq sig) :
    UnifConfig.init eq = .running [eq] idSubst 1 eq.fv := rfl

end LocalHelpers

/-! ### Section 4 Non-Idempotent Product T-Norm Counterexample (Lines 804–818) -/

section Sec4ProductCounterexample

/-- Constants `f : δ ⟹ δ ⟹ δ ⟹ δ` and `a, b : δ` for the Section 4 product T-norm
counterexample. -/
inductive Sec4ProdConst
  | f | a | b
  deriving DecidableEq, Repr

/-- Variables for the Section 4 product T-norm counterexample: `X = .inl ()` plus fresh pool. -/
abbrev Sec4ProdVar := Unit ⊕ (SimpleType Unit × ℕ)

/-- Typed signature for the Section 4 product T-norm counterexample
(`f(X, X, X) ≃^? f(a, b, b)`). -/
def sec4ProdSig : Signature Unit Sec4ProdConst Sec4ProdVar where
  constType
    | .f => .base () ⟹ .base () ⟹ .base () ⟹ .base ()
    | .a | .b => .base ()
  varType
    | .inl () => .base ()
    | .inr p => p.1

/-- `sec4ProdSig` satisfies `HasFreshVars`. -/
theorem sec4ProdSig_hasFreshVars : HasFreshVars sec4ProdSig := fun τ ↦
  Infinite.of_injective
    (fun n : ℕ ↦ (⟨.inr (τ, n), rfl⟩ : { X : Sec4ProdVar // sec4ProdSig.varType X = τ }))
    fun _ _ h ↦ by cases h; rfl

/-- Alphabet fuzzy relation with `R_A(a, b) = 0.5`, `1` on the diagonal, and `0` elsewhere. -/
noncomputable def sec4ProdRel : FuzzyRel (HeadAtom Sec4ProdConst Sec4ProdVar)
  | .const .a, .const .b | .const .b, .const .a => halfUnitInterval
  | h₁, h₂ => if h₁ = h₂ then 1 else 0

/-- `sec4ProdRel` is a `TNorm.product`-similarity relation on head atoms. -/
theorem sec4ProdRel_isSimilarityRel : IsSimilarityRel TNorm.product sec4ProdRel := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h; cases h with
    | bvar _ | fvar _ => simp [sec4ProdRel]
    | const c => cases c <;> simp [sec4ProdRel]
  · intro h₁ h₂
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => simp only [sec4ProdRel]; by_cases h : i = j <;> simp [h, eq_comm]
      | fvar _ | const _ => simp [sec4ProdRel]
    | fvar X => cases h₂ with
      | fvar Y => simp only [sec4ProdRel]; by_cases h : X = Y <;> simp [h, eq_comm]
      | bvar _ | const _ => simp [sec4ProdRel]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [sec4ProdRel]
      | const c₂ => cases c₁ <;> cases c₂ <;> simp [sec4ProdRel]
  · intro h₁ h₂ h₃
    rw [TNorm.product_apply]
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => cases h₃ with
        | bvar k =>
          simp only [sec4ProdRel]
          by_cases hij : i = j
          · subst hij; by_cases hjk : i = k <;> simp [hjk]
          · simp [hij]
        | fvar _ | const _ => simp [sec4ProdRel]
      | fvar _ | const _ => simp [sec4ProdRel]
    | fvar X => cases h₂ with
      | fvar Y => cases h₃ with
        | fvar Z =>
          simp only [sec4ProdRel]
          by_cases hXY : X = Y
          · subst hXY; by_cases hYZ : X = Z <;> simp [hYZ]
          · simp [hXY]
        | bvar _ | const _ => simp [sec4ProdRel]
      | bvar _ | const _ => simp [sec4ProdRel]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [sec4ProdRel]
      | const c₂ => cases h₃ with
        | bvar _ | fvar _ => simp [sec4ProdRel]
        | const c₃ =>
          cases c₁ <;> cases c₂ <;> cases c₃ <;>
            simp only [sec4ProdRel, HeadAtom.const.injEq, reduceCtorEq, ↓reduceIte,
              mul_one, one_mul, mul_zero, zero_mul]
          all_goals first | exact le_rfl | exact bot_le | exact le_top

/-- `sec4ProdRel` satisfies `IsAlphabetFuzzyRel sec4ProdSig`. -/
theorem sec4ProdRel_isAlphabetFuzzyRel : IsAlphabetFuzzyRel sec4ProdSig sec4ProdRel where
  bvar_ne i j hij := by simp [sec4ProdRel, hij]
  fvar_ne X Y hXY := by simp [sec4ProdRel, hXY]
  const_type c₁ c₂ hty := by
    cases c₁ <;> cases c₂ <;> simp [sec4ProdSig] at hty <;> simp [sec4ProdRel]
  bvar_fvar _ _ := by simp [sec4ProdRel]
  fvar_bvar _ _ := by simp [sec4ProdRel]
  bvar_const _ _ := by simp [sec4ProdRel]
  const_bvar _ _ := by simp [sec4ProdRel]
  fvar_const _ _ := by simp [sec4ProdRel]
  const_fvar _ _ := by simp [sec4ProdRel]

/-- Cut threshold `μ = 0.3 = 3/10`. -/
noncomputable def sec4Cut03 : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩

/-- Cut threshold `μ = 0.1 = 1/10`. -/
noncomputable def sec4Cut01 : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩

private lemma coe_sec4Cut03 : (sec4Cut03 : ℝ) = 3 / 10 := by unfold sec4Cut03; rfl

private lemma coe_sec4Cut01 : (sec4Cut01 : ℝ) = 1 / 10 := by unfold sec4Cut01; rfl

private lemma sec4Cut03_le_half : sec4Cut03 ≤ halfUnitInterval := by
  rw [← Subtype.coe_le_coe, coe_sec4Cut03, coe_halfUnitInterval]; norm_num

private lemma sec4Cut01_le_half : sec4Cut01 ≤ halfUnitInterval := by
  rw [← Subtype.coe_le_coe, coe_sec4Cut01, coe_halfUnitInterval]; norm_num

private lemma sec4Cut01_le_quarter : sec4Cut01 ≤ quarterUnitInterval := by
  rw [← Subtype.coe_le_coe, coe_sec4Cut01, coe_quarterUnitInterval]; norm_num

private lemma not_sec4Cut03_le_quarter : ¬ sec4Cut03 ≤ quarterUnitInterval := by
  rw [← Subtype.coe_le_coe, coe_sec4Cut03, coe_quarterUnitInterval]; norm_num

private lemma product_half_half :
    TNorm.product halfUnitInterval halfUnitInterval = quarterUnitInterval := by
  rw [TNorm.product_apply]
  ext
  change (halfUnitInterval : ℝ) * (halfUnitInterval : ℝ) = (quarterUnitInterval : ℝ)
  simp only [coe_halfUnitInterval, coe_quarterUnitInterval]
  norm_num

private lemma sec4ProdSig_constType_f :
    sec4ProdSig.constType .f = (.base () ⟹ .base () ⟹ .base () ⟹ .base ()) := by
  unfold sec4ProdSig; rfl

private lemma sec4ProdSig_constType_a : sec4ProdSig.constType .a = .base () := by
  unfold sec4ProdSig; rfl

private lemma sec4ProdSig_constType_b : sec4ProdSig.constType .b = .base () := by
  unfold sec4ProdSig; rfl

private lemma sec4ProdSig_varType_X : sec4ProdSig.varType (.inl ()) = .base () := by
  unfold sec4ProdSig; rfl

private lemma sec4Prod_X_wt :
    NipkowTerm.WellTyped sec4ProdSig []
      (.flex (B := Unit) (F := Sec4ProdConst) (.inl ()) []) (.base ()) :=
  .flex (τs := []) sec4ProdSig_varType_X rfl fun _ hk ↦ by simp at hk

private lemma sec4Prod_a_wt :
    NipkowTerm.WellTyped sec4ProdSig []
      (.rigid (.const Sec4ProdConst.a)
        ([] : List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar))) (.base ()) :=
  .rigid (τs := []) (isRigid_const Sec4ProdConst.a) sec4ProdSig_constType_a rfl
    fun _ hk ↦ by simp at hk

private lemma sec4Prod_b_wt :
    NipkowTerm.WellTyped sec4ProdSig []
      (.rigid (.const Sec4ProdConst.b)
        ([] : List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar))) (.base ()) :=
  .rigid (τs := []) (isRigid_const Sec4ProdConst.b) sec4ProdSig_constType_b rfl
    fun _ hk ↦ by simp at hk

private lemma sec4Prod_fXXX_wt :
    NipkowTerm.WellTyped sec4ProdSig []
      (.rigid (.const Sec4ProdConst.f)
        [.flex (.inl ()) [], .flex (.inl ()) [], .flex (.inl ()) []]) (.base ()) :=
  .rigid (τs := [.base (), .base (), .base ()]) (isRigid_const Sec4ProdConst.f)
    sec4ProdSig_constType_f rfl fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by simp at hk; omega) with rfl | rfl | rfl <;>
        exact sec4Prod_X_wt

private lemma sec4Prod_fabb_wt :
    NipkowTerm.WellTyped sec4ProdSig []
      (.rigid (.const Sec4ProdConst.f)
        [.rigid (.const Sec4ProdConst.a) [],
         .rigid (.const Sec4ProdConst.b) [],
         .rigid (.const Sec4ProdConst.b) []]) (.base ()) :=
  .rigid (τs := [.base (), .base (), .base ()]) (isRigid_const Sec4ProdConst.f)
    sec4ProdSig_constType_f rfl fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by simp at hk; omega) with rfl | rfl | rfl
      · exact sec4Prod_a_wt
      · exact sec4Prod_b_wt
      · exact sec4Prod_b_wt

private lemma sec4Prod_X_pat :
    IsNipkowPattern
      (.flex (B := Unit) (F := Sec4ProdConst) (V := Sec4ProdVar) (.inl ()) []) := by
  rw [isNipkowPattern_flex]; exact List.nodup_nil

private lemma sec4Prod_a_pat :
    IsNipkowPattern (.rigid (B := Unit) (F := Sec4ProdConst) (V := Sec4ProdVar)
      (.const Sec4ProdConst.a) []) := by
  rw [isNipkowPattern_rigid]
  exact ⟨trivial, fun _ h ↦ False.elim (List.not_mem_nil h)⟩

private lemma sec4Prod_b_pat :
    IsNipkowPattern (.rigid (B := Unit) (F := Sec4ProdConst) (V := Sec4ProdVar)
      (.const Sec4ProdConst.b) []) := by
  rw [isNipkowPattern_rigid]
  exact ⟨trivial, fun _ h ↦ False.elim (List.not_mem_nil h)⟩

/-- Unification equation `f(X, X, X) ≃^? f(a, b, b)` (`TR-DK-Fuzzy-hopu.tex`, line 805). -/
def sec4ProdEq : PatternUnifEq sec4ProdSig where
  ctx := []
  lhs := .rigid (.const Sec4ProdConst.f)
    [.flex (.inl ()) [], .flex (.inl ()) [], .flex (.inl ()) []]
  rhs := .rigid (.const Sec4ProdConst.f)
    [.rigid (.const Sec4ProdConst.a) [],
     .rigid (.const Sec4ProdConst.b) [],
     .rigid (.const Sec4ProdConst.b) []]
  ty := .base ()
  lhs_wt := sec4Prod_fXXX_wt
  rhs_wt := sec4Prod_fabb_wt
  lhs_pat := by
    simp only [isNipkowPattern_rigid, isRigid_const, List.mem_cons, List.not_mem_nil, or_false,
      true_and]
    intro u hu; rcases hu with rfl | rfl | rfl <;> exact sec4Prod_X_pat
  rhs_pat := by
    simp only [isNipkowPattern_rigid, isRigid_const, List.mem_cons, List.not_mem_nil, or_false,
      true_and]
    intro u hu
    rcases hu with rfl | rfl | rfl
    · exact sec4Prod_a_pat
    · exact sec4Prod_b_pat
    · exact sec4Prod_b_pat

private lemma sec4ProdEq_lhs :
    sec4ProdEq.lhs =
      .rigid (.const Sec4ProdConst.f)
        [.flex (.inl ()) [], .flex (.inl ()) [], .flex (.inl ()) []] := by
  unfold sec4ProdEq; rfl

private lemma sec4ProdEq_rhs :
    sec4ProdEq.rhs =
      .rigid (.const Sec4ProdConst.f)
        [.rigid (.const Sec4ProdConst.a) [],
         .rigid (.const Sec4ProdConst.b) [],
         .rigid (.const Sec4ProdConst.b) []] := by
  unfold sec4ProdEq; rfl

private lemma sec4ProdEq_ctx : sec4ProdEq.ctx = [] := by unfold sec4ProdEq; rfl

private lemma sec4ProdEq_ty : sec4ProdEq.ty = .base () := by unfold sec4ProdEq; rfl

private lemma sec4ProdEq_fv : sec4ProdEq.fv = {.inl ()} := by
  simp [PatternUnifEq.fv_apply, sec4ProdEq_lhs, sec4ProdEq_rhs]

/-- Substitution `{X ↦ a}`. -/
def sec4ProdSubstA : Subst Unit Sec4ProdConst Sec4ProdVar
  | .inl () => .const Sec4ProdConst.a
  | Y => .fvar Y

/-- Substitution `{X ↦ b}`. -/
def sec4ProdSubstB : Subst Unit Sec4ProdConst Sec4ProdVar
  | .inl () => .const Sec4ProdConst.b
  | Y => .fvar Y

private lemma sec4ProdSubstA_wt : IsWellTypedSubst sec4ProdSig sec4ProdSubstA := fun Y ↦ by
  cases Y with
  | inl u =>
    cases u
    change HasType sec4ProdSig [] (.const Sec4ProdConst.a) (sec4ProdSig.varType (.inl ()))
    rw [sec4ProdSig_varType_X, ← sec4ProdSig_constType_a]
    exact HasType.const
  | inr _ => exact HasType.fvar

private lemma sec4ProdSubstB_wt : IsWellTypedSubst sec4ProdSig sec4ProdSubstB := fun Y ↦ by
  cases Y with
  | inl u =>
    cases u
    change HasType sec4ProdSig [] (.const Sec4ProdConst.b) (sec4ProdSig.varType (.inl ()))
    rw [sec4ProdSig_varType_X, ← sec4ProdSig_constType_b]
    exact HasType.const
  | inr _ => exact HasType.fvar

private lemma sec4ProdEq_toUnifEq_ctx : sec4ProdEq.toUnifEq.ctx = [] := by
  change sec4ProdEq.ctx = []; exact sec4ProdEq_ctx

private lemma sec4ProdEq_toUnifEq_ty : sec4ProdEq.toUnifEq.ty = .base () := by
  change sec4ProdEq.ty = .base (); exact sec4ProdEq_ty

private lemma sec4ProdEq_toUnifEq_lhs_substA :
    sec4ProdEq.toUnifEq.lhs.subst sec4ProdSubstA =
      .app (.app (.app (.const Sec4ProdConst.f) (.const Sec4ProdConst.a))
        (.const Sec4ProdConst.a)) (.const Sec4ProdConst.a) := by
  change sec4ProdEq.lhs.toTerm.subst sec4ProdSubstA = _
  rw [sec4ProdEq_lhs]
  simp [sec4ProdSubstA]

private lemma sec4ProdEq_toUnifEq_lhs_substB :
    sec4ProdEq.toUnifEq.lhs.subst sec4ProdSubstB =
      .app (.app (.app (.const Sec4ProdConst.f) (.const Sec4ProdConst.b))
        (.const Sec4ProdConst.b)) (.const Sec4ProdConst.b) := by
  change sec4ProdEq.lhs.toTerm.subst sec4ProdSubstB = _
  rw [sec4ProdEq_lhs]
  simp [sec4ProdSubstB]

private lemma sec4ProdEq_toUnifEq_rhs_subst (σ : Subst Unit Sec4ProdConst Sec4ProdVar) :
    sec4ProdEq.toUnifEq.rhs.subst σ =
      .app (.app (.app (.const Sec4ProdConst.f) (.const Sec4ProdConst.a))
        (.const Sec4ProdConst.b)) (.const Sec4ProdConst.b) := by
  change sec4ProdEq.rhs.toTerm.subst σ = _
  rw [sec4ProdEq_rhs]
  simp

private lemma sec4Prod_f_hasType :
    HasType sec4ProdSig [] (.const Sec4ProdConst.f : Term Unit Sec4ProdConst Sec4ProdVar)
      (.base () ⟹ .base () ⟹ .base () ⟹ .base ()) :=
  sec4ProdSig_constType_f ▸ HasType.const

private lemma sec4Prod_a_hasType :
    HasType sec4ProdSig [] (.const Sec4ProdConst.a : Term Unit Sec4ProdConst Sec4ProdVar)
      (.base ()) :=
  sec4ProdSig_constType_a ▸ HasType.const

private lemma sec4Prod_b_hasType :
    HasType sec4ProdSig [] (.const Sec4ProdConst.b : Term Unit Sec4ProdConst Sec4ProdVar)
      (.base ()) :=
  sec4ProdSig_constType_b ▸ HasType.const

private lemma sec4Prod_substA_lhs_norm :
    etaLongBetaNorm (hasType_subst sec4ProdSubstA_wt sec4ProdEq.toUnifEq.lhs_wt) =
      .neutral (.const Sec4ProdConst.f)
        [.neutral (.const Sec4ProdConst.a) [],
         .neutral (.const Sec4ProdConst.a) [],
         .neutral (.const Sec4ProdConst.a) []] := by
  have hwt : HasType sec4ProdSig []
      (.app (.app (.app (.const Sec4ProdConst.f) (.const Sec4ProdConst.a))
        (.const Sec4ProdConst.a)) (.const Sec4ProdConst.a)) (.base ()) :=
    .app (.app (.app sec4Prod_f_hasType sec4Prod_a_hasType) sec4Prod_a_hasType) sec4Prod_a_hasType
  rw [etaLongBetaNorm_cast_de sec4ProdEq_toUnifEq_ctx sec4ProdEq_toUnifEq_lhs_substA
    sec4ProdEq_toUnifEq_ty _ hwt]
  exact etaLongBetaNorm_of_evalRel_de hwt
    (.app (.app (.app (.const _) (.const _)) (.const _)) (.const _)) rfl

private lemma sec4Prod_substA_rhs_norm :
    etaLongBetaNorm (hasType_subst sec4ProdSubstA_wt sec4ProdEq.toUnifEq.rhs_wt) =
      .neutral (.const Sec4ProdConst.f)
        [.neutral (.const Sec4ProdConst.a) [],
         .neutral (.const Sec4ProdConst.b) [],
         .neutral (.const Sec4ProdConst.b) []] := by
  have hwt : HasType sec4ProdSig []
      (.app (.app (.app (.const Sec4ProdConst.f) (.const Sec4ProdConst.a))
        (.const Sec4ProdConst.b)) (.const Sec4ProdConst.b)) (.base ()) :=
    .app (.app (.app sec4Prod_f_hasType sec4Prod_a_hasType) sec4Prod_b_hasType) sec4Prod_b_hasType
  rw [etaLongBetaNorm_cast_de sec4ProdEq_toUnifEq_ctx (sec4ProdEq_toUnifEq_rhs_subst _)
    sec4ProdEq_toUnifEq_ty _ hwt]
  exact etaLongBetaNorm_of_evalRel_de hwt
    (.app (.app (.app (.const _) (.const _)) (.const _)) (.const _)) rfl

private lemma sec4Prod_substB_lhs_norm :
    etaLongBetaNorm (hasType_subst sec4ProdSubstB_wt sec4ProdEq.toUnifEq.lhs_wt) =
      .neutral (.const Sec4ProdConst.f)
        [.neutral (.const Sec4ProdConst.b) [],
         .neutral (.const Sec4ProdConst.b) [],
         .neutral (.const Sec4ProdConst.b) []] := by
  have hwt : HasType sec4ProdSig []
      (.app (.app (.app (.const Sec4ProdConst.f) (.const Sec4ProdConst.b))
        (.const Sec4ProdConst.b)) (.const Sec4ProdConst.b)) (.base ()) :=
    .app (.app (.app sec4Prod_f_hasType sec4Prod_b_hasType) sec4Prod_b_hasType) sec4Prod_b_hasType
  rw [etaLongBetaNorm_cast_de sec4ProdEq_toUnifEq_ctx sec4ProdEq_toUnifEq_lhs_substB
    sec4ProdEq_toUnifEq_ty _ hwt]
  exact etaLongBetaNorm_of_evalRel_de hwt
    (.app (.app (.app (.const _) (.const _)) (.const _)) (.const _)) rfl

private lemma sec4Prod_substB_rhs_norm :
    etaLongBetaNorm (hasType_subst sec4ProdSubstB_wt sec4ProdEq.toUnifEq.rhs_wt) =
      .neutral (.const Sec4ProdConst.f)
        [.neutral (.const Sec4ProdConst.a) [],
         .neutral (.const Sec4ProdConst.b) [],
         .neutral (.const Sec4ProdConst.b) []] := by
  have hwt : HasType sec4ProdSig []
      (.app (.app (.app (.const Sec4ProdConst.f) (.const Sec4ProdConst.a))
        (.const Sec4ProdConst.b)) (.const Sec4ProdConst.b)) (.base ()) :=
    .app (.app (.app sec4Prod_f_hasType sec4Prod_a_hasType) sec4Prod_b_hasType) sec4Prod_b_hasType
  rw [etaLongBetaNorm_cast_de sec4ProdEq_toUnifEq_ctx (sec4ProdEq_toUnifEq_rhs_subst _)
    sec4ProdEq_toUnifEq_ty _ hwt]
  exact etaLongBetaNorm_of_evalRel_de hwt
    (.app (.app (.app (.const _) (.const _)) (.const _)) (.const _)) rfl

private lemma sec4ProdSubstB_degree :
    unifDegree TNorm.product sec4ProdRel (PatternUnifProb.toUnifProb [sec4ProdEq])
      sec4ProdSubstB_wt = halfUnitInterval := by
  rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil, unifDegree_cons,
    unifDegree_nil, TNorm.product.one_right]
  change normalTermSim TNorm.product sec4ProdRel
      (etaLongBetaNorm (hasType_subst sec4ProdSubstB_wt sec4ProdEq.toUnifEq.lhs_wt))
      (etaLongBetaNorm (hasType_subst sec4ProdSubstB_wt sec4ProdEq.toUnifEq.rhs_wt)) = _
  rw [sec4Prod_substB_lhs_norm, sec4Prod_substB_rhs_norm]
  simp [sec4ProdRel, TNorm.one_left, TNorm.one_right]

/-- `{X ↦ b}` is a `(sec4ProdRel, 0.3)`-unifier of `f(X, X, X) ≃^? f(a, b, b)`
with degree `0.5`. -/
theorem sec4_prod_substB_isUnifier_03 :
    IsUnifier TNorm.product sec4ProdRel sec4Cut03 (PatternUnifProb.toUnifProb [sec4ProdEq])
      sec4ProdSubstB halfUnitInterval :=
  ⟨sec4ProdSubstB_wt, sec4ProdSubstB_degree, sec4Cut03_le_half⟩

/-- `{X ↦ a}` has unification degree `0.25 = 0.5 * 0.5` on `f(X, X, X) ≃^? f(a, b, b)` under the
product T-norm, so it is a `(sec4ProdRel, 0.1)`-unifier but not a `(sec4ProdRel, 0.3)`-unifier. -/
theorem sec4_prod_substA_degree :
    ∃ hA : IsWellTypedSubst sec4ProdSig sec4ProdSubstA,
      unifDegree TNorm.product sec4ProdRel (PatternUnifProb.toUnifProb [sec4ProdEq]) hA =
        quarterUnitInterval ∧
      IsUnifier TNorm.product sec4ProdRel sec4Cut01 (PatternUnifProb.toUnifProb [sec4ProdEq])
        sec4ProdSubstA quarterUnitInterval ∧
      ¬ sec4Cut03 ≤ quarterUnitInterval := by
  have hdeg :
      unifDegree TNorm.product sec4ProdRel (PatternUnifProb.toUnifProb [sec4ProdEq])
        sec4ProdSubstA_wt = quarterUnitInterval := by
    rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil, unifDegree_cons,
      unifDegree_nil, TNorm.product.one_right]
    change normalTermSim TNorm.product sec4ProdRel
        (etaLongBetaNorm (hasType_subst sec4ProdSubstA_wt sec4ProdEq.toUnifEq.lhs_wt))
        (etaLongBetaNorm (hasType_subst sec4ProdSubstA_wt sec4ProdEq.toUnifEq.rhs_wt)) = _
    rw [sec4Prod_substA_lhs_norm, sec4Prod_substA_rhs_norm]
    simp only [normalTermSim_neutral_neutral, List.length_cons, List.length_nil, ↓reduceIte,
      List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons, foldTNorm_nil,
      TNorm.one_right]
    have hff : sec4ProdRel (.const Sec4ProdConst.f) (.const Sec4ProdConst.f) = 1 := by
      simp [sec4ProdRel]
    have haa : sec4ProdRel (.const Sec4ProdConst.a) (.const Sec4ProdConst.a) = 1 := by
      simp [sec4ProdRel]
    have hab :
        sec4ProdRel (.const Sec4ProdConst.a) (.const Sec4ProdConst.b) = halfUnitInterval := by
      simp [sec4ProdRel]
    rw [hff, haa, hab, TNorm.one_left, TNorm.one_left, product_half_half]
  exact ⟨sec4ProdSubstA_wt, hdeg, ⟨sec4ProdSubstA_wt, hdeg, sec4Cut01_le_quarter⟩,
    not_sec4Cut03_le_quarter⟩

/-! #### Multiset Unification Configurations and `MultisetStepSU` (Section 4, Line 805) -/

section MultisetFV

variable {B : Type u} {F : Type v} {V : Type w}

private lemma patternUnifProb_fv_perm [DecidableEq V] {sig : Signature B F V} :
    ∀ {P₁ P₂ : PatternUnifProb sig}, P₁.Perm P₂ → P₁.fv = P₂.fv
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons _ hp => by
    simp only [PatternUnifProb.fv_cons, patternUnifProb_fv_perm hp]
  | _ :: _ :: _, _ :: _ :: _, .swap _ _ _ => by
    simp only [PatternUnifProb.fv_cons, Finset.union_left_comm]
  | _, _, .trans h₁ h₂ => (patternUnifProb_fv_perm h₁).trans (patternUnifProb_fv_perm h₂)

/-- Free variables occurring in a multiset unification problem, lifted via `Quotient.lift`. -/
def multisetProbFV [DecidableEq V] {sig : Signature B F V}
    (P : Multiset (PatternUnifEq sig)) : Finset V :=
  Quotient.lift PatternUnifProb.fv (fun _ _ h ↦ patternUnifProb_fv_perm h) P

end MultisetFV

/-- Multiset unification configuration `⟦P⟧; σ; deg` (Section 4, line 805) or failure `⊥`. -/
inductive MultisetUnifConfig {B : Type u} {F : Type v} {V : Type w}
    (sig : Signature B F V) : Type _
  | running (prob : Multiset (PatternUnifEq sig)) (subst : Subst B F V)
      (deg : unitInterval) (used : Finset V) : MultisetUnifConfig sig
  | fail : MultisetUnifConfig sig

/-- Single-step multiset higher-order pattern unification relation parameterized by an arbitrary
T-norm `T` (Section 4, lines 804–818). -/
inductive MultisetStepSU {B : Type u} {F : Type v} {V : Type w} [DecidableEq V]
    (sig : Signature B F V) (T : TNorm) (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval)
    (hfresh : HasFreshVars sig) :
    MultisetUnifConfig sig → MultisetUnifConfig sig → Prop
  | abs {eq : PatternUnifEq sig} {P : Multiset (PatternUnifEq sig)} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {τ τ' : SimpleType B} {lhs' rhs' : NipkowTerm B F V}
      (hlhs : eq.lhs = .lam τ lhs') (hrhs : eq.rhs = .lam τ rhs') (hty : eq.ty = .arrow τ τ')
      (hlhs_wt : lhs'.WellTyped sig (τ :: eq.ctx) τ')
      (hrhs_wt : rhs'.WellTyped sig (τ :: eq.ctx) τ')
      (hlhs_pat : IsNipkowPattern lhs') (hrhs_pat : IsNipkowPattern rhs') :
      MultisetStepSU sig T R_A μ hfresh (.running (eq ::ₘ P) σ deg used)
        (.running (PatternUnifEq.mk (τ :: eq.ctx) lhs' rhs' τ'
          hlhs_wt hrhs_wt hlhs_pat hrhs_pat ::ₘ P) σ deg used)
  | dec {eq : PatternUnifEq sig} {P : Multiset (PatternUnifEq sig)} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {h₁ h₂ : HeadAtom F V} {ts ss : List (NipkowTerm B F V)}
      {σs : List (SimpleType B)} {δ : B}
      (hr₁ : IsRigid h₁) (hr₂ : IsRigid h₂)
      (hlhs : eq.lhs = .rigid h₁ ts) (hrhs : eq.rhs = .rigid h₂ ss) (hty : eq.ty = .base δ)
      (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
      (hh₁ : h₁.hasType sig eq.ctx (mkArrow σs (.base δ)))
      (hh₂ : h₂.hasType sig eq.ctx (mkArrow σs (.base δ)))
      (hcut : μ ≤ T deg (R_A h₁ h₂))
      (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig eq.ctx (σs[k]'(hlen_t ▸ hk)))
      (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_s ▸ hk)))
      (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
      MultisetStepSU sig T R_A μ hfresh (.running (eq ::ₘ P) σ deg used)
        (.running (Multiset.ofList
          (decSubEqs eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat) + P)
          σ (T deg (R_A h₁ h₂)) used)
  | sv {eq : PatternUnifEq sig} {P : Multiset (PatternUnifEq sig)} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {F₀ : V} {xs ys : List ℕ} {τs : List (SimpleType B)} {δ : B}
      (hlhs : eq.lhs = .flex F₀ xs) (hrhs : eq.rhs = .flex F₀ ys) (hty : eq.ty = .base δ)
      (hF : sig.varType F₀ = mkArrow τs (.base δ))
      (hlen_xs : xs.length = τs.length) (hlen_ys : ys.length = τs.length)
      (hxs : ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
      {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
      (hpat : IsPatternPatternSubst ϑ)
      (hϑ : ϑ = singlePatternSubst F₀ (projFlexTerm F xs τs
        (hfresh.freshVar (mkArrow (svTargetTypes δ xs τs hlen_xs (commonPosVars xs ys)) (.base δ))
          (used ∪ multisetProbFV (eq ::ₘ P))).1
        (commonPosVars xs ys))) :
      MultisetStepSU sig T R_A μ hfresh (.running (eq ::ₘ P) σ deg used)
        (.running (P.map (PatternUnifEq.subst hwt hpat)) (compSubst σ ϑ.toSubst) deg
          (insert
            (hfresh.freshVar
              (mkArrow (svTargetTypes δ xs τs hlen_xs (commonPosVars xs ys)) (.base δ))
              (used ∪ multisetProbFV (eq ::ₘ P))).1
            (used ∪ multisetProbFV (eq ::ₘ P))))
  | ori {eq : PatternUnifEq sig} {P : Multiset (PatternUnifEq sig)} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {a : HeadAtom F V} {ss : List (NipkowTerm B F V)} {F₀ : V} {xs : List ℕ}
      (ha : IsRigid a) (hlhs : eq.lhs = .rigid a ss) (hrhs : eq.rhs = .flex F₀ xs) :
      MultisetStepSU sig T R_A μ hfresh (.running (eq ::ₘ P) σ deg used)
        (.running (eq.swap ::ₘ P) σ deg used)
  | lf {eq : PatternUnifEq sig} {P : Multiset (PatternUnifEq sig)} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {F₀ : V} {xs : List ℕ}
      (hlhs : eq.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq.rhs.toTerm.fv)
      (hve : (varelimsu sig [eq] idPatternSubst (used ∪ multisetProbFV (eq ::ₘ P))).1 = [])
      {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
      (hpat : IsPatternPatternSubst ϑ)
      (hϑ : ϑ = restrictPatternSubst (insert F₀ eq.rhs.toTerm.fv)
        (varelimsu sig [eq] idPatternSubst (used ∪ multisetProbFV (eq ::ₘ P))).2.1) :
      MultisetStepSU sig T R_A μ hfresh (.running (eq ::ₘ P) σ deg used)
        (.running (P.map (PatternUnifEq.subst hwt hpat)) (compSubst σ ϑ.toSubst) deg
          (varelimsu sig [eq] idPatternSubst (used ∪ multisetProbFV (eq ::ₘ P))).2.2)
  | fail {eq : PatternUnifEq sig} {P : Multiset (PatternUnifEq sig)} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      (hfail : CanFail sig T R_A μ deg (used ∪ multisetProbFV (eq ::ₘ P)) eq) :
      MultisetStepSU sig T R_A μ hfresh (.running (eq ::ₘ P) σ deg used) .fail

private def sec4EqXa : PatternUnifEq sec4ProdSig where
  ctx := []
  lhs := .flex (.inl ()) []
  rhs := .rigid (.const Sec4ProdConst.a) []
  ty := .base ()
  lhs_wt := sec4Prod_X_wt
  rhs_wt := sec4Prod_a_wt
  lhs_pat := sec4Prod_X_pat
  rhs_pat := sec4Prod_a_pat

private def sec4EqXb : PatternUnifEq sec4ProdSig where
  ctx := []
  lhs := .flex (.inl ()) []
  rhs := .rigid (.const Sec4ProdConst.b) []
  ty := .base ()
  lhs_wt := sec4Prod_X_wt
  rhs_wt := sec4Prod_b_wt
  lhs_pat := sec4Prod_X_pat
  rhs_pat := sec4Prod_b_pat

private def sec4EqAb : PatternUnifEq sec4ProdSig where
  ctx := []
  lhs := .rigid (.const Sec4ProdConst.a) []
  rhs := .rigid (.const Sec4ProdConst.b) []
  ty := .base ()
  lhs_wt := sec4Prod_a_wt
  rhs_wt := sec4Prod_b_wt
  lhs_pat := sec4Prod_a_pat
  rhs_pat := sec4Prod_b_pat

private lemma sec4EqXa_lhs : sec4EqXa.lhs = .flex (.inl ()) [] := rfl
private lemma sec4EqXa_rhs : sec4EqXa.rhs = .rigid (.const Sec4ProdConst.a) [] := rfl
private lemma sec4EqXb_lhs : sec4EqXb.lhs = .flex (.inl ()) [] := rfl
private lemma sec4EqXb_rhs : sec4EqXb.rhs = .rigid (.const Sec4ProdConst.b) [] := rfl
private lemma sec4EqAb_lhs : sec4EqAb.lhs = .rigid (.const Sec4ProdConst.a) [] := rfl
private lemma sec4EqAb_rhs : sec4EqAb.rhs = .rigid (.const Sec4ProdConst.b) [] := rfl
private lemma sec4EqAb_ctx : sec4EqAb.ctx = [] := rfl
private lemma sec4EqAb_ty : sec4EqAb.ty = .base () := rfl

private lemma sec4Prod_varelimsu_Xa (avoid : Finset Sec4ProdVar) :
    (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst avoid).1 = [] ∧
    restrictPatternSubst (insert (.inl ()) sec4EqXa.rhs.toTerm.fv)
      (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst avoid).2.1 =
      singlePatternSubst (.inl ()) (.rigid (.const Sec4ProdConst.a) []) := by
  have hex : ∃ s', VarElimStep sec4ProdSig ([sec4EqXa], idPatternSubst, avoid) s' := by
    refine ⟨_, VarElimStep.ve1 (τs := []) (σs := []) (Hs := [])
      sec4EqXa_lhs sec4EqXa_rhs rfl sec4ProdSig_varType_X rfl (fun _ hk ↦ by simp at hk)
      (isRigid_const Sec4ProdConst.a) (by simp [HeadAtom.hasType_const, sec4ProdSig_constType_a])
      trivial rfl (fun _ hk ↦ by simp at hk) rfl List.nodup_nil
      (fun _ h ↦ by simp at h) (fun _ hk ↦ by simp at hk) List.nodup_nil
      (fun _ h ↦ by simp at h)⟩
  have hstep1_eq := varelimsu_eq sec4ProdSig [sec4EqXa] idPatternSubst avoid
  cases hdet : varelimStepDet sec4ProdSig ([sec4EqXa], idPatternSubst, avoid) with
  | none => exfalso; exact (varelimStepDet_eq_none_iff _ _).mp hdet hex
  | some p =>
    rcases p with ⟨⟨Q₁, φ₁, av₁⟩, hstep⟩
    rw [hdet] at hstep1_eq; dsimp only at hstep1_eq
    cases hstep with
    | abs hl _ _ _ _ _ _ => rw [sec4EqXa_lhs] at hl; cases hl
    | ve2 _ hr _ _ _ _ _ _ _ _ _ => rw [sec4EqXa_rhs] at hr; cases hr
    | @ve1 _ _ _ _ F₁ xs₁ τs₁ δ₁ a₁ ss₁ σs₁ Hs hl₁ hr₁ hty₁ _ hlen_xs₁ hxs₁ _ ha₁ _
        hlen_ss₁ hss₁ hHs_len₁ _ _ hHs_ty₁ _ _ =>
      have hF₁_eq : F₁ = .inl () := by rw [sec4EqXa_lhs] at hl₁; cases hl₁; rfl
      have hxs₁_eq : xs₁ = [] := by rw [sec4EqXa_lhs] at hl₁; cases hl₁; rfl
      have ha₁_eq : a₁ = .const Sec4ProdConst.a := by rw [sec4EqXa_rhs] at hr₁; cases hr₁; rfl
      have hss₁_eq : ss₁ = [] := by rw [sec4EqXa_rhs] at hr₁; cases hr₁; rfl
      cases δ₁
      subst hF₁_eq; subst hxs₁_eq; subst ha₁_eq; subst hss₁_eq
      have hτs₁ : τs₁ = [] := by cases τs₁ <;> simp at hlen_xs₁ ⊢
      have hσs₁ : σs₁ = [] := by cases σs₁ <;> simp at hlen_ss₁ ⊢
      subst hτs₁; subst hσs₁
      have hHs_eq : Hs = [] := by cases Hs <;> simp at hHs_len₁ ⊢
      subst hHs_eq
      have hQ₁ : ve1SubEqs sec4EqXa [] List.nodup_nil hlen_xs₁ hxs₁ [] [] hlen_ss₁ hss₁
          (fun _ h ↦ by simp at h) [] hHs_len₁ hHs_ty₁ ++ [] = [] := by
        simp [ve1SubEqs_def_de]
      let φ_end := compPatternSubst idPatternSubst
        (singlePatternSubst (.inl ())
          (ve1Term [] [] (.const Sec4ProdConst.a) [] [] hHs_len₁))
      let av_end := avoid ∪ PatternUnifProb.fv [sec4EqXa] ∪ [].toFinset
      have hstep2_eq := varelimsu_eq sec4ProdSig [] φ_end av_end
      have hdet2 : varelimStepDet sec4ProdSig ([], φ_end, av_end) = none :=
        (varelimStepDet_eq_none_iff _ _).mpr fun ⟨_, h⟩ ↦ by cases h
      rw [hdet2] at hstep2_eq; dsimp only at hstep2_eq
      rw [hQ₁] at hstep1_eq
      have htot : varelimsu sec4ProdSig [sec4EqXa] idPatternSubst avoid = ([], φ_end, av_end) :=
        hstep1_eq.trans hstep2_eq
      refine ⟨by rw [htot], ?_⟩
      rw [htot]
      funext X
      have hfv_rhs : sec4EqXa.rhs.toTerm.fv = ∅ := by simp [sec4EqXa_rhs]
      dsimp only [φ_end]
      simp only [restrictPatternSubst_apply, hfv_rhs, Finset.mem_insert, Finset.notMem_empty,
        or_false, compPatternSubst_apply, idPatternSubst_apply, singlePatternSubst_apply,
        ve1Term_def_de, liftInLams_const_de, List.length_nil, NipkowTerm.lams_nil,
        List.ofFn_zero]
      split_ifs <;> simp

private lemma sec4Prod_subst_Xb_eq {ϑ : PatternSubst Unit Sec4ProdConst Sec4ProdVar}
    (hwt : IsWellTypedPatternSubst sec4ProdSig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (hϑ : ϑ = singlePatternSubst (.inl ()) (.rigid (.const Sec4ProdConst.a) [])) :
    sec4EqXb.subst hwt hpat = sec4EqAb := by
  refine patternUnifEq_ext_de rfl ?_ ?_ rfl
  · simp [PatternUnifEq.subst_lhs, sec4EqXb_lhs, NipkowTerm.subst_flex, hϑ,
      singlePatternSubst_apply, NipkowTerm.stripLams_zero, NipkowTerm.instBVar_rigid_const,
      sec4EqAb_lhs]
  · simp [PatternUnifEq.subst_rhs, sec4EqXb_rhs, NipkowTerm.subst_rigid, sec4EqAb_rhs]

private lemma sec4Prod_dec_step_list (μ : unitInterval) (hμ : μ ≤ 1) :
    StepSU sec4ProdSig TNorm.product sec4ProdRel μ sec4ProdSig_hasFreshVars
      (UnifConfig.init sec4ProdEq)
      (.running [sec4EqXa, sec4EqXb, sec4EqXb] idSubst 1 {.inl ()}) := by
  have hlen_t : ([NipkowTerm.flex (B := Unit) (F := Sec4ProdConst) (.inl ()) [],
      .flex (.inl ()) [], .flex (.inl ()) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)).length =
      ([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit)).length := rfl
  have hlen_s : ([NipkowTerm.rigid (B := Unit) (F := Sec4ProdConst) (.const Sec4ProdConst.a) [],
      .rigid (.const Sec4ProdConst.b) [], .rigid (.const Sec4ProdConst.b) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)).length =
      ([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit)).length := rfl
  have hts_wt : ∀ (k : ℕ) (hk : k < 3),
      ([NipkowTerm.flex (B := Unit) (F := Sec4ProdConst) (.inl ()) [],
        .flex (.inl ()) [], .flex (.inl ()) []][k]'hk).WellTyped sec4ProdSig []
        (([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit))[k]'hk) :=
    fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> exact sec4Prod_X_wt
  have hss_wt : ∀ (k : ℕ) (hk : k < 3),
      ([NipkowTerm.rigid (B := Unit) (F := Sec4ProdConst) (.const Sec4ProdConst.a) [],
        .rigid (.const Sec4ProdConst.b) [], .rigid (.const Sec4ProdConst.b) []][k]'hk).WellTyped
          sec4ProdSig []
          (([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit))[k]'hk) :=
    fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact sec4Prod_a_wt
      · exact sec4Prod_b_wt
      · exact sec4Prod_b_wt
  have hts_pat : ∀ u ∈ ([NipkowTerm.flex (B := Unit) (F := Sec4ProdConst) (.inl ()) [],
      .flex (.inl ()) [], .flex (.inl ()) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)), IsNipkowPattern u := fun u hu ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> exact sec4Prod_X_pat
  have hss_pat : ∀ u ∈ ([NipkowTerm.rigid (B := Unit) (F := Sec4ProdConst)
      (.const Sec4ProdConst.a) [], .rigid (.const Sec4ProdConst.b) [],
      .rigid (.const Sec4ProdConst.b) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)), IsNipkowPattern u := fun u hu ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact sec4Prod_a_pat
    · exact sec4Prod_b_pat
    · exact sec4Prod_b_pat
  have hcut :
      μ ≤ TNorm.product 1 (sec4ProdRel (.const Sec4ProdConst.f) (.const Sec4ProdConst.f)) := by
    simpa [sec4ProdRel, TNorm.one_left] using hμ
  have hh : (HeadAtom.const Sec4ProdConst.f : HeadAtom Sec4ProdConst Sec4ProdVar).hasType
      sec4ProdSig sec4ProdEq.ctx (mkArrow [.base (), .base (), .base ()] (.base ())) := by
    rw [sec4ProdEq_ctx]; exact sec4ProdSig_constType_f
  have hdec := StepSU.dec (T := TNorm.product) (R_A := sec4ProdRel) (μ := μ)
    (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4ProdEq) (P := []) (σ := idSubst) (deg := 1)
    (used := {.inl ()}) (h₁ := .const Sec4ProdConst.f) (h₂ := .const Sec4ProdConst.f)
    (isRigid_const Sec4ProdConst.f) (isRigid_const Sec4ProdConst.f)
    sec4ProdEq_lhs sec4ProdEq_rhs sec4ProdEq_ty hlen_t hlen_s hh hh hcut
    hts_wt hss_wt hts_pat hss_pat
  have hsub_eq : decSubEqs sec4ProdEq.ctx
      [NipkowTerm.flex (.inl ()) [], .flex (.inl ()) [], .flex (.inl ()) []]
      [.rigid (.const Sec4ProdConst.a) [], .rigid (.const Sec4ProdConst.b) [],
       .rigid (.const Sec4ProdConst.b) []]
      [.base (), .base (), .base ()] hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat ++ [] =
      [sec4EqXa, sec4EqXb, sec4EqXb] := by
    rw [List.append_nil]
    refine List.cons_eq_cons.mpr ⟨patternUnifEq_ext_de sec4ProdEq_ctx rfl rfl rfl,
      List.cons_eq_cons.mpr ⟨patternUnifEq_ext_de sec4ProdEq_ctx rfl rfl rfl,
        List.cons_eq_cons.mpr ⟨patternUnifEq_ext_de sec4ProdEq_ctx rfl rfl rfl, rfl⟩⟩⟩
  have hdeg_eq : TNorm.product 1 (sec4ProdRel (.const Sec4ProdConst.f) (.const Sec4ProdConst.f)) =
      1 := by
    simp [sec4ProdRel]
  rw [hsub_eq, hdeg_eq] at hdec
  rw [unifConfig_init_def_de, sec4ProdEq_fv]
  exact hdec

private lemma sec4Prod_dec_step_multiset (μ : unitInterval) (hμ : μ ≤ 1)
    (used : Finset Sec4ProdVar) :
    MultisetStepSU sec4ProdSig TNorm.product sec4ProdRel μ sec4ProdSig_hasFreshVars
      (.running {sec4ProdEq} idSubst 1 used)
      (.running (sec4EqXa ::ₘ sec4EqXb ::ₘ sec4EqXb ::ₘ 0) idSubst 1 used) := by
  have hlen_t : ([NipkowTerm.flex (B := Unit) (F := Sec4ProdConst) (.inl ()) [],
      .flex (.inl ()) [], .flex (.inl ()) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)).length =
      ([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit)).length := rfl
  have hlen_s : ([NipkowTerm.rigid (B := Unit) (F := Sec4ProdConst) (.const Sec4ProdConst.a) [],
      .rigid (.const Sec4ProdConst.b) [], .rigid (.const Sec4ProdConst.b) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)).length =
      ([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit)).length := rfl
  have hts_wt : ∀ (k : ℕ) (hk : k < 3),
      ([NipkowTerm.flex (B := Unit) (F := Sec4ProdConst) (.inl ()) [],
        .flex (.inl ()) [], .flex (.inl ()) []][k]'hk).WellTyped sec4ProdSig []
        (([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit))[k]'hk) :=
    fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> exact sec4Prod_X_wt
  have hss_wt : ∀ (k : ℕ) (hk : k < 3),
      ([NipkowTerm.rigid (B := Unit) (F := Sec4ProdConst) (.const Sec4ProdConst.a) [],
        .rigid (.const Sec4ProdConst.b) [], .rigid (.const Sec4ProdConst.b) []][k]'hk).WellTyped
          sec4ProdSig []
          (([SimpleType.base (), .base (), .base ()] : List (SimpleType Unit))[k]'hk) :=
    fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact sec4Prod_a_wt
      · exact sec4Prod_b_wt
      · exact sec4Prod_b_wt
  have hts_pat : ∀ u ∈ ([NipkowTerm.flex (B := Unit) (F := Sec4ProdConst) (.inl ()) [],
      .flex (.inl ()) [], .flex (.inl ()) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)), IsNipkowPattern u := fun u hu ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> exact sec4Prod_X_pat
  have hss_pat : ∀ u ∈ ([NipkowTerm.rigid (B := Unit) (F := Sec4ProdConst)
      (.const Sec4ProdConst.a) [], .rigid (.const Sec4ProdConst.b) [],
      .rigid (.const Sec4ProdConst.b) []] :
        List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)), IsNipkowPattern u := fun u hu ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact sec4Prod_a_pat
    · exact sec4Prod_b_pat
    · exact sec4Prod_b_pat
  have hcut :
      μ ≤ TNorm.product 1 (sec4ProdRel (.const Sec4ProdConst.f) (.const Sec4ProdConst.f)) := by
    simpa [sec4ProdRel, TNorm.one_left] using hμ
  have hh : (HeadAtom.const Sec4ProdConst.f : HeadAtom Sec4ProdConst Sec4ProdVar).hasType
      sec4ProdSig sec4ProdEq.ctx (mkArrow [.base (), .base (), .base ()] (.base ())) := by
    rw [sec4ProdEq_ctx]; exact sec4ProdSig_constType_f
  have hdec := MultisetStepSU.dec (T := TNorm.product) (R_A := sec4ProdRel) (μ := μ)
    (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4ProdEq) (P := 0) (σ := idSubst) (deg := 1)
    (used := used) (h₁ := .const Sec4ProdConst.f) (h₂ := .const Sec4ProdConst.f)
    (isRigid_const Sec4ProdConst.f) (isRigid_const Sec4ProdConst.f)
    sec4ProdEq_lhs sec4ProdEq_rhs sec4ProdEq_ty hlen_t hlen_s hh hh hcut
    hts_wt hss_wt hts_pat hss_pat
  have hsub_eq : decSubEqs sec4ProdEq.ctx
      [NipkowTerm.flex (.inl ()) [], .flex (.inl ()) [], .flex (.inl ()) []]
      [.rigid (.const Sec4ProdConst.a) [], .rigid (.const Sec4ProdConst.b) [],
       .rigid (.const Sec4ProdConst.b) []]
      [.base (), .base (), .base ()] hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat =
      [sec4EqXa, sec4EqXb, sec4EqXb] := by
    refine List.cons_eq_cons.mpr ⟨patternUnifEq_ext_de sec4ProdEq_ctx rfl rfl rfl,
      List.cons_eq_cons.mpr ⟨patternUnifEq_ext_de sec4ProdEq_ctx rfl rfl rfl,
        List.cons_eq_cons.mpr ⟨patternUnifEq_ext_de sec4ProdEq_ctx rfl rfl rfl, rfl⟩⟩⟩
  have hdeg_eq : TNorm.product 1 (sec4ProdRel (.const Sec4ProdConst.f) (.const Sec4ProdConst.f)) =
      1 := by
    simp [sec4ProdRel]
  rw [hsub_eq, hdeg_eq] at hdec
  rw [add_zero] at hdec
  exact hdec

private lemma sec4Prod_dec_ab_list (μ deg : unitInterval)
    (hcut : μ ≤ TNorm.product deg halfUnitInterval)
    (P : PatternUnifProb sec4ProdSig) (σ : Subst Unit Sec4ProdConst Sec4ProdVar)
    (used : Finset Sec4ProdVar) :
    StepSU sec4ProdSig TNorm.product sec4ProdRel μ sec4ProdSig_hasFreshVars
      (.running (sec4EqAb :: P) σ deg used)
      (.running P σ (TNorm.product deg halfUnitInterval) used) := by
  have hcut' : μ ≤ TNorm.product deg (sec4ProdRel (.const Sec4ProdConst.a)
      (.const Sec4ProdConst.b)) := by
    simpa [sec4ProdRel] using hcut
  have hha : (HeadAtom.const Sec4ProdConst.a : HeadAtom Sec4ProdConst Sec4ProdVar).hasType
      sec4ProdSig sec4EqAb.ctx (mkArrow [] (.base ())) := by
    rw [sec4EqAb_ctx]; exact sec4ProdSig_constType_a
  have hhb : (HeadAtom.const Sec4ProdConst.b : HeadAtom Sec4ProdConst Sec4ProdVar).hasType
      sec4ProdSig sec4EqAb.ctx (mkArrow [] (.base ())) := by
    rw [sec4EqAb_ctx]; exact sec4ProdSig_constType_b
  have hdec := StepSU.dec (T := TNorm.product) (R_A := sec4ProdRel) (μ := μ)
    (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqAb) (P := P) (σ := σ) (deg := deg)
    (used := used) (h₁ := .const Sec4ProdConst.a) (h₂ := .const Sec4ProdConst.b)
    (isRigid_const Sec4ProdConst.a) (isRigid_const Sec4ProdConst.b) sec4EqAb_lhs sec4EqAb_rhs
    sec4EqAb_ty (σs := []) rfl rfl hha hhb hcut'
    (fun _ hk ↦ by simp at hk) (fun _ hk ↦ by simp at hk)
    (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
  have hnil : decSubEqs sec4EqAb.ctx ([] : List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)) []
      [] rfl rfl (fun _ hk ↦ by simp at hk) (fun _ hk ↦ by simp at hk)
      (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) ++ P = P := by
    simp [decSubEqs_def_de]
  have hrel_ab : sec4ProdRel (.const Sec4ProdConst.a) (.const Sec4ProdConst.b) =
      halfUnitInterval := by
    simp [sec4ProdRel]
  rw [hnil, hrel_ab] at hdec
  exact hdec

private lemma sec4Prod_dec_ab_multiset (μ deg : unitInterval)
    (hcut : μ ≤ TNorm.product deg halfUnitInterval) (P : Multiset (PatternUnifEq sec4ProdSig))
    (σ : Subst Unit Sec4ProdConst Sec4ProdVar) (used : Finset Sec4ProdVar) :
    MultisetStepSU sec4ProdSig TNorm.product sec4ProdRel μ sec4ProdSig_hasFreshVars
      (.running (sec4EqAb ::ₘ P) σ deg used)
      (.running P σ (TNorm.product deg halfUnitInterval) used) := by
  have hcut' : μ ≤ TNorm.product deg (sec4ProdRel (.const Sec4ProdConst.a)
      (.const Sec4ProdConst.b)) := by
    simpa [sec4ProdRel] using hcut
  have hha : (HeadAtom.const Sec4ProdConst.a : HeadAtom Sec4ProdConst Sec4ProdVar).hasType
      sec4ProdSig sec4EqAb.ctx (mkArrow [] (.base ())) := by
    rw [sec4EqAb_ctx]; exact sec4ProdSig_constType_a
  have hhb : (HeadAtom.const Sec4ProdConst.b : HeadAtom Sec4ProdConst Sec4ProdVar).hasType
      sec4ProdSig sec4EqAb.ctx (mkArrow [] (.base ())) := by
    rw [sec4EqAb_ctx]; exact sec4ProdSig_constType_b
  have hdec := MultisetStepSU.dec (T := TNorm.product) (R_A := sec4ProdRel) (μ := μ)
    (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqAb) (P := P) (σ := σ) (deg := deg)
    (used := used) (h₁ := .const Sec4ProdConst.a) (h₂ := .const Sec4ProdConst.b)
    (isRigid_const Sec4ProdConst.a) (isRigid_const Sec4ProdConst.b) sec4EqAb_lhs sec4EqAb_rhs
    sec4EqAb_ty (σs := []) rfl rfl hha hhb hcut'
    (fun _ hk ↦ by simp at hk) (fun _ hk ↦ by simp at hk)
    (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
  have hnil : Multiset.ofList (decSubEqs sec4EqAb.ctx
      ([] : List (NipkowTerm Unit Sec4ProdConst Sec4ProdVar)) [] [] rfl rfl
      (fun _ hk ↦ by simp at hk) (fun _ hk ↦ by simp at hk)
      (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)) + P = P := by
    simp [decSubEqs_def_de]
  have hrel_ab : sec4ProdRel (.const Sec4ProdConst.a) (.const Sec4ProdConst.b) =
      halfUnitInterval := by
    simp [sec4ProdRel]
  rw [hnil, hrel_ab] at hdec
  exact hdec

/-- **Section 4 non-idempotent product T-norm incompleteness counterexample**
(`TR-DK-Fuzzy-hopu.tex`, lines 804–816): at cut `μ = 0.3` on `f(X, X, X) ≃_{R, 0.3}^? f(a, b, b)`
with `R_A(a, b) = 0.5`, both the multiset modification `MultisetStepSU` (lines 807–812) and
deterministic `hopsu` terminate with `.fail`, even though `{X ↦ b}` is a valid `(R, 0.3)`-unifier
with degree `0.5 > 0.3` (`sec4_prod_substB_isUnifier_03`). -/
theorem sec4_prod_hopsu_03_fail :
    (∃ C₁ C₂ C₃ : MultisetUnifConfig sec4ProdSig,
      MultisetStepSU sec4ProdSig TNorm.product sec4ProdRel sec4Cut03 sec4ProdSig_hasFreshVars
        (.running {sec4ProdEq} idSubst 1 {.inl ()}) C₁ ∧
      MultisetStepSU sec4ProdSig TNorm.product sec4ProdRel sec4Cut03 sec4ProdSig_hasFreshVars
        C₁ C₂ ∧
      MultisetStepSU sec4ProdSig TNorm.product sec4ProdRel sec4Cut03 sec4ProdSig_hasFreshVars
        C₂ C₃ ∧
      MultisetStepSU sec4ProdSig TNorm.product sec4ProdRel sec4Cut03 sec4ProdSig_hasFreshVars
        C₃ .fail) ∧
    hopsu sec4ProdSig TNorm.product sec4ProdRel sec4Cut03 sec4ProdSig_hasFreshVars
      (UnifConfig.init sec4ProdEq) = .fail := by
  have hve_list := sec4Prod_varelimsu_Xa
    ({.inl ()} ∪ PatternUnifProb.fv [sec4EqXa, sec4EqXb, sec4EqXb])
  have hve_ms := sec4Prod_varelimsu_Xa
    ({.inl ()} ∪ multisetProbFV (sec4EqXa ::ₘ sec4EqXb ::ₘ sec4EqXb ::ₘ 0))
  let ϑL : PatternSubst Unit Sec4ProdConst Sec4ProdVar :=
    restrictPatternSubst (insert (.inl ()) sec4EqXa.rhs.toTerm.fv)
      (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
        ({.inl ()} ∪ PatternUnifProb.fv [sec4EqXa, sec4EqXb, sec4EqXb])).2.1
  let ϑM : PatternSubst Unit Sec4ProdConst Sec4ProdVar :=
    restrictPatternSubst (insert (.inl ()) sec4EqXa.rhs.toTerm.fv)
      (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
        ({.inl ()} ∪ multisetProbFV (sec4EqXa ::ₘ sec4EqXb ::ₘ sec4EqXb ::ₘ 0))).2.1
  have hϑL_eq : ϑL = singlePatternSubst (.inl ()) (.rigid (.const Sec4ProdConst.a) []) := hve_list.2
  have hϑM_eq : ϑM = singlePatternSubst (.inl ()) (.rigid (.const Sec4ProdConst.a) []) := hve_ms.2
  have hwtL : IsWellTypedPatternSubst sec4ProdSig ϑL := fun X u hu ↦ by
    rw [hϑL_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    subst hX; injection hu with hu; subst hu; rw [sec4ProdSig_varType_X]; exact sec4Prod_a_wt
  have hpatL : IsPatternPatternSubst ϑL := fun X u hu ↦ by
    rw [hϑL_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    injection hu with hu; subst hu; exact sec4Prod_a_pat
  have hwtM : IsWellTypedPatternSubst sec4ProdSig ϑM := fun X u hu ↦ by
    rw [hϑM_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    subst hX; injection hu with hu; subst hu; rw [sec4ProdSig_varType_X]; exact sec4Prod_a_wt
  have hpatM : IsPatternPatternSubst ϑM := fun X u hu ↦ by
    rw [hϑM_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    injection hu with hu; subst hu; exact sec4Prod_a_pat
  let usedL := (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
    ({.inl ()} ∪ PatternUnifProb.fv [sec4EqXa, sec4EqXb, sec4EqXb])).2.2
  let usedM := (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
    ({.inl ()} ∪ multisetProbFV (sec4EqXa ::ₘ sec4EqXb ::ₘ sec4EqXb ::ₘ 0))).2.2
  have hfail_ab : ∀ av : Finset Sec4ProdVar,
      CanFail sec4ProdSig TNorm.product sec4ProdRel sec4Cut03 halfUnitInterval av sec4EqAb := by
    intro av
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, _, _, hl, _⟩; rw [sec4EqAb_lhs] at hl; cases hl
    · rintro ⟨h₁, h₂, _, _, _, _, _, _, hl, hr, _, _, _, _, _, hcut⟩
      rw [sec4EqAb_lhs] at hl; rw [sec4EqAb_rhs] at hr; cases hl; cases hr
      have hrel : sec4ProdRel (.const Sec4ProdConst.a) (.const Sec4ProdConst.b) =
          halfUnitInterval := by
        simp [sec4ProdRel]
      rw [hrel, product_half_half] at hcut
      exact not_sec4Cut03_le_quarter hcut
    · rintro ⟨_, _, _, hl, _⟩; rw [sec4EqAb_lhs] at hl; cases hl
    · rintro ⟨_, _, _, _, _, _, hr⟩; rw [sec4EqAb_rhs] at hr; cases hr
    · rintro ⟨_, _, hl, _⟩; rw [sec4EqAb_lhs] at hl; cases hl
  constructor
  · have hm1 := sec4Prod_dec_step_multiset sec4Cut03 (le_trans sec4Cut03_le_half le_top) {.inl ()}
    have hm2 := MultisetStepSU.lf (T := TNorm.product) (R_A := sec4ProdRel) (μ := sec4Cut03)
      (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqXa) (P := sec4EqXb ::ₘ sec4EqXb ::ₘ 0)
      (σ := idSubst) (deg := 1) (used := {.inl ()}) sec4EqXa_lhs (by simp [sec4EqXa_rhs])
      hve_ms.1 hwtM hpatM rfl
    have hmap_ms : (sec4EqXb ::ₘ sec4EqXb ::ₘ 0).map (PatternUnifEq.subst hwtM hpatM) =
        sec4EqAb ::ₘ sec4EqAb ::ₘ 0 := by
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
        sec4Prod_subst_Xb_eq hwtM hpatM hϑM_eq]
    rw [hmap_ms] at hm2
    have hm3 := sec4Prod_dec_ab_multiset sec4Cut03 1
      (by simpa [TNorm.one_left] using sec4Cut03_le_half)
      (sec4EqAb ::ₘ 0) (compSubst idSubst ϑM.toSubst) usedM
    rw [TNorm.one_left] at hm3
    have hm4 := MultisetStepSU.fail (T := TNorm.product) (R_A := sec4ProdRel) (μ := sec4Cut03)
      (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqAb) (P := 0)
      (σ := compSubst idSubst ϑM.toSubst) (deg := halfUnitInterval) (used := usedM)
      (hfail_ab _)
    exact ⟨_, _, _, hm1, hm2, hm3, hm4⟩
  · have hs1 := sec4Prod_dec_step_list sec4Cut03 (le_trans sec4Cut03_le_half le_top)
    have hs2 := StepSU.lf (T := TNorm.product) (R_A := sec4ProdRel) (μ := sec4Cut03)
      (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqXa) (P := [sec4EqXb, sec4EqXb])
      (σ := idSubst) (deg := 1) (used := {.inl ()}) sec4EqXa_lhs (by simp [sec4EqXa_rhs])
      hve_list.1 hwtL hpatL rfl
    have hmap_list :
        PatternUnifProb.subst hwtL hpatL ([sec4EqXb, sec4EqXb] : PatternUnifProb sec4ProdSig) =
          [sec4EqAb, sec4EqAb] := by
      simp [PatternUnifProb.subst_def, sec4Prod_subst_Xb_eq hwtL hpatL hϑL_eq]
    rw [hmap_list] at hs2
    have hs3 := sec4Prod_dec_ab_list sec4Cut03 1
      (by simpa [TNorm.one_left] using sec4Cut03_le_half)
      [sec4EqAb] (compSubst idSubst ϑL.toSubst) usedL
    rw [TNorm.one_left] at hs3
    have hs4 := StepSU.fail (T := TNorm.product) (R_A := sec4ProdRel) (μ := sec4Cut03)
      (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqAb) (P := [])
      (σ := compSubst idSubst ϑL.toSubst) (deg := halfUnitInterval) (used := usedL)
      (hfail_ab _)
    have hnf : Relation.IsNormalForm
        (StepSU sec4ProdSig TNorm.product sec4ProdRel sec4Cut03 sec4ProdSig_hasFreshVars)
        (.fail : UnifConfig sec4ProdSig) :=
      (isNormalForm_stepSU_iff sec4ProdSig TNorm.product sec4ProdRel sec4Cut03
        sec4ProdSig_hasFreshVars .fail).mpr (Or.inl rfl)
    have hrtc := (((Relation.ReflTransGen.single hs1).tail hs2).tail hs3).tail hs4
    exact (stepSU_eq_hopsu_of_hasNormalForm hrtc hnf).symm

/-- **Section 4 non-idempotent product T-norm suboptimality counterexample**
(`TR-DK-Fuzzy-hopu.tex`, lines 817–818): at cut `μ = 0.1`, both `MultisetStepSU` and `hopsu`
compute `{X ↦ a}` with unification degree `0.25`, missing the strictly better unifier `{X ↦ b}`
whose actual degree is `0.5 > 0.25` (and `0.5 ≠ 0.3`, witnessing the printed typo `0.3` on line
817). -/
theorem sec4_prod_hopsu_01_suboptimal :
    (∃ σ_m used_m,
      Relation.ReflTransGen
        (MultisetStepSU sec4ProdSig TNorm.product sec4ProdRel sec4Cut01 sec4ProdSig_hasFreshVars)
        (.running {sec4ProdEq} idSubst 1 {.inl ()})
        (.running 0 σ_m quarterUnitInterval used_m) ∧
      σ_m (.inl ()) = .const Sec4ProdConst.a) ∧
    (∃ σ_l used_l,
      hopsu sec4ProdSig TNorm.product sec4ProdRel sec4Cut01 sec4ProdSig_hasFreshVars
        (UnifConfig.init sec4ProdEq) = .running [] σ_l quarterUnitInterval used_l ∧
      σ_l (.inl ()) = .const Sec4ProdConst.a) ∧
    IsUnifier TNorm.product sec4ProdRel sec4Cut01 (PatternUnifProb.toUnifProb [sec4ProdEq])
      sec4ProdSubstB halfUnitInterval ∧
    quarterUnitInterval < halfUnitInterval ∧
    (halfUnitInterval : ℝ) ≠ (3 / 10 : ℝ) := by
  have hve_list := sec4Prod_varelimsu_Xa
    ({.inl ()} ∪ PatternUnifProb.fv [sec4EqXa, sec4EqXb, sec4EqXb])
  have hve_ms := sec4Prod_varelimsu_Xa
    ({.inl ()} ∪ multisetProbFV (sec4EqXa ::ₘ sec4EqXb ::ₘ sec4EqXb ::ₘ 0))
  let ϑL : PatternSubst Unit Sec4ProdConst Sec4ProdVar :=
    restrictPatternSubst (insert (.inl ()) sec4EqXa.rhs.toTerm.fv)
      (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
        ({.inl ()} ∪ PatternUnifProb.fv [sec4EqXa, sec4EqXb, sec4EqXb])).2.1
  let ϑM : PatternSubst Unit Sec4ProdConst Sec4ProdVar :=
    restrictPatternSubst (insert (.inl ()) sec4EqXa.rhs.toTerm.fv)
      (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
        ({.inl ()} ∪ multisetProbFV (sec4EqXa ::ₘ sec4EqXb ::ₘ sec4EqXb ::ₘ 0))).2.1
  have hϑL_eq : ϑL = singlePatternSubst (.inl ()) (.rigid (.const Sec4ProdConst.a) []) := hve_list.2
  have hϑM_eq : ϑM = singlePatternSubst (.inl ()) (.rigid (.const Sec4ProdConst.a) []) := hve_ms.2
  have hwtL : IsWellTypedPatternSubst sec4ProdSig ϑL := fun X u hu ↦ by
    rw [hϑL_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    subst hX; injection hu with hu; subst hu; rw [sec4ProdSig_varType_X]; exact sec4Prod_a_wt
  have hpatL : IsPatternPatternSubst ϑL := fun X u hu ↦ by
    rw [hϑL_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    injection hu with hu; subst hu; exact sec4Prod_a_pat
  have hwtM : IsWellTypedPatternSubst sec4ProdSig ϑM := fun X u hu ↦ by
    rw [hϑM_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    subst hX; injection hu with hu; subst hu; rw [sec4ProdSig_varType_X]; exact sec4Prod_a_wt
  have hpatM : IsPatternPatternSubst ϑM := fun X u hu ↦ by
    rw [hϑM_eq, singlePatternSubst_apply] at hu
    split_ifs at hu with hX
    injection hu with hu; subst hu; exact sec4Prod_a_pat
  let usedL := (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
    ({.inl ()} ∪ PatternUnifProb.fv [sec4EqXa, sec4EqXb, sec4EqXb])).2.2
  let usedM := (varelimsu sec4ProdSig [sec4EqXa] idPatternSubst
    ({.inl ()} ∪ multisetProbFV (sec4EqXa ::ₘ sec4EqXb ::ₘ sec4EqXb ::ₘ 0))).2.2
  have hσL_a : (compSubst idSubst ϑL.toSubst) (.inl ()) = .const Sec4ProdConst.a := by
    simp [PatternSubst.toSubst_apply, hϑL_eq, singlePatternSubst_apply]
  have hσM_a : (compSubst idSubst ϑM.toSubst) (.inl ()) = .const Sec4ProdConst.a := by
    simp [PatternSubst.toSubst_apply, hϑM_eq, singlePatternSubst_apply]
  have hm1 := sec4Prod_dec_step_multiset sec4Cut01 (le_trans sec4Cut01_le_half le_top) {.inl ()}
  have hm2 := MultisetStepSU.lf (T := TNorm.product) (R_A := sec4ProdRel) (μ := sec4Cut01)
    (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqXa) (P := sec4EqXb ::ₘ sec4EqXb ::ₘ 0)
    (σ := idSubst) (deg := 1) (used := {.inl ()}) sec4EqXa_lhs (by simp [sec4EqXa_rhs])
    hve_ms.1 hwtM hpatM rfl
  have hmap_ms : (sec4EqXb ::ₘ sec4EqXb ::ₘ 0).map (PatternUnifEq.subst hwtM hpatM) =
      sec4EqAb ::ₘ sec4EqAb ::ₘ 0 := by
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
      sec4Prod_subst_Xb_eq hwtM hpatM hϑM_eq]
  rw [hmap_ms] at hm2
  have hm3 := sec4Prod_dec_ab_multiset sec4Cut01 1
    (by simpa [TNorm.one_left] using sec4Cut01_le_half)
    (sec4EqAb ::ₘ 0) (compSubst idSubst ϑM.toSubst) usedM
  rw [TNorm.one_left] at hm3
  have hm4 := sec4Prod_dec_ab_multiset sec4Cut01 halfUnitInterval
    (by rw [product_half_half]; exact sec4Cut01_le_quarter)
    0 (compSubst idSubst ϑM.toSubst) usedM
  rw [product_half_half] at hm4
  have hrtc_ms := (((Relation.ReflTransGen.single hm1).tail hm2).tail hm3).tail hm4
  have hs1 := sec4Prod_dec_step_list sec4Cut01 (le_trans sec4Cut01_le_half le_top)
  have hs2 := StepSU.lf (T := TNorm.product) (R_A := sec4ProdRel) (μ := sec4Cut01)
    (hfresh := sec4ProdSig_hasFreshVars) (eq := sec4EqXa) (P := [sec4EqXb, sec4EqXb])
    (σ := idSubst) (deg := 1) (used := {.inl ()}) sec4EqXa_lhs (by simp [sec4EqXa_rhs])
    hve_list.1 hwtL hpatL rfl
  have hmap_list :
      PatternUnifProb.subst hwtL hpatL ([sec4EqXb, sec4EqXb] : PatternUnifProb sec4ProdSig) =
        [sec4EqAb, sec4EqAb] := by
    simp [PatternUnifProb.subst_def, sec4Prod_subst_Xb_eq hwtL hpatL hϑL_eq]
  rw [hmap_list] at hs2
  have hs3 := sec4Prod_dec_ab_list sec4Cut01 1
    (by simpa [TNorm.one_left] using sec4Cut01_le_half)
    [sec4EqAb] (compSubst idSubst ϑL.toSubst) usedL
  rw [TNorm.one_left] at hs3
  have hs4 := sec4Prod_dec_ab_list sec4Cut01 halfUnitInterval
    (by rw [product_half_half]; exact sec4Cut01_le_quarter)
    [] (compSubst idSubst ϑL.toSubst) usedL
  rw [product_half_half] at hs4
  have hnf : Relation.IsNormalForm
      (StepSU sec4ProdSig TNorm.product sec4ProdRel sec4Cut01 sec4ProdSig_hasFreshVars)
      (.running [] (compSubst idSubst ϑL.toSubst) quarterUnitInterval usedL) :=
    (isNormalForm_stepSU_iff sec4ProdSig TNorm.product sec4ProdRel sec4Cut01
      sec4ProdSig_hasFreshVars _).mpr (Or.inr ⟨_, _, _, rfl⟩)
  have hrtc_list := (((Relation.ReflTransGen.single hs1).tail hs2).tail hs3).tail hs4
  have hlt : quarterUnitInterval < halfUnitInterval := by
    rw [← Subtype.coe_lt_coe, coe_quarterUnitInterval, coe_halfUnitInterval]; norm_num
  have hne : (halfUnitInterval : ℝ) ≠ (3 / 10 : ℝ) := by
    rw [coe_halfUnitInterval]; norm_num
  exact ⟨⟨compSubst idSubst ϑM.toSubst, usedM, hrtc_ms, hσM_a⟩,
    ⟨compSubst idSubst ϑL.toSubst, usedL,
      (stepSU_eq_hopsu_of_hasNormalForm hrtc_list hnf).symm, hσL_a⟩,
    ⟨sec4ProdSubstB_wt, sec4ProdSubstB_degree, sec4Cut01_le_half⟩, hlt, hne⟩

end Sec4ProductCounterexample

end Papers.arxiv_2507_13208
