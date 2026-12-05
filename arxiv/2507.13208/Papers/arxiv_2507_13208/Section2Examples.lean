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

public import Papers.arxiv_2507_13208.SubstitutionSim

/-!
# Section 2 Examples: Non-Idempotent Product T-Norm and Unifier Generality vs. Degree

This module formalizes the two concrete examples from Section 2 of
`TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

1. **Product T-norm non-invariance under substitution** (`TR-DK-Fuzzy-hopu.tex`, lines 281–285):
   for the non-idempotent product T-norm $T_{\mathrm{P}}(x, y) = x \cdot y$, $\mathcal{R}_A(a, b) =
   0.5$, and $\sigma = \{X \mapsto \lambda x.\, f(x, x)\}$, we have
   $\mathcal{R}(X(a), X(b)) = 0.5 > 0$, whereas
   $\mathcal{R}(X(a)\sigma, X(b)\sigma) = \mathcal{R}(f(a, a), f(b, b)) = 0.5 \cdot 0.5 = 0.25$.
2. **Example 1** (`\label{exmp:unif1}`, `TR-DK-Fuzzy-hopu.tex`, lines 357–375): for the
   $(\mathcal{R}, \mu)$-unification problem
   $\lambda x.\, \lambda y.\, f(F(x), F(y)) \simeq_{\mathcal{R}, 0.4}^?
   \lambda x.\, \lambda y.\, g(a(G(y, x)), b(G(x, y)))$ under the Gödel T-norm with
   $\mathcal{R}(f, g) = 0.8$, $\mathcal{R}(a, b) = 0.6$, and $\mathcal{R}(b, c) =
   \mathcal{R}(a, c) = 0.5$, the five unifiers $\sigma_1, \ldots, \sigma_5$ have degrees
   $0.6, 0.6, 0.5, 0.6, 0.5$; $\sigma_1, \sigma_2, \sigma_3$ are mutually
   $(\mathcal{R}, 0.4)$-equivalent on $V = \{F, G\}$ and are most general unifiers (`IsMGU`)
   despite $\sigma_3$ having degree $0.5 < 0.6$ (non-maximal), while $\sigma_4$ and $\sigma_5$ are
   strictly less general than $\sigma_1$ despite $\sigma_4$ having the maximum unification degree
   $0.6$.

## Main declarations

- `ProdExConst`, `prodExSig`, `prodExRel`, `prodExTermA`, `prodExTermB`, `prodExSubst`: signature,
  similarity relation, terms, and substitution for the product T-norm non-invariance example.
- `prodEx_termSim_before`, `prodEx_termSim_after`, `prodEx_termSim_pos_and_ne`: exact similarity
  values $1/2$ before substitution and $1/4$ after substitution.
- `Ex1Const`, `Ex1Var`, `ex1Sig`, `ex1Rel`, `ex1TermT`, `ex1TermS`, `ex1Prob`,
  `ex1Subst1`..`ex1Subst5`: signature, similarity relation, unification problem, and five
  unifiers of Example 1.
- `ex1_isUnifier_1`..`ex1_isUnifier_5`: verification that each $\sigma_i$ is an
  $(\mathcal{R}, 0.4)$-unifier with exact stated degree.
- `ex1_sigma1_sigma2_sigma3_equiv`, `ex1_sigma4_strictly_less_general`,
  `ex1_sigma5_strictly_less_general`: mutual $(\mathcal{R}, 0.4)$-equivalence of $\sigma_1,
  \sigma_2, \sigma_3$ on $V = \{F, G\}$ and strict non-generality of $\sigma_4, \sigma_5$.
- `ex1_max_degree`, `ex1_isMGU_1`, `ex1_isMGU_2`, `ex1_isMGU_3`, `ex1_half_lt_max_degree`:
  global degree upper bound $0.6$, `IsMGU` proofs for $\sigma_1, \sigma_2, \sigma_3$, and strict
  non-maximality of degree $0.5 < 0.6$.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 (`\label{sect:prelim}`, lines 281–285): `prodEx_termSim_before`,
  `prodEx_termSim_after`, `prodEx_termSim_pos_and_ne`.
- Section 2, Example 1 (`\label{exmp:unif1}`, lines 357–375): `ex1_isUnifier_1`..`ex1_isUnifier_5`,
  `ex1_sigma1_sigma2_sigma3_equiv`, `ex1_sigma4_strictly_less_general`,
  `ex1_sigma5_strictly_less_general`, `ex1_max_degree`, `ex1_isMGU_1`..`ex1_isMGU_3`,
  `ex1_half_lt_max_degree`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Private Helper for Syntax-Directed NbE Normalization -/

private lemma etaLongBetaNorm_of_evalRel {B F V : Type*} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {v : Sem B F V τ} {nt : NormalTerm B F V}
    (hv : EvalRel sig t (idSemEnv B F V Γ) v)
    (hreify : reify B F V τ v Γ.length = nt) :
    etaLongBetaNorm ht = nt := by
  change reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length = nt
  rw [(eval_spec ht (idSemEnv B F V Γ)).unique hv]
  exact hreify

/-! ### Example 1a: Product T-Norm Non-Invariance Under Substitution (Lines 281–285) -/

section ProductTNormExample

/-- Constants `a, b : δ` and `f : δ ⟹ δ ⟹ δ` for the product T-norm substitution example. -/
inductive ProdExConst
  | a | b | f
  deriving DecidableEq, Repr

/-- Typed signature with `a, b : δ`, `f : δ ⟹ δ ⟹ δ`, and variable `X : δ ⟹ δ`. -/
def prodExSig : Signature Unit ProdExConst Unit where
  constType
    | .a | .b => .base ()
    | .f => .base () ⟹ .base () ⟹ .base ()
  varType _ := .base () ⟹ .base ()

/-- Alphabet fuzzy relation with `R_A(a, b) = 1/2`, `1` on the diagonal, and `0` elsewhere. -/
noncomputable def prodExRel : FuzzyRel (HeadAtom ProdExConst Unit)
  | .const .a, .const .b => halfUnitInterval
  | .const .b, .const .a => halfUnitInterval
  | h₁, h₂ => if h₁ = h₂ then 1 else 0

/-- `prodExRel` is a `TNorm.product`-similarity relation on head atoms. -/
theorem prodExRel_isSimilarityRel : IsSimilarityRel TNorm.product prodExRel := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    cases h with
    | bvar _ | fvar _ => simp [prodExRel]
    | const c => cases c <;> simp [prodExRel]
  · intro h₁ h₂
    cases h₁ with
    | bvar i =>
      cases h₂ with
      | bvar j => simp only [prodExRel]; by_cases h : i = j <;> simp [h, eq_comm]
      | fvar _ | const _ => simp [prodExRel]
    | fvar _ =>
      cases h₂ with
      | fvar _ => simp [prodExRel]
      | bvar _ | const _ => simp [prodExRel]
    | const c₁ =>
      cases h₂ with
      | bvar _ | fvar _ => simp [prodExRel]
      | const c₂ => cases c₁ <;> cases c₂ <;> simp [prodExRel]
  · intro h₁ h₂ h₃
    rw [TNorm.product_apply]
    cases h₁ with
    | bvar i =>
      cases h₂ with
      | bvar j =>
        cases h₃ with
        | bvar k =>
          simp only [prodExRel]
          by_cases hij : i = j
          · subst hij; by_cases hjk : i = k <;> simp [hjk]
          · simp [hij]
        | fvar _ | const _ => simp [prodExRel]
      | fvar _ | const _ => simp [prodExRel]
    | fvar _ =>
      cases h₂ with
      | fvar _ =>
        cases h₃ with
        | fvar _ => simp [prodExRel]
        | bvar _ | const _ => simp [prodExRel]
      | bvar _ | const _ => simp [prodExRel]
    | const c₁ =>
      cases h₂ with
      | bvar _ | fvar _ => simp [prodExRel]
      | const c₂ =>
        cases h₃ with
        | bvar _ | fvar _ => simp [prodExRel]
        | const c₃ =>
          cases c₁ <;> cases c₂ <;> cases c₃ <;>
            simp only [prodExRel, HeadAtom.const.injEq, reduceCtorEq, ↓reduceIte,
              mul_one, one_mul, mul_zero, zero_mul]
          all_goals first | exact le_rfl | exact bot_le | exact le_top

/-- `prodExRel` satisfies the alphabet fuzzy relation conditions for `prodExSig`. -/
theorem prodExRel_isAlphabetFuzzyRel : IsAlphabetFuzzyRel prodExSig prodExRel where
  bvar_ne i j hij := by simp [prodExRel, hij]
  fvar_ne X Y hXY := absurd (Subsingleton.elim X Y) hXY
  const_type c₁ c₂ hty := by
    cases c₁ <;> cases c₂ <;> simp [prodExSig] at hty <;> simp [prodExRel]
  bvar_fvar _ _ := by simp [prodExRel]
  fvar_bvar _ _ := by simp [prodExRel]
  bvar_const _ _ := by simp [prodExRel]
  const_bvar _ _ := by simp [prodExRel]
  fvar_const _ _ := by simp [prodExRel]
  const_fvar _ _ := by simp [prodExRel]

/-- Left term `X(a)` in the product T-norm substitution example. -/
def prodExTermA : Term Unit ProdExConst Unit :=
  .app (.fvar ()) (.const .a)

/-- Right term `X(b)` in the product T-norm substitution example. -/
def prodExTermB : Term Unit ProdExConst Unit :=
  .app (.fvar ()) (.const .b)

/-- Non-linear substitution `σ = {X ↦ λ x. f(x, x)}`. -/
def prodExSubst : Subst Unit ProdExConst Unit :=
  fun _ ↦ .lam (.base ()) (.app (.app (.const .f) (.bvar 0)) (.bvar 0))

/-- Typing derivation `[] ⊢ X(a) : δ`. -/
theorem prodExTermA_hasType : HasType prodExSig [] prodExTermA (.base ()) :=
  .app .fvar .const

/-- Typing derivation `[] ⊢ X(b) : δ`. -/
theorem prodExTermB_hasType : HasType prodExSig [] prodExTermB (.base ()) :=
  .app .fvar .const

/-- `prodExSubst` is well-typed in `prodExSig`. -/
theorem prodExSubst_wellTyped : IsWellTypedSubst prodExSig prodExSubst :=
  fun _ ↦ .lam (.app (.app .const (.bvar rfl)) (.bvar rfl))

private lemma prodExTermA_norm :
    etaLongBetaNorm prodExTermA_hasType = .neutral (.fvar ()) [.neutral (.const .a) []] :=
  etaLongBetaNorm_of_evalRel prodExTermA_hasType (.app (.fvar _) (.const _)) rfl

private lemma prodExTermB_norm :
    etaLongBetaNorm prodExTermB_hasType = .neutral (.fvar ()) [.neutral (.const .b) []] :=
  etaLongBetaNorm_of_evalRel prodExTermB_hasType (.app (.fvar _) (.const _)) rfl

private lemma prodExTermASubst_norm :
    etaLongBetaNorm (hasType_subst prodExSubst_wellTyped prodExTermA_hasType) =
      .neutral (.const .f) [.neutral (.const .a) [], .neutral (.const .a) []] :=
  etaLongBetaNorm_of_evalRel _
    (.app (.lam fun _ ↦ .app (.app (.const _) (.bvar rfl _)) (.bvar rfl _)) (.const _)) rfl

private lemma prodExTermBSubst_norm :
    etaLongBetaNorm (hasType_subst prodExSubst_wellTyped prodExTermB_hasType) =
      .neutral (.const .f) [.neutral (.const .b) [], .neutral (.const .b) []] :=
  etaLongBetaNorm_of_evalRel _
    (.app (.lam fun _ ↦ .app (.app (.const _) (.bvar rfl _)) (.bvar rfl _)) (.const _)) rfl

/-- Before applying `σ = {X ↦ λ x. f(x, x)}`, `R(X(a), X(b)) = 0.5` (`halfUnitInterval`). -/
theorem prodEx_termSim_before :
    termSim TNorm.product prodExRel prodExTermA_hasType prodExTermB_hasType = halfUnitInterval := by
  change normalTermSim TNorm.product prodExRel
    (etaLongBetaNorm prodExTermA_hasType) (etaLongBetaNorm prodExTermB_hasType) = _
  rw [prodExTermA_norm, prodExTermB_norm]
  simp only [normalTermSim_neutral_neutral, List.length_singleton, ↓reduceIte, prodExRel,
    List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons, foldTNorm_nil, TNorm.one_left,
    TNorm.one_right]

/-- After applying `σ = {X ↦ λ x. f(x, x)}`,
`R(X(a)σ, X(b)σ) = R(f(a, a), f(b, b)) = 0.5 * 0.5 = 0.25` (`quarterUnitInterval`). -/
theorem prodEx_termSim_after :
    termSim TNorm.product prodExRel
      (hasType_subst prodExSubst_wellTyped prodExTermA_hasType)
      (hasType_subst prodExSubst_wellTyped prodExTermB_hasType) = quarterUnitInterval := by
  change normalTermSim TNorm.product prodExRel
    (etaLongBetaNorm (hasType_subst prodExSubst_wellTyped prodExTermA_hasType))
    (etaLongBetaNorm (hasType_subst prodExSubst_wellTyped prodExTermB_hasType)) = _
  rw [prodExTermASubst_norm, prodExTermBSubst_norm]
  simp only [normalTermSim_neutral_neutral, List.length_cons, List.length_nil, ↓reduceIte,
    prodExRel, List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons, foldTNorm_nil,
    TNorm.one_left, TNorm.one_right, TNorm.product_apply]
  ext
  change (halfUnitInterval : ℝ) * (halfUnitInterval : ℝ) = (quarterUnitInterval : ℝ)
  simp only [coe_halfUnitInterval, coe_quarterUnitInterval]
  norm_num

/-- Non-invariance under substitution for the non-idempotent product T-norm (`TR-DK-Fuzzy-hopu.tex`,
lines 281–285): `R(X(a), X(b)) > 0` yet `R(X(a)σ, X(b)σ) ≠ R(X(a), X(b))`. -/
theorem prodEx_termSim_pos_and_ne :
    0 < termSim TNorm.product prodExRel prodExTermA_hasType prodExTermB_hasType ∧
    termSim TNorm.product prodExRel
      (hasType_subst prodExSubst_wellTyped prodExTermA_hasType)
      (hasType_subst prodExSubst_wellTyped prodExTermB_hasType) ≠
    termSim TNorm.product prodExRel prodExTermA_hasType prodExTermB_hasType := by
  rw [prodEx_termSim_before, prodEx_termSim_after]
  refine ⟨Subtype.mk_lt_mk.mpr (by norm_num), ?_⟩
  intro h
  have hval : (quarterUnitInterval : ℝ) = (halfUnitInterval : ℝ) := congrArg Subtype.val h
  simp only [coe_quarterUnitInterval, coe_halfUnitInterval] at hval
  norm_num at hval

end ProductTNormExample

/-! ### Example 1 (`\label{exmp:unif1}`, Lines 357–375): MGU vs. Degree-Maximality -/

section Example1

/-- Constants `f, g : δ ⟹ δ ⟹ δ` and `a, b, c : δ ⟹ δ` in Example 1. -/
inductive Ex1Const
  | f | g | a | b | c
  deriving DecidableEq, Repr

/-- Free variables `F, H : δ ⟹ δ` and `G : δ ⟹ δ ⟹ δ` in Example 1. -/
inductive Ex1Var
  | F | G | H
  deriving DecidableEq, Repr

/-- Typed signature for Example 1. -/
def ex1Sig : Signature Unit Ex1Const Ex1Var where
  constType
    | .f | .g => .base () ⟹ .base () ⟹ .base ()
    | .a | .b | .c => .base () ⟹ .base ()
  varType
    | .F | .H => .base () ⟹ .base ()
    | .G => .base () ⟹ .base () ⟹ .base ()

/-- Similarity degree `R_A(f, g) = 0.8 = 4/5` in Example 1. -/
noncomputable def ex1SimFG : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩

/-- Similarity degree `R_A(a, b) = 0.6 = 3/5` in Example 1. -/
noncomputable def ex1SimAB : unitInterval := ⟨3 / 5, by norm_num, by norm_num⟩

/-- Cut threshold `μ = 0.4 = 2/5` in Example 1. -/
noncomputable def ex1Cut : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩

@[simp]
lemma coe_ex1SimFG : (ex1SimFG : ℝ) = 4 / 5 := by unfold ex1SimFG; rfl

@[simp]
lemma coe_ex1SimAB : (ex1SimAB : ℝ) = 3 / 5 := by unfold ex1SimAB; rfl

@[simp]
lemma coe_ex1Cut : (ex1Cut : ℝ) = 2 / 5 := by unfold ex1Cut; rfl

lemma ex1Sig_constType_f : ex1Sig.constType .f = (.base () ⟹ .base () ⟹ .base ()) := by
  unfold ex1Sig; rfl
lemma ex1Sig_constType_g : ex1Sig.constType .g = (.base () ⟹ .base () ⟹ .base ()) := by
  unfold ex1Sig; rfl
lemma ex1Sig_constType_a : ex1Sig.constType .a = (.base () ⟹ .base ()) := by
  unfold ex1Sig; rfl
lemma ex1Sig_constType_b : ex1Sig.constType .b = (.base () ⟹ .base ()) := by
  unfold ex1Sig; rfl
lemma ex1Sig_constType_c : ex1Sig.constType .c = (.base () ⟹ .base ()) := by
  unfold ex1Sig; rfl
lemma ex1Sig_varType_F : ex1Sig.varType .F = (.base () ⟹ .base ()) := by
  unfold ex1Sig; rfl
lemma ex1Sig_varType_G : ex1Sig.varType .G = (.base () ⟹ .base () ⟹ .base ()) := by
  unfold ex1Sig; rfl
lemma ex1Sig_varType_H : ex1Sig.varType .H = (.base () ⟹ .base ()) := by
  unfold ex1Sig; rfl

/-- Alphabet fuzzy relation `R_A` for Example 1:
`R_A(f, g) = 0.8`, `R_A(a, b) = 0.6`, `R_A(b, c) = R_A(a, c) = 0.5`, `1` on the diagonal,
and `0` elsewhere. -/
noncomputable def ex1Rel : FuzzyRel (HeadAtom Ex1Const Ex1Var)
  | .const .f, .const .g | .const .g, .const .f => ex1SimFG
  | .const .a, .const .b | .const .b, .const .a => ex1SimAB
  | .const .b, .const .c | .const .c, .const .b => halfUnitInterval
  | .const .a, .const .c | .const .c, .const .a => halfUnitInterval
  | h₁, h₂ => if h₁ = h₂ then 1 else 0

lemma ex1Rel_def (h₁ h₂ : HeadAtom Ex1Const Ex1Var) :
    ex1Rel h₁ h₂ =
      match h₁, h₂ with
      | .const .f, .const .g | .const .g, .const .f => ex1SimFG
      | .const .a, .const .b | .const .b, .const .a => ex1SimAB
      | .const .b, .const .c | .const .c, .const .b => halfUnitInterval
      | .const .a, .const .c | .const .c, .const .a => halfUnitInterval
      | h₁, h₂ => if h₁ = h₂ then 1 else 0 := by
  cases h₁ with
  | bvar _ | fvar _ => cases h₂ <;> rfl
  | const c₁ =>
    cases c₁ <;> cases h₂ with
    | bvar _ | fvar _ => rfl
    | const c₂ => cases c₂ <;> rfl

/-- `ex1Rel` is a `TNorm.godel`-similarity relation on head atoms. -/
theorem ex1Rel_isSimilarityRel : IsSimilarityRel TNorm.godel ex1Rel := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    cases h with
    | bvar _ | fvar _ => simp [ex1Rel]
    | const c₀ => cases c₀ <;> simp [ex1Rel]
  · intro h₁ h₂
    cases h₁ with
    | bvar i =>
      cases h₂ with
      | bvar j => simp only [ex1Rel]; by_cases h : i = j <;> simp [h, eq_comm]
      | fvar _ | const _ => simp [ex1Rel]
    | fvar X =>
      cases h₂ with
      | fvar Y => simp only [ex1Rel]; by_cases h : X = Y <;> simp [h, eq_comm]
      | bvar _ | const _ => simp [ex1Rel]
    | const c₁ =>
      cases h₂ with
      | bvar _ | fvar _ => simp [ex1Rel]
      | const c₂ => cases c₁ <;> cases c₂ <;> simp [ex1Rel]
  · intro h₁ h₂ h₃
    rw [TNorm.godel_apply]
    cases h₁ with
    | bvar i =>
      cases h₂ with
      | bvar j =>
        cases h₃ with
        | bvar k =>
          simp only [ex1Rel]
          by_cases hij : i = j
          · subst hij; by_cases hjk : i = k <;> simp [hjk]
          · simp [hij]
        | fvar _ | const _ => simp [ex1Rel]
      | fvar _ | const _ => simp [ex1Rel]
    | fvar X =>
      cases h₂ with
      | fvar Y =>
        cases h₃ with
        | fvar Z =>
          simp only [ex1Rel]
          by_cases hXY : X = Y
          · subst hXY; by_cases hYZ : X = Z <;> simp [hYZ]
          · simp [hXY]
        | bvar _ | const _ => simp [ex1Rel]
      | bvar _ | const _ => simp [ex1Rel]
    | const c₁ =>
      cases h₂ with
      | bvar _ | fvar _ => simp [ex1Rel]
      | const c₂ =>
        cases h₃ with
        | bvar _ | fvar _ => simp [ex1Rel]
        | const c₃ =>
          cases c₁ <;> cases c₂ <;> cases c₃ <;>
            simp only [ex1Rel, HeadAtom.const.injEq, reduceCtorEq, ↓reduceIte,
              min_self, min_le_iff, le_refl, zero_le_one, true_or, or_true] <;>
            (rw [← Subtype.coe_le_coe];
              simp only [coe_ex1SimFG, coe_ex1SimAB, coe_halfUnitInterval];
              norm_num)

/-- `ex1Rel` satisfies the alphabet fuzzy relation conditions for `ex1Sig`. -/
theorem ex1Rel_isAlphabetFuzzyRel : IsAlphabetFuzzyRel ex1Sig ex1Rel where
  bvar_ne i j hij := by simp [ex1Rel, hij]
  fvar_ne X Y hXY := by simp [ex1Rel, hXY]
  const_type c₁ c₂ hty := by
    cases c₁ <;> cases c₂ <;> simp [ex1Sig] at hty <;> simp [ex1Rel]
  bvar_fvar _ _ := by simp [ex1Rel]
  fvar_bvar _ _ := by simp [ex1Rel]
  bvar_const _ _ := by simp [ex1Rel]
  const_bvar _ _ := by simp [ex1Rel]
  fvar_const _ _ := by simp [ex1Rel]
  const_fvar _ _ := by simp [ex1Rel]

/-- Left-hand term `t = λ x. λ y. f(F(x), F(y))` of Example 1. -/
def ex1TermT : Term Unit Ex1Const Ex1Var :=
  .lam (.base ()) (.lam (.base ())
    (.app (.app (.const .f) (.app (.fvar .F) (.bvar 1)))
      (.app (.fvar .F) (.bvar 0))))

/-- Right-hand term `s = λ x. λ y. g(a(G(y, x)), b(G(x, y)))` of Example 1. -/
def ex1TermS : Term Unit Ex1Const Ex1Var :=
  .lam (.base ()) (.lam (.base ())
    (.app (.app (.const .g)
        (.app (.const .a) (.app (.app (.fvar .G) (.bvar 0)) (.bvar 1))))
      (.app (.const .b) (.app (.app (.fvar .G) (.bvar 1)) (.bvar 0)))))

/-- Typing derivation `[] ⊢ t : δ ⟹ δ ⟹ δ`. -/
theorem ex1TermT_hasType : HasType ex1Sig [] ex1TermT (.base () ⟹ .base () ⟹ .base ()) :=
  .lam (.lam (.app (.app .const (.app .fvar (.bvar rfl))) (.app .fvar (.bvar rfl))))

/-- Typing derivation `[] ⊢ s : δ ⟹ δ ⟹ δ`. -/
theorem ex1TermS_hasType : HasType ex1Sig [] ex1TermS (.base () ⟹ .base () ⟹ .base ()) :=
  .lam (.lam (.app (.app .const
      (.app .const (.app (.app .fvar (.bvar rfl)) (.bvar rfl))))
    (.app .const (.app (.app .fvar (.bvar rfl)) (.bvar rfl)))))

/-- Both `t` and `s` in Example 1 are higher-order patterns. -/
theorem ex1_terms_isHigherOrderPattern :
    IsHigherOrderPattern ex1TermT_hasType ∧ IsHigherOrderPattern ex1TermS_hasType := by
  have ht : etaLongBetaNorm ex1TermT_hasType =
      .lam (.base ()) (.lam (.base ())
        (.neutral (.const .f)
          [.neutral (.fvar .F) [.neutral (.bvar 1) []],
           .neutral (.fvar .F) [.neutral (.bvar 0) []]])) :=
    etaLongBetaNorm_of_evalRel ex1TermT_hasType
      (.lam fun _ ↦ .lam fun _ ↦
        .app (.app (.const _) (.app (.fvar _) (.bvar rfl _))) (.app (.fvar _) (.bvar rfl _))) rfl
  have hs : etaLongBetaNorm ex1TermS_hasType =
      .lam (.base ()) (.lam (.base ())
        (.neutral (.const .g)
          [.neutral (.const .a)
              [.neutral (.fvar .G) [.neutral (.bvar 0) [], .neutral (.bvar 1) []]],
           .neutral (.const .b)
              [.neutral (.fvar .G) [.neutral (.bvar 1) [], .neutral (.bvar 0) []]]])) :=
    etaLongBetaNorm_of_evalRel ex1TermS_hasType
      (.lam fun _ ↦ .lam fun _ ↦
        .app (.app (.const _)
            (.app (.const _) (.app (.app (.fvar _) (.bvar rfl _)) (.bvar rfl _))))
          (.app (.const _) (.app (.app (.fvar _) (.bvar rfl _)) (.bvar rfl _)))) rfl
  refine ⟨?_, ?_⟩
  · change IsPatternNormal (etaLongBetaNorm ex1TermT_hasType)
    rw [ht]
    simp only [isPatternNormal_lam, isPatternNormal_neutral_const,
      List.mem_cons, List.not_mem_nil, or_false]
    intro u hu
    rcases hu with rfl | rfl <;> rw [isPatternNormal_neutral_fvar]
    · exact ⟨2, [1], by decide, by decide,
        List.Forall₂.cons ⟨.base (), rfl⟩ List.Forall₂.nil⟩
    · exact ⟨2, [0], by decide, by decide,
        List.Forall₂.cons ⟨.base (), rfl⟩ List.Forall₂.nil⟩
  · change IsPatternNormal (etaLongBetaNorm ex1TermS_hasType)
    rw [hs]
    simp only [isPatternNormal_lam, isPatternNormal_neutral_const,
      List.mem_cons, List.not_mem_nil, or_false]
    intro u hu
    rcases hu with rfl | rfl <;>
      simp only [isPatternNormal_neutral_const, List.mem_singleton] <;>
      intro v hv <;> subst hv <;> rw [isPatternNormal_neutral_fvar]
    · exact ⟨2, [0, 1], by decide, by decide,
        List.Forall₂.cons ⟨.base (), rfl⟩
          (List.Forall₂.cons ⟨.base (), rfl⟩ List.Forall₂.nil)⟩
    · exact ⟨2, [1, 0], by decide, by decide,
        List.Forall₂.cons ⟨.base (), rfl⟩
          (List.Forall₂.cons ⟨.base (), rfl⟩ List.Forall₂.nil)⟩

lemma ex1TermT_def :
    ex1TermT =
      .lam (.base ()) (.lam (.base ())
        (.app (.app (.const .f) (.app (.fvar .F) (.bvar 1)))
          (.app (.fvar .F) (.bvar 0)))) := by
  unfold ex1TermT; rfl

lemma ex1TermS_def :
    ex1TermS =
      .lam (.base ()) (.lam (.base ())
        (.app (.app (.const .g)
            (.app (.const .a) (.app (.app (.fvar .G) (.bvar 0)) (.bvar 1))))
          (.app (.const .b) (.app (.app (.fvar .G) (.bvar 1)) (.bvar 0))))) := by
  unfold ex1TermS; rfl

lemma ex1TermT_fv : ex1TermT.fv = {.F} := by decide

lemma ex1TermS_fv : ex1TermS.fv = {.G} := by decide

/-- The unification equation `t ≃_{R, 0.4}^? s` of Example 1. -/
def ex1Eq : UnifEq ex1Sig where
  ctx := []
  lhs := ex1TermT
  rhs := ex1TermS
  ty := .base () ⟹ .base () ⟹ .base ()
  lhs_wt := ex1TermT_hasType
  rhs_wt := ex1TermS_hasType

/-- The unification problem `[t ≃_{R, 0.4}^? s]` of Example 1. -/
def ex1Prob : UnifProb ex1Sig := [ex1Eq]

/-- Variable restriction set `V = {F, G}` of Example 1. -/
def ex1Vars : Finset Ex1Var := {.F, .G}

lemma ex1Vars_def : ex1Vars = {.F, .G} := by unfold ex1Vars; rfl

lemma unifDegree_ex1Prob {τ : Subst Unit Ex1Const Ex1Var} (hτ : IsWellTypedSubst ex1Sig τ) :
    unifDegree TNorm.godel ex1Rel ex1Prob hτ =
      termSim TNorm.godel ex1Rel (hasType_subst hτ ex1TermT_hasType)
        (hasType_subst hτ ex1TermS_hasType) := by
  change foldTNorm TNorm.godel
    [termSim TNorm.godel ex1Rel (hasType_subst hτ ex1TermT_hasType)
      (hasType_subst hτ ex1TermS_hasType)] = _
  rw [foldTNorm_cons, foldTNorm_nil, TNorm.one_right]

/-- Free variables of `ex1Prob` coincide with `V = {F, G}`. -/
theorem ex1Prob_fv : ex1Prob.fv = ex1Vars := by
  decide

/-- First unifier `σ₁ = {F ↦ λ x. a(H(x)), G ↦ λ y. λ x. H(x)}` of Example 1. -/
def ex1Subst1 : Subst Unit Ex1Const Ex1Var
  | .F => .lam (.base ()) (.app (.const .a) (.app (.fvar .H) (.bvar 0)))
  | .G => .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0)))
  | .H => .fvar .H

/-- Second unifier `σ₂ = {F ↦ λ x. b(H(x)), G ↦ λ y. λ x. H(x)}` of Example 1. -/
def ex1Subst2 : Subst Unit Ex1Const Ex1Var
  | .F => .lam (.base ()) (.app (.const .b) (.app (.fvar .H) (.bvar 0)))
  | .G => .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0)))
  | .H => .fvar .H

/-- Third unifier `σ₃ = {F ↦ λ x. c(H(x)), G ↦ λ y. λ x. H(x)}` of Example 1. -/
def ex1Subst3 : Subst Unit Ex1Const Ex1Var
  | .F => .lam (.base ()) (.app (.const .c) (.app (.fvar .H) (.bvar 0)))
  | .G => .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0)))
  | .H => .fvar .H

lemma ex1Subst1_F :
    ex1Subst1 .F = .lam (.base ()) (.app (.const .a) (.app (.fvar .H) (.bvar 0))) := by
  unfold ex1Subst1; rfl

lemma ex1Subst1_G :
    ex1Subst1 .G = .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0))) := by
  unfold ex1Subst1; rfl

lemma ex1Subst2_F :
    ex1Subst2 .F = .lam (.base ()) (.app (.const .b) (.app (.fvar .H) (.bvar 0))) := by
  unfold ex1Subst2; rfl

lemma ex1Subst2_G :
    ex1Subst2 .G = .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0))) := by
  unfold ex1Subst2; rfl

lemma ex1Subst3_F :
    ex1Subst3 .F = .lam (.base ()) (.app (.const .c) (.app (.fvar .H) (.bvar 0))) := by
  unfold ex1Subst3; rfl

lemma ex1Subst3_G :
    ex1Subst3 .G = .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0))) := by
  unfold ex1Subst3; rfl

/-- Fourth unifier `σ₄ = {F ↦ λ x. a(a(x)), G ↦ λ y. λ x. a(x)}` of Example 1. -/
def ex1Subst4 : Subst Unit Ex1Const Ex1Var
  | .F => .lam (.base ()) (.app (.const .a) (.app (.const .a) (.bvar 0)))
  | .G => .lam (.base ()) (.lam (.base ()) (.app (.const .a) (.bvar 0)))
  | .H => .fvar .H

/-- Fifth unifier `σ₅ = {F ↦ λ x. c(a(x)), G ↦ λ y. λ x. a(x)}` of Example 1. -/
def ex1Subst5 : Subst Unit Ex1Const Ex1Var
  | .F => .lam (.base ()) (.app (.const .c) (.app (.const .a) (.bvar 0)))
  | .G => .lam (.base ()) (.lam (.base ()) (.app (.const .a) (.bvar 0)))
  | .H => .fvar .H

/-- `σ₁` is well-typed in `ex1Sig`. -/
theorem ex1Subst1_wellTyped : IsWellTypedSubst ex1Sig ex1Subst1
  | .F => .lam (.app .const (.app .fvar (.bvar rfl)))
  | .G => .lam (.lam (.app .fvar (.bvar rfl)))
  | .H => .fvar

/-- `σ₂` is well-typed in `ex1Sig`. -/
theorem ex1Subst2_wellTyped : IsWellTypedSubst ex1Sig ex1Subst2
  | .F => .lam (.app .const (.app .fvar (.bvar rfl)))
  | .G => .lam (.lam (.app .fvar (.bvar rfl)))
  | .H => .fvar

/-- `σ₃` is well-typed in `ex1Sig`. -/
theorem ex1Subst3_wellTyped : IsWellTypedSubst ex1Sig ex1Subst3
  | .F => .lam (.app .const (.app .fvar (.bvar rfl)))
  | .G => .lam (.lam (.app .fvar (.bvar rfl)))
  | .H => .fvar

/-- `σ₄` is well-typed in `ex1Sig`. -/
theorem ex1Subst4_wellTyped : IsWellTypedSubst ex1Sig ex1Subst4
  | .F => .lam (.app .const (.app .const (.bvar rfl)))
  | .G => .lam (.lam (.app .const (.bvar rfl)))
  | .H => .fvar

/-- `σ₅` is well-typed in `ex1Sig`. -/
theorem ex1Subst5_wellTyped : IsWellTypedSubst ex1Sig ex1Subst5
  | .F => .lam (.app .const (.app .const (.bvar rfl)))
  | .G => .lam (.lam (.app .const (.bvar rfl)))
  | .H => .fvar

/-! #### Normal Forms and Unification Degrees of `σ₁..σ₅` -/

private def ex1UnaryAppNorm (c₀ : Ex1Const) (inner : NormalTerm Unit Ex1Const Ex1Var) :
    NormalTerm Unit Ex1Const Ex1Var :=
  .lam (.base ()) (.neutral (.const c₀) [inner])

private def ex1BinaryTermNorm (head : Ex1Const) (c₁ c₂ : Ex1Const)
    (arg₁ arg₂ : NormalTerm Unit Ex1Const Ex1Var) : NormalTerm Unit Ex1Const Ex1Var :=
  .lam (.base ()) (.lam (.base ())
    (.neutral (.const head)
      [.neutral (.const c₁) [arg₁], .neutral (.const c₂) [arg₂]]))

private lemma ex1TSubst_const_norm (c₀ : Ex1Const)
    (hc₀ : ex1Sig.constType c₀ = (.base () ⟹ .base ()))
    (σ : Subst Unit Ex1Const Ex1Var) (hσ : IsWellTypedSubst ex1Sig σ)
    (hF : σ .F = .lam (.base ()) (.app (.const c₀) (.app (.fvar .H) (.bvar 0)))) :
    etaLongBetaNorm (hasType_subst hσ ex1TermT_hasType) =
      ex1BinaryTermNorm .f c₀ c₀
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) := by
  have hterm : ex1TermT.subst σ =
      .lam (.base ()) (.lam (.base ())
        (.app (.app (.const .f)
            (.app (.lam (.base ()) (.app (.const c₀) (.app (.fvar .H) (.bvar 0)))) (.bvar 1)))
          (.app (.lam (.base ()) (.app (.const c₀) (.app (.fvar .H) (.bvar 0)))) (.bvar 0)))) := by
    simp [ex1TermT, hF]
  refine (etaLongBetaNorm_congr_term hterm (hasType_subst hσ ex1TermT_hasType)
    (.lam (.lam (.app (.app .const
        (.app (.lam (.app (hc₀ ▸ .const) (.app .fvar (.bvar rfl)))) (.bvar rfl)))
      (.app (.lam (.app (hc₀ ▸ .const) (.app .fvar (.bvar rfl)))) (.bvar rfl)))))).trans ?_
  cases c₀ <;> simp [ex1Sig] at hc₀ <;>
    exact etaLongBetaNorm_of_evalRel _
      (.lam fun _ ↦ .lam fun _ ↦
        .app (.app (.const _)
            (.app (.lam fun _ ↦ .app (.const _) (.app (.fvar _) (.bvar rfl _))) (.bvar rfl _)))
          (.app (.lam fun _ ↦ .app (.const _) (.app (.fvar _) (.bvar rfl _))) (.bvar rfl _))) rfl

private lemma ex1SSubst_proj1_norm (σ : Subst Unit Ex1Const Ex1Var)
    (hσ : IsWellTypedSubst ex1Sig σ)
    (hG : σ .G = .lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0)))) :
    etaLongBetaNorm (hasType_subst hσ ex1TermS_hasType) =
      ex1BinaryTermNorm .g .a .b
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) := by
  have hterm : ex1TermS.subst σ =
      .lam (.base ()) (.lam (.base ())
        (.app (.app (.const .g)
            (.app (.const .a)
              (.app (.app (.lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0))))
                (.bvar 0)) (.bvar 1))))
          (.app (.const .b)
            (.app (.app (.lam (.base ()) (.lam (.base ()) (.app (.fvar .H) (.bvar 0))))
              (.bvar 1)) (.bvar 0))))) := by
    simp [ex1TermS, hG]
  refine (etaLongBetaNorm_congr_term hterm (hasType_subst hσ ex1TermS_hasType)
    (.lam (.lam (.app (.app .const
        (.app .const (.app (.app (.lam (.lam (.app .fvar (.bvar rfl)))) (.bvar rfl)) (.bvar rfl))))
      (.app .const
        (.app (.app (.lam (.lam (.app .fvar (.bvar rfl)))) (.bvar rfl)) (.bvar rfl))))))).trans ?_
  exact etaLongBetaNorm_of_evalRel _
    (.lam fun _ ↦ .lam fun _ ↦
      .app (.app (.const _)
          (.app (.const _)
            (.app (.app (.lam fun _ ↦ .lam fun _ ↦ .app (.fvar _) (.bvar rfl _)) (.bvar rfl _))
              (.bvar rfl _))))
        (.app (.const _)
          (.app (.app (.lam fun _ ↦ .lam fun _ ↦ .app (.fvar _) (.bvar rfl _)) (.bvar rfl _))
            (.bvar rfl _)))) rfl

private lemma ex1TSubst1_norm :
    etaLongBetaNorm (hasType_subst ex1Subst1_wellTyped ex1TermT_hasType) =
      ex1BinaryTermNorm .f .a .a
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  ex1TSubst_const_norm .a rfl ex1Subst1 ex1Subst1_wellTyped rfl

private lemma ex1SSubst1_norm :
    etaLongBetaNorm (hasType_subst ex1Subst1_wellTyped ex1TermS_hasType) =
      ex1BinaryTermNorm .g .a .b
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  ex1SSubst_proj1_norm ex1Subst1 ex1Subst1_wellTyped rfl

private lemma ex1TSubst2_norm :
    etaLongBetaNorm (hasType_subst ex1Subst2_wellTyped ex1TermT_hasType) =
      ex1BinaryTermNorm .f .b .b
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  ex1TSubst_const_norm .b rfl ex1Subst2 ex1Subst2_wellTyped rfl

private lemma ex1SSubst2_norm :
    etaLongBetaNorm (hasType_subst ex1Subst2_wellTyped ex1TermS_hasType) =
      ex1BinaryTermNorm .g .a .b
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  ex1SSubst_proj1_norm ex1Subst2 ex1Subst2_wellTyped rfl

private lemma ex1TSubst3_norm :
    etaLongBetaNorm (hasType_subst ex1Subst3_wellTyped ex1TermT_hasType) =
      ex1BinaryTermNorm .f .c .c
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  ex1TSubst_const_norm .c rfl ex1Subst3 ex1Subst3_wellTyped rfl

private lemma ex1SSubst3_norm :
    etaLongBetaNorm (hasType_subst ex1Subst3_wellTyped ex1TermS_hasType) =
      ex1BinaryTermNorm .g .a .b
        (.neutral (.fvar .H) [.neutral (.bvar 1) []])
        (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  ex1SSubst_proj1_norm ex1Subst3 ex1Subst3_wellTyped rfl

private lemma ex1TSubst4_norm :
    etaLongBetaNorm (hasType_subst ex1Subst4_wellTyped ex1TermT_hasType) =
      ex1BinaryTermNorm .f .a .a
        (.neutral (.const .a) [.neutral (.bvar 1) []])
        (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel _
    (.lam fun _ ↦ .lam fun _ ↦
      .app (.app (.const _)
          (.app (.lam fun _ ↦ .app (.const _) (.app (.const _) (.bvar rfl _))) (.bvar rfl _)))
        (.app (.lam fun _ ↦ .app (.const _) (.app (.const _) (.bvar rfl _))) (.bvar rfl _))) rfl

private lemma ex1SSubst4_norm :
    etaLongBetaNorm (hasType_subst ex1Subst4_wellTyped ex1TermS_hasType) =
      ex1BinaryTermNorm .g .a .b
        (.neutral (.const .a) [.neutral (.bvar 1) []])
        (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel _
    (.lam fun _ ↦ .lam fun _ ↦
      .app (.app (.const _)
          (.app (.const _)
            (.app (.app (.lam fun _ ↦ .lam fun _ ↦ .app (.const _) (.bvar rfl _)) (.bvar rfl _))
              (.bvar rfl _))))
        (.app (.const _)
          (.app (.app (.lam fun _ ↦ .lam fun _ ↦ .app (.const _) (.bvar rfl _)) (.bvar rfl _))
            (.bvar rfl _)))) rfl

private lemma ex1TSubst5_norm :
    etaLongBetaNorm (hasType_subst ex1Subst5_wellTyped ex1TermT_hasType) =
      ex1BinaryTermNorm .f .c .c
        (.neutral (.const .a) [.neutral (.bvar 1) []])
        (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel _
    (.lam fun _ ↦ .lam fun _ ↦
      .app (.app (.const _)
          (.app (.lam fun _ ↦ .app (.const _) (.app (.const _) (.bvar rfl _))) (.bvar rfl _)))
        (.app (.lam fun _ ↦ .app (.const _) (.app (.const _) (.bvar rfl _))) (.bvar rfl _))) rfl

private lemma ex1SSubst5_norm :
    etaLongBetaNorm (hasType_subst ex1Subst5_wellTyped ex1TermS_hasType) =
      ex1BinaryTermNorm .g .a .b
        (.neutral (.const .a) [.neutral (.bvar 1) []])
        (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel _
    (.lam fun _ ↦ .lam fun _ ↦
      .app (.app (.const _)
          (.app (.const _)
            (.app (.app (.lam fun _ ↦ .lam fun _ ↦ .app (.const _) (.bvar rfl _)) (.bvar rfl _))
              (.bvar rfl _))))
        (.app (.const _)
          (.app (.app (.lam fun _ ↦ .lam fun _ ↦ .app (.const _) (.bvar rfl _)) (.bvar rfl _))
            (.bvar rfl _)))) rfl

private lemma ex1BinaryTermNorm_sim (c₁ c₂ : Ex1Const)
    (arg₁ arg₂ : NormalTerm Unit Ex1Const Ex1Var)
    (harg₁ : normalTermSim TNorm.godel ex1Rel arg₁ arg₁ = 1)
    (harg₂ : normalTermSim TNorm.godel ex1Rel arg₂ arg₂ = 1) :
    normalTermSim TNorm.godel ex1Rel
      (ex1BinaryTermNorm .f c₁ c₂ arg₁ arg₂)
      (ex1BinaryTermNorm .g .a .b arg₁ arg₂) =
    min ex1SimFG (min (ex1Rel (.const c₁) (.const .a)) (ex1Rel (.const c₂) (.const .b))) := by
  simp only [ex1BinaryTermNorm, normalTermSim_lam_lam, normalTermSim_neutral_neutral,
    List.length_cons, List.length_nil, ↓reduceIte, List.zipWith_cons_cons,
    List.zipWith_nil_left, foldTNorm_cons, foldTNorm_nil, TNorm.one_right, TNorm.godel_apply,
    harg₁, harg₂, ex1Rel]

/-- `σ₁ = {F ↦ λ x. a(H(x)), G ↦ λ y. λ x. H(x)}` is an `(R, 0.4)`-unifier with degree
`0.6` (`ex1SimAB`). -/
theorem ex1_isUnifier_1 :
    IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst1 ex1SimAB := by
  refine ⟨ex1Subst1_wellTyped, ?_, ?_⟩
  · change foldTNorm TNorm.godel
      [normalTermSim TNorm.godel ex1Rel
        (etaLongBetaNorm (hasType_subst ex1Subst1_wellTyped ex1TermT_hasType))
        (etaLongBetaNorm (hasType_subst ex1Subst1_wellTyped ex1TermS_hasType))] = ex1SimAB
    rw [ex1TSubst1_norm, ex1SSubst1_norm, foldTNorm_cons, foldTNorm_nil, TNorm.one_right,
      ex1BinaryTermNorm_sim .a .a _ _ (by simp [ex1Rel]) (by simp [ex1Rel])]
    ext
    change min (ex1SimFG : ℝ) (min (1 : ℝ) (ex1SimAB : ℝ)) = (ex1SimAB : ℝ)
    simp only [coe_ex1SimFG, coe_ex1SimAB]
    norm_num
  · rw [← Subtype.coe_le_coe]
    simp only [coe_ex1Cut, coe_ex1SimAB]
    norm_num

/-- `σ₂ = {F ↦ λ x. b(H(x)), G ↦ λ y. λ x. H(x)}` is an `(R, 0.4)`-unifier with degree
`0.6` (`ex1SimAB`). -/
theorem ex1_isUnifier_2 :
    IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst2 ex1SimAB := by
  refine ⟨ex1Subst2_wellTyped, ?_, ?_⟩
  · change foldTNorm TNorm.godel
      [normalTermSim TNorm.godel ex1Rel
        (etaLongBetaNorm (hasType_subst ex1Subst2_wellTyped ex1TermT_hasType))
        (etaLongBetaNorm (hasType_subst ex1Subst2_wellTyped ex1TermS_hasType))] = ex1SimAB
    rw [ex1TSubst2_norm, ex1SSubst2_norm, foldTNorm_cons, foldTNorm_nil, TNorm.one_right,
      ex1BinaryTermNorm_sim .b .b _ _ (by simp [ex1Rel]) (by simp [ex1Rel])]
    ext
    change min (ex1SimFG : ℝ) (min (ex1SimAB : ℝ) (1 : ℝ)) = (ex1SimAB : ℝ)
    simp only [coe_ex1SimFG, coe_ex1SimAB]
    norm_num
  · rw [← Subtype.coe_le_coe]
    simp only [coe_ex1Cut, coe_ex1SimAB]
    norm_num

/-- `σ₃ = {F ↦ λ x. c(H(x)), G ↦ λ y. λ x. H(x)}` is an `(R, 0.4)`-unifier with degree
`0.5` (`halfUnitInterval`). -/
theorem ex1_isUnifier_3 :
    IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst3 halfUnitInterval := by
  refine ⟨ex1Subst3_wellTyped, ?_, ?_⟩
  · change foldTNorm TNorm.godel
      [normalTermSim TNorm.godel ex1Rel
        (etaLongBetaNorm (hasType_subst ex1Subst3_wellTyped ex1TermT_hasType))
        (etaLongBetaNorm (hasType_subst ex1Subst3_wellTyped ex1TermS_hasType))] = halfUnitInterval
    rw [ex1TSubst3_norm, ex1SSubst3_norm, foldTNorm_cons, foldTNorm_nil, TNorm.one_right,
      ex1BinaryTermNorm_sim .c .c _ _ (by simp [ex1Rel]) (by simp [ex1Rel])]
    ext
    change min (ex1SimFG : ℝ) (min (halfUnitInterval : ℝ) (halfUnitInterval : ℝ)) =
      (halfUnitInterval : ℝ)
    simp only [coe_ex1SimFG, coe_halfUnitInterval]
    norm_num
  · rw [← Subtype.coe_le_coe]
    simp only [coe_ex1Cut, coe_halfUnitInterval]
    norm_num

/-- `σ₄ = {F ↦ λ x. a(a(x)), G ↦ λ y. λ x. a(x)}` is an `(R, 0.4)`-unifier with degree
`0.6` (`ex1SimAB`). -/
theorem ex1_isUnifier_4 :
    IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst4 ex1SimAB := by
  refine ⟨ex1Subst4_wellTyped, ?_, ?_⟩
  · change foldTNorm TNorm.godel
      [normalTermSim TNorm.godel ex1Rel
        (etaLongBetaNorm (hasType_subst ex1Subst4_wellTyped ex1TermT_hasType))
        (etaLongBetaNorm (hasType_subst ex1Subst4_wellTyped ex1TermS_hasType))] = ex1SimAB
    rw [ex1TSubst4_norm, ex1SSubst4_norm, foldTNorm_cons, foldTNorm_nil, TNorm.one_right,
      ex1BinaryTermNorm_sim .a .a _ _ (by simp [ex1Rel]) (by simp [ex1Rel])]
    ext
    change min (ex1SimFG : ℝ) (min (1 : ℝ) (ex1SimAB : ℝ)) = (ex1SimAB : ℝ)
    simp only [coe_ex1SimFG, coe_ex1SimAB]
    norm_num
  · rw [← Subtype.coe_le_coe]
    simp only [coe_ex1Cut, coe_ex1SimAB]
    norm_num

/-- `σ₅ = {F ↦ λ x. c(a(x)), G ↦ λ y. λ x. a(x)}` is an `(R, 0.4)`-unifier with degree
`0.5` (`halfUnitInterval`). -/
theorem ex1_isUnifier_5 :
    IsUnifier TNorm.godel ex1Rel ex1Cut ex1Prob ex1Subst5 halfUnitInterval := by
  refine ⟨ex1Subst5_wellTyped, ?_, ?_⟩
  · change foldTNorm TNorm.godel
      [normalTermSim TNorm.godel ex1Rel
        (etaLongBetaNorm (hasType_subst ex1Subst5_wellTyped ex1TermT_hasType))
        (etaLongBetaNorm (hasType_subst ex1Subst5_wellTyped ex1TermS_hasType))] = halfUnitInterval
    rw [ex1TSubst5_norm, ex1SSubst5_norm, foldTNorm_cons, foldTNorm_nil, TNorm.one_right,
      ex1BinaryTermNorm_sim .c .c _ _ (by simp [ex1Rel]) (by simp [ex1Rel])]
    ext
    change min (ex1SimFG : ℝ) (min (halfUnitInterval : ℝ) (halfUnitInterval : ℝ)) =
      (halfUnitInterval : ℝ)
    simp only [coe_ex1SimFG, coe_halfUnitInterval]
    norm_num
  · rw [← Subtype.coe_le_coe]
    simp only [coe_ex1Cut, coe_halfUnitInterval]
    norm_num

/-! #### Generality Ordering and Equivalence on `V = {F, G}` -/

private lemma ex1UnaryApp_sim (c₁ c₂ : Ex1Const)
    (inner : NormalTerm Unit Ex1Const Ex1Var)
    (hinner : normalTermSim TNorm.godel ex1Rel inner inner = 1) :
    normalTermSim TNorm.godel ex1Rel
      (ex1UnaryAppNorm c₁ inner) (ex1UnaryAppNorm c₂ inner) =
    ex1Rel (.const c₁) (.const c₂) := by
  simp only [ex1UnaryAppNorm, normalTermSim_lam_lam, normalTermSim_neutral_neutral,
    List.length_singleton, ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_left,
    foldTNorm_cons, foldTNorm_nil, TNorm.one_right, hinner]

private def ex1BindHToA : Subst Unit Ex1Const Ex1Var
  | .F => .fvar .F
  | .G => .fvar .G
  | .H => .lam (.base ()) (.app (.const .a) (.bvar 0))

private theorem ex1BindHToA_wellTyped : IsWellTypedSubst ex1Sig ex1BindHToA
  | .F => .fvar
  | .G => .fvar
  | .H => .lam (.app .const (.bvar rfl))

private lemma ex1Subst1_F_norm :
    etaLongBetaNorm (ex1Subst1_wellTyped .F) =
      ex1UnaryAppNorm .a (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel (ex1Subst1_wellTyped .F)
    (.lam fun _ ↦ .app (.const _) (.app (.fvar _) (.bvar rfl _))) rfl

private lemma ex1Subst2_F_norm :
    etaLongBetaNorm (ex1Subst2_wellTyped .F) =
      ex1UnaryAppNorm .b (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel (ex1Subst2_wellTyped .F)
    (.lam fun _ ↦ .app (.const _) (.app (.fvar _) (.bvar rfl _))) rfl

private lemma ex1Subst3_F_norm :
    etaLongBetaNorm (ex1Subst3_wellTyped .F) =
      ex1UnaryAppNorm .c (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel (ex1Subst3_wellTyped .F)
    (.lam fun _ ↦ .app (.const _) (.app (.fvar _) (.bvar rfl _))) rfl

private lemma ex1Subst1_F_id_norm :
    etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (ex1Subst1_wellTyped .F)) =
      ex1UnaryAppNorm .a (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  (etaLongBetaNorm_irrel _ (ex1Subst1_wellTyped .F)).trans ex1Subst1_F_norm

private lemma ex1Subst2_F_id_norm :
    etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (ex1Subst2_wellTyped .F)) =
      ex1UnaryAppNorm .b (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  (etaLongBetaNorm_irrel _ (ex1Subst2_wellTyped .F)).trans ex1Subst2_F_norm

private lemma ex1Subst3_F_id_norm :
    etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (ex1Subst3_wellTyped .F)) =
      ex1UnaryAppNorm .c (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
  (etaLongBetaNorm_irrel _ (ex1Subst3_wellTyped .F)).trans ex1Subst3_F_norm

private lemma ex1Subst1_G_norm :
    etaLongBetaNorm (ex1Subst1_wellTyped .G) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []])) :=
  etaLongBetaNorm_of_evalRel (ex1Subst1_wellTyped .G)
    (.lam fun _ ↦ .lam fun _ ↦ .app (.fvar _) (.bvar rfl _)) rfl

private lemma ex1Subst2_G_norm :
    etaLongBetaNorm (ex1Subst2_wellTyped .G) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []])) :=
  (etaLongBetaNorm_irrel _ (ex1Subst1_wellTyped .G)).trans ex1Subst1_G_norm

private lemma ex1Subst3_G_norm :
    etaLongBetaNorm (ex1Subst3_wellTyped .G) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []])) :=
  (etaLongBetaNorm_irrel _ (ex1Subst1_wellTyped .G)).trans ex1Subst1_G_norm

private lemma ex1Subst1_G_id_norm :
    etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (ex1Subst1_wellTyped .G)) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []])) :=
  (etaLongBetaNorm_irrel _ (ex1Subst1_wellTyped .G)).trans ex1Subst1_G_norm

private lemma ex1Subst2_G_id_norm :
    etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (ex1Subst2_wellTyped .G)) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []])) :=
  (etaLongBetaNorm_irrel _ (ex1Subst1_wellTyped .G)).trans ex1Subst1_G_norm

private lemma ex1Subst3_G_id_norm :
    etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (ex1Subst3_wellTyped .G)) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []])) :=
  (etaLongBetaNorm_irrel _ (ex1Subst1_wellTyped .G)).trans ex1Subst1_G_norm

private lemma ex1_G_H_sim_ge_cut :
    ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (.lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []])))
      (.lam (.base ()) (.lam (.base ()) (.neutral (.fvar .H) [.neutral (.bvar 0) []]))) := by
  simp only [normalTermSim_lam_lam, normalTermSim_neutral_neutral, List.length_singleton,
    ↓reduceIte, ex1Rel, List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons,
    foldTNorm_nil, TNorm.one_right]
  exact unitInterval.le_one _

private lemma ex1_moreGeneral_of_id {σ₁ σ₂ : Subst Unit Ex1Const Ex1Var}
    (hσ₁ : IsWellTypedSubst ex1Sig σ₁) (hσ₂ : IsWellTypedSubst ex1Sig σ₂)
    (hF : ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (hσ₁ .F)))
      (etaLongBetaNorm (hσ₂ .F)))
    (hG : ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst (isWellTypedSubst_id ex1Sig) (hσ₁ .G)))
      (etaLongBetaNorm (hσ₂ .G))) :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars σ₁ σ₂ := by
  refine ⟨idSubst, isWellTypedSubst_id ex1Sig, fun X hX ↦ ?_⟩
  simp only [ex1Vars, Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl
  · exact ⟨hasType_subst (isWellTypedSubst_id ex1Sig) (hσ₁ .F), hσ₂ .F, hF⟩
  · exact ⟨hasType_subst (isWellTypedSubst_id ex1Sig) (hσ₁ .G), hσ₂ .G, hG⟩

/-- `σ₁ ≼_{R, 0.4}^{F, G} σ₂`. -/
theorem ex1_moreGeneral_1_2 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst2 := by
  refine ex1_moreGeneral_of_id ex1Subst1_wellTyped ex1Subst2_wellTyped ?_ ?_
  · rw [ex1Subst1_F_id_norm, ex1Subst2_F_norm, ex1UnaryApp_sim .a .b _ (by simp [ex1Rel])]
    rw [← Subtype.coe_le_coe]
    simp only [ex1Rel, coe_ex1Cut, coe_ex1SimAB]
    norm_num
  · rw [ex1Subst1_G_id_norm, ex1Subst2_G_norm]
    exact ex1_G_H_sim_ge_cut

/-- `σ₂ ≼_{R, 0.4}^{F, G} σ₁`. -/
theorem ex1_moreGeneral_2_1 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst2 ex1Subst1 := by
  refine ex1_moreGeneral_of_id ex1Subst2_wellTyped ex1Subst1_wellTyped ?_ ?_
  · rw [ex1Subst2_F_id_norm, ex1Subst1_F_norm, ex1UnaryApp_sim .b .a _ (by simp [ex1Rel])]
    rw [← Subtype.coe_le_coe]
    simp only [ex1Rel, coe_ex1Cut, coe_ex1SimAB]
    norm_num
  · rw [ex1Subst2_G_id_norm, ex1Subst1_G_norm]
    exact ex1_G_H_sim_ge_cut

/-- `σ₂ ≼_{R, 0.4}^{F, G} σ₃`. -/
theorem ex1_moreGeneral_2_3 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst2 ex1Subst3 := by
  refine ex1_moreGeneral_of_id ex1Subst2_wellTyped ex1Subst3_wellTyped ?_ ?_
  · rw [ex1Subst2_F_id_norm, ex1Subst3_F_norm, ex1UnaryApp_sim .b .c _ (by simp [ex1Rel])]
    rw [← Subtype.coe_le_coe]
    simp only [ex1Rel, coe_ex1Cut, coe_halfUnitInterval]
    norm_num
  · rw [ex1Subst2_G_id_norm, ex1Subst3_G_norm]
    exact ex1_G_H_sim_ge_cut

/-- `σ₃ ≼_{R, 0.4}^{F, G} σ₂`. -/
theorem ex1_moreGeneral_3_2 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst3 ex1Subst2 := by
  refine ex1_moreGeneral_of_id ex1Subst3_wellTyped ex1Subst2_wellTyped ?_ ?_
  · rw [ex1Subst3_F_id_norm, ex1Subst2_F_norm, ex1UnaryApp_sim .c .b _ (by simp [ex1Rel])]
    rw [← Subtype.coe_le_coe]
    simp only [ex1Rel, coe_ex1Cut, coe_halfUnitInterval]
    norm_num
  · rw [ex1Subst3_G_id_norm, ex1Subst2_G_norm]
    exact ex1_G_H_sim_ge_cut

/-- `σ₁ ≼_{R, 0.4}^{F, G} σ₃`. -/
theorem ex1_moreGeneral_1_3 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst3 := by
  refine ex1_moreGeneral_of_id ex1Subst1_wellTyped ex1Subst3_wellTyped ?_ ?_
  · rw [ex1Subst1_F_id_norm, ex1Subst3_F_norm, ex1UnaryApp_sim .a .c _ (by simp [ex1Rel])]
    rw [← Subtype.coe_le_coe]
    simp only [ex1Rel, coe_ex1Cut, coe_halfUnitInterval]
    norm_num
  · rw [ex1Subst1_G_id_norm, ex1Subst3_G_norm]
    exact ex1_G_H_sim_ge_cut

/-- `σ₃ ≼_{R, 0.4}^{F, G} σ₁`. -/
theorem ex1_moreGeneral_3_1 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst3 ex1Subst1 := by
  refine ex1_moreGeneral_of_id ex1Subst3_wellTyped ex1Subst1_wellTyped ?_ ?_
  · rw [ex1Subst3_F_id_norm, ex1Subst1_F_norm, ex1UnaryApp_sim .c .a _ (by simp [ex1Rel])]
    rw [← Subtype.coe_le_coe]
    simp only [ex1Rel, coe_ex1Cut, coe_halfUnitInterval]
    norm_num
  · rw [ex1Subst3_G_id_norm, ex1Subst1_G_norm]
    exact ex1_G_H_sim_ge_cut

/-- The three unifiers `σ₁, σ₂, σ₃` are mutually `(R, 0.4)`-equivalent on `V = {F, G}`
(`TR-DK-Fuzzy-hopu.tex`, line 372). -/
theorem ex1_sigma1_sigma2_sigma3_equiv :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst2 ∧
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst2 ex1Subst1 ∧
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst2 ex1Subst3 ∧
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst3 ex1Subst2 ∧
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst3 ∧
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst3 ex1Subst1 :=
  ⟨ex1_moreGeneral_1_2, ex1_moreGeneral_2_1, ex1_moreGeneral_2_3,
   ex1_moreGeneral_3_2, ex1_moreGeneral_1_3, ex1_moreGeneral_3_1⟩

private lemma ex1Subst1_F_bindH_norm :
    etaLongBetaNorm (hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .F)) =
      ex1UnaryAppNorm .a (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel _
    (.lam fun _ ↦
      .app (.const _) (.app (.lam fun _ ↦ .app (.const _) (.bvar rfl _)) (.bvar rfl _))) rfl

private lemma ex1Subst1_G_bindH_norm :
    etaLongBetaNorm (hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .G)) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.const .a) [.neutral (.bvar 0) []])) :=
  etaLongBetaNorm_of_evalRel _
    (.lam fun _ ↦ .lam fun _ ↦
      .app (.lam fun _ ↦ .app (.const _) (.bvar rfl _)) (.bvar rfl _)) rfl

private lemma ex1Subst4_F_norm :
    etaLongBetaNorm (ex1Subst4_wellTyped .F) =
      ex1UnaryAppNorm .a (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel (ex1Subst4_wellTyped .F)
    (.lam fun _ ↦ .app (.const _) (.app (.const _) (.bvar rfl _))) rfl

private lemma ex1Subst4_G_norm :
    etaLongBetaNorm (ex1Subst4_wellTyped .G) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.const .a) [.neutral (.bvar 0) []])) :=
  etaLongBetaNorm_of_evalRel (ex1Subst4_wellTyped .G)
    (.lam fun _ ↦ .lam fun _ ↦ .app (.const _) (.bvar rfl _)) rfl

private lemma ex1Subst5_F_norm :
    etaLongBetaNorm (ex1Subst5_wellTyped .F) =
      ex1UnaryAppNorm .c (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
  etaLongBetaNorm_of_evalRel (ex1Subst5_wellTyped .F)
    (.lam fun _ ↦ .app (.const _) (.app (.const _) (.bvar rfl _))) rfl

private lemma ex1Subst5_G_norm :
    etaLongBetaNorm (ex1Subst5_wellTyped .G) =
      .lam (.base ()) (.lam (.base ()) (.neutral (.const .a) [.neutral (.bvar 0) []])) :=
  etaLongBetaNorm_of_evalRel (ex1Subst5_wellTyped .G)
    (.lam fun _ ↦ .lam fun _ ↦ .app (.const _) (.bvar rfl _)) rfl

/-- `σ₁ ≼_{R, 0.4}^{F, G} σ₄` via `τ = {H ↦ λ x. a(x)}`. -/
theorem ex1_moreGeneral_1_4 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst4 := by
  refine ⟨ex1BindHToA, ex1BindHToA_wellTyped, fun X hX ↦ ?_⟩
  simp only [ex1Vars, Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl
  · refine ⟨hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .F),
      ex1Subst4_wellTyped .F, ?_⟩
    change ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .F)))
      (etaLongBetaNorm (ex1Subst4_wellTyped .F))
    rw [ex1Subst1_F_bindH_norm, ex1Subst4_F_norm, ex1UnaryApp_sim .a .a _ (by simp [ex1Rel])]
    simp only [ex1Rel, ↓reduceIte]
    exact unitInterval.le_one _
  · refine ⟨hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .G),
      ex1Subst4_wellTyped .G, ?_⟩
    change ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .G)))
      (etaLongBetaNorm (ex1Subst4_wellTyped .G))
    rw [ex1Subst1_G_bindH_norm, ex1Subst4_G_norm]
    simp only [normalTermSim_lam_lam, normalTermSim_neutral_neutral, List.length_singleton,
      ↓reduceIte, ex1Rel, List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons,
      foldTNorm_nil, TNorm.one_right]
    exact unitInterval.le_one _

/-- `σ₁ ≼_{R, 0.4}^{F, G} σ₅` via `τ = {H ↦ λ x. a(x)}`. -/
theorem ex1_moreGeneral_1_5 :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst5 := by
  refine ⟨ex1BindHToA, ex1BindHToA_wellTyped, fun X hX ↦ ?_⟩
  simp only [ex1Vars, Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl
  · refine ⟨hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .F),
      ex1Subst5_wellTyped .F, ?_⟩
    change ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .F)))
      (etaLongBetaNorm (ex1Subst5_wellTyped .F))
    rw [ex1Subst1_F_bindH_norm, ex1Subst5_F_norm, ex1UnaryApp_sim .a .c _ (by simp [ex1Rel])]
    rw [← Subtype.coe_le_coe]
    simp only [ex1Rel, coe_ex1Cut, coe_halfUnitInterval]
    norm_num
  · refine ⟨hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .G),
      ex1Subst5_wellTyped .G, ?_⟩
    change ex1Cut ≤ normalTermSim TNorm.godel ex1Rel
      (etaLongBetaNorm (hasType_subst ex1BindHToA_wellTyped (ex1Subst1_wellTyped .G)))
      (etaLongBetaNorm (ex1Subst5_wellTyped .G))
    rw [ex1Subst1_G_bindH_norm, ex1Subst5_G_norm]
    simp only [normalTermSim_lam_lam, normalTermSim_neutral_neutral, List.length_singleton,
      ↓reduceIte, ex1Rel, List.zipWith_cons_cons, List.zipWith_nil_left, foldTNorm_cons,
      foldTNorm_nil, TNorm.one_right]
    exact unitInterval.le_one _

private lemma headAtom_fv_const (c₀ : Ex1Const) :
    (HeadAtom.const c₀ : HeadAtom Ex1Const Ex1Var).fv = ∅ := by
  cases c₀ <;> decide

private lemma headAtom_fv_bvar_zero :
    (HeadAtom.bvar 0 : HeadAtom Ex1Const Ex1Var).fv = ∅ := by
  decide

private lemma headAtom_fv_fvar_H :
    (HeadAtom.fvar .H : HeadAtom Ex1Const Ex1Var).fv = {.H} := by
  decide

private lemma ex1_not_moreGeneral_of_closed_F (σ : Subst Unit Ex1Const Ex1Var)
    (hσ : IsWellTypedSubst ex1Sig σ) (c₀ : Ex1Const)
    (hF_closed : ∀ X, X ∈ (σ .F).fv → False)
    (hF_norm : etaLongBetaNorm (hσ .F) =
      ex1UnaryAppNorm c₀ (.neutral (.const .a) [.neutral (.bvar 0) []])) :
    ¬ MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars σ ex1Subst1 := by
  rintro ⟨τ, -, hF⟩
  obtain ⟨h1, h2, hsim⟩ := hF .F (by simp [ex1Vars])
  have hpos : 0 < normalTermSim TNorm.godel ex1Rel (etaLongBetaNorm h1) (etaLongBetaNorm h2) :=
    lt_of_lt_of_le (Subtype.mk_lt_mk.mpr (by norm_num)) hsim
  have hfv := normalTermSim_pos_fv_eq ex1Rel_isAlphabetFuzzyRel TNorm.godel _ _ hpos
  have hclosed : (σ .F).subst τ = σ .F :=
    (subst_eq_of_eqOn_fv (σ₂ := idSubst) (fun X hX ↦ (hF_closed X hX).elim)).trans
      (subst_id _)
  have hnt1 : etaLongBetaNorm h1 =
      ex1UnaryAppNorm c₀ (.neutral (.const .a) [.neutral (.bvar 0) []]) :=
    (etaLongBetaNorm_congr_term hclosed h1 (hσ .F)).trans hF_norm
  have hnt2 : etaLongBetaNorm h2 =
      ex1UnaryAppNorm .a (.neutral (.fvar .H) [.neutral (.bvar 0) []]) :=
    (etaLongBetaNorm_irrel h2 (ex1Subst1_wellTyped .F)).trans ex1Subst1_F_norm
  rw [hnt1, hnt2] at hfv
  simp [ex1UnaryAppNorm, headAtom_fv_const, headAtom_fv_bvar_zero, headAtom_fv_fvar_H] at hfv

/-- `σ₄` is NOT `(R, 0.4)`-more general than `σ₁` on `V = {F, G}`: `F σ₄` has no free variables,
so `F σ₄ τ` remains closed for every substitution `τ`, whereas `F σ₁` contains free variable `H`. -/
theorem ex1_not_moreGeneral_4_1 :
    ¬ MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst4 ex1Subst1 :=
  ex1_not_moreGeneral_of_closed_F ex1Subst4 ex1Subst4_wellTyped .a
    (fun X hX ↦ by simp [ex1Subst4] at hX) ex1Subst4_F_norm

/-- `σ₅` is NOT `(R, 0.4)`-more general than `σ₁` on `V = {F, G}`: `F σ₅` has no free variables,
so `F σ₅ τ` remains closed for every substitution `τ`, whereas `F σ₁` contains free variable `H`. -/
theorem ex1_not_moreGeneral_5_1 :
    ¬ MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst5 ex1Subst1 :=
  ex1_not_moreGeneral_of_closed_F ex1Subst5 ex1Subst5_wellTyped .c
    (fun X hX ↦ by simp [ex1Subst5] at hX) ex1Subst5_F_norm

/-- `σ₄` is strictly less `(R, 0.4)`-general on `V = {F, G}` than `σ₁`, despite having maximal
unification degree `0.6` (`TR-DK-Fuzzy-hopu.tex`, lines 372–373). -/
theorem ex1_sigma4_strictly_less_general :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst4 ∧
    ¬ MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst4 ex1Subst1 :=
  ⟨ex1_moreGeneral_1_4, ex1_not_moreGeneral_4_1⟩

/-- `σ₅` is strictly less `(R, 0.4)`-general on `V = {F, G}` than `σ₁` (`TR-DK-Fuzzy-hopu.tex`,
line 373). -/
theorem ex1_sigma5_strictly_less_general :
    MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst1 ex1Subst5 ∧
    ¬ MoreGeneral ex1Sig TNorm.godel ex1Rel ex1Cut ex1Vars ex1Subst5 ex1Subst1 :=
  ⟨ex1_moreGeneral_1_5, ex1_not_moreGeneral_5_1⟩

end Example1

end Papers.arxiv_2507_13208
