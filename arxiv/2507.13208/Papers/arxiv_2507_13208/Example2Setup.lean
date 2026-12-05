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
public import Papers.arxiv_2507_13208.Section2Examples

import Mathlib.Tactic

/-!
# Setup and Prefix Traces for Worked Unification Example 2 (Section 3)

This module sets up the signature, similarity relation, equations, substitutions, and `Abs`/`Dec`/
`LF` prefix traces for **Example 2** (`\label{exmp:unif}`, `TR-DK-Fuzzy-hopu.tex`, lines 473–498)
from Dundua and Kutsia (`arXiv:2507.13208v1`).

## Main declarations

- `Ex2Var`, `ex2Sig`, `ex2Sig_hasFreshVars`, `ex2Rel`, `ex2Rel_isSimilarityRel`,
  `ex2Rel_isAlphabetFuzzyRel`: Example 2 signature with fresh variable pool and Gödel similarity
  relation.
- `ex2Eq`, `ex2EqAbs2`, `ex2EqLF`, `ex2EqSecond`, `ex2Subst1`, `ex2Subst2`: initial equation,
  decomposed subequations, and embedded substitutions from Example 1.
- `ex2_abs_trace`, `ex2_abs_dec_trace`, `ex2_varelimsu_aux`, `ex2_lf_prefix_cut`: verified `Abs`,
  `Dec`, and `varelimsu`/`LF` step traces used in `Example2.lean`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3, Example 2 (`\label{exmp:unif}`, lines 473–498): configuration setup and prefix steps.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section LocalHelpers

private lemma patternUnifEq_ext_e2s {B F V : Type*} {sig : Signature B F V}
    {e₁ e₂ : PatternUnifEq sig}
    (hc : e₁.ctx = e₂.ctx) (hl : e₁.lhs = e₂.lhs) (hr : e₁.rhs = e₂.rhs) (ht : e₁.ty = e₂.ty) :
    e₁ = e₂ := by
  cases e₁; cases e₂; dsimp at hc hl hr ht; subst hc hl hr ht; rfl

private lemma projFlexTerm_def_e2s {B : Type*} {V : Type*} (F : Type*) (xs : List ℕ)
    (τs : List (SimpleType B)) (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma posInBoundVars_def_e2s (xs zs : List ℕ) :
    posInBoundVars xs zs = zs.map (fun z ↦ xs.length - 1 - xs.idxOf z) := rfl

private lemma ve1Term_def_e2s {B F V : Type*} (xs : List ℕ) (τs : List (SimpleType B))
    (a : HeadAtom F V) (σs : List (SimpleType B)) (Hs : List V) (hHs_len : Hs.length = σs.length) :
    ve1Term xs τs a σs Hs hHs_len =
      NipkowTerm.lams τs (.rigid (a.liftInLams xs τs)
        (List.ofFn fun k : Fin σs.length ↦
          NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) (List.range τs.length).reverse σs[k.1])) :=
  rfl

private lemma ve1SubEqs_def_e2s {B F V : Type*} {sig : Signature B F V}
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

private lemma ve2Subst_apply_e2s {B F V : Type*} [DecidableEq V]
    (F₀ G₀ : V) (tF tG : NipkowTerm B F V) (X : V) :
    ve2Subst F₀ G₀ tF tG X = if X = F₀ then some tF else if X = G₀ then some tG else none := rfl

private lemma liftInLams_const_e2s {B F V : Type*} (xs : List ℕ) (τs : List (SimpleType B))
    (c : F) :
    (HeadAtom.const c : HeadAtom F V).liftInLams xs τs = .const c := rfl

private lemma unifConfig_init_def_e2s {B F V : Type*} [DecidableEq V] {sig : Signature B F V}
    (eq : PatternUnifEq sig) :
    UnifConfig.init eq = .running [eq] idSubst 1 eq.fv := rfl

private lemma decSubEqs_def_e2s {B F V : Type*} {sig : Signature B F V}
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

private lemma commonBoundVars_def_e2s (xs ys : List ℕ) :
    commonBoundVars xs ys = xs.filter (fun x ↦ x ∈ ys) := rfl

private lemma instIdx_def_e2s (xs : List ℕ) (i : ℕ) :
    NipkowTerm.instIdx xs i =
      if hi : i < xs.length then xs[xs.length - 1 - i]'(by omega) else i - xs.length :=
  rfl

end LocalHelpers

/-! ### Example 2 Signature, Similarity Relation, Equations, and Prefix Traces -/

section Example2Setup

/-- Free variables for Example 2: `F, G, H` from Example 1 plus an infinite fresh variable pool. -/
abbrev Ex2Var := Ex1Var ⊕ (SimpleType Unit × ℕ)

/-- Typed signature for Example 2 extending `ex1Sig` with fresh variables of every simple type. -/
def ex2Sig : Signature Unit Ex1Const Ex2Var where
  constType
    | .f | .g => .base () ⟹ .base () ⟹ .base ()
    | .a | .b | .c => .base () ⟹ .base ()
  varType
    | .inl .F | .inl .H => .base () ⟹ .base ()
    | .inl .G => .base () ⟹ .base () ⟹ .base ()
    | .inr p => p.1

/-- Type of constants `f` and `g` in `ex2Sig`. -/
lemma ex2Sig_constType_fg :
    ex2Sig.constType .f = (.base () ⟹ .base () ⟹ .base ()) ∧
    ex2Sig.constType .g = (.base () ⟹ .base () ⟹ .base ()) :=
  ⟨rfl, rfl⟩

/-- Type of constants `a` and `b` in `ex2Sig`. -/
lemma ex2Sig_constType_ab {c₀ : Ex1Const} (hc : c₀ = .a ∨ c₀ = .b) :
    ex2Sig.constType c₀ = (.base () ⟹ .base ()) := by
  rcases hc with rfl | rfl <;> rfl

/-- Type of `.inl .F` in `ex2Sig`. -/
lemma ex2Sig_varType_inlF : ex2Sig.varType (.inl .F) = (.base () ⟹ .base ()) := by
  unfold ex2Sig; rfl

/-- Type of `.inl .G` in `ex2Sig`. -/
lemma ex2Sig_varType_inlG : ex2Sig.varType (.inl .G) = (.base () ⟹ .base () ⟹ .base ()) := by
  unfold ex2Sig; rfl

/-- Type of `.inl .H` in `ex2Sig`. -/
lemma ex2Sig_varType_inlH : ex2Sig.varType (.inl .H) = (.base () ⟹ .base ()) := by
  unfold ex2Sig; rfl

/-- `ex2Sig` has infinitely many variables of every simple type (`HasFreshVars`). -/
theorem ex2Sig_hasFreshVars : HasFreshVars ex2Sig := fun τ ↦
  Infinite.of_injective (fun n : ℕ ↦ (⟨.inr (τ, n), rfl⟩ : { X : Ex2Var // ex2Sig.varType X = τ }))
    fun _ _ h ↦ by cases h; rfl

/-- Similarity degree `R_A(f, g) = 0.8 = 4/5` in Example 2. -/
noncomputable def ex2SimFG : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩

/-- Similarity degree `R_A(a, b) = 0.6 = 3/5` in Example 2. -/
noncomputable def ex2SimAB : unitInterval := ⟨3 / 5, by norm_num, by norm_num⟩

/-- Cut threshold `μ = 0.4 = 2/5` in Example 2. -/
noncomputable def ex2Cut04 : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩

/-- Cut threshold `μ = 0.7 = 7/10` in Example 2. -/
noncomputable def ex2Cut07 : unitInterval := ⟨7 / 10, by norm_num, by norm_num⟩

/-- Real coercion of `ex2SimFG`. -/
lemma coe_ex2SimFG : (ex2SimFG : ℝ) = 4 / 5 := by unfold ex2SimFG; rfl

/-- Real coercion of `ex2SimAB`. -/
lemma coe_ex2SimAB : (ex2SimAB : ℝ) = 3 / 5 := by unfold ex2SimAB; rfl

/-- Real coercion of `ex2Cut04`. -/
lemma coe_ex2Cut04 : (ex2Cut04 : ℝ) = 2 / 5 := by unfold ex2Cut04; rfl

/-- Real coercion of `ex2Cut07`. -/
lemma coe_ex2Cut07 : (ex2Cut07 : ℝ) = 7 / 10 := by unfold ex2Cut07; rfl

/-- Positivity of `ex2Cut04`. -/
lemma ex2Cut04_pos : 0 < ex2Cut04 :=
  Subtype.mk_lt_mk.mpr (by norm_num [coe_ex2Cut04])

/-- `0.4 ≤ 0.8`. -/
lemma ex2Cut04_le_simFG : ex2Cut04 ≤ ex2SimFG := by
  rw [← Subtype.coe_le_coe, coe_ex2Cut04, coe_ex2SimFG]; norm_num

/-- `0.4 ≤ 0.6`. -/
lemma ex2Cut04_le_simAB : ex2Cut04 ≤ ex2SimAB := by
  rw [← Subtype.coe_le_coe, coe_ex2Cut04, coe_ex2SimAB]; norm_num

/-- `0.7 ≤ 0.8`. -/
lemma ex2Cut07_le_simFG : ex2Cut07 ≤ ex2SimFG := by
  rw [← Subtype.coe_le_coe, coe_ex2Cut07, coe_ex2SimFG]; norm_num

/-- `0.6 < 0.8`. -/
lemma ex2SimAB_lt_simFG : ex2SimAB < ex2SimFG := by
  rw [← Subtype.coe_lt_coe, coe_ex2SimAB, coe_ex2SimFG]; norm_num

/-- `¬ (0.7 ≤ 0.6)`. -/
lemma ex2Cut07_not_le_simAB : ¬ ex2Cut07 ≤ ex2SimAB := by
  rw [← Subtype.coe_le_coe, coe_ex2Cut07, coe_ex2SimAB]; norm_num

/-- `¬ (1 ≤ 0.8)`. -/
lemma one_not_le_simFG : ¬ (1 : unitInterval) ≤ ex2SimFG := by
  rw [← Subtype.coe_le_coe, coe_ex2SimFG]
  change ¬ (1 : ℝ) ≤ 4 / 5
  norm_num

/-- `TNorm.godel 0.8 0.6 = 0.6`. -/
lemma godel_ex2SimFG_ex2SimAB : TNorm.godel ex2SimFG ex2SimAB = ex2SimAB := by
  rw [TNorm.godel_apply]
  ext
  change min (ex2SimFG : ℝ) (ex2SimAB : ℝ) = (ex2SimAB : ℝ)
  simp only [coe_ex2SimFG, coe_ex2SimAB]; norm_num

/-- Alphabet fuzzy relation `R_A` for Example 2 (`R_A(f, g) = 0.8`, `R_A(a, b) = 0.6`,
`R_A(b, c) = R_A(a, c) = 0.5`). -/
noncomputable def ex2Rel : FuzzyRel (HeadAtom Ex1Const Ex2Var)
  | .const .f, .const .g | .const .g, .const .f => ex2SimFG
  | .const .a, .const .b | .const .b, .const .a => ex2SimAB
  | .const .b, .const .c | .const .c, .const .b => halfUnitInterval
  | .const .a, .const .c | .const .c, .const .a => halfUnitInterval
  | h₁, h₂ => if h₁ = h₂ then 1 else 0

/-- `ex2Rel` value on `(a, b)` and `(b, a)`. -/
lemma ex2Rel_ab {c₁ c₂ : Ex1Const} (hc : (c₁ = .a ∧ c₂ = .b) ∨ (c₁ = .b ∧ c₂ = .a)) :
    ex2Rel (.const c₁) (.const c₂) = ex2SimAB := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ex2Rel]

/-- `ex2Rel` value on `(f, g)`. -/
lemma ex2Rel_fg : ex2Rel (.const .f) (.const .g) = ex2SimFG := by
  simp [ex2Rel]

/-- `ex2Rel` is a `TNorm.godel`-similarity relation on head atoms. -/
theorem ex2Rel_isSimilarityRel : IsSimilarityRel TNorm.godel ex2Rel := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h; cases h with
    | bvar _ | fvar _ => simp [ex2Rel]
    | const c₀ => cases c₀ <;> simp [ex2Rel]
  · intro h₁ h₂
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => simp only [ex2Rel]; by_cases h : i = j <;> simp [h, eq_comm]
      | fvar _ | const _ => simp [ex2Rel]
    | fvar X => cases h₂ with
      | fvar Y => simp only [ex2Rel]; by_cases h : X = Y <;> simp [h, eq_comm]
      | bvar _ | const _ => simp [ex2Rel]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [ex2Rel]
      | const c₂ => cases c₁ <;> cases c₂ <;> simp [ex2Rel]
  · intro h₁ h₂ h₃
    rw [TNorm.godel_apply]
    cases h₁ with
    | bvar i => cases h₂ with
      | bvar j => cases h₃ with
        | bvar k =>
          simp only [ex2Rel]
          by_cases hij : i = j
          · subst hij; by_cases hjk : i = k <;> simp [hjk]
          · simp [hij]
        | fvar _ | const _ => simp [ex2Rel]
      | fvar _ | const _ => simp [ex2Rel]
    | fvar X => cases h₂ with
      | fvar Y => cases h₃ with
        | fvar Z =>
          simp only [ex2Rel]
          by_cases hXY : X = Y
          · subst hXY; by_cases hYZ : X = Z <;> simp [hYZ]
          · simp [hXY]
        | bvar _ | const _ => simp [ex2Rel]
      | bvar _ | const _ => simp [ex2Rel]
    | const c₁ => cases h₂ with
      | bvar _ | fvar _ => simp [ex2Rel]
      | const c₂ => cases h₃ with
        | bvar _ | fvar _ => simp [ex2Rel]
        | const c₃ =>
          cases c₁ <;> cases c₂ <;> cases c₃ <;>
            simp only [ex2Rel, HeadAtom.const.injEq, reduceCtorEq, ↓reduceIte,
              min_self, min_le_iff, le_refl, zero_le_one, true_or, or_true] <;>
            (rw [← Subtype.coe_le_coe];
              simp only [coe_ex2SimFG, coe_ex2SimAB, coe_halfUnitInterval];
              norm_num)

/-- `ex2Rel` satisfies all alphabet fuzzy relation conditions for `ex2Sig`. -/
theorem ex2Rel_isAlphabetFuzzyRel : IsAlphabetFuzzyRel ex2Sig ex2Rel where
  bvar_ne i j hij := by simp [ex2Rel, hij]
  fvar_ne X Y hXY := by simp [ex2Rel, hXY]
  const_type c₁ c₂ hty := by
    cases c₁ <;> cases c₂ <;> simp [ex2Sig] at hty <;> simp [ex2Rel]
  bvar_fvar _ _ := by simp [ex2Rel]
  fvar_bvar _ _ := by simp [ex2Rel]
  bvar_const _ _ := by simp [ex2Rel]
  const_bvar _ _ := by simp [ex2Rel]
  fvar_const _ _ := by simp [ex2Rel]
  const_fvar _ _ := by simp [ex2Rel]

private def ex2BodyT : NipkowTerm Unit Ex1Const Ex2Var :=
  .rigid (.const .f) [.flex (.inl .F) [1], .flex (.inl .F) [0]]

private def ex2BodyS : NipkowTerm Unit Ex1Const Ex2Var :=
  .rigid (.const .g)
    [.rigid (.const .a) [.flex (.inl .G) [0, 1]],
     .rigid (.const .b) [.flex (.inl .G) [1, 0]]]

private lemma ex2_F1_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()]
      (.flex (B := Unit) (F := Ex1Const) (.inl .F) [1]) (.base ()) :=
  .flex (τs := [.base ()]) rfl rfl fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl

private lemma ex2_F0_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()]
      (.flex (B := Unit) (F := Ex1Const) (.inl .F) [0]) (.base ()) :=
  .flex (τs := [.base ()]) rfl rfl fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl

private lemma ex2_G01_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()]
      (.flex (B := Unit) (F := Ex1Const) (.inl .G) [0, 1]) (.base ()) :=
  .flex (τs := [.base (), .base ()]) rfl rfl fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl <;> rfl

private lemma ex2_G10_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()]
      (.flex (B := Unit) (F := Ex1Const) (.inl .G) [1, 0]) (.base ()) :=
  .flex (τs := [.base (), .base ()]) rfl rfl fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl <;> rfl

private lemma ex2_aG01_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()]
      (.rigid (.const .a) [.flex (.inl .G) [0, 1]]) (.base ()) :=
  .rigid (τs := [.base ()]) (isRigid_const Ex1Const.a) rfl rfl fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ex2_G01_wt

private lemma ex2_bG10_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()]
      (.rigid (.const .b) [.flex (.inl .G) [1, 0]]) (.base ()) :=
  .rigid (τs := [.base ()]) (isRigid_const Ex1Const.b) rfl rfl fun k hk ↦ by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ex2_G10_wt

private lemma ex2BodyT_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()] ex2BodyT (.base ()) :=
  .rigid (τs := [.base (), .base ()]) (isRigid_const Ex1Const.f) rfl rfl fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
    · exact ex2_F1_wt
    · exact ex2_F0_wt

private lemma ex2BodyS_wt :
    NipkowTerm.WellTyped ex2Sig [.base (), .base ()] ex2BodyS (.base ()) :=
  .rigid (τs := [.base (), .base ()]) (isRigid_const Ex1Const.g) rfl rfl fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
    · exact ex2_aG01_wt
    · exact ex2_bG10_wt

private lemma ex2BodyT_pat : IsNipkowPattern ex2BodyT := by
  simp only [ex2BodyT, isNipkowPattern_rigid, isRigid_const, List.mem_cons, List.not_mem_nil,
    or_false, true_and]
  intro u hu; rcases hu with rfl | rfl <;> rw [isNipkowPattern_flex] <;> decide

private lemma ex2BodyS_pat : IsNipkowPattern ex2BodyS := by
  simp only [ex2BodyS, isNipkowPattern_rigid, isRigid_const, List.mem_cons, List.not_mem_nil,
    or_false, true_and]
  intro u hu; rcases hu with rfl | rfl <;>
    simp only [isNipkowPattern_rigid, isRigid_const, List.mem_singleton, true_and] <;>
    intro v hv <;> subst hv <;> rw [isNipkowPattern_flex] <;> decide

/-- Initial unification equation `λ x. λ y. f(F(x), F(y)) ≃^? λ x. λ y. g(a(G(y, x)), b(G(x, y)))`
for Example 2 (`\label{exmp:unif}`, line 476). -/
def ex2Eq : PatternUnifEq ex2Sig where
  ctx := []
  lhs := .lam (.base ()) (.lam (.base ()) ex2BodyT)
  rhs := .lam (.base ()) (.lam (.base ()) ex2BodyS)
  ty := .base () ⟹ .base () ⟹ .base ()
  lhs_wt := .lam (.lam ex2BodyT_wt)
  rhs_wt := .lam (.lam ex2BodyS_wt)
  lhs_pat := by simp [ex2BodyT_pat]
  rhs_pat := by simp [ex2BodyS_pat]

private def ex2EqAbs1 : PatternUnifEq ex2Sig where
  ctx := [.base ()]
  lhs := .lam (.base ()) ex2BodyT
  rhs := .lam (.base ()) ex2BodyS
  ty := .base () ⟹ .base ()
  lhs_wt := .lam ex2BodyT_wt
  rhs_wt := .lam ex2BodyS_wt
  lhs_pat := by simp [ex2BodyT_pat]
  rhs_pat := by simp [ex2BodyS_pat]

/-- Body equation `f(F(x), F(y)) ≃^? g(a(G(y, x)), b(G(x, y)))` after two `Abs` steps. -/
def ex2EqAbs2 : PatternUnifEq ex2Sig where
  ctx := [.base (), .base ()]
  lhs := ex2BodyT
  rhs := ex2BodyS
  ty := .base ()
  lhs_wt := ex2BodyT_wt
  rhs_wt := ex2BodyS_wt
  lhs_pat := ex2BodyT_pat
  rhs_pat := ex2BodyS_pat

/-- First decomposed subequation `F(x) ≃^? a(G(y, x))` in Example 2. -/
def ex2EqLF : PatternUnifEq ex2Sig where
  ctx := [.base (), .base ()]
  lhs := .flex (.inl .F) [1]
  rhs := .rigid (.const .a) [.flex (.inl .G) [0, 1]]
  ty := .base ()
  lhs_wt := ex2_F1_wt
  rhs_wt := ex2_aG01_wt
  lhs_pat := by rw [isNipkowPattern_flex]; decide
  rhs_pat := by
    simp only [isNipkowPattern_rigid, isRigid_const, List.mem_singleton, true_and]
    intro v hv; subst hv; rw [isNipkowPattern_flex]; decide

/-- Second decomposed subequation `F(y) ≃^? b(G(x, y))` in Example 2. -/
def ex2EqSecond : PatternUnifEq ex2Sig where
  ctx := [.base (), .base ()]
  lhs := .flex (.inl .F) [0]
  rhs := .rigid (.const .b) [.flex (.inl .G) [1, 0]]
  ty := .base ()
  lhs_wt := ex2_F0_wt
  rhs_wt := ex2_bG10_wt
  lhs_pat := by rw [isNipkowPattern_flex]; decide
  rhs_pat := by
    simp only [isNipkowPattern_rigid, isRigid_const, List.mem_singleton, true_and]
    intro v hv; subst hv; rw [isNipkowPattern_flex]; decide

/-- Free variables of `ex2Eq` equal `{.inl .F, .inl .G}`. -/
lemma ex2Eq_fv_eq : ex2Eq.fv = {.inl .F, .inl .G} := by
  unfold ex2Eq ex2BodyT ex2BodyS
  simp only [PatternUnifEq.fv_apply, nipkowTerm_toTerm_fv_lam, nipkowTerm_toTerm_fv_rigid,
    headAtom_fv_const, List.foldr_cons, List.foldr_nil, nipkowTerm_toTerm_fv_flex,
    Finset.empty_union, Finset.union_empty]
  ext X
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

/-- Context of `ex2EqAbs2`. -/
lemma ex2EqAbs2_ctx : ex2EqAbs2.ctx = [.base (), .base ()] := by unfold ex2EqAbs2; rfl
/-- Left-hand side of `ex2EqAbs2`. -/
lemma ex2EqAbs2_lhs :
    ex2EqAbs2.lhs = .rigid (.const .f) [.flex (.inl .F) [1], .flex (.inl .F) [0]] := by
  unfold ex2EqAbs2 ex2BodyT; rfl
/-- Right-hand side of `ex2EqAbs2`. -/
lemma ex2EqAbs2_rhs :
    ex2EqAbs2.rhs = .rigid (.const .g)
      [.rigid (.const .a) [.flex (.inl .G) [0, 1]],
       .rigid (.const .b) [.flex (.inl .G) [1, 0]]] := by
  unfold ex2EqAbs2 ex2BodyS; rfl
/-- Type of `ex2EqAbs2`. -/
lemma ex2EqAbs2_ty : ex2EqAbs2.ty = .base () := by unfold ex2EqAbs2; rfl

/-- Context of `ex2EqLF`. -/
lemma ex2EqLF_ctx : ex2EqLF.ctx = [.base (), .base ()] := by unfold ex2EqLF; rfl
/-- Left-hand side of `ex2EqLF`. -/
lemma ex2EqLF_lhs : ex2EqLF.lhs = .flex (.inl .F) [1] := by unfold ex2EqLF; rfl
/-- Right-hand side of `ex2EqLF`. -/
lemma ex2EqLF_rhs : ex2EqLF.rhs = .rigid (.const .a) [.flex (.inl .G) [0, 1]] := by
  unfold ex2EqLF; rfl
/-- Type of `ex2EqLF`. -/
lemma ex2EqLF_ty : ex2EqLF.ty = .base () := by unfold ex2EqLF; rfl

/-- Context of `ex2EqSecond`. -/
lemma ex2EqSecond_ctx : ex2EqSecond.ctx = [.base (), .base ()] := by unfold ex2EqSecond; rfl
/-- Left-hand side of `ex2EqSecond`. -/
lemma ex2EqSecond_lhs : ex2EqSecond.lhs = .flex (.inl .F) [0] := by unfold ex2EqSecond; rfl
/-- Right-hand side of `ex2EqSecond`. -/
lemma ex2EqSecond_rhs : ex2EqSecond.rhs = .rigid (.const .b) [.flex (.inl .G) [1, 0]] := by
  unfold ex2EqSecond; rfl
/-- Type of `ex2EqSecond`. -/
lemma ex2EqSecond_ty : ex2EqSecond.ty = .base () := by unfold ex2EqSecond; rfl

/-- Embedded version of `ex1Subst1` (`{F ↦ λ x. a(H(x)), G ↦ λ y. λ x. H(x)}`) in `ex2Sig`. -/
def ex2Subst1 (H : Ex2Var) : Subst Unit Ex1Const Ex2Var
  | .inl .F => .lam (.base ()) (.app (.const .a) (.app (.fvar H) (.bvar 0)))
  | .inl .G => .lam (.base ()) (.lam (.base ()) (.app (.fvar H) (.bvar 0)))
  | X => .fvar X

/-- Embedded version of `ex1Subst2` (`{F ↦ λ x. b(H(x)), G ↦ λ y. λ x. H(x)}`) in `ex2Sig`. -/
def ex2Subst2 (H : Ex2Var) : Subst Unit Ex1Const Ex2Var
  | .inl .F => .lam (.base ()) (.app (.const .b) (.app (.fvar H) (.bvar 0)))
  | .inl .G => .lam (.base ()) (.lam (.base ()) (.app (.fvar H) (.bvar 0)))
  | X => .fvar X

/-- Value of `ex2Subst1 H` at `.inl .F`. -/
lemma ex2Subst1_F (H : Ex2Var) :
    ex2Subst1 H (.inl .F) = .lam (.base ()) (.app (.const .a) (.app (.fvar H) (.bvar 0))) := by
  unfold ex2Subst1; rfl

/-- Value of `ex2Subst1 H` at `.inl .G`. -/
lemma ex2Subst1_G (H : Ex2Var) :
    ex2Subst1 H (.inl .G) = .lam (.base ()) (.lam (.base ()) (.app (.fvar H) (.bvar 0))) := by
  unfold ex2Subst1; rfl

/-- Value of `ex2Subst2 H` at `.inl .F`. -/
lemma ex2Subst2_F (H : Ex2Var) :
    ex2Subst2 H (.inl .F) = .lam (.base ()) (.app (.const .b) (.app (.fvar H) (.bvar 0))) := by
  unfold ex2Subst2; rfl

/-- Value of `ex2Subst2 H` at `.inl .G`. -/
lemma ex2Subst2_G (H : Ex2Var) :
    ex2Subst2 H (.inl .G) = .lam (.base ()) (.lam (.base ()) (.app (.fvar H) (.bvar 0))) := by
  unfold ex2Subst2; rfl

/-- `ex2Subst1 H` is well-typed when `H : δ ⟹ δ`. -/
lemma ex2Subst1_wt {H : Ex2Var} (hH : ex2Sig.varType H = (.base () ⟹ .base ())) :
    IsWellTypedSubst ex2Sig (ex2Subst1 H) := fun X ↦ by
  cases X with
  | inr _ => exact .fvar
  | inl x => cases x with
    | F => exact .lam (.app .const (.app (hH ▸ .fvar) (.bvar rfl)))
    | G => exact .lam (.lam (.app (hH ▸ .fvar) (.bvar rfl)))
    | H => exact .fvar

/-- `ex2Subst2 H` is well-typed when `H : δ ⟹ δ`. -/
lemma ex2Subst2_wt {H : Ex2Var} (hH : ex2Sig.varType H = (.base () ⟹ .base ())) :
    IsWellTypedSubst ex2Sig (ex2Subst2 H) := fun X ↦ by
  cases X with
  | inr _ => exact .fvar
  | inl x => cases x with
    | F => exact .lam (.app .const (.app (hH ▸ .fvar) (.bvar rfl)))
    | G => exact .lam (.lam (.app (hH ▸ .fvar) (.bvar rfl)))
    | H => exact .fvar

/-- Two initial `Abs` steps from `UnifConfig.init ex2Eq` to `[ex2EqAbs2]` for any cut `μ`. -/
lemma ex2_abs_trace (μ : unitInterval) :
    Relation.ReflTransGen (StepSU ex2Sig TNorm.godel ex2Rel μ ex2Sig_hasFreshVars)
      (UnifConfig.init ex2Eq)
      (.running [ex2EqAbs2] idSubst 1 {.inl .F, .inl .G}) := by
  have h1 : StepSU ex2Sig TNorm.godel ex2Rel μ ex2Sig_hasFreshVars
      (UnifConfig.init ex2Eq) (.running [ex2EqAbs1] idSubst 1 {.inl .F, .inl .G}) := by
    rw [unifConfig_init_def_e2s, ex2Eq_fv_eq]
    have hs := StepSU.abs (T := TNorm.godel) (R_A := ex2Rel) (μ := μ)
      (hfresh := ex2Sig_hasFreshVars) (eq := ex2Eq) (P := []) (σ := idSubst) (deg := 1)
      (used := {.inl .F, .inl .G}) (τ := .base ()) (τ' := .base () ⟹ .base ())
      (lhs' := .lam (.base ()) ex2BodyT) (rhs' := .lam (.base ()) ex2BodyS)
      rfl rfl rfl (.lam ex2BodyT_wt) (.lam ex2BodyS_wt) (by simp [ex2BodyT_pat])
      (by simp [ex2BodyS_pat])
    have heq1 : PatternUnifEq.mk (.base () :: ex2Eq.ctx) (.lam (.base ()) ex2BodyT)
        (.lam (.base ()) ex2BodyS) (.base () ⟹ .base ()) (.lam ex2BodyT_wt) (.lam ex2BodyS_wt)
        (by simp [ex2BodyT_pat]) (by simp [ex2BodyS_pat]) = ex2EqAbs1 :=
      patternUnifEq_ext_e2s rfl rfl rfl rfl
    rwa [heq1] at hs
  have h2 : StepSU ex2Sig TNorm.godel ex2Rel μ ex2Sig_hasFreshVars
      (.running [ex2EqAbs1] idSubst 1 {.inl .F, .inl .G})
      (.running [ex2EqAbs2] idSubst 1 {.inl .F, .inl .G}) := by
    have hs := StepSU.abs (T := TNorm.godel) (R_A := ex2Rel) (μ := μ)
      (hfresh := ex2Sig_hasFreshVars) (eq := ex2EqAbs1) (P := []) (σ := idSubst) (deg := 1)
      (used := {.inl .F, .inl .G}) (τ := .base ()) (τ' := .base ())
      (lhs' := ex2BodyT) (rhs' := ex2BodyS)
      rfl rfl rfl ex2BodyT_wt ex2BodyS_wt ex2BodyT_pat ex2BodyS_pat
    have heq2 : PatternUnifEq.mk (.base () :: ex2EqAbs1.ctx) ex2BodyT ex2BodyS (.base ())
        ex2BodyT_wt ex2BodyS_wt ex2BodyT_pat ex2BodyS_pat = ex2EqAbs2 :=
      patternUnifEq_ext_e2s rfl rfl rfl rfl
    rw [heq2] at hs
    exact hs
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)

/-- For `μ ≤ 0.8`, `Abs → Abs → Dec(0.8)` reaches `[ex2EqLF, ex2EqSecond]`. -/
lemma ex2_abs_dec_trace {μ : unitInterval} (hμ : μ ≤ ex2SimFG) :
    Relation.ReflTransGen (StepSU ex2Sig TNorm.godel ex2Rel μ ex2Sig_hasFreshVars)
      (UnifConfig.init ex2Eq)
      (.running [ex2EqLF, ex2EqSecond] idSubst ex2SimFG {.inl .F, .inl .G}) := by
  have hμ' : μ ≤ TNorm.godel 1 (ex2Rel (.const .f) (.const .g)) := by
    simpa [ex2Rel] using hμ
  let ts0 : List (NipkowTerm Unit Ex1Const Ex2Var) :=
    [.flex (.inl .F) [1], .flex (.inl .F) [0]]
  let ss0 : List (NipkowTerm Unit Ex1Const Ex2Var) :=
    [.rigid (.const .a) [.flex (.inl .G) [0, 1]],
     .rigid (.const .b) [.flex (.inl .G) [1, 0]]]
  have hts : ∀ (k : ℕ) (hk : k < ts0.length),
      ts0[k].WellTyped ex2Sig ex2EqAbs2.ctx
        (([SimpleType.base (), .base ()] : List (SimpleType Unit))[k]'hk) := by
    intro k hk; rcases (show k = 0 ∨ k = 1 by simp [ts0] at hk; omega) with rfl | rfl
    · exact ex2_F1_wt
    · exact ex2_F0_wt
  have hss : ∀ (k : ℕ) (hk : k < ss0.length),
      ss0[k].WellTyped ex2Sig ex2EqAbs2.ctx
        (([SimpleType.base (), .base ()] : List (SimpleType Unit))[k]'hk) := by
    intro k hk; rcases (show k = 0 ∨ k = 1 by simp [ss0] at hk; omega) with rfl | rfl
    · exact ex2_aG01_wt
    · exact ex2_bG10_wt
  have hts_pat : ∀ u ∈ ts0, IsNipkowPattern u := by
    intro u hu
    simp only [ts0, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> rw [isNipkowPattern_flex] <;> decide
  have hss_pat : ∀ u ∈ ss0, IsNipkowPattern u := by
    intro u hu
    simp only [ss0, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
      simp only [isNipkowPattern_rigid, isRigid_const, List.mem_singleton, true_and] <;>
      intro v hv <;> subst hv <;> rw [isNipkowPattern_flex] <;> decide
  have hdec := StepSU.dec (T := TNorm.godel) (R_A := ex2Rel) (μ := μ)
    (hfresh := ex2Sig_hasFreshVars) (eq := ex2EqAbs2) (P := []) (σ := idSubst) (deg := 1)
    (used := {.inl .F, .inl .G})
    (h₁ := (HeadAtom.const Ex1Const.f : HeadAtom Ex1Const Ex2Var))
    (h₂ := (HeadAtom.const Ex1Const.g : HeadAtom Ex1Const Ex2Var))
    (ts := ts0) (ss := ss0) (σs := [.base (), .base ()]) (δ := ())
    (isRigid_const Ex1Const.f) (isRigid_const Ex1Const.g) rfl rfl rfl rfl rfl
    (by simp [HeadAtom.hasType_const, ex2Sig])
    (by simp [HeadAtom.hasType_const, ex2Sig])
    hμ' hts hss hts_pat hss_pat
  have hlist : decSubEqs ex2EqAbs2.ctx ts0 ss0
      [.base (), .base ()] rfl rfl hts hss hts_pat hss_pat ++ [] = [ex2EqLF, ex2EqSecond] := by
    simp only [decSubEqs_def_e2s, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.val_zero,
      Fin.val_succ, List.append_nil, List.getElem_cons_zero, List.getElem_cons_succ,
      List.cons.injEq, and_true]
    exact ⟨patternUnifEq_ext_e2s rfl rfl rfl rfl, patternUnifEq_ext_e2s rfl rfl rfl rfl⟩
  have hdeg_eq : TNorm.godel 1 (ex2Rel (.const .f) (.const .g)) = ex2SimFG := by
    simp [ex2Rel]
  rw [hlist, hdeg_eq] at hdec
  exact (ex2_abs_trace μ).trans (Relation.ReflTransGen.single hdec)

private lemma ex2_varelimsu_aux
    {c₀ : Ex1Const} (hc₀ : c₀ = .a ∨ c₀ = .b)
    {idxX y₁ y₂ : ℕ} (hidx : idxX = 1 ∨ idxX = 0)
    (hy : y₁ = 0 ∧ y₂ = 1 ∨ y₁ = 1 ∧ y₂ = 0) (hne_idx : idxX = y₂)
    (eq : PatternUnifEq ex2Sig)
    (hxs_eq : eq.lhs = .flex (.inl .F) [idxX])
    (hy_rhs : eq.rhs = .rigid (.const c₀) [.flex (.inl .G) [y₁, y₂]])
    (hctx : eq.ctx = [.base (), .base ()]) (hty : eq.ty = .base ())
    (avoid₀ : Finset Ex2Var) (hG_av : .inl .G ∈ avoid₀) :
    ∃ (H₁ H₂ : Ex2Var),
      H₁ ∉ avoid₀ ∧ H₂ ∉ insert H₁ avoid₀ ∧
      ex2Sig.varType H₂ = (.base () ⟹ .base ()) ∧
      (varelimsu ex2Sig [eq] idPatternSubst avoid₀).1 = [] ∧
      (restrictPatternSubst (insert (.inl .F) eq.rhs.toTerm.fv)
        (varelimsu ex2Sig [eq] idPatternSubst avoid₀).2.1) (.inl .F) =
          some (.lam (.base ()) (.rigid (.const c₀) [.flex H₂ [0]])) ∧
      (restrictPatternSubst (insert (.inl .F) eq.rhs.toTerm.fv)
        (varelimsu ex2Sig [eq] idPatternSubst avoid₀).2.1) (.inl .G) =
          some (NipkowTerm.lams [.base (), .base ()] (.flex H₂ [0])) := by
  have hc₀_ty : ex2Sig.constType c₀ = (.base () ⟹ .base ()) := ex2Sig_constType_ab hc₀
  have hex_ve1 : ∃ s', VarElimStep ex2Sig ([eq], idPatternSubst, avoid₀) s' := by
    let av₁ := avoid₀ ∪ PatternUnifProb.fv [eq]
    let p₁ := ex2Sig_hasFreshVars.freshVar (.base () ⟹ .base ()) av₁
    have hp₁_fresh : p₁.1 ∉ av₁ := p₁.2.1
    have hp₁_ty : ex2Sig.varType p₁.1 = (.base () ⟹ .base ()) := p₁.2.2
    have hidx_wt : eq.ctx[idxX]? = some (.base ()) := by
      rw [hctx]; rcases hidx with rfl | rfl <;> rfl
    have hxs_fn : ∀ (k : ℕ) (hk : k < ([idxX] : List ℕ).length),
        eq.ctx[[idxX][k]]? = some (([SimpleType.base ()] : List (SimpleType Unit))[k]'hk) := by
      intro k hk; have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact hidx_wt
    have hy₁_wt : eq.ctx[y₁]? = some (.base ()) := by
      rw [hctx]; rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hy₂_wt : eq.ctx[y₂]? = some (.base ()) := by
      rw [hctx]; rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have harg_wt : (NipkowTerm.flex (B := Unit) (F := Ex1Const) (.inl .G) [y₁, y₂]).WellTyped
        ex2Sig eq.ctx (.base ()) :=
      .flex (τs := [.base (), .base ()]) rfl rfl fun k hk ↦ by
        rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl <;> assumption
    have hss_wt : ∀ (k : ℕ) (hk : k < ([NipkowTerm.flex (B := Unit) (F := Ex1Const)
        (.inl .G) [y₁, y₂]] : List (NipkowTerm Unit Ex1Const Ex2Var)).length),
        ([NipkowTerm.flex (.inl .G) [y₁, y₂]][k]).WellTyped ex2Sig eq.ctx
          (([SimpleType.base ()] : List (SimpleType Unit))[k]'hk) := by
      intro k hk; have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact harg_wt
    have hss_pat : ∀ u ∈ ([NipkowTerm.flex (B := Unit) (F := Ex1Const) (.inl .G) [y₁, y₂]] :
        List (NipkowTerm Unit Ex1Const Ex2Var)), IsNipkowPattern u := by
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      rw [isNipkowPattern_flex]; rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine ⟨_, VarElimStep.ve1 hxs_eq hy_rhs hty rfl rfl hxs_fn (isRigid_const c₀)
      (by simp [HeadAtom.hasType_const, hc₀_ty]) trivial rfl hss_wt rfl (List.nodup_singleton _)
      (fun H hH ↦ by simp only [List.mem_singleton] at hH; subst hH; exact hp₁_fresh)
      (fun k hk ↦ by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simpa using hp₁_ty)
      (List.nodup_singleton _) hss_pat⟩
  have hstep1_eq := varelimsu_eq ex2Sig [eq] idPatternSubst avoid₀
  cases hdet1 : varelimStepDet ex2Sig ([eq], idPatternSubst, avoid₀) with
  | none => exfalso; exact (varelimStepDet_eq_none_iff _ _).mp hdet1 hex_ve1
  | some p1 =>
    rcases p1 with ⟨⟨Q₁, φ₁, av₁⟩, hstep1⟩
    rw [hdet1] at hstep1_eq; dsimp only at hstep1_eq
    cases hstep1 with
    | abs hl _ _ _ _ _ _ => rw [hxs_eq] at hl; cases hl
    | ve2 _ hr _ _ _ _ _ _ _ _ _ => rw [hy_rhs] at hr; cases hr
    | @ve1 _ _ _ _ F₁ xs₁ τs₁ δ₁ a₁ ss₁ σs₁ Hs hl₁ hr₁ hty₁ hF₁ hlen_xs₁ hxs₁ _ ha₁ _
        hlen_ss₁ hss₁ hHs_len₁ hHs_nodup₁ hHs_fresh₁ hHs_ty₁ hxs_nodup₁ hss_pat₁ =>
      have hF₁_eq : F₁ = .inl .F := by rw [hxs_eq] at hl₁; cases hl₁; rfl
      have hxs₁_eq : xs₁ = [idxX] := by rw [hxs_eq] at hl₁; cases hl₁; rfl
      subst hF₁_eq; subst hxs₁_eq
      have ha₁_eq : a₁ = .const c₀ := by rw [hy_rhs] at hr₁; cases hr₁; rfl
      have hss₁_eq : ss₁ = [.flex (.inl .G) [y₁, y₂]] := by
        rw [hy_rhs] at hr₁; cases hr₁; rfl
      subst ha₁_eq; cases δ₁
      have hτs₁ : τs₁ = [.base ()] := by
        have hF₁' : mkArrow τs₁ (.base ()) = mkArrow [.base ()] (.base ()) := hF₁.symm
        exact mkArrow_inj_of_length_eq (by simpa using hlen_xs₁.symm) hF₁'
      subst hτs₁
      have hσs₁ : σs₁ = [.base ()] := by
        have ha1' : ex2Sig.constType c₀ = mkArrow σs₁ (.base ()) := ha₁
        rw [hc₀_ty] at ha1'
        cases σs₁ with
        | nil => cases ha1'
        | cons s₀ σs' =>
          simp only [mkArrow_cons, SimpleType.arrow.injEq] at ha1'
          rcases ha1' with ⟨rfl, ha1''⟩
          cases σs' with
          | nil => rfl
          | cons _ _ => cases ha1''
      subst hσs₁
      rcases Hs with _ | ⟨H₁, _ | _⟩
      · simp at hHs_len₁
      · have hH₁_av : H₁ ∉ avoid₀ := fun h ↦
          (hHs_fresh₁ H₁ List.mem_cons_self) (Finset.mem_union_left _ h)
        have hH₁_ne_G : H₁ ≠ .inl .G := fun h ↦ hH₁_av (h ▸ hG_av)
        have hH₁_ty : ex2Sig.varType H₁ = (.base () ⟹ .base ()) := by
          simpa using hHs_ty₁ 0 (by simp)
        let Q₁_list :=
          ve1SubEqs eq [idxX] hxs_nodup₁ hlen_xs₁ hxs₁ ss₁ [.base ()]
            hlen_ss₁ hss₁ hss_pat₁ [H₁] hHs_len₁ hHs_ty₁ ++ []
        have hQ₁_len : Q₁_list.length = 1 := by
          simp [Q₁_list, ve1SubEqs_def_e2s, hlen_ss₁]
        obtain ⟨eq₂, hQ₁_eq⟩ : ∃ eq₂, Q₁_list = [eq₂] := by
          rcases hQ : Q₁_list with _ | ⟨e, _ | ⟨_, _⟩⟩
          · simp [hQ] at hQ₁_len
          · exact ⟨e, rfl⟩
          · simp [hQ] at hQ₁_len
        have heq₂_lhs : eq₂.lhs = .flex H₁ [idxX] := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]; simp [ve1SubEqs_def_e2s, NipkowTerm.etaExpandFlex_def]
        have heq₂_rhs : eq₂.rhs = .flex (.inl .G) [y₁, y₂] := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]; simp [ve1SubEqs_def_e2s, hss₁_eq]
        have heq₂_ctx : eq₂.ctx = eq.ctx := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]; simp [ve1SubEqs_def_e2s]
        have heq₂_ty : eq₂.ty = .base () := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]; simp [ve1SubEqs_def_e2s]
        have hcommon_eq : commonBoundVars [idxX] [y₁, y₂] = [idxX] := by
          rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne_idx, commonBoundVars_def_e2s]
        have hposF : posInBoundVars [idxX] [idxX] = [0] := by simp [posInBoundVars_def_e2s]
        have hposG : posInBoundVars [y₁, y₂] [idxX] = [0] := by
          rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne_idx, posInBoundVars_def_e2s]
        have hcommon_sub : ∀ z ∈ commonBoundVars [idxX] [y₁, y₂], z ∈ [idxX] := fun z hz ↦
          (commonBoundVars_mem_iff.mp hz).1
        have hcommon_sub_r : ∀ z ∈ commonBoundVars [idxX] [y₁, y₂], z ∈ [y₁, y₂] := fun z hz ↦
          (commonBoundVars_mem_iff.mp hz).2
        have hidx_eq2 : ∀ (k : ℕ) (hk : k < ([idxX] : List ℕ).length),
            eq₂.ctx[[idxX][k]]? = some (([SimpleType.base ()] : List (SimpleType Unit))[k]'hk) := by
          intro k hk; rw [heq₂_ctx]; exact hxs₁ k hk
        have hy_eq2 : ∀ (k : ℕ) (hk : k < ([y₁, y₂] : List ℕ).length),
            eq₂.ctx[[y₁, y₂][k]]? =
              some (([SimpleType.base (), .base ()] : List (SimpleType Unit))[k]'hk) := by
          intro k hk; rw [heq₂_ctx, hctx]
          rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl <;>
            rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        let av_mid := avoid₀ ∪ PatternUnifProb.fv [eq] ∪ [H₁].toFinset
        let φ_mid := compPatternSubst idPatternSubst
          (singlePatternSubst (.inl .F) (ve1Term [idxX] [.base ()] (.const c₀)
            [.base ()] [H₁] hHs_len₁))
        have hex_ve2 : ∃ s', VarElimStep ex2Sig (Q₁_list, φ_mid, av_mid) s' := by
          rw [hQ₁_eq]
          let av₂ := av_mid ∪ PatternUnifProb.fv [eq₂]
          let zs := commonBoundVars [idxX] [y₁, y₂]
          have hzs_len : zs.length = 1 := by simp [zs, hcommon_eq]
          have hzs_len' : zs.length = ([SimpleType.base ()] : List (SimpleType Unit)).length := by
            simpa using hzs_len
          have hzs_mem : ∀ (k : ℕ) (hk : k < zs.length),
              eq₂.ctx[zs[k]]? = some (([SimpleType.base ()] : List (SimpleType Unit))[k]'(by
                simpa [hzs_len] using hk)) := by
            intro k hk; have hk0 : k = 0 := by omega
            subst hk0
            have hmem := hcommon_sub zs[0] (List.getElem_mem hk)
            rw [List.mem_singleton] at hmem; rw [hmem]; exact hidx_eq2 0 (by simp)
          let p₂ := ex2Sig_hasFreshVars.freshVar (.base () ⟹ .base ()) av₂
          have hp₂_ty : ex2Sig.varType p₂.1 = mkArrow [.base ()] (.base ()) := p₂.2.2
          let tF := projFlexTerm Ex1Const [idxX] [.base ()] p₂.1 zs
          let tG := projFlexTerm Ex1Const [y₁, y₂] [.base (), .base ()] p₂.1 zs
          let ϑ₂ := ve2Subst H₁ (.inl .G) tF tG
          have hwt₂ : IsWellTypedPatternSubst ex2Sig ϑ₂ := by
            intro X u hu; dsimp only [ϑ₂] at hu; rw [ve2Subst_apply_e2s] at hu
            split_ifs at hu with hX₁ hX₂
            · subst hX₁; injection hu with hu; subst hu; rw [hH₁_ty]
              exact projFlexTerm_wellTyped hp₂_ty rfl hidx_eq2 hzs_len' hcommon_sub hzs_mem
            · subst hX₂; injection hu with hu; subst hu
              change NipkowTerm.WellTyped ex2Sig [] tG (mkArrow [.base (), .base ()] (.base ()))
              exact projFlexTerm_wellTyped hp₂_ty rfl hy_eq2 hzs_len' hcommon_sub_r hzs_mem
          have hpat₂ : IsPatternPatternSubst ϑ₂ := by
            intro X u hu; dsimp only [ϑ₂] at hu; rw [ve2Subst_apply_e2s] at hu
            split_ifs at hu with hX₁ hX₂
            · subst hX₁; injection hu with hu; subst hu
              exact projFlexTerm_isNipkowPattern [idxX] [.base ()] p₂.1
                (commonBoundVars_nodup (List.nodup_singleton _)) hcommon_sub
            · subst hX₂; injection hu with hu; subst hu
              exact projFlexTerm_isNipkowPattern [y₁, y₂] [.base (), .base ()] p₂.1
                (commonBoundVars_nodup (List.nodup_singleton _)) hcommon_sub_r
          refine ⟨_, VarElimStep.ve2 (Q := []) (τs := [.base ()]) (σs := [.base (), .base ()])
            heq₂_lhs heq₂_rhs heq₂_ty hH₁_ne_G hH₁_ty rfl rfl rfl p₂.2.1 hwt₂ hpat₂⟩
        have hstep2_eq := varelimsu_eq ex2Sig Q₁_list φ_mid av_mid
        cases hdet2 : varelimStepDet ex2Sig (Q₁_list, φ_mid, av_mid) with
        | none => exfalso; exact (varelimStepDet_eq_none_iff _ _).mp hdet2 hex_ve2
        | some p2 =>
          rcases p2 with ⟨⟨Q₂, φ₂, av₂⟩, hstep2⟩
          rw [hdet2] at hstep2_eq; dsimp only at hstep2_eq; rw [hQ₁_eq] at hstep2
          cases hstep2 with
          | abs hl₂ _ _ _ _ _ _ => rw [heq₂_lhs] at hl₂; cases hl₂
          | ve1 _ hr₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [heq₂_rhs] at hr₂; cases hr₂
          | @ve2 _ _ _ _ F₂ G₂ xs₂ ys₂ τs₂ σs₂ δ₂ H₂ hl₂ hr₂ hty₂ _ hF₂ hlen_xs₂ hG₂ hlen_ys₂
              hH₂_fresh hwt₂ hpat₂ =>
            have hF₂_eq : F₂ = H₁ := by rw [heq₂_lhs] at hl₂; cases hl₂; rfl
            obtain rfl : G₂ = .inl .G := by rw [heq₂_rhs] at hr₂; cases hr₂; rfl
            obtain rfl : xs₂ = [idxX] := by rw [heq₂_lhs] at hl₂; cases hl₂; rfl
            obtain rfl : ys₂ = [y₁, y₂] := by rw [heq₂_rhs] at hr₂; cases hr₂; rfl
            cases δ₂
            rw [hF₂_eq] at hF₂
            have hτs₂ : τs₂ = [.base ()] :=
              mkArrow_inj_of_length_eq (by simpa using hlen_xs₂.symm) (hF₂.symm.trans hH₁_ty)
            subst hτs₂
            have hσs₂ : σs₂ = [.base (), .base ()] :=
              mkArrow_inj_of_length_eq (by simpa using hlen_ys₂.symm) hG₂.symm
            subst hσs₂
            have hH₂_fresh' : H₂ ∉ insert H₁ avoid₀ := fun hmem ↦ hH₂_fresh (by
              rcases Finset.mem_insert.mp hmem with rfl | hmem
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
              · exact Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _ hmem)))
            have hstep3_eq := varelimsu_eq ex2Sig [] (compPatternSubst φ_mid
                (ve2Subst H₁ (.inl .G)
                  (projFlexTerm Ex1Const [idxX] [.base ()] H₂ (commonBoundVars [idxX] [y₁, y₂]))
                  (projFlexTerm Ex1Const [y₁, y₂] [.base (), .base ()] H₂
                    (commonBoundVars [idxX] [y₁, y₂]))))
              (insert H₂ (av_mid ∪ PatternUnifProb.fv [eq₂]))
            have hdet3 : varelimStepDet ex2Sig ([], compPatternSubst φ_mid
                (ve2Subst H₁ (.inl .G)
                  (projFlexTerm Ex1Const [idxX] [.base ()] H₂ (commonBoundVars [idxX] [y₁, y₂]))
                  (projFlexTerm Ex1Const [y₁, y₂] [.base (), .base ()] H₂
                    (commonBoundVars [idxX] [y₁, y₂]))),
                insert H₂ (av_mid ∪ PatternUnifProb.fv [eq₂])) = none :=
              (varelimStepDet_eq_none_iff _ _).mpr fun ⟨_, h⟩ ↦ by cases h
            rw [hdet3] at hstep3_eq; dsimp only at hstep3_eq
            rw [show PatternUnifProb.subst hwt₂ hpat₂ ([] : PatternUnifProb ex2Sig) = [] from rfl]
              at hstep2_eq
            rw [hF₂_eq] at hstep2_eq
            have htot : varelimsu ex2Sig [eq] idPatternSubst avoid₀ =
                ([], compPatternSubst φ_mid (ve2Subst H₁ (.inl .G)
                  (projFlexTerm Ex1Const [idxX] [.base ()] H₂ (commonBoundVars [idxX] [y₁, y₂]))
                  (projFlexTerm Ex1Const [y₁, y₂] [.base (), .base ()] H₂
                    (commonBoundVars [idxX] [y₁, y₂]))),
                  insert H₂ (av_mid ∪ PatternUnifProb.fv [eq₂])) :=
              hstep1_eq.trans (hstep2_eq.trans hstep3_eq)
            have hH₂_ty : ex2Sig.varType H₂ = (.base () ⟹ .base ()) := by
              have hF₂_wt := hwt₂ F₂
                (projFlexTerm Ex1Const [idxX] [.base ()] H₂ (commonBoundVars [idxX] [y₁, y₂]))
                (by rw [ve2Subst_apply_e2s, ite_eq_left rfl])
              rw [hF₂_eq, hH₁_ty] at hF₂_wt
              have hpos_len :
                  (posInBoundVars [idxX] (commonBoundVars [idxX] [y₁, y₂])).length = 1 := by
                simp [hcommon_eq, hposF]
              rw [projFlexTerm_def_e2s] at hF₂_wt
              cases hF₂_wt with
              | lam hbody => cases hbody with
                | @flex _ _ ζs _ _ hH2 hlen_ζ hargs =>
                  have hζ1 : ζs.length = 1 := by rw [← hlen_ζ, hpos_len]
                  rcases List.length_eq_one_iff.mp hζ1 with ⟨ζ₀, rfl⟩
                  have ha0 := hargs 0 (by simp [hpos_len])
                  simp only [hcommon_eq, hposF, List.getElem_cons_zero,
                    List.getElem?_cons_zero, Option.some.injEq] at ha0
                  rw [hH2, mkArrow_cons, mkArrow_nil, ha0]
            have hfv_rhs : eq.rhs.toTerm.fv = {.inl .G} := by
              rw [hy_rhs, NipkowTerm.toTerm_rigid, Term.fv_apps, HeadAtom.toTerm_const]
              simp [Term.fv_const, NipkowTerm.toTerm_flex]
            refine ⟨H₁, H₂, hH₁_av, hH₂_fresh', hH₂_ty, ?_, ?_, ?_⟩
            · rw [htot]
            · rw [htot]
              simp only [restrictPatternSubst_apply, Finset.mem_insert, true_or, ↓reduceIte]
              dsimp only [φ_mid]
              rw [compPatternSubst_apply, compPatternSubst_apply, idPatternSubst_apply,
                singlePatternSubst_apply, ite_eq_left rfl, ve1Term_def_e2s, liftInLams_const_e2s]
              simp only [List.length_singleton, List.range_one, List.reverse_singleton,
                NipkowTerm.lams_cons, NipkowTerm.lams_nil, List.ofFn_succ, List.ofFn_zero,
                Fin.isValue, Fin.val_zero, List.getElem_cons_zero, NipkowTerm.etaExpandFlex_def,
                SimpleType.argTypes_base, List.length_nil, List.range_zero, List.reverse_nil,
                List.append_nil, NipkowTerm.subst_lam, NipkowTerm.subst_rigid, List.map_cons,
                List.map_nil, add_zero, NipkowTerm.subst_flex, ve2Subst_apply_e2s, ↓reduceIte,
                projFlexTerm_def_e2s, hcommon_eq, hposF]
              simp [NipkowTerm.stripLams_succ_lam, instIdx_def_e2s]
            · rw [htot]
              simp only [restrictPatternSubst_apply, hfv_rhs, Finset.mem_insert,
                Finset.mem_singleton, or_true, ↓reduceIte]
              dsimp only [φ_mid]
              rw [compPatternSubst_apply, compPatternSubst_apply, idPatternSubst_apply,
                singlePatternSubst_apply, ite_eq_right (fun h ↦ by cases h),
                ve2Subst_apply_e2s, ite_eq_right hH₁_ne_G.symm, ite_eq_left rfl]
              simp_rw [projFlexTerm_def_e2s]
              rw [hcommon_eq, hposG]
      · simp at hHs_len₁

/-- Generic `LF` step from `[eq₁, eq₂]` (`F(x) ≃^? c₁(G(...))`, `F(y) ≃^? c₂(G(...))`) yielding
`[c₁(H₂(idx_other)) ≃^? c₂(H₂(idx_other))]`. -/
lemma ex2_lf_step_pair
    {μ : unitInterval} {c₁ c₂ : Ex1Const} (hc₁ : c₁ = .a ∨ c₁ = .b)
    {idx₁ idx₂ y₁ y₂ : ℕ} (hidx₁ : idx₁ = 1 ∨ idx₁ = 0)
    (hy : y₁ = 0 ∧ y₂ = 1 ∨ y₁ = 1 ∧ y₂ = 0) (hne_idx : idx₁ = y₂) (hne_idx2 : idx₂ = y₁)
    (eq₁ eq₂ : PatternUnifEq ex2Sig)
    (h₁_lhs : eq₁.lhs = .flex (.inl .F) [idx₁])
    (h₁_rhs : eq₁.rhs = .rigid (.const c₁) [.flex (.inl .G) [y₁, y₂]])
    (h₁_ctx : eq₁.ctx = [.base (), .base ()]) (h₁_ty : eq₁.ty = .base ())
    (h₂_lhs : eq₂.lhs = .flex (.inl .F) [idx₂])
    (h₂_rhs : eq₂.rhs = .rigid (.const c₂) [.flex (.inl .G) [y₂, y₁]]) :
    ∃ (H₂ : Ex2Var) (eq_after : PatternUnifEq ex2Sig)
      (σ₁ : Subst Unit Ex1Const Ex2Var) (used₁ : Finset Ex2Var),
      ex2Sig.varType H₂ = (.base () ⟹ .base ()) ∧
      eq_after.ctx = eq₂.ctx ∧
      eq_after.lhs = .rigid (.const c₁) [.flex H₂ [idx₂]] ∧
      eq_after.rhs = .rigid (.const c₂) [.flex H₂ [idx₂]] ∧
      eq_after.ty = eq₂.ty ∧
      σ₁ (.inl .F) = (NipkowTerm.lam (.base ()) (.rigid (.const c₁) [.flex H₂ [0]])).toTerm ∧
      σ₁ (.inl .G) = (NipkowTerm.lams [.base (), .base ()] (.flex H₂ [0])).toTerm ∧
      StepSU ex2Sig TNorm.godel ex2Rel μ ex2Sig_hasFreshVars
        (.running [eq₁, eq₂] idSubst ex2SimFG {.inl .F, .inl .G})
        (.running [eq_after] σ₁ ex2SimFG used₁) := by
  let avoid₀ : Finset Ex2Var := {.inl .F, .inl .G} ∪ PatternUnifProb.fv [eq₁, eq₂]
  have hG_av : .inl .G ∈ avoid₀ := by simp [avoid₀]
  obtain ⟨_, H₂, _, _, hH₂_ty, hve_nil, hresF, hresG⟩ :=
    ex2_varelimsu_aux hc₁ hidx₁ hy hne_idx eq₁ h₁_lhs h₁_rhs h₁_ctx h₁_ty avoid₀ hG_av
  have hnotmem : .inl .F ∉ eq₁.rhs.toTerm.fv := by
    simp [h₁_rhs, NipkowTerm.toTerm_rigid, NipkowTerm.toTerm_flex]
  have hsub : insert (.inl .F) eq₁.rhs.toTerm.fv ⊆ avoid₀ := by
    intro Z hZ; refine Finset.mem_union_right _ ?_
    simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, h₁_lhs,
      nipkowTerm_toTerm_fv_flex] at hZ ⊢
    exact Finset.mem_union_left _ hZ
  have hspec := varelimsu_spec ex2Sig eq₁ (.inl .F) [idx₁] avoid₀ h₁_lhs hnotmem hsub
  have hstep_lf := StepSU.lf (T := TNorm.godel) (R_A := ex2Rel) (μ := μ)
    (hfresh := ex2Sig_hasFreshVars) (eq := eq₁) (P := [eq₂]) (σ := idSubst)
    (deg := ex2SimFG) (used := {.inl .F, .inl .G}) (F₀ := .inl .F) (xs := [idx₁])
    h₁_lhs hnotmem hve_nil hspec.1 hspec.2.1 rfl
  let eq_after := eq₂.subst hspec.1 hspec.2.1
  have hsub_eq : PatternUnifProb.subst hspec.1 hspec.2.1 [eq₂] = [eq_after] := rfl
  rw [hsub_eq] at hstep_lf
  have heq_lhs : eq_after.lhs = .rigid (.const c₁) [.flex H₂ [idx₂]] := by
    dsimp only [eq_after]; rw [PatternUnifEq.subst_lhs, h₂_lhs, NipkowTerm.subst_flex, hresF]
    simp [NipkowTerm.stripLams_succ_lam, instIdx_def_e2s]
  have heq_rhs : eq_after.rhs = .rigid (.const c₂) [.flex H₂ [idx₂]] := by
    dsimp only [eq_after]; rw [PatternUnifEq.subst_rhs, h₂_rhs, NipkowTerm.subst_rigid,
      List.map_cons, List.map_nil, NipkowTerm.subst_flex, hresG]
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hne_idx2 <;>
      simp [NipkowTerm.lams_cons, NipkowTerm.lams_nil, NipkowTerm.stripLams_succ_lam,
        instIdx_def_e2s]
  refine ⟨H₂, eq_after, compSubst idSubst (restrictPatternSubst (insert (.inl .F)
      eq₁.rhs.toTerm.fv) (varelimsu ex2Sig [eq₁] idPatternSubst avoid₀).2.1).toSubst,
    (varelimsu ex2Sig [eq₁] idPatternSubst
      ({.inl .F, .inl .G} ∪ PatternUnifProb.fv [eq₁, eq₂])).2.2,
    hH₂_ty, rfl, heq_lhs, heq_rhs, rfl, ?_, ?_, hstep_lf⟩
  · simp [PatternSubst.toSubst_apply, hresF]
  · simp [PatternSubst.toSubst_apply, hresG]

/-- Prefix trace `Init ~> Abs ~> Abs ~> Dec(0.8) ~> LF` for Example 2 (`μ ≤ 0.8`). -/
lemma ex2_lf_prefix_cut {μ : unitInterval} (hμ : μ ≤ ex2SimFG) :
    ∃ (H₂ : Ex2Var) (eq_after : PatternUnifEq ex2Sig)
      (σ₁ : Subst Unit Ex1Const Ex2Var) (used₁ : Finset Ex2Var),
      ex2Sig.varType H₂ = (.base () ⟹ .base ()) ∧
      eq_after.ctx = [.base (), .base ()] ∧
      eq_after.lhs = .rigid (.const .a) [.flex H₂ [0]] ∧
      eq_after.rhs = .rigid (.const .b) [.flex H₂ [0]] ∧
      eq_after.ty = .base () ∧
      σ₁ (.inl .F) = (NipkowTerm.lam (.base ()) (.rigid (.const .a) [.flex H₂ [0]])).toTerm ∧
      σ₁ (.inl .G) = (NipkowTerm.lams [.base (), .base ()] (.flex H₂ [0])).toTerm ∧
      Relation.ReflTransGen (StepSU ex2Sig TNorm.godel ex2Rel μ ex2Sig_hasFreshVars)
        (UnifConfig.init ex2Eq) (.running [eq_after] σ₁ ex2SimFG used₁) := by
  obtain ⟨H₂, eq_after, σ₁, used₁, hH₂_ty, hctx, hlhs, hrhs, hty, hF₁, hG₁, hstep_lf⟩ :=
    ex2_lf_step_pair (μ := μ) (Or.inl rfl) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) rfl rfl
      ex2EqLF ex2EqSecond rfl rfl rfl rfl rfl rfl
  exact ⟨H₂, eq_after, σ₁, used₁, hH₂_ty, hctx, hlhs, hrhs, hty, hF₁, hG₁,
    (ex2_abs_dec_trace hμ).tail hstep_lf⟩

end Example2Setup

end Papers.arxiv_2507_13208
