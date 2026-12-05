module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "On the Formal
   Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple
   Substitutions", arXiv:2510.12300, https://arxiv.org/abs/2510.12300, DOI:
   https://doi.org/10.4204/EPTCS.431.2. Original paper copyright (c) 2025 Sebastián Urciuoli,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12300.Typing

/-!
# Closure Under Substitution, Standard Pure Type Systems, and Calculus of Constructions

This module formalizes well-typed multiple substitutions, closure of typing judgments under
simultaneous and unary substitution (cut), the standard finitary Pure Type System presentation and
its soundness and completeness with respect to the infinitary presentation from `arXiv:2510.12300`
(Sections 4.4 and 4.5), together with concrete intended-domain instantiations on Barendregt's
Calculus of Constructions ($\lambda C$) over `String` variable names, proved unconditionally in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12300.TypedSub`, `Papers.arxiv_2510_12300.subRen`,
  `Papers.arxiv_2510_12300.closureSub`: well-typed multiple substitutions `σ : Γ ⇀ Δ`, extension
  along fresh variable renaming, and closure of typing derivations under simultaneous substitution.
* `Papers.arxiv_2510_12300.subCxt`, `Papers.arxiv_2510_12300.subUnary`,
  `Papers.arxiv_2510_12300.cut`: pointwise substitution on typing contexts, well-typedness of
  unary substitution into `subCxt Γ idSub`, and the cut (unary substitution) theorem.
* `Papers.arxiv_2510_12300.WfCxtStd`, `Papers.arxiv_2510_12300.HasTypeStd`: standard finitary
  mutually inductive Pure Type System judgments without cofinite premises or the auxiliary
  application well-sortedness premise.
* `Papers.arxiv_2510_12300.HasTypeStdLiteralFig3`,
  `Papers.arxiv_2510_12300.not_hasTypeStdLiteralFig3`,
  `Papers.arxiv_2510_12300.not_ptsSound_literal_fig3_typo`: literal model and counterexample
  recording the omitted turnstile subscripts in Figure 3.
* `Papers.arxiv_2510_12300.ptsSoundCxt`, `Papers.arxiv_2510_12300.ptsSound`,
  `Papers.arxiv_2510_12300.unaryRen`, `Papers.arxiv_2510_12300.ptsCompleteCxt`,
  `Papers.arxiv_2510_12300.ptsComplete`, `Papers.arxiv_2510_12300.wfCxt_iff_wfCxtStd`,
  `Papers.arxiv_2510_12300.hasType_iff_hasTypeStd`: soundness, unary renaming, completeness, and
  extensional equivalence between the infinitary and finitary Pure Type Systems.
* `Papers.arxiv_2510_12300.CCSort`, `Papers.arxiv_2510_12300.ccAxiom`,
  `Papers.arxiv_2510_12300.ccRule`, `Papers.arxiv_2510_12300.ccPolyId`,
  `Papers.arxiv_2510_12300.ccPolyIdTy`, `Papers.arxiv_2510_12300.hasTypeStd_ccPolyId`,
  `Papers.arxiv_2510_12300.hasType_ccPolyId`, `Papers.arxiv_2510_12300.ccBaseCxt`,
  `Papers.arxiv_2510_12300.hasType_ccPolyId_applied`,
  `Papers.arxiv_2510_12300.betaReds_ccPolyId_applied`,
  `Papers.arxiv_2510_12300.typedSub_ccBenchSub`, `Papers.arxiv_2510_12300.not_hasType_cc_box`:
  concrete instantiation of Barendregt's Calculus of Constructions over `String` variable names.

## Source correspondence

* Section 4.4, closure under substitution:
  - `TypedSub` (`σ ∶ Γ ⇀ Δ`),
  - `\label{lemma:renaming}`: `subRen`,
  - `\label{lemma:substitution}`: `closureSub`,
  - `subCxt` (`_∙∙_`),
  - `\label{lemma:unary}`: `subUnary`,
  - `cut`.
* Section 4.5 and `\label{fig:standardSystem}` (Figure 3), standard finitary Pure Type System:
  - `WfCxtStd`, `HasTypeStd`, `HasTypeStdLiteralFig3`, `not_hasTypeStdLiteralFig3`,
    `not_ptsSound_literal_fig3_typo`,
  - `ptsSoundCxt`, `ptsSound`,
  - `\label{lemma:unaryRen}`: `unaryRen`,
  - `ptsCompleteCxt`, `ptsComplete`, `wfCxt_iff_wfCxtStd`, `hasType_iff_hasTypeStd`.
* Section 1 (`String` variable names) and Section 3 (Pure Type System instances): `CCSort`,
  `ccAxiom`, `ccRule`, `ccPolyId`, `ccPolyIdTy`, `hasTypeStd_ccPolyId`, `hasType_ccPolyId`,
  `ccBaseCxt`, `wfCxt_ccBaseCxt`, `hasType_ccPolyId_applied`, `betaReds_ccPolyId_applied`,
  `ccBenchSub`, `typedSub_ccBenchSub`, `hasType_ccBenchSub_applied`, `not_hasType_cc_box`.

## Formalization Notes

* In `arXiv:2510.12300` (`main.tex`, lines 996, 1008, 1027, and
  1034–1038, Figure 3), the displayed inference rules `cons`, `sort`,
  `var`, and `conv` omit the subscript `s` on the typing turnstile (printing `⊢` rather than `⊢ₛ`),
  whereas `prod`, `abs`, and `app` print `⊢ₛ`. Taken literally so that `⊢ₛ` is generated solely by
  the rules whose printed conclusions carry `⊢ₛ`, the resulting inductive predicate
  `HasTypeStdLiteralFig3` has no base constructors (`not_hasTypeStdLiteralFig3`) and soundness fails
  (`not_ptsSound_literal_fig3_typo`). `WfCxtStd` and `HasTypeStd` formalize the intended mutually
  inductive finitary system in which all typing premises and conclusions refer to `⊢ₛ`.
-/

@[expose] public section

namespace Papers.arxiv_2510_12300

/-! ### Well-typed multiple substitutions and closure under substitution -/

/-- Well-typed multiple substitution `σ : Γ ⇀ Δ` mapping every declaration `(x, D) ∈ Γ` to a term
`σ x` of substituted type `sub D σ` in `Δ`. -/
def TypedSub {C V : Type*} [VarSupply V] (A : C → C → Prop) (R : C → C → C → Prop)
    (σ : Sub C V) (Γ Δ : Cxt C V) : Prop :=
  ∀ {x : V} {D : Term C V}, (x, D) ∈ Γ → HasType A R Δ (σ x) (sub D σ)

/-- Definitional unfolding of `TypedSub`. -/
lemma typedSub_def {C V : Type*} [VarSupply V] (A : C → C → Prop) (R : C → C → C → Prop)
    (σ : Sub C V) (Γ Δ : Cxt C V) :
    TypedSub A R σ Γ Δ =
      (∀ {x : V} {D : Term C V}, (x, D) ∈ Γ → HasType A R Δ (σ x) (sub D σ)) := rfl

/-- Pointwise membership characterization of `TypedSub`. -/
@[simp, grind =]
lemma typedSub_iff {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {σ : Sub C V} {Γ Δ : Cxt C V} :
    TypedSub A R σ Γ Δ ↔
      ∀ {x : V} {D : Term C V}, (x, D) ∈ Γ → HasType A R Δ (σ x) (sub D σ) := Iff.rfl

/-- Every substitution is vacuously well-typed out of the empty context. -/
lemma typedSub_nil {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    (σ : Sub C V) (Δ : Cxt C V) : TypedSub A R σ [] Δ := by
  intro _ _ hmem
  cases hmem

/-- Weakening the target context of a well-typed multiple substitution along context inclusion. -/
lemma TypedSub.thinning {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {σ : Sub C V} {Γ Δ Δ' : Cxt C V}
    (hsub : Δ ⊆ Δ') (hΔ' : WfCxt A R Δ') (hσ : TypedSub A R σ Γ Δ) :
    TypedSub A R σ Γ Δ' := by
  intro _ _ hmem
  exact Papers.arxiv_2510_12300.thinning hsub hΔ' (typedSub_iff.mp hσ hmem)

/-- Extending a well-typed substitution `σ : Γ ⇀ Δ` by mapping a fresh variable `x ∉ dom Γ` to a
fresh variable `.var y` with `y ∉ dom Δ` yields a well-typed substitution from `(x, D) :: Γ` to
`(y, sub D σ) :: Δ`. -/
theorem subRen {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {x y : V} {s : C} {D : Term C V} {σ : Sub C V}
    (hx : x ∉ dom Γ) (hy : y ∉ dom Δ)
    (hD : HasType A R Γ D (.const s))
    (hDσ : HasType A R Δ (sub D σ) (.const s))
    (hσ : TypedSub A R σ Γ Δ) :
    TypedSub A R (updSub σ x (.var y)) ((x, D) :: Γ) ((y, sub D σ) :: Δ) := by
  have hΓ : WfCxt A R Γ := validCxt hD
  have hΔy : WfCxt A R ((y, sub D σ) :: Δ) := .cons (validCxt hDσ) hDσ hy
  rw [typedSub_iff]
  intro z E hmem
  rcases List.mem_cons.mp hmem with heq | htail
  · cases heq
    rw [updSub_self, updFresh (freshAsg_left hx hD)]
    exact .var hΔy (List.Mem.head _)
  · have hxz : x ≠ z := fun h ↦ hx (h ▸ mem_dom_of_mem htail)
    have hxE : FreshFor x E := freshCxt hΓ hx htail
    rw [updSub_of_ne hxz, updFresh hxE]
    exact thinning_cons hΔy (typedSub_iff.mp hσ htail)

private lemma closureSub_binder {C V : Type*} [VarSupply V]
    {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {x y z : V} {s₁ : C} {D M B : Term C V} {σ : Sub C V}
    (hD : HasType A R Γ D (.const s₁))
    (hDσ : HasType A R Δ (sub D σ) (.const s₁))
    (hσ : TypedSub A R σ Γ Δ)
    (hz : z ∉ dom Δ)
    (ih : ∀ w, w ∉ dom Γ →
      ∀ {Δ' : Cxt C V} {τ : Sub C V},
        TypedSub A R τ ((w, D) :: Γ) Δ' → WfCxt A R Δ' →
        HasType A R Δ' (sub (unarySub M x (.var w)) τ) (sub (unarySub B y (.var w)) τ)) :
    HasType A R ((z, sub D σ) :: Δ)
      (unarySub (sub M (updSub σ x (.var (chiRes (σ, delVar (fv M) x)))))
        (chiRes (σ, delVar (fv M) x)) (.var z))
      (unarySub (sub B (updSub σ y (.var (chiRes (σ, delVar (fv B) y)))))
        (chiRes (σ, delVar (fv B) y)) (.var z)) := by
  let w := chiVar (dom Γ ++ (delVar (fv M) x ++ delVar (fv B) y))
  obtain ⟨hwΓ, hwMB⟩ := appNotIn.mp (Xpfresh (dom Γ ++ (delVar (fv M) x ++ delVar (fv B) y)))
  obtain ⟨hwM, hwB⟩ := appNotIn.mp hwMB
  have hσw : TypedSub A R (updSub σ w (.var z)) ((w, D) :: Γ) ((z, sub D σ) :: Δ) :=
    subRen hwΓ hz hD hDσ hσ
  have hΔz : WfCxt A R ((z, sub D σ) :: Δ) := .cons (validCxt hDσ) hDσ hz
  have hstep : HasType A R ((z, sub D σ) :: Δ)
      (sub M (updSub σ x (.var z))) (sub B (updSub σ y (.var z))) := by
    have hraw := ih w hwΓ hσw hΔz
    rwa [← composRenUpd hwM, ← composRenUpd hwB] at hraw
  have hαM : AlphaConv (sub M (updSub σ x (.var z)))
      (unarySub (sub M (updSub σ x (.var (chiRes (σ, delVar (fv M) x)))))
        (chiRes (σ, delVar (fv M) x)) (.var z)) :=
    alphaConv_symm (composRenUnary (Xfresh σ (delVar (fv M) x)))
  have hαB : AlphaConv (sub B (updSub σ y (.var z)))
      (unarySub (sub B (updSub σ y (.var (chiRes (σ, delVar (fv B) y)))))
        (chiRes (σ, delVar (fv B) y)) (.var z)) :=
    alphaConv_symm (composRenUnary (Xfresh σ (delVar (fv B) y)))
  exact closAlphaBoth (alphaConvCxt_refl _) hαM hαB hstep

/-- Closure of typing derivations under well-typed multiple substitutions: whenever `σ : Γ ⇀ Δ`,
`Δ` is well-formed, and `Γ ⊢ M : D`, it follows that `Δ ⊢ sub M σ : sub D σ`. -/
theorem closureSub {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {M D : Term C V} {σ : Sub C V}
    (hσ : TypedSub A R σ Γ Δ) (hΔ : WfCxt A R Δ) (h : HasType A R Γ M D) :
    HasType A R Δ (sub M σ) (sub D σ) := by
  revert Δ σ hσ hΔ
  refine
    @HasType.rec C V _ A R
      (fun _ _ ↦ True)
      (fun Γ M D _ ↦ ∀ {Δ : Cxt C V} {σ : Sub C V},
        TypedSub A R σ Γ Δ → WfCxt A R Δ → HasType A R Δ (sub M σ) (sub D σ))
      trivial
      (fun _ _ _ _ _ ↦ trivial)
      (fun _ hA _ _ _ _ hΔ ↦ .sort hΔ hA)
      ?_
      (fun _ hmem _ _ _ hσ _ ↦ typedSub_iff.mp hσ hmem)
      ?_
      ?_
      ?_
      Γ M D h
  · intro Γ₀ x D₀ B s₁ s₂ s₃ hD _ hR ihD ihB Δ σ hσ hΔ
    have hDσ : HasType A R Δ (sub D₀ σ) (.const s₁) := ihD hσ hΔ
    rw [sub_pi, sub_const]
    exact .prod hDσ (fun z hz ↦ closureSub_binder (B := .const s₂) (y := x) hD hDσ hσ hz ihB) hR
  · intro Γ₀ x y D₀ M₀ B s₁ s₂ s₃ hD _ _ hR ihD ihB ihM Δ σ hσ hΔ
    have hDσ : HasType A R Δ (sub D₀ σ) (.const s₁) := ihD hσ hΔ
    rw [sub_lam, sub_pi]
    exact .abs hDσ
      (fun z hz ↦ closureSub_binder (B := .const s₂) (y := y) hD hDσ hσ hz ihB)
      (fun z hz ↦ closureSub_binder hD hDσ hσ hz ihM)
      hR
  · intro _ x M₀ N₀ D₀ B s _ _ _ ihM ihN ihBN Δ σ hσ hΔ
    have hMσ := ihM hσ hΔ
    rw [sub_pi] at hMσ
    have hNσ := ihN hσ hΔ
    have hBNσ : HasType A R Δ (sub (unarySub B x N₀) σ) (.const s) := ihBN hσ hΔ
    have hα : AlphaConv
        (unarySub (sub B (updSub σ x (.var (chiRes (σ, delVar (fv B) x)))))
          (chiRes (σ, delVar (fv B) x)) (sub N₀ σ))
        (sub (unarySub B x N₀) σ) := by
      rw [← subDistribUpd]
      exact composRenUnary (Xfresh σ (delVar (fv B) x))
    have hBN_ren : HasType A R Δ
        (unarySub (sub B (updSub σ x (.var (chiRes (σ, delVar (fv B) x)))))
          (chiRes (σ, delVar (fv B) x)) (sub N₀ σ))
        (.const s) :=
      closAlphaAsg (alphaConvCxt_refl Δ) (alphaConv_symm hα) hBNσ
    rw [sub_app]
    exact closAlphaPr (alphaConvCxt_refl Δ) hα (.app hMσ hNσ hBN_ren)
  · intro _ M₀ D₀ B s _ hconv _ ihM ihB Δ σ hσ hΔ
    exact .conv (ihM hσ hΔ) (compatConvSub hconv) (ihB hσ hΔ)

/-- Closure of the well-sortedness judgment `IsType` under well-typed multiple substitutions. -/
lemma IsType.closureSub {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {D : Term C V} {σ : Sub C V}
    (hσ : TypedSub A R σ Γ Δ) (hΔ : WfCxt A R Δ) (hD : IsType A R Γ D) :
    IsType A R Δ (sub D σ) := by
  obtain ⟨s, hs⟩ := isType_iff.mp hD
  exact isType_iff.mpr ⟨s, Papers.arxiv_2510_12300.closureSub hσ hΔ hs⟩

/-! ### Context substitution, unary substitution, and cut -/

/-- Pointwise application of a multiple substitution `σ` to the declared types in a typing context
`Γ`, preserving the declared variable names. -/
def subCxt {C V : Type*} [VarSupply V] (Γ : Cxt C V) (σ : Sub C V) : Cxt C V :=
  Γ.map (fun p ↦ (p.1, sub p.2 σ))

/-- Definitional unfolding of `subCxt`. -/
lemma subCxt_def {C V : Type*} [VarSupply V] (Γ : Cxt C V) (σ : Sub C V) :
    subCxt Γ σ = Γ.map (fun p ↦ (p.1, sub p.2 σ)) := rfl

/-- Applying any substitution to the empty context yields the empty context. -/
@[simp, grind =]
lemma subCxt_nil {C V : Type*} [VarSupply V] (σ : Sub C V) :
    subCxt ([] : Cxt C V) σ = [] := rfl

/-- Pointwise unfolding of `subCxt` on a context extension `(x, D) :: Γ`. -/
@[simp, grind =]
lemma subCxt_cons {C V : Type*} [VarSupply V] (x : V) (D : Term C V) (Γ : Cxt C V)
    (σ : Sub C V) :
    subCxt ((x, D) :: Γ) σ = (x, sub D σ) :: subCxt Γ σ := rfl

/-- Pointwise context substitution preserves the list of declared variable names. -/
lemma dom_subCxt {C V : Type*} [VarSupply V] (Γ : Cxt C V) (σ : Sub C V) :
    dom (subCxt Γ σ) = dom Γ := by
  induction Γ with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨x, D⟩
    simp [ih]

/-- Any declaration `(x, D) ∈ Γ` maps to `(x, sub D σ) ∈ subCxt Γ σ`. -/
lemma mem_subCxt_of_mem {C V : Type*} [VarSupply V] {Γ : Cxt C V} {x : V} {D : Term C V}
    (σ : Sub C V) (h : (x, D) ∈ Γ) : (x, sub D σ) ∈ subCxt Γ σ := by
  induction Γ with
  | nil => cases h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with heq | htail
    · subst heq
      exact List.Mem.head _
    · exact List.mem_cons_of_mem _ (ih htail)

/-- Every context `Γ` is pointwise $\alpha$-convertible to its identity-substituted image
`subCxt Γ idSub`. -/
lemma alphaConvCxt_subCxt_idSub {C V : Type*} [VarSupply V] (Γ : Cxt C V) :
    AlphaConvCxt Γ (subCxt Γ idSub) := by
  induction Γ with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (alphaConv_sub_idSub hd.2) ih

/-- In any well-formed context `Γ`, the identity substitution is well-typed from `Γ` into
`subCxt Γ idSub`. -/
lemma typedSub_idSub_subCxt {C V : Type*} [VarSupply V]
    {A : C → C → Prop} {R : C → C → C → Prop} {Γ : Cxt C V} (hΓ : WfCxt A R Γ) :
    TypedSub A R idSub Γ (subCxt Γ idSub) := by
  have hΓι : WfCxt A R (subCxt Γ idSub) := closAlphaCxt (alphaConvCxt_subCxt_idSub Γ) hΓ
  rw [typedSub_iff]
  intro x D hmem
  rw [idSub_apply]
  exact .var hΓι (mem_subCxt_of_mem idSub hmem)

/-- Updating `idSub` at `x ∉ dom Γ` with a term `N` of type `sub D idSub` in `subCxt Γ idSub`
produces a well-typed substitution `(updSub idSub x N) : ((x, D) :: Γ) ⇀ subCxt Γ idSub`. -/
theorem subUnary {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {x : V} {Γ : Cxt C V} {N D : Term C V}
    (hx : x ∉ dom Γ) (hD : IsType A R Γ D)
    (hN : HasType A R (subCxt Γ idSub) N (sub D idSub)) :
    TypedSub A R (updSub idSub x N) ((x, D) :: Γ) (subCxt Γ idSub) := by
  obtain ⟨s, hDs⟩ := isType_iff.mp hD
  have hΓ : WfCxt A R Γ := validCxt hDs
  have hΓι : WfCxt A R (subCxt Γ idSub) := validCxt hN
  rw [typedSub_iff]
  intro z E hmem
  rcases List.mem_cons.mp hmem with heq | htail
  · cases heq
    rw [updSub_self, updFresh (freshAsg_left hx hDs)]
    exact hN
  · have hxz : x ≠ z := fun h ↦ hx (h ▸ mem_dom_of_mem htail)
    have hxE : FreshFor x E := freshCxt hΓ hx htail
    rw [updSub_of_ne hxz, idSub_apply, updFresh hxE]
    exact .var hΓι (mem_subCxt_of_mem idSub htail)

/-- Variant of `subUnary` under the weaker syntactic-validity hypothesis
`∃ s, D = .const s ∨ HasType A R Γ D (.const s)` produced by `syntacticValidity`. -/
theorem subUnary_of_validType {C V : Type*} [VarSupply V]
    {A : C → C → Prop} {R : C → C → C → Prop}
    {x : V} {Γ : Cxt C V} {N D : Term C V}
    (hx : x ∉ dom Γ) (hD : ∃ s, D = .const s ∨ HasType A R Γ D (.const s))
    (hN : HasType A R (subCxt Γ idSub) N (sub D idSub)) :
    TypedSub A R (updSub idSub x N) ((x, D) :: Γ) (subCxt Γ idSub) := by
  have hΓι : WfCxt A R (subCxt Γ idSub) := validCxt hN
  have hΓ : WfCxt A R Γ := closAlphaCxt (alphaConvCxt_symm (alphaConvCxt_subCxt_idSub Γ)) hΓι
  rw [typedSub_iff]
  intro z E hmem
  rcases List.mem_cons.mp hmem with heq | htail
  · cases heq
    have hxD : FreshFor x D := by
      obtain ⟨s, rfl | hDs⟩ := hD
      · exact freshFor_const x s
      · exact freshAsg_left hx hDs
    rw [updSub_self, updFresh hxD]
    exact hN
  · have hxz : x ≠ z := fun h ↦ hx (h ▸ mem_dom_of_mem htail)
    have hxE : FreshFor x E := freshCxt hΓ hx htail
    rw [updSub_of_ne hxz, idSub_apply, updFresh hxE]
    exact .var hΓι (mem_subCxt_of_mem idSub htail)

/-- Cut (unary substitution) theorem: if `((x, D) :: Γ) ⊢ M : B` and `Γ ⊢ N : D`, then
`Γ ⊢ unarySub M x N : unarySub B x N`. -/
theorem cut {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M N D B : Term C V} {x : V}
    (hM : HasType A R ((x, D) :: Γ) M B) (hN : HasType A R Γ N D) :
    HasType A R Γ (unarySub M x N) (unarySub B x N) := by
  obtain ⟨hΓ, hD, hx⟩ := wfCxt_cons_inv (validCxt hM)
  have hαΓ : AlphaConvCxt Γ (subCxt Γ idSub) := alphaConvCxt_subCxt_idSub Γ
  have hNι : HasType A R (subCxt Γ idSub) N (sub D idSub) :=
    closAlphaBoth hαΓ (alphaConv_refl N) (alphaConv_sub_idSub D) hN
  have hσ : TypedSub A R (updSub idSub x N) ((x, D) :: Γ) (subCxt Γ idSub) :=
    subUnary hx hD hNι
  have hΓι : WfCxt A R (subCxt Γ idSub) := closAlphaCxt hαΓ hΓ
  have hsub : HasType A R (subCxt Γ idSub) (unarySub M x N) (unarySub B x N) := by
    rw [unarySub_def, unarySub_def]
    exact closureSub hσ hΓι hM
  exact closAlphaAsg (alphaConvCxt_symm hαΓ) (alphaConv_refl _) hsub

/-- Unary substitution (cut) for the well-sortedness judgment `IsType`. -/
lemma IsType.cut {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {N D B : Term C V} {x : V}
    (hB : IsType A R ((x, D) :: Γ) B) (hN : HasType A R Γ N D) :
    IsType A R Γ (unarySub B x N) := by
  obtain ⟨s, hs⟩ := isType_iff.mp hB
  exact isType_iff.mpr ⟨s, Papers.arxiv_2510_12300.cut hs hN⟩

/-! ### Standard finitary Pure Type Systems, soundness, and completeness -/

section
universe u v

mutual
/-- Context well-formedness judgment `Γ okₛ` in the standard finitary Pure Type System
parameterized by sort axiom relation `A` and product-formation rule relation `R`. -/
inductive WfCxtStd {C : Type u} {V : Type v} [VarSupply V] (A : C → C → Prop)
    (R : C → C → C → Prop) : Cxt C V → Prop where
  /-- The empty context is well-formed in the finitary presentation. -/
  | nil : WfCxtStd A R []
  /-- Extending a well-formed context `Γ` with a fresh variable `x ∉ dom Γ` of well-sorted type `D`
  preserves finitary context well-formedness. -/
  | cons {Γ : Cxt C V} {x : V} {D : Term C V} {s : C} :
      WfCxtStd A R Γ → HasTypeStd A R Γ D (.const s) → x ∉ dom Γ → WfCxtStd A R ((x, D) :: Γ)

/-- Typing judgment `Γ ⊢ₛ M : D` in the standard finitary Pure Type System parameterized by sort
axiom relation `A` and product-formation rule relation `R`. -/
inductive HasTypeStd {C : Type u} {V : Type v} [VarSupply V] (A : C → C → Prop)
    (R : C → C → C → Prop) : Cxt C V → Term C V → Term C V → Prop where
  /-- Sort axiom rule assigning `.const s₂` to `.const s₁` when `A s₁ s₂` holds in a well-formed
  finitary context. -/
  | sort {Γ : Cxt C V} {s₁ s₂ : C} :
      WfCxtStd A R Γ → A s₁ s₂ → HasTypeStd A R Γ (.const s₁) (.const s₂)
  /-- Finitary dependent product formation rule using a single witness variable `y` avoiding free
  occurrences in `B` other than `x`. -/
  | prod {Γ : Cxt C V} {x y : V} {D B : Term C V} {s₁ s₂ s₃ : C} :
      HasTypeStd A R Γ D (.const s₁) →
      HasTypeStd A R ((y, D) :: Γ) (unarySub B x (.var y)) (.const s₂) →
      R s₁ s₂ s₃ →
      y ∉ delVar (fv B) x →
      HasTypeStd A R Γ (.pi x D B) (.const s₃)
  /-- Variable lookup rule in a well-formed finitary context. -/
  | var {Γ : Cxt C V} {x : V} {D : Term C V} :
      WfCxtStd A R Γ → (x, D) ∈ Γ → HasTypeStd A R Γ (.var x) D
  /-- Finitary Church-style $\lambda$-abstraction rule using a single witness variable `z` avoiding
  free occurrences in `M` (other than `x`) and in `B` (other than `y`). -/
  | abs {Γ : Cxt C V} {x y z : V} {D M B : Term C V} {s₁ s₂ s₃ : C} :
      HasTypeStd A R Γ D (.const s₁) →
      HasTypeStd A R ((z, D) :: Γ) (unarySub B y (.var z)) (.const s₂) →
      HasTypeStd A R ((z, D) :: Γ) (unarySub M x (.var z)) (unarySub B y (.var z)) →
      R s₁ s₂ s₃ →
      z ∉ delVar (fv M) x →
      z ∉ delVar (fv B) y →
      HasTypeStd A R Γ (.lam x D M) (.pi y D B)
  /-- Finitary application rule without an auxiliary codomain well-sortedness premise. -/
  | app {Γ : Cxt C V} {x : V} {M N D B : Term C V} :
      HasTypeStd A R Γ M (.pi x D B) →
      HasTypeStd A R Γ N D →
      HasTypeStd A R Γ (.app M N) (unarySub B x N)
  /-- Type conversion rule along $\beta$-conversion into a well-sorted target type `B`. -/
  | conv {Γ : Cxt C V} {M D B : Term C V} {s : C} :
      HasTypeStd A R Γ M D →
      BetaConv D B →
      HasTypeStd A R Γ B (.const s) →
      HasTypeStd A R Γ M B
end

end

/-- Inversion of finitary context well-formedness on a non-empty context `(x, D) :: Γ`. -/
lemma wfCxtStd_cons_inv {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {x : V} {D : Term C V} (h : WfCxtStd A R ((x, D) :: Γ)) :
    WfCxtStd A R Γ ∧ (∃ s, HasTypeStd A R Γ D (.const s)) ∧ x ∉ dom Γ := by
  cases h with
  | cons hΓ hD hx => exact ⟨hΓ, ⟨_, hD⟩, hx⟩

/-- Literal transcription of only those finitary typing rules whose printed conclusions carry the
subscripted turnstile `⊢ₛ` (`prod`, `abs`, and `app`), omitting `sort`, `var`, and `conv` where the
printed turnstile lacks the subscript `s`. -/
inductive HasTypeStdLiteralFig3 {C V : Type*} [VarSupply V] (R : C → C → C → Prop) :
    Cxt C V → Term C V → Term C V → Prop where
  /-- Dependent product rule concluding `⊢ₛ`. -/
  | prod {Γ : Cxt C V} {x y : V} {D B : Term C V} {s₁ s₂ s₃ : C} :
      HasTypeStdLiteralFig3 R Γ D (.const s₁) →
      HasTypeStdLiteralFig3 R ((y, D) :: Γ) (unarySub B x (.var y)) (.const s₂) →
      R s₁ s₂ s₃ →
      y ∉ delVar (fv B) x →
      HasTypeStdLiteralFig3 R Γ (.pi x D B) (.const s₃)
  /-- Church-style $\lambda$-abstraction rule concluding `⊢ₛ`. -/
  | abs {Γ : Cxt C V} {x y z : V} {D M B : Term C V} {s₁ s₂ s₃ : C} :
      HasTypeStdLiteralFig3 R Γ D (.const s₁) →
      HasTypeStdLiteralFig3 R ((z, D) :: Γ) (unarySub B y (.var z)) (.const s₂) →
      HasTypeStdLiteralFig3 R ((z, D) :: Γ) (unarySub M x (.var z)) (unarySub B y (.var z)) →
      R s₁ s₂ s₃ →
      z ∉ delVar (fv M) x →
      z ∉ delVar (fv B) y →
      HasTypeStdLiteralFig3 R Γ (.lam x D M) (.pi y D B)
  /-- Application rule concluding `⊢ₛ`. -/
  | app {Γ : Cxt C V} {x : V} {M N D B : Term C V} :
      HasTypeStdLiteralFig3 R Γ M (.pi x D B) →
      HasTypeStdLiteralFig3 R Γ N D →
      HasTypeStdLiteralFig3 R Γ (.app M N) (unarySub B x N)

/-- Because every constructor of `HasTypeStdLiteralFig3` has a recursive `HasTypeStdLiteralFig3`
premise and no base constructors exist when `sort` and `var` omit the subscript `s`, the literal
relation is empty. -/
lemma not_hasTypeStdLiteralFig3 {C V : Type*} [VarSupply V] {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} : ¬ HasTypeStdLiteralFig3 R Γ M D := by
  intro h
  induction h with
  | prod _ _ _ _ ihD _ => exact ihD
  | abs _ _ _ _ _ _ ihD _ _ => exact ihD
  | app _ _ ihM _ => exact ihM

/-- Counterexample witnessing that if `⊢ₛ` were generated solely by the rules whose printed
conclusions carry the subscript `s`, soundness from `HasType` would fail even on `.const ()`. -/
theorem not_ptsSound_literal_fig3_typo :
    ∃ (Γ : Cxt Unit ℕ) (M D : Term Unit ℕ),
      HasType (fun _ _ ↦ True) (fun _ _ _ ↦ True) Γ M D ∧
        ¬ HasTypeStdLiteralFig3 (fun _ _ _ ↦ True) Γ M D :=
  ⟨[], .const (), .const (), .sort .nil trivial, not_hasTypeStdLiteralFig3⟩

/-- Soundness of infinitary typing with respect to the standard finitary Pure Type System: every
derivation `Γ ⊢ M : D` translates to a finitary derivation `Γ ⊢ₛ M : D`. -/
theorem ptsSound {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} (h : HasType A R Γ M D) : HasTypeStd A R Γ M D := by
  refine
    @HasType.rec C V _ A R
      (fun Γ _ ↦ WfCxtStd A R Γ)
      (fun Γ M D _ ↦ HasTypeStd A R Γ M D)
      .nil
      (fun _ _ hx ihΓ ihD ↦ .cons ihΓ ihD hx)
      (fun _ hA ihΓ ↦ .sort ihΓ hA)
      ?_
      (fun _ hmem ihΓ ↦ .var ihΓ hmem)
      ?_
      (fun _ _ _ ihM ihN _ ↦ .app ihM ihN)
      (fun _ hconv _ ihM ihB ↦ .conv ihM hconv ihB)
      Γ M D h
  · intro Γ₀ x D₀ B s₁ s₂ s₃ _ _ hR ihD ihB
    let y := chiVar (dom Γ₀ ++ delVar (fv B) x)
    obtain ⟨hyΓ, hyB⟩ := appNotIn.mp (Xpfresh (dom Γ₀ ++ delVar (fv B) x))
    exact .prod ihD (ihB y hyΓ) hR hyB
  · intro Γ₀ x y D₀ M₀ B s₁ s₂ s₃ _ _ _ hR ihD ihB ihM
    let z := chiVar (dom Γ₀ ++ (delVar (fv M₀) x ++ delVar (fv B) y))
    obtain ⟨hzΓ, hzMB⟩ := appNotIn.mp (Xpfresh (dom Γ₀ ++ (delVar (fv M₀) x ++ delVar (fv B) y)))
    obtain ⟨hzM, hzB⟩ := appNotIn.mp hzMB
    exact .abs ihD (ihB z hzΓ) (ihM z hzΓ) hR hzM hzB

/-- Soundness of infinitary context well-formedness with respect to the standard finitary Pure Type
System: `Γ ok` implies `Γ okₛ`. -/
theorem ptsSoundCxt {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} (h : WfCxt A R Γ) : WfCxtStd A R Γ := by
  induction Γ with
  | nil => exact .nil
  | cons _ _ ih =>
    cases h with
    | cons htl hD hx => exact .cons (ih htl) (ptsSound hD) hx

/-- Unary variable-renaming lemma: any typing judgment in `(x, D) :: Γ` renames `x` to any fresh
variable `y ∉ dom Γ` in `(y, D) :: Γ`. -/
theorem unaryRen {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {x y : V} {D M B : Term C V}
    (hy : y ∉ dom Γ) (h : HasType A R ((x, D) :: Γ) M B) :
    HasType A R ((y, D) :: Γ) (unarySub M x (.var y)) (unarySub B x (.var y)) := by
  obtain ⟨hΓ, hD, hx⟩ := wfCxt_cons_inv (validCxt h)
  obtain ⟨s, hDs⟩ := isType_iff.mp hD
  have hαΓ : AlphaConvCxt Γ (subCxt Γ idSub) := alphaConvCxt_subCxt_idSub Γ
  have hyι : y ∉ dom (subCxt Γ idSub) := by
    rw [dom_subCxt]
    exact hy
  have hDsι : HasType A R (subCxt Γ idSub) (sub D idSub) (.const s) :=
    closAlphaAsg hαΓ (alphaConv_sub_idSub D) hDs
  have hσ : TypedSub A R (updSub idSub x (.var y)) ((x, D) :: Γ)
      ((y, sub D idSub) :: subCxt Γ idSub) :=
    subRen hx hyι hDs hDsι (typedSub_idSub_subCxt hΓ)
  have hΔy : WfCxt A R ((y, sub D idSub) :: subCxt Γ idSub) :=
    .cons (closAlphaCxt hαΓ hΓ) hDsι hyι
  have hsub : HasType A R ((y, sub D idSub) :: subCxt Γ idSub)
      (unarySub M x (.var y)) (unarySub B x (.var y)) := by
    rw [unarySub_def, unarySub_def]
    exact closureSub hσ hΔy h
  have hαExt : AlphaConvCxt ((y, D) :: Γ) ((y, sub D idSub) :: subCxt Γ idSub) :=
    .cons (alphaConv_sub_idSub D) hαΓ
  exact closAlphaAsg (alphaConvCxt_symm hαExt) (alphaConv_refl _) hsub

/-- Completeness of infinitary typing with respect to the standard finitary Pure Type System: every
finitary derivation `Γ ⊢ₛ M : D` translates to an infinitary derivation `Γ ⊢ M : D`. -/
theorem ptsComplete {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} (h : HasTypeStd A R Γ M D) : HasType A R Γ M D := by
  refine
    @HasTypeStd.rec C V _ A R
      (fun Γ _ ↦ WfCxt A R Γ)
      (fun Γ M D _ ↦ HasType A R Γ M D)
      .nil
      (fun _ _ hx ihΓ ihD ↦ .cons ihΓ ihD hx)
      (fun _ hA ihΓ ↦ .sort ihΓ hA)
      ?_
      (fun _ hmem ihΓ ↦ .var ihΓ hmem)
      ?_
      ?_
      (fun _ hconv _ ihM ihB ↦ .conv ihM hconv ihB)
      Γ M D h
  · intro Γ₀ x y D₀ B s₁ s₂ s₃ _ _ hR hyB ihD ihB
    refine .prod ihD (fun z hz ↦ ?_) hR
    have hren : HasType A R ((z, D₀) :: Γ₀)
        (unarySub (unarySub B x (.var y)) y (.var z)) (.const s₂) :=
      unaryRen hz ihB
    rwa [unarySub_unarySub_var hyB] at hren
  · intro Γ₀ x y z D₀ M₀ B s₁ s₂ s₃ _ _ _ hR hzM hzB ihD ihB ihM
    refine .abs ihD (fun z' hz' ↦ ?_) (fun z' hz' ↦ ?_) hR
    · have hren : HasType A R ((z', D₀) :: Γ₀)
          (unarySub (unarySub B y (.var z)) z (.var z')) (.const s₂) :=
        unaryRen hz' ihB
      rwa [unarySub_unarySub_var hzB] at hren
    · have hren := unaryRen hz' ihM
      rwa [unarySub_unarySub_var hzM, unarySub_unarySub_var hzB] at hren
  · intro Γ₀ x M₀ N₀ D₀ B _ _ ihM ihN
    let z := chiVar (dom Γ₀ ++ delVar (fv B) x)
    obtain ⟨hzΓ, hzB⟩ := appNotIn.mp (Xpfresh (dom Γ₀ ++ delVar (fv B) x))
    obtain ⟨s', hpi_eq | hpi_sort⟩ := syntacticValidity ihM
    · nomatch hpi_eq
    · obtain ⟨_, s₂, _, _, _, hBcod, _⟩ := genProd hpi_sort
      have hcut : HasType A R Γ₀ (unarySub (unarySub B x (.var z)) z N₀) (.const s₂) :=
        cut (hBcod z hzΓ) ihN
      rw [unarySub_unarySub_var hzB] at hcut
      exact .app ihM ihN hcut

/-- Completeness of infinitary context well-formedness with respect to the standard finitary Pure
Type System: `Γ okₛ` implies `Γ ok`. -/
theorem ptsCompleteCxt {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} (h : WfCxtStd A R Γ) : WfCxt A R Γ := by
  induction Γ with
  | nil => exact .nil
  | cons _ _ ih =>
    cases h with
    | cons htl hD hx => exact .cons (ih htl) (ptsComplete hD) hx

/-- Extensional equivalence between infinitary and standard finitary context well-formedness. -/
theorem wfCxt_iff_wfCxtStd {C V : Type*} [VarSupply V] {A : C → C → Prop}
    {R : C → C → C → Prop} {Γ : Cxt C V} :
    WfCxt A R Γ ↔ WfCxtStd A R Γ :=
  ⟨ptsSoundCxt, ptsCompleteCxt⟩

/-- Extensional equivalence between infinitary and standard finitary Pure Type System typing
judgments. -/
theorem hasType_iff_hasTypeStd {C V : Type*} [VarSupply V] {A : C → C → Prop}
    {R : C → C → C → Prop} {Γ : Cxt C V} {M D : Term C V} :
    HasType A R Γ M D ↔ HasTypeStd A R Γ M D :=
  ⟨ptsSound, ptsComplete⟩

/-- Context validity for the standard finitary Pure Type System, transported via equivalence with
the infinitary presentation. -/
theorem validCxtStd {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} (h : HasTypeStd A R Γ M D) : WfCxtStd A R Γ :=
  ptsSoundCxt (validCxt (ptsComplete h))

/-- Thinning for the standard finitary Pure Type System. -/
theorem thinningStd {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {M D : Term C V}
    (hsub : Γ ⊆ Δ) (hΔ : WfCxtStd A R Δ) (h : HasTypeStd A R Γ M D) :
    HasTypeStd A R Δ M D :=
  ptsSound (thinning hsub (ptsCompleteCxt hΔ) (ptsComplete h))

/-- Cut (unary substitution) for the standard finitary Pure Type System. -/
theorem cutStd {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M N D B : Term C V} {x : V}
    (hM : HasTypeStd A R ((x, D) :: Γ) M B) (hN : HasTypeStd A R Γ N D) :
    HasTypeStd A R Γ (unarySub M x N) (unarySub B x N) :=
  ptsSound (cut (ptsComplete hM) (ptsComplete hN))

/-! ### Barendregt's Calculus of Constructions ($\lambda C$) over `String` variables -/

/-- Sort universe of Barendregt's Calculus of Constructions ($\lambda C$), consisting of the
impredicative sort `star` (`*`) of propositions and types and the top sort `box` (`□`) of kinds. -/
inductive CCSort : Type
  /-- Impredicative sort `*` of types and propositions. -/
  | star
  /-- Top sort `□` classifying `*` and type constructors. -/
  | box
  deriving DecidableEq

/-- Sort axiom relation of the Calculus of Constructions, assigning `.box` to `.star` and leaving
`.box` untyped. -/
def ccAxiom : CCSort → CCSort → Prop
  | .star, .box => True
  | _, _ => False

/-- Definitional unfolding of `ccAxiom` by cases on the two sorts. -/
lemma ccAxiom_def (s₁ s₂ : CCSort) :
    ccAxiom s₁ s₂ =
      match s₁, s₂ with
      | .star, .box => True
      | _, _ => False := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Characterization of `ccAxiom`: `ccAxiom s₁ s₂` holds if and only if `s₁ = .star` and
`s₂ = .box`. -/
@[simp, grind =]
lemma ccAxiom_iff {s₁ s₂ : CCSort} :
    ccAxiom s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box := by
  cases s₁ <;> cases s₂ <;> simp [ccAxiom]

/-- Product-formation rule relation of the Calculus of Constructions, admitting every dependent
product `(s₁, s₂, s₂)` across all pairs of sorts `(s₁, s₂)`. -/
def ccRule : CCSort → CCSort → CCSort → Prop :=
  fun _ s₂ s₃ ↦ s₂ = s₃

/-- Definitional unfolding of `ccRule`. -/
lemma ccRule_def : ccRule = fun _ s₂ s₃ ↦ s₂ = s₃ := rfl

/-- Characterization of `ccRule`: `ccRule s₁ s₂ s₃` holds if and only if `s₂ = s₃`. -/
@[simp, grind =]
lemma ccRule_iff {s₁ s₂ s₃ : CCSort} : ccRule s₁ s₂ s₃ ↔ s₂ = s₃ := Iff.rfl

/-- Church-style polymorphic identity term `λ [A : *] λ [x : A] x` in the Calculus of Constructions
over `String` variable names. -/
def ccPolyId : Term CCSort String :=
  .lam "A" (.const .star) (.lam "x" (.var "A") (.var "x"))

/-- Definitional unfolding of `ccPolyId`. -/
lemma ccPolyId_def :
    ccPolyId = .lam "A" (.const .star) (.lam "x" (.var "A") (.var "x")) := rfl

/-- Polymorphic $\Pi$-type `Π [A : *] Π [y : A] A` of `ccPolyId`, choosing a codomain binder name
`"y"` distinct from `"x"` to exercise Church-style abstraction typing with distinct bound names. -/
def ccPolyIdTy : Term CCSort String :=
  .pi "A" (.const .star) (.pi "y" (.var "A") (.var "A"))

/-- Definitional unfolding of `ccPolyIdTy`. -/
lemma ccPolyIdTy_def :
    ccPolyIdTy = .pi "A" (.const .star) (.pi "y" (.var "A") (.var "A")) := rfl

private lemma unarySub_pi_var_same_cod (y A z : String) (hyA : A ≠ y) :
    unarySub (.pi y (.var A) (.var A) : Term CCSort String) A (.var z) =
      .pi (chiRes (updSub idSub A (.var z : Term CCSort String),
        delVar (fv (.var A : Term CCSort String)) y)) (.var z) (.var z) := by
  rw [unarySub_def, sub_pi, sub_var, sub_var, updSub_self, updSub_of_ne (Ne.symm hyA), updSub_self]

private lemma chiRes_pi_var_ne (y A z : String) (hyA : A ≠ y) :
    chiRes (updSub idSub A (.var z : Term CCSort String),
      delVar (fv (.var A : Term CCSort String)) y) ≠ z := by
  have hmem : A ∈ delVar (fv (.var A : Term CCSort String)) y :=
    delIn.mpr ⟨hyA, by simp⟩
  have hfresh :=
    (freshForRes_iff.mp (Xfresh (updSub idSub A (.var z : Term CCSort String))
      (delVar (fv (.var A : Term CCSort String)) y))) A hmem
  simp only [updSub_self, freshFor_var_iff] at hfresh
  exact hfresh

private lemma unarySub_lam_id_body (x A z : String) :
    unarySub (.lam x (.var A) (.var x) : Term CCSort String) A (.var z) =
      .lam (chiRes (updSub idSub A (.var z : Term CCSort String),
        delVar (fv (.var x : Term CCSort String)) x)) (.var z)
        (.var (chiRes (updSub idSub A (.var z : Term CCSort String),
          delVar (fv (.var x : Term CCSort String)) x))) := by
  rw [unarySub_def, sub_lam, sub_var, sub_var, updSub_self, updSub_self]

/-- Derivation in the standard finitary Pure Type System showing that the polymorphic identity
`ccPolyId` has type `ccPolyIdTy` in the empty context of the Calculus of Constructions over
`String` variables. -/
theorem hasTypeStd_ccPolyId : HasTypeStd ccAxiom ccRule [] ccPolyId ccPolyIdTy := by
  rw [ccPolyId_def, ccPolyIdTy_def]
  have hstar : HasTypeStd ccAxiom ccRule ([] : Cxt CCSort String) (.const .star) (.const .box) :=
    .sort .nil (ccAxiom_iff.mpr ⟨rfl, rfl⟩)
  have hΓA : WfCxtStd ccAxiom ccRule [("A", .const .star)] :=
    .cons .nil hstar (by simp)
  have hvarA : HasTypeStd ccAxiom ccRule [("A", .const .star)] (.var "A") (.const .star) :=
    .var hΓA (List.Mem.head _)
  have hΓAw : WfCxtStd ccAxiom ccRule [("w", .var "A"), ("A", .const .star)] :=
    .cons hΓA hvarA (by simp)
  have hAy : ("A" : String) ≠ "y" := by decide
  let v := chiRes (updSub idSub "A" (.var "A" : Term CCSort String),
    delVar (fv (.var "A" : Term CCSort String)) "y")
  have hvA : v ≠ "A" := chiRes_pi_var_ne "y" "A" "A" hAy
  have hAw_var : HasTypeStd ccAxiom ccRule
      [("w", .var "A"), ("A", .const .star)] (unarySub (.var "A") v (.var "w")) (.const .star) := by
    rw [unarySub_var_of_ne hvA]
    exact .var hΓAw (List.mem_cons_of_mem _ (List.Mem.head _))
  have hw_not_delA : "w" ∉ delVar (fv (.var "A" : Term CCSort String)) v :=
    delNotIn.mpr (Or.inr (by simp))
  refine .abs (z := "A") (s₁ := .box) (s₂ := .star) (s₃ := .star) hstar ?_ ?_
      (ccRule_iff.mpr rfl) (delNotIn.mpr (Or.inl rfl)) (delNotIn.mpr (Or.inl rfl))
  · rw [unarySub_pi_var_same_cod "y" "A" "A" hAy]
    exact .prod (y := "w") (s₁ := .star) (s₂ := .star) hvarA hAw_var
      (ccRule_iff.mpr rfl) hw_not_delA
  · rw [unarySub_lam_id_body "x" "A" "A", unarySub_pi_var_same_cod "y" "A" "A" hAy]
    let u := chiRes (updSub idSub "A" (.var "A" : Term CCSort String),
      delVar (fv (.var "x" : Term CCSort String)) "x")
    have hbody_w : HasTypeStd ccAxiom ccRule [("w", .var "A"), ("A", .const .star)]
        (unarySub (.var u) u (.var "w")) (unarySub (.var "A") v (.var "w")) := by
      rw [unarySub_var_self, unarySub_var_of_ne hvA]
      exact .var hΓAw (List.Mem.head _)
    have hw_not_delu : "w" ∉ delVar (fv (.var u : Term CCSort String)) u := by
      rw [fv_var, delVar_cons_self, delVar_nil]
      exact List.not_mem_nil
    exact .abs (z := "w") (s₁ := .star) (s₂ := .star) (s₃ := .star)
      hvarA hAw_var hbody_w (ccRule_iff.mpr rfl) hw_not_delu hw_not_delA

/-- Infinitary Pure Type System derivation assigning `ccPolyIdTy` to `ccPolyId` in the empty
context of the Calculus of Constructions over `String` variables. -/
theorem hasType_ccPolyId : HasType ccAxiom ccRule [] ccPolyId ccPolyIdTy :=
  ptsComplete hasTypeStd_ccPolyId

/-- Non-empty dependent context `[("b", .var "B"), ("B", .const .star)]` declaring a type variable
`"B"` and a term variable `"b"` of type `"B"` in $\lambda C$. -/
def ccBaseCxt : Cxt CCSort String :=
  [("b", .var "B"), ("B", .const .star)]

/-- Definitional unfolding of `ccBaseCxt`. -/
lemma ccBaseCxt_def : ccBaseCxt = [("b", .var "B"), ("B", .const .star)] := rfl

/-- Well-formedness of the dependent context `ccBaseCxt` in the Calculus of Constructions. -/
theorem wfCxt_ccBaseCxt : WfCxt ccAxiom ccRule ccBaseCxt := by
  rw [ccBaseCxt_def]
  have hstar : HasType ccAxiom ccRule ([] : Cxt CCSort String) (.const .star) (.const .box) :=
    .sort .nil (ccAxiom_iff.mpr ⟨rfl, rfl⟩)
  have hB_cxt : WfCxt ccAxiom ccRule [("B", .const .star)] := .cons .nil hstar (by simp)
  exact .cons hB_cxt (.var hB_cxt (List.Mem.head _)) (by simp)

/-- Applying `ccPolyId` to type variable `"B"` and inhabitant `"b"` in `ccBaseCxt` yields a
well-typed term of type `.var "B"`. -/
theorem hasType_ccPolyId_applied :
    HasType ccAxiom ccRule ccBaseCxt (.app (.app ccPolyId (.var "B")) (.var "b")) (.var "B") := by
  apply ptsComplete
  have hwfStd : WfCxtStd ccAxiom ccRule ccBaseCxt := ptsSoundCxt wfCxt_ccBaseCxt
  have hpoly : HasTypeStd ccAxiom ccRule ccBaseCxt ccPolyId ccPolyIdTy :=
    thinningStd (List.nil_subset _) hwfStd hasTypeStd_ccPolyId
  have hB : HasTypeStd ccAxiom ccRule ccBaseCxt (.var "B") (.const .star) := by
    refine .var hwfStd ?_
    rw [ccBaseCxt_def]
    exact List.mem_cons_of_mem _ (List.Mem.head _)
  have hb : HasTypeStd ccAxiom ccRule ccBaseCxt (.var "b") (.var "B") := by
    refine .var hwfStd ?_
    rw [ccBaseCxt_def]
    exact List.Mem.head _
  have hAy : ("A" : String) ≠ "y" := by decide
  have happ₁ : HasTypeStd ccAxiom ccRule ccBaseCxt (.app ccPolyId (.var "B"))
      (.pi (chiRes (updSub idSub "A" (.var "B" : Term CCSort String),
        delVar (fv (.var "A" : Term CCSort String)) "y")) (.var "B") (.var "B")) := by
    rw [ccPolyIdTy_def] at hpoly
    have hraw := HasTypeStd.app hpoly hB
    rwa [unarySub_pi_var_same_cod "y" "A" "B" hAy] at hraw
  have hvB := chiRes_pi_var_ne "y" "A" "B" hAy
  have happ₂ := HasTypeStd.app happ₁ hb
  rwa [unarySub_var_of_ne hvB] at happ₂

/-- Many-step $\beta$-reduction reducing `(.app (.app ccPolyId (.var "B")) (.var "b"))` to
`.var "b"`. -/
theorem betaReds_ccPolyId_applied :
    BetaReds (.app (.app ccPolyId (.var "B")) (.var "b")) (.var "b") := by
  have hstep₁ : BetaRed (.app (.app ccPolyId (.var "B")) (.var "b"))
      (.app (unarySub (.lam "x" (.var "A") (.var "x")) "A" (.var "B")) (.var "b")) := by
    rw [ccPolyId_def, betaRed_iff]
    exact .appL (.cxt .beta)
  have hstep₂ : BetaRed (C := CCSort)
      (.app (unarySub (.lam "x" (.var "A") (.var "x")) "A" (.var "B")) (.var "b"))
      (.var "b") := by
    rw [unarySub_lam_id_body "x" "A" "B", betaRed_iff]
    let u := chiRes (updSub idSub "A" (.var "B" : Term CCSort String),
      delVar (fv (.var "x" : Term CCSort String)) "x")
    have hcontr : BetaContr (.app (.lam u (.var "B" : Term CCSort String) (.var u)) (.var "b"))
        (unarySub (.var u) u (.var "b")) := .beta
    rw [unarySub_var_self] at hcontr
    exact .cxt hcontr
  exact betaReds_trans (.of_betaRed hstep₁) (.of_betaRed hstep₂)

/-- Target context `[("T", .const .star)]` for the concrete substitution benchmark in the Calculus
of Constructions. -/
def ccTargetCxt : Cxt CCSort String :=
  [("T", .const .star)]

/-- Definitional unfolding of `ccTargetCxt`. -/
lemma ccTargetCxt_def : ccTargetCxt = [("T", .const .star)] := rfl

/-- Well-formedness of `ccTargetCxt` in the Calculus of Constructions. -/
theorem wfCxt_ccTargetCxt : WfCxt ccAxiom ccRule ccTargetCxt := by
  rw [ccTargetCxt_def]
  exact .cons .nil (.sort .nil (ccAxiom_iff.mpr ⟨rfl, rfl⟩)) (by simp)

/-- Concrete multiple substitution instantiating `"B"` to the function type `Π [u : T] T` and `"b"`
to the identity abstraction `λ [u : T] u` over `ccTargetCxt`. -/
def ccBenchSub : Sub CCSort String :=
  updSub (updSub idSub "B" (.pi "u" (.var "T") (.var "T"))) "b" (.lam "u" (.var "T") (.var "u"))

/-- Definitional unfolding of `ccBenchSub`. -/
lemma ccBenchSub_def :
    ccBenchSub =
      updSub (updSub idSub "B" (.pi "u" (.var "T") (.var "T")))
        "b" (.lam "u" (.var "T") (.var "u")) := rfl

/-- Non-vacuity witness for `TypedSub`: `ccBenchSub` is a well-typed multiple substitution from the
dependent context `ccBaseCxt` into `ccTargetCxt`. -/
theorem typedSub_ccBenchSub : TypedSub ccAxiom ccRule ccBenchSub ccBaseCxt ccTargetCxt := by
  have hwfT : WfCxtStd ccAxiom ccRule ccTargetCxt := ptsSoundCxt wfCxt_ccTargetCxt
  have hT_var : HasTypeStd ccAxiom ccRule ccTargetCxt (.var "T") (.const .star) := by
    refine .var hwfT ?_
    rw [ccTargetCxt_def]
    exact List.Mem.head _
  have hwfTw : WfCxtStd ccAxiom ccRule (("w", .var "T") :: ccTargetCxt) := by
    refine .cons hwfT hT_var ?_
    rw [ccTargetCxt_def]
    simp
  have huT : ("u" : String) ≠ "T" := by decide
  have hTw_cod : HasTypeStd ccAxiom ccRule (("w", .var "T") :: ccTargetCxt)
      (unarySub (.var "T") "u" (.var "w")) (.const .star) := by
    rw [unarySub_var_of_ne huT]
    exact .var hwfTw (List.mem_cons_of_mem _ (by rw [ccTargetCxt_def]; exact List.Mem.head _))
  have hw_not_delT : "w" ∉ delVar (fv (.var "T" : Term CCSort String)) "u" :=
    delNotIn.mpr (Or.inr (by simp))
  have hpi : HasType ccAxiom ccRule ccTargetCxt
      (.pi "u" (.var "T") (.var "T")) (.const .star) :=
    ptsComplete (.prod (y := "w") (s₁ := .star) (s₂ := .star) hT_var hTw_cod
      (ccRule_iff.mpr rfl) hw_not_delT)
  have hlam : HasType ccAxiom ccRule ccTargetCxt
      (.lam "u" (.var "T") (.var "u")) (.pi "u" (.var "T") (.var "T")) := by
    apply ptsComplete
    have hbody : HasTypeStd ccAxiom ccRule (("w", .var "T") :: ccTargetCxt)
        (unarySub (.var "u") "u" (.var "w")) (unarySub (.var "T") "u" (.var "w")) := by
      rw [unarySub_var_self, unarySub_var_of_ne huT]
      exact .var hwfTw (List.Mem.head _)
    have hw_not_delu : "w" ∉ delVar (fv (.var "u" : Term CCSort String)) "u" := by
      rw [fv_var, delVar_cons_self, delVar_nil]
      exact List.not_mem_nil
    exact .abs (z := "w") (s₁ := .star) (s₂ := .star) (s₃ := .star)
      hT_var hTw_cod hbody (ccRule_iff.mpr rfl) hw_not_delu hw_not_delT
  rw [typedSub_iff, ccBaseCxt_def]
  intro x D hmem
  rcases List.mem_cons.mp hmem with heq | htail
  · cases heq
    rw [ccBenchSub_def, updSub_self, sub_var, updSub_of_ne (by decide : ("b" : String) ≠ "B"),
      updSub_self]
    exact hlam
  · rcases List.mem_cons.mp htail with heq | hnil
    · cases heq
      rw [ccBenchSub_def, updSub_of_ne (by decide : ("b" : String) ≠ "B"), updSub_self, sub_const]
      exact hpi
    · cases hnil

/-- Joint instantiation of `closureSub` along `typedSub_ccBenchSub`, transporting
`hasType_ccPolyId_applied` from `ccBaseCxt` into `ccTargetCxt` at type `Π [u : T] T`. -/
theorem hasType_ccBenchSub_applied :
    HasType ccAxiom ccRule ccTargetCxt
      (.app (.app (sub ccPolyId ccBenchSub) (.pi "u" (.var "T") (.var "T")))
        (.lam "u" (.var "T") (.var "u")))
      (.pi "u" (.var "T") (.var "T")) := by
  have hsub := closureSub typedSub_ccBenchSub wfCxt_ccTargetCxt hasType_ccPolyId_applied
  simpa only [sub_app, sub_var, ccBenchSub_def, updSub_self,
    updSub_of_ne (by decide : ("b" : String) ≠ "B")] using hsub

/-- In Barendregt's Calculus of Constructions, the top sort `.const .box` has no type in any
context `Γ`. -/
theorem not_hasType_cc_box_cxt (Γ : Cxt CCSort String) (T : Term CCSort String) :
    ¬ HasType ccAxiom ccRule Γ (.const .box) T := by
  suffices ∀ {M : Term CCSort String}, HasType ccAxiom ccRule Γ M T → M ≠ .const .box from
    fun h ↦ this h rfl
  intro M h
  refine
    @HasType.rec CCSort String _ ccAxiom ccRule
      (fun _ _ ↦ True)
      (fun _ M _ _ ↦ M ≠ .const .box)
      trivial
      (fun _ _ _ _ _ ↦ trivial)
      ?_
      (fun _ _ _ _ _ hpi ↦ nomatch hpi)
      (fun _ _ _ hvar ↦ nomatch hvar)
      (fun _ _ _ _ _ _ _ hlam ↦ nomatch hlam)
      (fun _ _ _ _ _ _ happ ↦ nomatch happ)
      (fun _ _ _ ihM _ ↦ ihM)
      Γ M T h
  intro _ s₁ s₂ _ hA _ heq
  cases heq
  exact nomatch (ccAxiom_iff.mp hA).1

/-- Negative typing benchmark in the Calculus of Constructions: the top sort `.const .box` is
untyped in the empty context. -/
theorem not_hasType_cc_box (T : Term CCSort String) :
    ¬ HasType ccAxiom ccRule [] (.const .box) T :=
  not_hasType_cc_box_cxt [] T

end Papers.arxiv_2510_12300

end
