module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12523.ReductionDecidability

/-!
# Guarded Second-Order Translation (Section 4.2, Steps 2--3)

This module formalizes Steps 2--3 of Section 4.2 of *Distribution-Free Modal Logics: Sahlqvist --
Van Benthem Correspondence* (`arXiv:2503.12523v1`), along with multi-sorted quantifier prefix
utilities used by Step 4 (`SimpleAntecedentNF.lean`):

- Multi-sorted bound-variable prefix embedding and concatenation (`bvarAppendPrefix`, `bvarConcat`,
  `liftPrefix`) together with existential pull-out (`realize_alls_imp_liftPrefix`).
- `t`-invariance formulas (`\eqref{t-invariance condition 1}`,
  `\eqref{t-invariance condition dual}`) and semantic equivalence with Galois stability and
  co-stability (`rhoI_lambdaI_eq_closureOne`, `rhoDualI_lambdaDualI_eq_closureDual`).
- `InequalitySystem.WellFormedCvc` invariance along `SoundReductionStep` and adequacy between
  constrained `SatisfiesConstraints` validity and the guarded second-order translation
  (`\eqref{guarded second order}`, `\eqref{guarded second order dual}`).

## Main declarations

- `Papers.arxiv_2503_12523.bvarAppendPrefix`, `bvarConcat`, `liftPrefix`,
  `realize_exs_iff`, `realize_alls_iff`, `realize_alls_imp_liftPrefix`:
  prefix-lifting and quantifier-prefix realization lemmas for `MSBoundedFormula`.
- `Papers.arxiv_2503_12523.tOperatorFormula`, `tInvConjunct`, `InequalitySystem.tInvFormula`:
  first-order `t`-invariance guard formulas in `modelLang`.
- `Papers.arxiv_2503_12523.InequalitySystem.WellFormedCvc`,
  `SoundReduces.wellFormedCvc`, `InequalitySystem.applyCvcModel`,
  `InequalitySystem.guardedSOValid_iff_frameValid`:
  CVC disjointness invariant and guarded second-order adequacy.

## Source correspondence

- `main.tex`: Section `\label{reduction structure section}`
  (Steps 2--3, Equations `\eqref{t-invariance condition 1}`, `\eqref{t-invariance condition dual}`,
  `\eqref{guarded second order}`, `\eqref{guarded second order dual}`).

## Formalization Notes

None in the definitions and results of this module.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section PrefixAndBVarHelpers

/-- Embed a bound variable in `Ω` past an inner prefix `Δ` into `Δ ++ Ω`. -/
def bvarAppendPrefix {S : Type*} : ∀ (Δ : List S) {Ω : List S} {s : S},
    BVar Ω s → BVar (Δ ++ Ω) s
  | [], _, _, v => v
  | _ :: Δ, _, _, v => .succ (bvarAppendPrefix Δ v)

/-- Concatenate a bound valuation `ds` on `Δ` with `ys` on `Ω` to a valuation on `Δ ++ Ω`. -/
def bvarConcat {S : Type*} {M : S → Sort*} :
    ∀ {Δ Ω : List S}, (∀ ⦃s⦄, BVar Δ s → M s) → (∀ ⦃s⦄, BVar Ω s → M s) →
      (∀ ⦃s⦄, BVar (Δ ++ Ω) s → M s)
  | [], _, _, ys, _, v => ys v
  | _ :: _, _, ds, _ys, _, .zero => ds .zero
  | _ :: _, _, ds, ys, _, .succ v => bvarConcat (fun _ w ↦ ds (.succ w)) ys v

lemma bvarConcat_cons {S : Type*} {M : S → Sort*} {s₀ : S} {Δ Ω : List S}
    (a : M s₀) (ds : ∀ ⦃s⦄, BVar Δ s → M s) (ys : ∀ ⦃s⦄, BVar Ω s → M s) :
    bvarConcat (M := M) (Δ := s₀ :: Δ) (Ω := Ω) (BVar.cons a ds) ys =
      BVar.cons a (bvarConcat ds ys) := by
  funext s v
  cases v <;> rfl

@[simp] lemma bvarConcat_appendPrefix {S : Type*} {M : S → Sort*} (Δ : List S) {Ω : List S}
    (ds : ∀ ⦃s⦄, BVar Δ s → M s) (ys : ∀ ⦃s⦄, BVar Ω s → M s) {s : S} (v : BVar Ω s) :
    bvarConcat ds ys (bvarAppendPrefix Δ v) = ys v := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih => exact ih (fun _ w ↦ ds (.succ w))

/-- Lift a bounded formula in context `Ω` into `Δ ++ Ω` by skipping prefix `Δ`. -/
def liftPrefix {S : Type*} {L : MSLanguage S} {α : S → Type*} (Δ : List S) {Ω : List S}
    (φ : L.MSBoundedFormula α Ω) : L.MSBoundedFormula α (Δ ++ Ω) :=
  φ.mapVars fun _ ↦ Sum.map id (bvarAppendPrefix Δ)

@[simp] lemma realize_liftPrefix {S : Type*} {L : MSLanguage S} {M : S → Type*} [L.MSStructure M]
    {α : S → Type*} {Δ Ω : List S} (φ : L.MSBoundedFormula α Ω)
    (v : ∀ s, α s → M s) (ds : ∀ ⦃s⦄, BVar Δ s → M s) (ys : ∀ ⦃s⦄, BVar Ω s → M s) :
    (liftPrefix Δ φ).Realize v (bvarConcat ds ys) ↔ φ.Realize v ys := by
  rw [liftPrefix, MSBoundedFormula.realize_mapVars]
  have hv : (fun s a ↦ Sum.elim (v s) (fun u ↦ bvarConcat ds ys u)
      (Sum.map id (bvarAppendPrefix Δ) (.inl a))) = v := funext fun _ ↦ funext fun _ ↦ rfl
  have hxs : (fun ⦃s⦄ u ↦ Sum.elim (v s) (fun w ↦ bvarConcat ds ys w)
      (Sum.map id (bvarAppendPrefix Δ) (.inr u))) = ys :=
    funext fun _ ↦ funext fun u ↦ bvarConcat_appendPrefix Δ ds ys u
  rw [hv, hxs]

lemma realize_exs_iff {S : Type*} {L : MSLanguage S} {M : S → Type*} [L.MSStructure M]
    {α : S → Type*} {Δ Ω : List S} (φ : L.MSBoundedFormula α (Δ ++ Ω))
    (v : ∀ s, α s → M s) (ys : ∀ ⦃s⦄, BVar Ω s → M s) :
    (MSBoundedFormula.exs Δ φ).Realize v ys ↔
      ∃ ds : (∀ ⦃s⦄, BVar Δ s → M s), φ.Realize v (bvarConcat ds ys) := by
  induction Δ generalizing ys with
  | nil =>
    change φ.Realize v ys ↔ ∃ ds : (∀ ⦃s⦄, BVar [] s → M s), φ.Realize v (bvarConcat ds ys)
    exact ⟨fun h ↦ ⟨BVar.elimNil, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons s₀ Δ ih =>
    rw [show MSBoundedFormula.exs (s₀ :: Δ) φ = MSBoundedFormula.exs Δ (φ.ex s₀) from rfl, ih]
    constructor
    · rintro ⟨ds, hds⟩
      rw [MSBoundedFormula.realize_ex] at hds
      rcases hds with ⟨a, ha⟩
      exact ⟨BVar.cons a ds, by rwa [bvarConcat_cons]⟩
    · rintro ⟨ds, hds⟩
      refine ⟨fun _ w ↦ ds (.succ w), ?_⟩
      rw [MSBoundedFormula.realize_ex]
      refine ⟨ds .zero, ?_⟩
      have heq : BVar.cons (ds .zero) (fun ⦃s⦄ w ↦ ds (.succ w)) = ds := by
        funext s w; cases w <;> rfl
      rw [← bvarConcat_cons, heq]
      exact hds

lemma realize_alls_iff {S : Type*} {L : MSLanguage S} {M : S → Type*} [L.MSStructure M]
    {α : S → Type*} {Δ Ω : List S} (φ : L.MSBoundedFormula α (Δ ++ Ω))
    (v : ∀ s, α s → M s) (ys : ∀ ⦃s⦄, BVar Ω s → M s) :
    (MSBoundedFormula.alls Δ φ).Realize v ys ↔
      ∀ ds : (∀ ⦃s⦄, BVar Δ s → M s), φ.Realize v (bvarConcat ds ys) := by
  induction Δ generalizing ys with
  | nil =>
    change φ.Realize v ys ↔ ∀ ds : (∀ ⦃s⦄, BVar [] s → M s), φ.Realize v (bvarConcat ds ys)
    exact ⟨fun h _ ↦ h, fun h ↦ h BVar.elimNil⟩
  | cons s₀ Δ ih =>
    rw [show MSBoundedFormula.alls (s₀ :: Δ) φ = MSBoundedFormula.alls Δ (φ.all s₀) from rfl, ih]
    constructor
    · intro h ds
      have hds := h (fun _ w ↦ ds (.succ w))
      rw [MSBoundedFormula.realize_all] at hds
      have heq : BVar.cons (ds .zero) (fun ⦃s⦄ w ↦ ds (.succ w)) = ds := by
        funext s w; cases w <;> rfl
      rw [← heq, bvarConcat_cons]
      exact hds (ds .zero)
    · intro h ds
      rw [MSBoundedFormula.realize_all]
      intro a
      rw [← bvarConcat_cons]
      exact h (BVar.cons a ds)

/-- Existential pull-out equivalence (`∀ z₁...zᵣ (φ → ψ) ↔ (∃ z₁...zᵣ φ) → ψ`). -/
theorem realize_alls_imp_liftPrefix {S : Type*} {L : MSLanguage S} {M : S → Type*}
    [L.MSStructure M] {α : S → Type*} {Δ Ω : List S}
    (φ : L.MSBoundedFormula α (Δ ++ Ω)) (ψ : L.MSBoundedFormula α Ω)
    (v : ∀ s, α s → M s) (ys : ∀ ⦃s⦄, BVar Ω s → M s) :
    (MSBoundedFormula.alls Δ (φ ⟹ liftPrefix Δ ψ)).Realize v ys ↔
      ((MSBoundedFormula.exs Δ φ ⟹ ψ).Realize v ys) := by
  rw [realize_alls_iff, MSBoundedFormula.realize_imp, realize_exs_iff]
  simp only [MSBoundedFormula.realize_imp, realize_liftPrefix]
  exact ⟨fun h ⟨ds, hds⟩ ↦ h ds hds, fun h ds hds ↦ h ⟨ds, hds⟩⟩

end PrefixAndBVarHelpers

section TInvarianceAndGuardedSO

universe u

private lemma evalVar_cons_succ {α : FrameSort → Type*} {Γ : List FrameSort}
    {s₀ s : FrameSort} {Z : FrameSort → Type*}
    (v : ∀ t, α t → Z t) (xs : ∀ ⦃t⦄, BVar Γ t → Z t) (a : Z s₀) (u : α s ⊕ BVar Γ s) :
    Sum.elim (v s) (fun w ↦ BVar.cons a xs w) (Sum.map id BVar.succ u) =
      Sum.elim (v s) (@xs s) u := by
  cases u <;> rfl

/-- First-order `t`-operator formula `t(Pᵢ)(u)` in `modelLang`
(Equations `\eqref{t-invariance condition 1}` and `\eqref{t-invariance condition dual}`). -/
def tOperatorFormula {αVar : FrameSort → Type*} {Γ : List FrameSort} :
    ∀ s : FrameSort, ℕ → (αVar s ⊕ BVar Γ s) → modelLang.MSBoundedFormula αVar Γ
  | .one, i, u =>
    let u' := Sum.map id BVar.succ u
    (frameToModelLHom.onBoundedFormula (relIFormula (.var u') (bvar0 .dual)) ⟹
      (frameToModelLHom.onBoundedFormula (relIFormula (bvar0 .one) (bvar1 .one .dual)) ⊓
        MSBoundedFormula.rel (propToModelLHom.onRelation (.prop .one i))
          (term1 (bvar0 .one))).ex .one).all .dual
  | .dual, i, v =>
    let v' := Sum.map id BVar.succ v
    (frameToModelLHom.onBoundedFormula (relIFormula (bvar0 .one) (.var v')) ⟹
      (frameToModelLHom.onBoundedFormula (relIFormula (bvar1 .dual .one) (bvar0 .dual)) ⊓
        MSBoundedFormula.rel (propToModelLHom.onRelation (.prop .dual i))
          (term1 (bvar0 .dual))).ex .dual).all .one

/-- Single `t`-invariance conjunct `∀^{s} u (t(P)(u) → P(u))`. -/
def tInvConjunct {αVar : FrameSort → Type*} {Γ : List FrameSort} (p : FrameSort × ℕ) :
    modelLang.MSBoundedFormula αVar Γ :=
  (tOperatorFormula p.1 p.2 (.inr .zero) ⟹
    MSBoundedFormula.rel (propToModelLHom.onRelation (.prop p.1 p.2))
      (term1 (bvar0 p.1))).all p.1

/-- Guard `t-INV` for a formal inequality system `S` (Step 2 of Section 4.2). -/
def InequalitySystem.tInvFormula {s : FrameSort} {αVar : FrameSort → Type*}
    {Γ : List FrameSort} (S : InequalitySystem s) : modelLang.MSBoundedFormula αVar Γ :=
  MSBoundedFormula.listInf
    ((S.stb ++ S.cvc.map ChangeVarConstraint.lhsVar).map tInvConjunct)

theorem realize_tOperatorFormula_one {F : SortedFrame.{u}} (M : SortedModel F)
    {αVar : FrameSort → Type*} {Γ : List FrameSort} (i : ℕ) (u : αVar .one ⊕ BVar Γ .one)
    (v : ∀ s, αVar s → F.carrier s) (xs : ∀ ⦃s⦄, BVar Γ s → F.carrier s) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        (tOperatorFormula .one i u) v xs ↔
      Sum.elim (v .one) (@xs .one) u ∈ closureOne F.I (M.valOne i) := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [← rhoI_lambdaI_eq_closureOne]
  simp only [tOperatorFormula, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf, realize_frameToModel,
    realize_relIFormula, realize_propAtom, MSTerm.realize_var, Sum.elim_inr,
    BVar.cons_zero, BVar.cons_succ, evalVar_cons_succ]
  rfl

theorem realize_tOperatorFormula_dual {F : SortedFrame.{u}} (M : SortedModel F)
    {αVar : FrameSort → Type*} {Γ : List FrameSort} (i : ℕ) (u : αVar .dual ⊕ BVar Γ .dual)
    (v : ∀ s, αVar s → F.carrier s) (xs : ∀ ⦃s⦄, BVar Γ s → F.carrier s) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        (tOperatorFormula .dual i u) v xs ↔
      Sum.elim (v .dual) (@xs .dual) u ∈ closureDual F.I (M.valDual i) := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [← rhoDualI_lambdaDualI_eq_closureDual]
  simp only [tOperatorFormula, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf, realize_frameToModel,
    realize_relIFormula, realize_propAtom, MSTerm.realize_var, Sum.elim_inr,
    BVar.cons_zero, BVar.cons_succ, evalVar_cons_succ]
  rfl

theorem realize_tInvConjunct_iff {F : SortedFrame.{u}} (M : SortedModel F)
    {αVar : FrameSort → Type*} {Γ : List FrameSort} (p : FrameSort × ℕ)
    (v : ∀ s, αVar s → F.carrier s) (xs : ∀ ⦃s⦄, BVar Γ s → F.carrier s) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        (tInvConjunct p) v xs ↔
      IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rcases p with ⟨sp, i⟩
  cases sp with
  | one =>
    rw [tInvConjunct, MSBoundedFormula.realize_all]
    simp only [MSBoundedFormula.realize_imp, realize_tOperatorFormula_one, realize_propAtom,
      Sum.elim_inr, BVar.cons_zero]
    rw [isGaloisAt_one, isGaloisOne_iff]
    change (closureOne F.I (M.valOne i) ⊆ M.valOne i) ↔ closureOne F.I (M.valOne i) = M.valOne i
    exact ⟨fun h ↦ Set.Subset.antisymm h (subset_closureOne _), fun h ↦ le_of_eq h⟩
  | dual =>
    rw [tInvConjunct, MSBoundedFormula.realize_all]
    simp only [MSBoundedFormula.realize_imp, realize_tOperatorFormula_dual, realize_propAtom,
      Sum.elim_inr, BVar.cons_zero]
    rw [isGaloisAt_dual, isGaloisDual_iff]
    change (closureDual F.I (M.valDual i) ⊆ M.valDual i) ↔
      closureDual F.I (M.valDual i) = M.valDual i
    exact ⟨fun h ↦ Set.Subset.antisymm h (subset_closureDual _), fun h ↦ le_of_eq h⟩

theorem InequalitySystem.realize_tInvFormula_iff {F : SortedFrame.{u}} (M : SortedModel F)
    {s : FrameSort} (S : InequalitySystem s) {αVar : FrameSort → Type*} {Γ : List FrameSort}
    (v : ∀ t, αVar t → F.carrier t) (xs : ∀ ⦃t⦄, BVar Γ t → F.carrier t) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        S.tInvFormula v xs ↔
      ∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [InequalitySystem.tInvFormula, MSBoundedFormula.realize_listInf]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    realize_tInvConjunct_iff, List.mem_append]
  constructor
  · intro h p hp
    simp only [InequalitySystem.isConstrained_def, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, beq_iff_eq] at hp
    rcases hp with hstb | ⟨c, hc, rfl⟩
    · exact h p (.inl hstb)
    · exact h c.lhsVar (.inr ⟨c, hc, rfl⟩)
  · intro h p hp
    apply h p
    simp only [InequalitySystem.isConstrained_def, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, beq_iff_eq]
    rcases hp with hstb | ⟨c, hc, rfl⟩
    · exact .inl hstb
    · exact .inr ⟨c, hc, rfl⟩

/-- Ordering-respecting change-of-variables disjointness invariant preserved by every
`SoundReductionStep`: every `c ∈ S.cvc` has `c.rhsVar` absent from `ant` and `cons`, and each
newly introduced `c₂` has distinct `rhsVar` from earlier `c₁` and `c₂.lhsVar` fresh wrt `c₁`. -/
def InequalitySystem.WellFormedCvc {s : FrameSort} (S : InequalitySystem s) : Prop :=
  (∀ c ∈ S.cvc, c.rhsVar ∉ S.ant.vars ∧ c.rhsVar ∉ S.cons.vars) ∧
  S.cvc.Pairwise fun c₁ c₂ ↦
    c₁.rhsVar ≠ c₂.rhsVar ∧ c₂.lhsVar ≠ c₁.rhsVar ∧ c₂.lhsVar ≠ c₁.lhsVar

lemma InequalitySystem.ofSequent_wellFormedCvc {s : FrameSort} (seq : SortedSequent s) :
    (InequalitySystem.ofSequent seq).WellFormedCvc :=
  ⟨(fun _ hc ↦ by cases hc), List.Pairwise.nil⟩

private lemma vars_rewriteDoublePrimeInter {s : FrameSort} {η ζ φ' : SortedFormula s}
    (h : φ' ∈ SortedFormula.rewriteDoublePrimeInter false η ζ) :
    φ'.vars ⊆ (SortedFormula.inter η ζ).closure.vars := by
  change φ' ∈ match η.unwrapDoublePrime, ζ.unwrapDoublePrime with
    | some η₀, some ζ₀ => [SortedFormula.inter η₀.closure ζ₀.closure]
    | _, _ => [] at h
  cases hη : η.unwrapDoublePrime with
  | none => rw [hη] at h; cases h
  | some η₀ =>
    cases hζ : ζ.unwrapDoublePrime with
    | none => rw [hη, hζ] at h; cases h
    | some ζ₀ =>
      rw [hη, hζ] at h
      obtain rfl := List.mem_singleton.mp h
      have h1 : η₀.closure.vars ⊆ η.vars := by
        cases s <;> cases η with
        | prime a =>
          cases a with
          | prime a₀ =>
            obtain rfl : η₀ = a₀ := Option.some.inj hη.symm
            intro r hr; exact hr
          | _ => cases hη
        | _ => cases hη
      have h2 : ζ₀.closure.vars ⊆ ζ.vars := by
        cases s <;> cases ζ with
        | prime b =>
          cases b with
          | prime b₀ =>
            obtain rfl : ζ₀ = b₀ := Option.some.inj hζ.symm
            intro r hr; exact hr
          | _ => cases hζ
        | _ => cases hζ
      intro r hr
      have hcl : (SortedFormula.inter η ζ).closure.vars = η.vars ∪ ζ.vars := by
        cases s <;> rfl
      rw [hcl]
      exact Finset.union_subset_union h1 h2 hr

private lemma mem_ite_singleton_vars {α : Type*} {b : Bool} {x y : α}
    (h : x ∈ (if b = true then [y] else [])) : x = y := by
  split_ifs at h with hb
  · exact List.mem_singleton.mp h
  · cases h

private lemma vars_headRewrites_prime_prime_one (constrained : FrameSort × ℕ → Bool)
    (c : SortedFormula .one) {φ' : SortedFormula .one}
    (h : φ' ∈ (SortedFormula.prime (s := .one) (.prime c)).headRewrites constrained false) :
    φ'.vars ⊆ (SortedFormula.prime (s := .one) (.prime c)).vars := by
  cases c with
  | boxMinus d =>
    cases d with
    | var _ => obtain rfl := mem_ite_singleton_vars h; exact fun r hr ↦ hr
    | _ => cases h
  | prime d =>
    cases d with
    | var _ => obtain rfl := List.mem_singleton.mp h; exact fun r hr ↦ hr
    | _ => cases h
  | inter η ζ => exact vars_rewriteDoublePrimeInter (s := .one) h
  | _ => cases h

private lemma vars_headRewrites_prime_prime_dual (constrained : FrameSort × ℕ → Bool)
    (c : SortedFormula .dual) {φ' : SortedFormula .dual}
    (h : φ' ∈ (SortedFormula.prime (s := .dual) (.prime c)).headRewrites constrained false) :
    φ'.vars ⊆ (SortedFormula.prime (s := .dual) (.prime c)).vars := by
  cases c with
  | boxVert d =>
    cases d with
    | var _ => obtain rfl := mem_ite_singleton_vars h; exact fun r hr ↦ hr
    | _ => cases h
  | prime d =>
    cases d with
    | var _ => obtain rfl := List.mem_singleton.mp h; exact fun r hr ↦ hr
    | _ => cases h
  | inter η ζ => exact vars_rewriteDoublePrimeInter (s := .dual) h
  | _ => cases h

private lemma vars_headRewrites_prime_tdown (constrained : FrameSort × ℕ → Bool)
    (c : SortedFormula .one) {φ' : SortedFormula .one}
    (h : φ' ∈ (SortedFormula.prime (s := .one) (.tdown c)).headRewrites constrained false) :
    φ'.vars ⊆ (SortedFormula.prime (s := .one) (.tdown c)).vars := by
  cases c with
  | prime d =>
    cases d with
    | prime α => obtain rfl := List.mem_singleton.mp h; exact fun r hr ↦ hr
    | _ => cases h
  | var _ => obtain rfl := mem_ite_singleton_vars h; exact fun r hr ↦ hr
  | _ => cases h

private lemma vars_headRewrites_prime_one (constrained : FrameSort × ℕ → Bool)
    (a : SortedFormula .dual) {φ' : SortedFormula .one}
    (h : φ' ∈ (SortedFormula.prime (s := .one) a).headRewrites constrained false) :
    φ'.vars ⊆ (SortedFormula.prime (s := .one) a).vars := by
  cases a with
  | diaMinus c =>
    cases c with
    | prime α =>
      obtain rfl := List.mem_singleton.mp h
      exact fun r hr ↦ hr
    | var _ => obtain rfl := mem_ite_singleton_vars h; exact fun r hr ↦ hr
    | _ => cases h
  | prime c => exact vars_headRewrites_prime_prime_one constrained c h
  | union η ζ => obtain rfl := List.mem_singleton.mp h; exact fun r hr ↦ hr
  | tdown c => exact vars_headRewrites_prime_tdown constrained c h
  | _ => cases h

private lemma vars_headRewrites_prime_dual (constrained : FrameSort × ℕ → Bool)
    (b : SortedFormula .one) {φ' : SortedFormula .dual}
    (h : φ' ∈ (SortedFormula.prime (s := .dual) b).headRewrites constrained false) :
    φ'.vars ⊆ (SortedFormula.prime (s := .dual) b).vars := by
  cases b with
  | diaVert c =>
    cases c with
    | prime β =>
      obtain rfl := List.mem_singleton.mp h
      exact fun r hr ↦ hr
    | var _ => obtain rfl := mem_ite_singleton_vars h; exact fun r hr ↦ hr
    | _ => cases h
  | prime c => exact vars_headRewrites_prime_prime_dual constrained c h
  | union η ζ => obtain rfl := List.mem_singleton.mp h; exact fun r hr ↦ hr
  | _ => cases h

private lemma vars_headRewrites_subset (constrained : FrameSort × ℕ → Bool) :
    ∀ {s : FrameSort} {φ φ' : SortedFormula s},
      φ' ∈ φ.headRewrites constrained false → φ'.vars ⊆ φ.vars
  | .one, φ, _, h => by
    cases φ with
    | prime a => exact vars_headRewrites_prime_one constrained a h
    | boxMinus a =>
      cases a with
      | inter _ _ => obtain rfl := List.mem_singleton.mp h; exact fun r hr ↦ hr
      | _ => cases h
    | impPow a b =>
      cases a with
      | var _ =>
        cases b with
        | var _ => obtain rfl := mem_ite_singleton_vars h; exact fun r hr ↦ hr
        | impPow c d =>
          cases c with
          | var _ => cases d with | var _ => cases h | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | .dual, φ, _, h => by
    cases φ with
    | prime b => exact vars_headRewrites_prime_dual constrained b h
    | boxVert a =>
      cases a with
      | inter _ _ => obtain rfl := List.mem_singleton.mp h; exact fun r hr ↦ hr
      | _ => cases h
    | _ => cases h

private lemma vars_subRewrites_subset (constrained : FrameSort × ℕ → Bool) :
    ∀ {s : FrameSort} (φ : SortedFormula s) {φ' : SortedFormula s},
      φ' ∈ φ.subRewrites constrained false → φ'.vars ⊆ φ.vars
  | _, .var _ _, _, h | _, .top _, _, h | _, .bot _, _, h => vars_headRewrites_subset constrained h
  | _, .inter a b, _, h | _, .union a b, _, h | _, .odot a b, _, h
  | _, .impPow a b, _, h | _, .tright a b, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_append.mp hsub with hl | hr
      · rcases List.mem_map.mp hl with ⟨a', ha', rfl⟩
        exact Finset.union_subset_union_left (vars_subRewrites_subset constrained a ha')
      · rcases List.mem_map.mp hr with ⟨b', hb', rfl⟩
        exact Finset.union_subset_union_right (vars_subRewrites_subset constrained b hb')
  | _, .prime a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      exact vars_subRewrites_subset constrained a ha'
  | _, .diaVert a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih
  | _, .bboxOne a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih
  | _, .boxMinus a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih
  | _, .bnegPow a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih
  | _, .diaMinus a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih
  | _, .bboxDual a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih
  | _, .boxVert a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih
  | _, .tdown a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact vars_headRewrites_subset constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      have ih := vars_subRewrites_subset constrained a ha'; exact ih

private lemma substDoublePrimed_prime_one_var (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .prime (.var .one j)) →
      (SortedFormula.prime (s := .one) φ).substDoublePrimed p =
        .prime (φ.substDoublePrimed p)
  | .prime (.var .one j), h => absurd rfl (h j)
  | .var _ _, _ | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _
  | .diaMinus _, _ | .bboxDual _, _ | .boxVert _, _ | .tdown _, _ | .tright _ _, _
  | .prime (.top _), _ | .prime (.bot _), _ | .prime (.inter _ _), _ | .prime (.union _ _), _
  | .prime (.prime _), _ | .prime (.diaVert _), _ | .prime (.bboxOne _), _
  | .prime (.boxMinus _), _ | .prime (.bnegPow _), _ | .prime (.odot _ _), _
  | .prime (.impPow _ _), _ => rfl

private lemma substDoublePrimed_prime_dual_var (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .prime (.var .dual j)) →
      (SortedFormula.prime (s := .dual) φ).substDoublePrimed p =
        .prime (φ.substDoublePrimed p)
  | .prime (.var .dual j), h => absurd rfl (h j)
  | .var _ _, _ | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _
  | .diaVert _, _ | .bboxOne _, _ | .boxMinus _, _ | .bnegPow _, _ | .odot _ _, _
  | .impPow _ _, _ | .prime (.top _), _ | .prime (.bot _), _ | .prime (.inter _ _), _
  | .prime (.union _ _), _ | .prime (.prime _), _ | .prime (.diaMinus _), _
  | .prime (.bboxDual _), _ | .prime (.boxVert _), _ | .prime (.tdown _), _
  | .prime (.tright _ _), _ => rfl

private lemma vars_substDoublePrimed_subset (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s), (φ.substDoublePrimed p).vars ⊆ φ.vars
  | _, .var _ _ | _, .top _ | _, .bot _ => Finset.Subset.rfl
  | _, .inter a b | _, .union a b | _, .odot a b | _, .impPow a b | _, .tright a b =>
    Finset.union_subset_union (vars_substDoublePrimed_subset p a)
      (vars_substDoublePrimed_subset p b)
  | .one, .prime φ => by
    let φ₀ : SortedFormula .dual := φ
    by_cases h : ∃ j, φ₀ = .prime (.var .one j)
    · rcases h with ⟨j, hj⟩
      have h_eq : φ = .prime (.var .one j) := hj; subst h_eq
      change (if (.one, j) = p then SortedFormula.var .one j
          else .prime (.prime (.var .one j))).vars ⊆ ({(.one, j)} : Finset _)
      split_ifs <;> exact fun r hr ↦ hr
    · have hne : ∀ j, φ₀ ≠ .prime (.var .one j) := fun j heq ↦ h ⟨j, heq⟩
      change ((SortedFormula.prime (s := .one) φ₀).substDoublePrimed p).vars ⊆ φ₀.vars
      rw [substDoublePrimed_prime_one_var p φ₀ hne]
      exact vars_substDoublePrimed_subset p φ₀
  | .dual, .prime φ => by
    let φ₀ : SortedFormula .one := φ
    by_cases h : ∃ j, φ₀ = .prime (.var .dual j)
    · rcases h with ⟨j, hj⟩
      have h_eq : φ = .prime (.var .dual j) := hj; subst h_eq
      change (if (.dual, j) = p then SortedFormula.var .dual j
          else .prime (.prime (.var .dual j))).vars ⊆ ({(.dual, j)} : Finset _)
      split_ifs <;> exact fun r hr ↦ hr
    · have hne : ∀ j, φ₀ ≠ .prime (.var .dual j) := fun j heq ↦ h ⟨j, heq⟩
      change ((SortedFormula.prime (s := .dual) φ₀).substDoublePrimed p).vars ⊆ φ₀.vars
      rw [substDoublePrimed_prime_dual_var p φ₀ hne]
      exact vars_substDoublePrimed_subset p φ₀
  | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a =>
    vars_substDoublePrimed_subset p a

private lemma substSinglePrimed_prime_one_var (p : FrameSort × ℕ) (qIdx : ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .var .dual j) → (∀ j, φ ≠ .prime (.var .one j)) →
      (SortedFormula.prime (s := .one) φ).substSinglePrimed p qIdx =
        .prime (φ.substSinglePrimed p qIdx)
  | .var .dual j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .one j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaMinus _, _, _ | .bboxDual _, _, _ | .boxVert _, _, _ | .tdown _, _, _
  | .tright _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaVert _), _, _ | .prime (.bboxOne _), _, _ | .prime (.boxMinus _), _, _
  | .prime (.bnegPow _), _, _ | .prime (.odot _ _), _, _ | .prime (.impPow _ _), _, _ => rfl

private lemma substSinglePrimed_prime_dual_var (p : FrameSort × ℕ) (qIdx : ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .var .one j) → (∀ j, φ ≠ .prime (.var .dual j)) →
      (SortedFormula.prime (s := .dual) φ).substSinglePrimed p qIdx =
        .prime (φ.substSinglePrimed p qIdx)
  | .var .one j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .dual j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaVert _, _, _ | .bboxOne _, _, _ | .boxMinus _, _, _ | .bnegPow _, _, _
  | .odot _ _, _, _ | .impPow _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaMinus _), _, _ | .prime (.bboxDual _), _, _ | .prime (.boxVert _), _, _
  | .prime (.tdown _), _, _ | .prime (.tright _ _), _, _ => rfl

private lemma occursOnlySinglePrimed_prime_one_var (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .var .dual j) → (∀ j, φ ≠ .prime (.var .one j)) →
      (SortedFormula.prime (s := .one) φ).occursOnlySinglePrimed p =
        φ.occursOnlySinglePrimed p
  | .var .dual j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .one j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaMinus _, _, _ | .bboxDual _, _, _ | .boxVert _, _, _ | .tdown _, _, _
  | .tright _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaVert _), _, _ | .prime (.bboxOne _), _, _ | .prime (.boxMinus _), _, _
  | .prime (.bnegPow _), _, _ | .prime (.odot _ _), _, _ | .prime (.impPow _ _), _, _ => rfl

private lemma occursOnlySinglePrimed_prime_dual_var (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .var .one j) → (∀ j, φ ≠ .prime (.var .dual j)) →
      (SortedFormula.prime (s := .dual) φ).occursOnlySinglePrimed p =
        φ.occursOnlySinglePrimed p
  | .var .one j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .dual j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaVert _, _, _ | .bboxOne _, _, _ | .boxMinus _, _, _ | .bnegPow _, _, _
  | .odot _ _, _, _ | .impPow _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaMinus _), _, _ | .prime (.bboxDual _), _, _ | .prime (.boxVert _), _, _
  | .prime (.tdown _), _, _ | .prime (.tright _ _), _, _ => rfl

private lemma mem_vars_substSinglePrimed (p : FrameSort × ℕ) (qIdx : ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.occursOnlySinglePrimed p = true →
      ∀ r ∈ (φ.substSinglePrimed p qIdx).vars,
        r = (p.1.flip, qIdx) ∨ (r ∈ φ.vars ∧ r ≠ p)
  | s', .var _ i, h, r, hr => by
    change r ∈ ({(s', i)} : Finset _) at hr
    rw [Finset.mem_singleton] at hr; subst hr
    have hne : (s', i) ≠ p := bne_iff_ne.mp h
    exact .inr ⟨Finset.mem_singleton_self _, hne⟩
  | _, .top _, _, r, hr | _, .bot _, _, r, hr => by
    change r ∈ (∅ : Finset _) at hr; cases hr
  | _, .inter a b, h, r, hr | _, .union a b, h, r, hr
  | _, .odot a b, h, r, hr | _, .impPow a b, h, r, hr | _, .tright a b, h, r, hr => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    have hr' : r ∈ (a.substSinglePrimed p qIdx).vars ∪ (b.substSinglePrimed p qIdx).vars := hr
    rw [Finset.mem_union] at hr'
    rcases hr' with ha' | hb'
    · rcases mem_vars_substSinglePrimed p qIdx a ha r ha' with rfl | ⟨hm, hne⟩
      · exact .inl rfl
      · exact .inr ⟨Finset.mem_union.mpr (.inl hm), hne⟩
    · rcases mem_vars_substSinglePrimed p qIdx b hb r hb' with rfl | ⟨hm, hne⟩
      · exact .inl rfl
      · exact .inr ⟨Finset.mem_union.mpr (.inr hm), hne⟩
  | .one, .prime a, h, r, hr => by
    let a₀ : SortedFormula .dual := a
    by_cases h₁ : ∃ j, a₀ = .var .dual j
    · rcases h₁ with ⟨j, hj⟩
      have ha_eq : a = .var .dual j := hj; subst ha_eq
      change r ∈ (if (.dual, j) = p then SortedFormula.var .one qIdx
          else .prime (.var .dual j)).vars at hr
      split_ifs at hr with heq
      · obtain rfl := Finset.mem_singleton.mp hr
        rw [← heq]; exact .inl rfl
      · obtain rfl := Finset.mem_singleton.mp hr
        exact .inr ⟨Finset.mem_singleton_self _, fun h0 ↦ heq (show (.dual, j) = p from by
          have := h0; rwa [FrameSort.flip_one] at this)⟩
    · by_cases h₂ : ∃ j, a₀ = .prime (.var .one j)
      · rcases h₂ with ⟨j, hj⟩
        have ha_eq : a = .prime (.var .one j) := hj; subst ha_eq
        have hne : (.one, j) ≠ p := bne_iff_ne.mp h
        change r ∈ ({(.one, j)} : Finset _) at hr
        obtain rfl := Finset.mem_singleton.mp hr
        exact .inr ⟨Finset.mem_singleton_self _, hne⟩
      · have hn₁ : ∀ j, a₀ ≠ .var .dual j := fun j h0 ↦ h₁ ⟨j, h0⟩
        have hn₂ : ∀ j, a₀ ≠ .prime (.var .one j) := fun j h0 ↦ h₂ ⟨j, h0⟩
        change (SortedFormula.prime (s := .one) a₀).occursOnlySinglePrimed p = true at h
        change r ∈ ((SortedFormula.prime (s := .one) a₀).substSinglePrimed p qIdx).vars at hr
        rw [occursOnlySinglePrimed_prime_one_var p a₀ hn₁ hn₂] at h
        rw [substSinglePrimed_prime_one_var p qIdx a₀ hn₁ hn₂] at hr
        exact mem_vars_substSinglePrimed p qIdx a₀ h r hr
  | .dual, .prime b, h, r, hr => by
    let b₀ : SortedFormula .one := b
    by_cases h₁ : ∃ j, b₀ = .var .one j
    · rcases h₁ with ⟨j, hj⟩
      have hb_eq : b = .var .one j := hj; subst hb_eq
      change r ∈ (if (.one, j) = p then SortedFormula.var .dual qIdx
          else .prime (.var .one j)).vars at hr
      split_ifs at hr with heq
      · obtain rfl := Finset.mem_singleton.mp hr
        rw [← heq]; exact .inl rfl
      · obtain rfl := Finset.mem_singleton.mp hr
        exact .inr ⟨Finset.mem_singleton_self _, fun h0 ↦ heq (show (.one, j) = p from by
          have := h0; rwa [FrameSort.flip_dual] at this)⟩
    · by_cases h₂ : ∃ j, b₀ = .prime (.var .dual j)
      · rcases h₂ with ⟨j, hj⟩
        have hb_eq : b = .prime (.var .dual j) := hj; subst hb_eq
        have hne : (.dual, j) ≠ p := bne_iff_ne.mp h
        change r ∈ ({(.dual, j)} : Finset _) at hr
        obtain rfl := Finset.mem_singleton.mp hr
        exact .inr ⟨Finset.mem_singleton_self _, hne⟩
      · have hn₁ : ∀ j, b₀ ≠ .var .one j := fun j h0 ↦ h₁ ⟨j, h0⟩
        have hn₂ : ∀ j, b₀ ≠ .prime (.var .dual j) := fun j h0 ↦ h₂ ⟨j, h0⟩
        change (SortedFormula.prime (s := .dual) b₀).occursOnlySinglePrimed p = true at h
        change r ∈ ((SortedFormula.prime (s := .dual) b₀).substSinglePrimed p qIdx).vars at hr
        rw [occursOnlySinglePrimed_prime_dual_var p b₀ hn₁ hn₂] at h
        rw [substSinglePrimed_prime_dual_var p qIdx b₀ hn₁ hn₂] at hr
        exact mem_vars_substSinglePrimed p qIdx b₀ h r hr
  | _, .diaVert a, h, r, hr | _, .bboxOne a, h, r, hr | _, .boxMinus a, h, r, hr
  | _, .bnegPow a, h, r, hr | _, .diaMinus a, h, r, hr | _, .bboxDual a, h, r, hr
  | _, .boxVert a, h, r, hr | _, .tdown a, h, r, hr =>
    mem_vars_substSinglePrimed p qIdx a h r hr

theorem SoundReductionStep.wellFormedCvc {s : FrameSort} {S₁ S₂ : InequalitySystem s}
    (hstep : SoundReductionStep S₁ S₂) (hwf : S₁.WellFormedCvc) : S₂.WellFormedCvc := by
  rcases hwf with ⟨hc, hpw⟩
  cases hstep with
  | r1 => exact ⟨hc, hpw⟩
  | r7_diaVert | r7_diaMinus =>
    refine ⟨fun c hmem ↦ ?_, hpw⟩
    rcases hc c hmem with ⟨ha, hco⟩
    exact ⟨fun hm ↦ ha hm, fun hm ↦ hco hm⟩
  | r7_imp _ _ α η ζ =>
    refine ⟨fun c hmem ↦ ?_, hpw⟩
    rcases hc c hmem with ⟨ha, hco⟩
    have hco' : c.rhsVar ∉ η.vars ∪ ζ.vars := hco
    rw [Finset.mem_union, not_or] at hco'
    refine ⟨fun hm ↦ ?_, hco'.2⟩
    have hm' : c.rhsVar ∈ η.vars ∪ α.vars := hm
    rw [Finset.mem_union] at hm'
    rcases hm' with hη | hα
    · exact hco'.1 hη
    · exact ha hα
  | r2 _ _ ζ cons _ =>
    refine ⟨fun c hmem ↦ ?_, hpw⟩
    rcases hc c hmem with ⟨ha, hco⟩
    refine ⟨fun hm ↦ ha ?_, hco⟩
    cases s <;> exact hm
  | r4 _ _ ant cons p _ _ =>
    refine ⟨fun c hmem ↦ ?_, hpw⟩
    rcases hc c hmem with ⟨ha, hco⟩
    exact ⟨fun hm ↦ ha (vars_substDoublePrimed_subset p ant hm),
      fun hm ↦ hco (vars_substDoublePrimed_subset p cons hm)⟩
  | r5_ant stb cvc ant ant' cons hrew =>
    refine ⟨fun c hmem ↦ ?_, hpw⟩
    rcases hc c hmem with ⟨ha, hco⟩
    exact ⟨fun hm ↦ ha (vars_subRewrites_subset _ ant hrew hm), hco⟩
  | r5_cons stb cvc ant cons cons' hrew =>
    refine ⟨fun c hmem ↦ ?_, hpw⟩
    rcases hc c hmem with ⟨ha, hco⟩
    exact ⟨ha, fun hm ↦ hco (vars_subRewrites_subset _ cons hrew hm)⟩
  | r6 stb cvc ant cons p qIdx hoccurs hsp hfresh =>
    let S₁ : InequalitySystem s := ⟨stb, cvc, ant, cons⟩
    have hq_ne_p : (p.1.flip, qIdx) ≠ p := fun h ↦ by
      have hf := congrArg Prod.fst h
      cases hp : p.1 <;> simp [hp] at hf
    let cNew : ChangeVarConstraint := ⟨p.1.flip, qIdx, p.2⟩
    have hcNew_rhs : cNew.rhsVar = p :=
      Prod.ext (FrameSort.flip_flip p.1) rfl
    have hcNew_lhs : cNew.lhsVar = (p.1.flip, qIdx) := rfl
    refine ⟨fun c hmem ↦ ?_, ?_⟩
    · rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hcin | rfl
      · rcases hc c hcin with ⟨ha, hco⟩
        have hcrhs_ne_q : c.rhsVar ≠ (p.1.flip, qIdx) := fun heq ↦
          hfresh (heq ▸ (InequalitySystem.mem_cvc_vars (S := S₁) hcin).2)
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
        · rcases mem_vars_substSinglePrimed p qIdx ant hsp.1 c.rhsVar hm with hq | ⟨hm', _⟩
          · exact hcrhs_ne_q hq
          · exact ha hm'
        · rcases mem_vars_substSinglePrimed p qIdx cons hsp.2 c.rhsVar hm with hq | ⟨hm', _⟩
          · exact hcrhs_ne_q hq
          · exact hco hm'
      · rw [hcNew_rhs]
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
        · rcases mem_vars_substSinglePrimed p qIdx ant hsp.1 p hm with hq | ⟨_, hne⟩
          · exact hq_ne_p hq.symm
          · exact hne rfl
        · rcases mem_vars_substSinglePrimed p qIdx cons hsp.2 p hm with hq | ⟨_, hne⟩
          · exact hq_ne_p hq.symm
          · exact hne rfl
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hc₂
      have hv := InequalitySystem.mem_cvc_vars (S := S₁) hc₁
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        rw [hcNew_rhs] at heq
        rcases hc c₁ hc₁ with ⟨ha, hco⟩
        rcases hoccurs with hpa | hpc
        · exact ha (heq ▸ hpa)
        · exact hco (heq ▸ hpc)
      · intro heq; exact hfresh (hcNew_lhs ▸ heq ▸ hv.2)
      · intro heq; exact hfresh (hcNew_lhs ▸ heq ▸ hv.1)

theorem SoundReduces.wellFormedCvc {s : FrameSort} {S₁ S₂ : InequalitySystem s}
    (hred : SoundReduces S₁ S₂) (hwf : S₁.WellFormedCvc) : S₂.WellFormedCvc := by
  induction hred with
  | refl => exact hwf
  | tail _ hstep ih => exact hstep.wellFormedCvc ih

/-- Update a `SortedModel` along a list of change-of-variables constraints from tail to head so
that later constraints are satisfied before earlier ones propagate. -/
def applyCvcList {F : SortedFrame.{u}} :
    List ChangeVarConstraint → SortedModel F → SortedModel F
  | [], M => M
  | c :: cs, M =>
    let M' := applyCvcList cs M
    M'.updateAt c.sort.flip c.rhsIdx (galoisAt F.I c.sort (M'.valAt c.sort c.lhsIdx))

private lemma applyCvcList_props {F : SortedFrame.{u}} (M : SortedModel F) :
    ∀ cs : List ChangeVarConstraint,
      cs.Pairwise (fun c₁ c₂ ↦
        c₁.rhsVar ≠ c₂.rhsVar ∧ c₂.lhsVar ≠ c₁.rhsVar ∧ c₂.lhsVar ≠ c₁.lhsVar) →
      (∀ c ∈ cs, IsGaloisAt F.I c.sort (M.valAt c.sort c.lhsIdx)) →
      (∀ r : FrameSort × ℕ, (∀ c ∈ cs, r ≠ c.rhsVar) →
        (applyCvcList cs M).valAt r.1 r.2 = M.valAt r.1 r.2) ∧
      (∀ r : FrameSort × ℕ, IsGaloisAt F.I r.1 (M.valAt r.1 r.2) →
        IsGaloisAt F.I r.1 ((applyCvcList cs M).valAt r.1 r.2)) ∧
      (∀ c ∈ cs, c.Holds (applyCvcList cs M))
  | [], _, _ => ⟨fun _ _ ↦ rfl, fun _ h ↦ h, fun _ hc ↦ by cases hc⟩
  | c :: cs, hpw, hgal => by
    rw [List.pairwise_cons] at hpw
    have ih := applyCvcList_props M cs hpw.2 fun d hd ↦ hgal d (List.mem_cons_of_mem c hd)
    let M' := applyCvcList cs M
    let valNew := galoisAt F.I c.sort (M'.valAt c.sort c.lhsIdx)
    let M'' := M'.updateAt c.sort.flip c.rhsIdx valNew
    have hcl_ne_cr : c.lhsVar ≠ c.rhsVar := by
      intro h; have hs := congrArg Prod.fst h
      cases hcs : c.sort <;>
        change (c.sort, c.lhsIdx).1 = (c.sort.flip, c.rhsIdx).1 at hs <;>
        simp [hcs] at hs
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hrc : r ≠ c.rhsVar := hr c List.mem_cons_self
      have hr' : ∀ d ∈ cs, r ≠ d.rhsVar := fun d hd ↦ hr d (List.mem_cons_of_mem c hd)
      change (M'.updateAt c.sort.flip c.rhsIdx valNew).valAt r.1 r.2 = M.valAt r.1 r.2
      rw [M'.valAt_updateAt_ne hrc.symm valNew, ih.1 r hr']
    · intro r hr
      by_cases hrc : r = c.rhsVar
      · subst hrc
        change IsGaloisAt F.I c.sort.flip
          ((M'.updateAt c.sort.flip c.rhsIdx valNew).valAt c.sort.flip c.rhsIdx)
        rw [M'.valAt_updateAt_self c.sort.flip c.rhsIdx valNew]
        exact isGaloisAt_galoisAt _
      · change IsGaloisAt F.I r.1 ((M'.updateAt c.sort.flip c.rhsIdx valNew).valAt r.1 r.2)
        rw [M'.valAt_updateAt_ne (Ne.symm hrc) valNew]
        exact ih.2.1 r hr
    · intro d hd
      rcases List.mem_cons.mp hd with hdc | hdcs
      · subst hdc
        have hM''l : M''.valAt d.sort d.lhsIdx = M'.valAt d.sort d.lhsIdx :=
          M'.valAt_updateAt_ne hcl_ne_cr.symm valNew
        have hM''r : M''.valAt d.sort.flip d.rhsIdx = valNew :=
          M'.valAt_updateAt_self d.sort.flip d.rhsIdx valNew
        have hgalM' : IsGaloisAt F.I d.sort (M'.valAt d.sort d.lhsIdx) :=
          ih.2.1 d.lhsVar (hgal d List.mem_cons_self)
        have hcl_eq : closureAt F.I d.sort (M'.valAt d.sort d.lhsIdx) =
            M'.valAt d.sort d.lhsIdx := isGaloisAt_iff.mp hgalM'
        rcases d with ⟨ds, dl, dr⟩
        cases ds with
        | one =>
          change M''.valOne dl = polarDual F.I (M''.valDual dr)
          have h1 : M''.valOne dl = M'.valOne dl := hM''l
          have h2 : M''.valDual dr = polarOne F.I (M'.valOne dl) := hM''r
          rw [h1, h2]
          change M'.valOne dl = closureOne F.I (M'.valOne dl)
          exact hcl_eq.symm
        | dual =>
          change M''.valDual dl = polarOne F.I (M''.valOne dr)
          have h1 : M''.valDual dl = M'.valDual dl := hM''l
          have h2 : M''.valOne dr = polarDual F.I (M'.valDual dl) := hM''r
          rw [h1, h2]
          change M'.valDual dl = closureDual F.I (M'.valDual dl)
          exact hcl_eq.symm
      · have hrel := hpw.1 d hdcs
        have hne_rhs : c.rhsVar ≠ d.rhsVar := hrel.1
        have hne_lhs : d.lhsVar ≠ c.rhsVar := hrel.2.1
        have hdM : d.Holds M' := ih.2.2 d hdcs
        have hM''l : M''.valAt d.lhsVar.1 d.lhsVar.2 = M'.valAt d.lhsVar.1 d.lhsVar.2 :=
          M'.valAt_updateAt_ne hne_lhs.symm valNew
        have hM''r : M''.valAt d.rhsVar.1 d.rhsVar.2 = M'.valAt d.rhsVar.1 d.rhsVar.2 :=
          M'.valAt_updateAt_ne hne_rhs valNew
        rcases d with ⟨ds, dl, dr⟩
        cases ds with
        | one =>
          change M''.valOne dl = polarDual F.I (M''.valDual dr)
          change M'.valOne dl = polarDual F.I (M'.valDual dr) at hdM
          have h1 : M''.valOne dl = M'.valOne dl := hM''l
          have h2 : M''.valDual dr = M'.valDual dr := hM''r
          rw [h1, h2]; exact hdM
        | dual =>
          change M''.valDual dl = polarOne F.I (M''.valOne dr)
          change M'.valDual dl = polarOne F.I (M'.valOne dr) at hdM
          have h1 : M''.valDual dl = M'.valDual dl := hM''l
          have h2 : M''.valOne dr = M'.valOne dr := hM''r
          rw [h1, h2]; exact hdM

/-- Repair a model `M` satisfying `t-INV` for `S` into a model satisfying all `S.cvc` equations
while agreeing with `M` on `S.ant.vars` and `S.cons.vars`. -/
def InequalitySystem.applyCvcModel {s : FrameSort} (S : InequalitySystem s)
    {F : SortedFrame.{u}} (M : SortedModel F) : SortedModel F :=
  applyCvcList S.cvc M

theorem InequalitySystem.applyCvcModel_satisfies {s : FrameSort} (S : InequalitySystem s)
    (hwf : S.WellFormedCvc) {F : SortedFrame.{u}} (M : SortedModel F)
    (hgal : ∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) :
    S.SatisfiesConstraints (S.applyCvcModel M) ∧
    S.ant.evalSet (S.applyCvcModel M) = S.ant.evalSet M ∧
    S.cons.evalSet (S.applyCvcModel M) = S.cons.evalSet M := by
  have hgal_cvc : ∀ c ∈ S.cvc, IsGaloisAt F.I c.sort (M.valAt c.sort c.lhsIdx) := by
    intro c hc
    apply hgal c.lhsVar
    rw [InequalitySystem.isConstrained_def, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨c, hc, beq_self_eq_true _⟩
  have hprops := applyCvcList_props M S.cvc hwf.2 hgal_cvc
  refine ⟨⟨fun p hp ↦ ?_, hprops.2.2⟩, ?_, ?_⟩
  · have hp_gal : IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      apply hgal p
      rw [InequalitySystem.isConstrained_def, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl hp
    have hcl := isGaloisAt_iff.mp (hprops.2.1 p hp_gal)
    exact subset_of_eq hcl
  · apply SortedFormula.evalSet_eq_of_agreeOn
    intro r hr
    exact hprops.1 r fun c hc heq ↦ (hwf.1 c hc).1 (heq ▸ hr)
  · apply SortedFormula.evalSet_eq_of_agreeOn
    intro r hr
    exact hprops.1 r fun c hc heq ↦ (hwf.1 c hc).2 (heq ▸ hr)

/-- Guarded second-order translation body `(t-INV ∧ ST_u(ant)) → ST_u(cons)` in `modelLang`
(Equations `\eqref{guarded second order}` and `\eqref{guarded second order dual}`). -/
def InequalitySystem.guardedSOBody {s : FrameSort} (S : InequalitySystem s)
    {αVar : FrameSort → Type*} {Γ : List FrameSort} (u : αVar s ⊕ BVar Γ s) :
    modelLang.MSBoundedFormula αVar Γ :=
  (S.tInvFormula ⊓ S.ant.stdTrans u) ⟹ S.cons.stdTrans u

/-- Closed world-quantified guarded second-order formula `∀^s x (t-INV ∧ ST_x(ant) → ST_x(cons))`
in `modelLang`. -/
def InequalitySystem.guardedSOFirstOrder {s : FrameSort} (S : InequalitySystem s) :
    modelLang.MSSentence :=
  (S.guardedSOBody (αVar := fun _ ↦ Empty) (Γ := [s]) (.inr .zero)).all s

/-- Guarded second-order frame validity of `S` on `F` (Equations `\eqref{guarded second order}`
and `\eqref{guarded second order dual}`). -/
def InequalitySystem.GuardedSOValid {s : FrameSort} (S : InequalitySystem s)
    (F : SortedFrame.{u}) : Prop :=
  ∀ M : SortedModel F,
    @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
      S.guardedSOFirstOrder (fun _ ↦ Empty.elim)

theorem InequalitySystem.realize_guardedSOFirstOrder_iff {s : FrameSort}
    (S : InequalitySystem s) {F : SortedFrame.{u}} (M : SortedModel F) :
    @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
        S.guardedSOFirstOrder (fun _ ↦ Empty.elim) ↔
      ((∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) →
        S.mainSequent.ValidInModel M) := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [InequalitySystem.guardedSOFirstOrder, MSFormula.realize_iff,
    MSBoundedFormula.realize_all]
  simp only [InequalitySystem.guardedSOBody, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_inf, InequalitySystem.realize_tInvFormula_iff,
    SortedFormula.realize_stdTrans, Sum.elim_inr, BVar.cons_zero]
  constructor
  · intro h hgal w hwa
    exact h w ⟨hgal, hwa⟩
  · intro h w ⟨hgal, hwa⟩
    exact h hgal hwa

/-- Adequacy of the guarded second-order translation (Step 3 of Section 4.2): under
`S.WellFormedCvc`, guarded second-order validity `S.GuardedSOValid F` is equivalent to
frame-wide validity across `S.SatisfiesConstraints` models. -/
theorem InequalitySystem.guardedSOValid_iff_frameValid {s : FrameSort} (S : InequalitySystem s)
    (hwf : S.WellFormedCvc) (F : SortedFrame.{u}) :
    S.GuardedSOValid F ↔
      (∀ M : SortedModel F, S.SatisfiesConstraints M → S.mainSequent.ValidInModel M) := by
  constructor
  · intro h M hM
    have hgal : ∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2) :=
      fun _ hp ↦ S.isGaloisAt_of_isConstrained hM hp
    exact ((S.realize_guardedSOFirstOrder_iff M).mp (h M)) hgal
  · intro h M
    rw [S.realize_guardedSOFirstOrder_iff M]
    intro hgal
    obtain ⟨hsat, ha, hc⟩ := S.applyCvcModel_satisfies hwf M hgal
    have hv := h (S.applyCvcModel M) hsat
    change S.ant.evalSet (S.applyCvcModel M) ⊆ S.cons.evalSet (S.applyCvcModel M) at hv
    rwa [ha, hc] at hv

end TInvarianceAndGuardedSO

end Papers.arxiv_2503_12523
