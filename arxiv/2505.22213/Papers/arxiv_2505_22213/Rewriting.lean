module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_2505_22213.Calculus

/-!
# Convergent Ground Rewrite Systems, Factor-Algebra Models, and Literal `I_ω`

This module formalizes Section 5's rewrite-system semantics (`main.tex:474-508`) on top of
`Cslib.Foundations.Relation`:
- Ground term rewrite systems (`GroundTRS`), one-step rewriting (`RewriteStep`), irreducibility
  (`Irreducible := Relation.Normal`), orientation by a simplification order (`IsOriented`), and
  left-reducedness (`IsLeftReduced`).
- Termination, local confluence (critical-pair-free proof for left-reduced ground systems),
  confluence via Newman's lemma (`Relation.LocallyConfluent.terminating_toConfluent`), convergence,
  and unique normal forms (`Relation.Convergent.unique_normal`).
- The factor-algebra `QuotModel R` (`main.tex:475`) satisfying `I ⊨ s ≈ t ↔ nf_I(s) = nf_I(t)`.
- Generic restriction-agreement lemmas for oriented rewrite systems (reused by both the literal
  term-indexed model `I_ω` here and the repaired Bachmair–Ganzinger model in `Completeness.lean`).
- The literal term-indexed model construction `I_{≺ l}`, `I_l`, `I_ω` (`main.tex:477-497`) and
  proofs of all five stated properties (`main.tex:501-508`).

## Main definitions

- `GroundTRS`, `RewriteStep`, `Irreducible`, `IsOriented`, `IsLeftReduced`.
- `rewriteSetoid`, `QuotCarrier`, `QuotModel`, `normalForm`.
- `literalRulesAt`, `literalRulesLt`, `literalRulesOmega`.

## Main results

- `convergent_of_isOriented_isLeftReduced`: every oriented left-reduced ground TRS is convergent.
- `quotModel_pos_iff_normalForm_eq`: factor-algebra equational semantics (`main.tex:475`).
- `literalRulesOmega_convergent`, `literalModel_agree_of_gt`, `literalModel_agree_omega`,
  `literalModel_irreducible_iff`, `literalModel_irreducible_gt_neg`: Properties 1–5 of `I_ω`
  (`main.tex:501-508`).
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

universe u v w

/-! ### Ground term rewrite systems and convergence via `Cslib` -/

/-- A ground term rewrite system is a set of ordered pairs `(l, r)` of ground terms. -/
abbrev GroundTRS (L : Language.{u, v}) := Set (GroundTerm L × GroundTerm L)

/-- One-step ground rewriting `s →_R t`: replacing an occurrence of `l` by `r` for `(l, r) ∈ R`
inside a ground context `ctx`. -/
@[expose] def RewriteStep {L : Language.{u, v}} (R : GroundTRS L) (s t : GroundTerm L) : Prop :=
  ∃ (ctx : TermContext L Empty) (l r : GroundTerm L),
    (l, r) ∈ R ∧ ctx.fill l = s ∧ ctx.fill r = t

/-- A ground term is irreducible in `R` iff it is a normal form of `RewriteStep R`. -/
@[expose] def Irreducible {L : Language.{u, v}} (R : GroundTRS L) (t : GroundTerm L) : Prop :=
  Relation.Normal (RewriteStep R) t

theorem irreducible_iff {L : Language.{u, v}} {R : GroundTRS L} {t : GroundTerm L} :
    Irreducible R t ↔ ∀ u, ¬ RewriteStep R t u :=
  ⟨fun h u hu ↦ h ⟨u, hu⟩, fun h ⟨u, hu⟩ ↦ h u hu⟩

/-- A ground TRS is oriented by `O` if `l ≻ r` for every rule `(l, r) ∈ R`. -/
@[expose] def IsOriented {L : Language.{u, v}} (O : SimplificationOrder L)
    (R : GroundTRS L) : Prop :=
  ∀ l r : GroundTerm L, (l, r) ∈ R → O.gt l r

/-- A ground TRS is left-reduced (non-overlapping) if every left-hand side determines at most one
right-hand side and no left-hand side is a strict subterm of another left-hand side. -/
@[expose] def IsLeftReduced {L : Language.{u, v}} (R : GroundTRS L) : Prop :=
  (∀ l r₁ r₂, (l, r₁) ∈ R → (l, r₂) ∈ R → r₁ = r₂) ∧
  (∀ l₁ r₁ l₂ r₂, (l₁, r₁) ∈ R → (l₂, r₂) ∈ R → ¬ IsStrictSubterm l₂ l₁)

theorem RewriteStep.mono {L : Language.{u, v}} {R₁ R₂ : GroundTRS L} (hsub : R₁ ⊆ R₂)
    {s t : GroundTerm L} (h : RewriteStep R₁ s t) : RewriteStep R₂ s t := by
  obtain ⟨ctx, l, r, hmem, hs, ht⟩ := h
  exact ⟨ctx, l, r, hsub hmem, hs, ht⟩

theorem RewriteStep.context {L : Language.{u, v}} {R : GroundTRS L}
    (ctx : TermContext L Empty) {s t : GroundTerm L} (h : RewriteStep R s t) :
    RewriteStep R (ctx.fill s) (ctx.fill t) := by
  obtain ⟨c', l, r, hmem, rfl, rfl⟩ := h
  exact ⟨ctx.comp c', l, r, hmem, TermContext.fill_comp ctx c' l, TermContext.fill_comp ctx c' r⟩

theorem rewriteStep_gt {L : Language.{u, v}} {O : SimplificationOrder L} {R : GroundTRS L}
    (hO : IsOriented O R) {s t : GroundTerm L} (h : RewriteStep R s t) : O.gt s t := by
  obtain ⟨ctx, l, r, hmem, rfl, rfl⟩ := h
  exact O.context_mono ctx (hO l r hmem)

theorem reflTransGen_ge {L : Language.{u, v}} {O : SimplificationOrder L} {R : GroundTRS L}
    (hO : IsOriented O R) {s t : GroundTerm L}
    (h : Relation.ReflTransGen (RewriteStep R) s t) : O.ge s t := by
  induction h with
  | refl => exact O.ge_refl s
  | tail _ hstep ih => exact O.ge_trans ih (Or.inl (rewriteStep_gt hO hstep))

theorem transGen_gt {L : Language.{u, v}} {O : SimplificationOrder L} {R : GroundTRS L}
    (hO : IsOriented O R) {s t : GroundTerm L}
    (h : Relation.TransGen (RewriteStep R) s t) : O.gt s t := by
  induction h with
  | single hstep => exact rewriteStep_gt hO hstep
  | tail _ hstep ih => exact O.trans ih (rewriteStep_gt hO hstep)

/-- Every ground TRS oriented by a simplification order is terminating. -/
theorem terminating_of_isOriented {L : Language.{u, v}} {O : SimplificationOrder L}
    {R : GroundTRS L} (hO : IsOriented O R) : Relation.Terminating (RewriteStep R) :=
  Subrelation.wf (fun h ↦ rewriteStep_gt hO h) O.wf

private lemma reflGen_context {L : Language.{u, v}} {R : GroundTRS L}
    (ctx : TermContext L Empty) {s t : GroundTerm L}
    (h : Relation.ReflGen (RewriteStep R) s t) :
    Relation.ReflGen (RewriteStep R) (ctx.fill s) (ctx.fill t) := by
  cases h with
  | refl => exact .refl
  | single hstep => exact .single (hstep.context ctx)

private lemma rewriteStep_diamond_reflGen {L : Language.{u, v}} {R : GroundTRS L}
    (hLR : IsLeftReduced R) (c₁ c₂ : TermContext L Empty) {l₁ r₁ l₂ r₂ : GroundTerm L}
    (h₁ : (l₁, r₁) ∈ R) (h₂ : (l₂, r₂) ∈ R) (heq : c₁.fill l₁ = c₂.fill l₂) :
    ∃ w : GroundTerm L,
      Relation.ReflGen (RewriteStep R) (c₁.fill r₁) w ∧
      Relation.ReflGen (RewriteStep R) (c₂.fill r₂) w := by
  induction c₁ generalizing c₂ with
  | hole =>
    cases c₂ with
    | hole =>
      have hl : l₁ = l₂ := heq
      subst hl
      have hr : r₁ = r₂ := hLR.1 l₁ r₁ r₂ h₁ h₂
      subst hr
      exact ⟨r₁, .refl, .refl⟩
    | func f₂ i₂ args₂ c₂' =>
      exact False.elim (hLR.2 l₁ r₁ l₂ r₂ h₁ h₂ ⟨.func f₂ i₂ args₂ c₂', by simp, heq.symm⟩)
  | func f₁ i₁ args₁ c₁' ih =>
    cases c₂ with
    | hole =>
      exact False.elim (hLR.2 l₂ r₂ l₁ r₁ h₂ h₁ ⟨.func f₁ i₁ args₁ c₁', by simp, heq⟩)
    | func f₂ i₂ args₂ c₂' =>
      simp only [TermContext.fill_func] at heq
      obtain ⟨hn, hf, hargs⟩ := term_func_inj heq
      subst hn
      subst hf
      by_cases hi : i₁ = i₂
      · subst hi
        have hfill : c₁'.fill l₁ = c₂'.fill l₂ := by
          have := congrFun hargs i₁
          simpa using this
        obtain ⟨w', hw₁, hw₂⟩ := ih c₂' hfill
        have hother : ∀ k, k ≠ i₁ → args₁ k = args₂ k := by
          intro k hk
          have := congrFun hargs k
          simpa [hk] using this
        let outer : TermContext L Empty := .func f₁ i₁ args₁ .hole
        have h_c1 : outer.fill (c₁'.fill r₁) = Term.func f₁
            (fun j ↦ if j = i₁ then c₁'.fill r₁ else args₁ j) := rfl
        have h_c2 : outer.fill (c₂'.fill r₂) = Term.func f₁
            (fun j ↦ if j = i₁ then c₂'.fill r₂ else args₂ j) := by
          simp only [outer, TermContext.fill_func, TermContext.fill_hole]
          congr 1
          funext j
          split_ifs with hj
          · rfl
          · exact hother j hj
        refine ⟨outer.fill w', ?_, ?_⟩
        · simp only [TermContext.fill_func]
          rw [← h_c1]
          exact reflGen_context outer hw₁
        · simp only [TermContext.fill_func]
          rw [← h_c2]
          exact reflGen_context outer hw₂
      · have hi1 : c₁'.fill l₁ = args₂ i₁ := by
          have := congrFun hargs i₁
          simpa [hi] using this
        have hi2 : args₁ i₂ = c₂'.fill l₂ := by
          have := congrFun hargs i₂
          have hne : i₂ ≠ i₁ := Ne.symm hi
          simpa [hne] using this
        have hother : ∀ k, k ≠ i₁ → k ≠ i₂ → args₁ k = args₂ k := by
          intro k hk1 hk2
          have := congrFun hargs k
          simpa [hk1, hk2] using this
        let w : GroundTerm L := Term.func f₁
          (fun j ↦ if j = i₁ then c₁'.fill r₁ else if j = i₂ then c₂'.fill r₂ else args₁ j)
        refine ⟨w, .single ?_, .single ?_⟩
        · refine ⟨.func f₁ i₂ (fun j ↦ if j = i₁ then c₁'.fill r₁ else args₁ j) c₂',
            l₂, r₂, h₂, ?_, ?_⟩
          · simp only [TermContext.fill_func]
            congr 1
            funext j
            split_ifs with h1 h2
            · subst h1; exact False.elim (hi h2.symm)
            · subst h1; exact hi2.symm
            · rfl
            · rfl
          · simp only [TermContext.fill_func, w]
            congr 1
            funext j
            split_ifs with h1 h2
            · subst h1; exact False.elim (hi h2.symm)
            · rfl
            · rfl
            · rfl
        · refine ⟨.func f₁ i₁ (fun j ↦ if j = i₂ then c₂'.fill r₂ else args₂ j) c₁',
            l₁, r₁, h₁, ?_, ?_⟩
          · simp only [TermContext.fill_func]
            congr 1
            funext j
            split_ifs with h1 h2
            · subst h1; exact False.elim (hi h2)
            · subst h1; exact hi1
            · rfl
            · rfl
          · simp only [TermContext.fill_func, w]
            congr 1
            funext j
            split_ifs with h1 h2
            · rfl
            · rfl
            · exact (hother j h1 h2).symm

/-- Every left-reduced ground TRS is locally confluent (in fact satisfies the diamond property on
reflexive single steps). -/
theorem locallyConfluent_of_isLeftReduced {L : Language.{u, v}} {R : GroundTRS L}
    (hLR : IsLeftReduced R) : Relation.LocallyConfluent (RewriteStep R) := by
  intro x y z hxy hxz
  obtain ⟨c₁, l₁, r₁, h₁, hx₁, rfl⟩ := hxy
  obtain ⟨c₂, l₂, r₂, h₂, hx₂, rfl⟩ := hxz
  obtain ⟨w, hw₁, hw₂⟩ := rewriteStep_diamond_reflGen hLR c₁ c₂ h₁ h₂ (hx₁.trans hx₂.symm)
  exact ⟨w, hw₁.to_reflTransGen, hw₂.to_reflTransGen⟩

/-- Every oriented, left-reduced ground TRS is convergent (via `Cslib`'s Newman's lemma). -/
theorem convergent_of_isOriented_isLeftReduced {L : Language.{u, v}}
    {O : SimplificationOrder L} {R : GroundTRS L}
    (hO : IsOriented O R) (hLR : IsLeftReduced R) : Relation.Convergent (RewriteStep R) :=
  let hterm := terminating_of_isOriented hO
  ⟨Relation.LocallyConfluent.terminating_toConfluent (locallyConfluent_of_isLeftReduced hLR) hterm,
    hterm⟩

/-! ### Normal forms and factor-algebra models (`main.tex:475`) -/

/-- The unique normal form of a ground term `t` in a convergent ground TRS `R`. -/
noncomputable def normalForm {L : Language.{u, v}} (R : GroundTRS L)
    (hconv : Relation.Convergent (RewriteStep R)) (t : GroundTerm L) : GroundTerm L :=
  Classical.choose (hconv.unique_normal t)

theorem reflTransGen_normalForm {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) (t : GroundTerm L) :
    Relation.ReflTransGen (RewriteStep R) t (normalForm R hconv t) :=
  (Classical.choose_spec (hconv.unique_normal t)).1.1

theorem normal_normalForm {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) (t : GroundTerm L) :
    Irreducible R (normalForm R hconv t) :=
  (Classical.choose_spec (hconv.unique_normal t)).1.2

theorem normalForm_eq_of_reflTransGen_normal {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) {s n : GroundTerm L}
    (hred : Relation.ReflTransGen (RewriteStep R) s n) (hnorm : Irreducible R n) :
    normalForm R hconv s = n :=
  ((Classical.choose_spec (hconv.unique_normal s)).2 n ⟨hred, hnorm⟩).symm

theorem normalForm_eq_self_of_irreducible {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) {t : GroundTerm L}
    (h : Irreducible R t) : normalForm R hconv t = t :=
  normalForm_eq_of_reflTransGen_normal hconv .refl h

theorem normalForm_eq_of_eqvGen {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) {s t : GroundTerm L}
    (heqv : Relation.EqvGen (RewriteStep R) s t) :
    normalForm R hconv s = normalForm R hconv t := by
  have hcr : Relation.ChurchRosser (RewriteStep R) :=
    Relation.confluent_iff_churchRosser.mp hconv.to_confluent
  have h1 : Relation.EqvGen (RewriteStep R) (normalForm R hconv s) s :=
    Relation.EqvGen.symm _ _ (Relation.ReflTransGen.to_eqvGen (reflTransGen_normalForm hconv s))
  have h2 : Relation.EqvGen (RewriteStep R) t (normalForm R hconv t) :=
    Relation.ReflTransGen.to_eqvGen (reflTransGen_normalForm hconv t)
  exact hcr.normal_eq (normal_normalForm hconv s) (normal_normalForm hconv t)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 heqv) h2)

theorem eqvGen_iff_normalForm_eq {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) (s t : GroundTerm L) :
    Relation.EqvGen (RewriteStep R) s t ↔ normalForm R hconv s = normalForm R hconv t := by
  constructor
  · exact normalForm_eq_of_eqvGen hconv
  · intro heq
    have h1 := Relation.ReflTransGen.to_eqvGen (reflTransGen_normalForm hconv s)
    have h2 := Relation.EqvGen.symm _ _
      (Relation.ReflTransGen.to_eqvGen (reflTransGen_normalForm hconv t))
    rw [heq] at h1
    exact Relation.EqvGen.trans _ _ _ h1 h2

/-- The setoid on `GroundTerm L` generated by `RewriteStep R`. -/
def rewriteSetoid {L : Language.{u, v}} (R : GroundTRS L) : Setoid (GroundTerm L) where
  r := Relation.EqvGen (RewriteStep R)
  iseqv := ⟨Relation.EqvGen.refl, Relation.EqvGen.symm _ _, Relation.EqvGen.trans _ _ _⟩

/-- Carrier of the factor-algebra `T(Σ) / ↔*_R`. -/
abbrev QuotCarrier {L : Language.{u, v}} (R : GroundTRS L) : Type u :=
  Quotient (rewriteSetoid R)

private lemma eqvGen_context {L : Language.{u, v}} {R : GroundTRS L}
    (ctx : TermContext L Empty) {s t : GroundTerm L}
    (h : Relation.EqvGen (RewriteStep R) s t) :
    Relation.EqvGen (RewriteStep R) (ctx.fill s) (ctx.fill t) := by
  induction h with
  | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (hstep.context ctx)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private lemma eqvGen_func {L : Language.{u, v}} {R : GroundTRS L} {n : ℕ}
    (f : L.Functions n) (a b : Fin n → GroundTerm L)
    (hab : ∀ i, Relation.EqvGen (RewriteStep R) (a i) (b i)) :
    Relation.EqvGen (RewriteStep R) (Term.func f a) (Term.func f b) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      Relation.EqvGen (RewriteStep R) (Term.func f a)
        (Term.func f (fun i : Fin n ↦ if i.val < k then b i else a i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (fun i : Fin n ↦ if i.val < 0 then b i else a i) = a := by funext i; simp
      rw [heq]
      exact Relation.EqvGen.refl _
    | succ k ihk =>
      intro hk
      apply Relation.EqvGen.trans _ _ _ (ihk (Nat.le_of_succ_le hk))
      let idx : Fin n := ⟨k, hk⟩
      let args : Fin n → GroundTerm L := fun i ↦ if i.val < k then b i else a i
      let ctx : TermContext L Empty := .func f idx args .hole
      have h1 : ctx.fill (a idx) = Term.func f args := by
        simp only [ctx, TermContext.fill_func, TermContext.fill_hole]
        congr 1; funext i
        by_cases hi : i = idx
        · subst hi
          have hlt : ¬ idx.val < k := Nat.lt_irrefl k
          simp [args, hlt]
        · simp [hi]
      have h2 : ctx.fill (b idx) =
          Term.func f (fun i : Fin n ↦ if i.val < k + 1 then b i else a i) := by
        simp only [ctx, TermContext.fill_func, TermContext.fill_hole]
        congr 1; funext i
        by_cases hi : i = idx
        · subst hi; simp [idx]
        · have hne : i.val ≠ k := fun hv ↦ hi (Fin.ext hv)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [hi, args, hiff]
      rw [← h1, ← h2]
      exact eqvGen_context ctx (hab idx)
  have hfull := hprefix n le_rfl
  have heq : (fun i : Fin n ↦ if i.val < n then b i else a i) = b := by
    funext i; simp [i.isLt]
  rwa [heq] at hfull

/-- The factor-algebra `L.Structure` on `QuotCarrier R = T(Σ) / ↔*_R` (`main.tex:475`). -/
@[instance_reducible] noncomputable def QuotModel {L : Language.{u, v}} (R : GroundTRS L) :
    L.Structure (QuotCarrier R) where
  funMap f xs := Quotient.mk (rewriteSetoid R) (Term.func f (fun i ↦ Quotient.out (xs i)))
  RelMap _ _ := False

theorem term_realize_quotModel {L : Language.{u, v}} (R : GroundTRS L) (t : GroundTerm L) :
    @Term.realize L (QuotCarrier R) (QuotModel R) Empty Empty.elim t =
      Quotient.mk (rewriteSetoid R) t := by
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    change Quotient.mk (rewriteSetoid R)
        (Term.func f (fun i ↦ Quotient.out (@Term.realize L (QuotCarrier R) (QuotModel R)
          Empty Empty.elim (ts i)))) =
      Quotient.mk (rewriteSetoid R) (Term.func f ts)
    apply Quotient.sound
    apply eqvGen_func
    intro i
    rw [ih i]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (rewriteSetoid R) (ts i)))

/-- Positive literal semantics in `QuotModel R`: `I ⊨ s ≈ t ↔ s ↔*_R t`. -/
theorem quotModel_pos_iff_eqvGen {L : Language.{u, v}} (R : GroundTRS L) (s t : GroundTerm L) :
    @Literal.Realize L Empty (QuotCarrier R) (QuotModel R) Empty.elim (Literal.pos s t) ↔
      Relation.EqvGen (RewriteStep R) s t := by
  let _ : L.Structure (QuotCarrier R) := QuotModel R
  simp only [Literal.realize_pos, term_realize_quotModel]
  exact Quotient.eq

/-- Factor-algebra equational semantics (`main.tex:475`): for a convergent ground TRS `R`,
`I ⊨ s ≈ t` iff `s` and `t` have the same normal form in `R`. -/
theorem quotModel_pos_iff_normalForm_eq {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) (s t : GroundTerm L) :
    @Literal.Realize L Empty (QuotCarrier R) (QuotModel R) Empty.elim (Literal.pos s t) ↔
      normalForm R hconv s = normalForm R hconv t :=
  (quotModel_pos_iff_eqvGen R s t).trans (eqvGen_iff_normalForm_eq hconv s t)

/-- Negative literal semantics in `QuotModel R`: `I ⊨ s ≉ t ↔ nf_R(s) ≠ nf_R(t)`. -/
theorem quotModel_neg_iff_normalForm_ne {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) (s t : GroundTerm L) :
    @Literal.Realize L Empty (QuotCarrier R) (QuotModel R) Empty.elim (Literal.neg s t) ↔
      normalForm R hconv s ≠ normalForm R hconv t := by
  let _ : L.Structure (QuotCarrier R) := QuotModel R
  have h : (Literal.neg s t).Realize (QuotCarrier R) Empty.elim ↔
      ¬ (Literal.pos s t).Realize (QuotCarrier R) Empty.elim := by
    simp
  exact h.trans (not_congr (quotModel_pos_iff_normalForm_eq hconv s t))

/-- General literal semantics in `QuotModel R` for `Literal.mkPol`. -/
theorem quotModel_mkPol_iff {L : Language.{u, v}} {R : GroundTRS L}
    (hconv : Relation.Convergent (RewriteStep R)) (pol : Bool) (s t : GroundTerm L) :
    @Literal.Realize L Empty (QuotCarrier R) (QuotModel R) Empty.elim (Literal.mkPol pol s t) ↔
      (if pol then normalForm R hconv s = normalForm R hconv t
        else normalForm R hconv s ≠ normalForm R hconv t) := by
  cases pol
  · simpa using quotModel_neg_iff_normalForm_ne hconv s t
  · simpa using quotModel_pos_iff_normalForm_eq hconv s t

/-- Rewriting a ground term preserves its interpretation in `QuotModel R`. -/
theorem quotModel_realize_eq_of_reflTransGen {L : Language.{u, v}} {R : GroundTRS L}
    {s t : GroundTerm L} (h : Relation.ReflTransGen (RewriteStep R) s t) :
    @Term.realize L (QuotCarrier R) (QuotModel R) Empty Empty.elim s =
      @Term.realize L (QuotCarrier R) (QuotModel R) Empty Empty.elim t := by
  rw [term_realize_quotModel, term_realize_quotModel]
  exact Quotient.sound (Relation.ReflTransGen.to_eqvGen h)

/-! ### Generic restriction-agreement lemmas for oriented rewrite systems -/

/-- If `R₁ ⊆ R₂`, `R₂` is oriented by `O`, and every rule `(l, r) ∈ R₂` with `t ⪰ l` lies in `R₁`,
then one-step rewriting from any term `u ⪯ t` agrees between `R₁` and `R₂`. -/
theorem rewriteStep_iff_of_rules_le {L : Language.{u, v}} {O : SimplificationOrder L}
    {R₁ R₂ : GroundTRS L} (hsub : R₁ ⊆ R₂) {t : GroundTerm L}
    (hagree : ∀ l r, (l, r) ∈ R₂ → O.ge t l → (l, r) ∈ R₁)
    {u v : GroundTerm L} (hu : O.ge t u) :
    RewriteStep R₂ u v ↔ RewriteStep R₁ u v := by
  constructor
  · rintro ⟨ctx, l, r, hmem, rfl, rfl⟩
    have hlu : O.ge (ctx.fill l) l := O.ge_of_isSubterm ⟨ctx, rfl⟩
    exact ⟨ctx, l, r, hagree l r hmem (O.ge_trans hu hlu), rfl, rfl⟩
  · exact RewriteStep.mono hsub

/-- Under the same restriction condition, irreducibility of any `u ⪯ t` agrees between `R₁` and
`R₂`. -/
theorem irreducible_iff_of_rules_le {L : Language.{u, v}} {O : SimplificationOrder L}
    {R₁ R₂ : GroundTRS L} (hsub : R₁ ⊆ R₂) {t : GroundTerm L}
    (hagree : ∀ l r, (l, r) ∈ R₂ → O.ge t l → (l, r) ∈ R₁)
    {u : GroundTerm L} (hu : O.ge t u) :
    Irreducible R₂ u ↔ Irreducible R₁ u := by
  simp only [Irreducible, Relation.normal_iff]
  exact forall_congr' fun v ↦ not_congr (rewriteStep_iff_of_rules_le hsub hagree hu)

/-- Under the same restriction condition, multi-step rewriting from any `u ⪯ t` agrees between
`R₁` and `R₂`. -/
theorem reflTransGen_iff_of_rules_le {L : Language.{u, v}} {O : SimplificationOrder L}
    {R₁ R₂ : GroundTRS L} (hO : IsOriented O R₂) (hsub : R₁ ⊆ R₂) {t : GroundTerm L}
    (hagree : ∀ l r, (l, r) ∈ R₂ → O.ge t l → (l, r) ∈ R₁)
    {u v : GroundTerm L} (hu : O.ge t u) :
    Relation.ReflTransGen (RewriteStep R₂) u v ↔ Relation.ReflTransGen (RewriteStep R₁) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      have hb : O.ge t b := O.ge_trans hu (reflTransGen_ge hO hab)
      exact ih.tail ((rewriteStep_iff_of_rules_le hsub hagree hb).mp hbc)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (hstep.mono hsub)

/-- Under the same restriction condition (with `R₁, R₂` convergent), normal forms of any `u ⪯ t`
agree between `R₁` and `R₂`. -/
theorem normalForm_eq_of_rules_le {L : Language.{u, v}} {O : SimplificationOrder L}
    {R₁ R₂ : GroundTRS L} (hO : IsOriented O R₂) (hsub : R₁ ⊆ R₂)
    (hconv₁ : Relation.Convergent (RewriteStep R₁))
    (hconv₂ : Relation.Convergent (RewriteStep R₂))
    {t : GroundTerm L} (hagree : ∀ l r, (l, r) ∈ R₂ → O.ge t l → (l, r) ∈ R₁)
    {u : GroundTerm L} (hu : O.ge t u) :
    normalForm R₂ hconv₂ u = normalForm R₁ hconv₁ u := by
  have hred₁ := reflTransGen_normalForm hconv₁ u
  have hnorm₁ := normal_normalForm hconv₁ u
  have hred₂ : Relation.ReflTransGen (RewriteStep R₂) u (normalForm R₁ hconv₁ u) :=
    (reflTransGen_iff_of_rules_le hO hsub hagree hu).mpr hred₁
  have hnf_le : O.ge t (normalForm R₁ hconv₁ u) := O.ge_trans hu (reflTransGen_ge hO hred₂)
  have hnorm₂ : Irreducible R₂ (normalForm R₁ hconv₁ u) :=
    (irreducible_iff_of_rules_le hsub hagree hnf_le).mpr hnorm₁
  exact normalForm_eq_of_reflTransGen_normal hconv₂ hred₂ hnorm₂

/-- Under the same restriction condition, ground clause satisfaction agrees between `QuotModel R₂`
and `QuotModel R₁` on any clause all of whose terms are `⪯ t`. -/
theorem clause_realize_iff_of_rules_le {L : Language.{u, v}} {O : SimplificationOrder L}
    {R₁ R₂ : GroundTRS L} (hO : IsOriented O R₂) (hsub : R₁ ⊆ R₂)
    (hconv₁ : Relation.Convergent (RewriteStep R₁))
    (hconv₂ : Relation.Convergent (RewriteStep R₂))
    {t : GroundTerm L} (hagree : ∀ l r, (l, r) ∈ R₂ → O.ge t l → (l, r) ∈ R₁)
    {C : GroundClause L} (hC : ∀ lit ∈ C, ∀ u ∈ lit.terms, O.ge t u) :
    @Clause.GroundRealize L (QuotCarrier R₂) (QuotModel R₂) C ↔
      @Clause.GroundRealize L (QuotCarrier R₁) (QuotModel R₁) C := by
  let _ : L.Structure (QuotCarrier R₂) := QuotModel R₂
  let _ : L.Structure (QuotCarrier R₁) := QuotModel R₁
  change (∃ lit ∈ C, _) ↔ (∃ lit ∈ C, _)
  apply exists_congr
  intro lit
  apply and_congr_right
  intro hlit
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ a b =>
  have ha : O.ge t a := hC ⟨s(a, b), pol⟩ hlit a (Sym2.mem_mk_left _ _)
  have hb : O.ge t b := hC ⟨s(a, b), pol⟩ hlit b (Sym2.mem_mk_right _ _)
  have hna := normalForm_eq_of_rules_le hO hsub hconv₁ hconv₂ hagree ha
  have hnb := normalForm_eq_of_rules_le hO hsub hconv₁ hconv₂ hagree hb
  change (@Literal.Realize L Empty (QuotCarrier R₂) (QuotModel R₂) Empty.elim
      (Literal.mkPol pol a b)) ↔
    (@Literal.Realize L Empty (QuotCarrier R₁) (QuotModel R₁) Empty.elim (Literal.mkPol pol a b))
  rw [quotModel_mkPol_iff hconv₂, quotModel_mkPol_iff hconv₁, hna, hnb]

/-- Property 5 (generic form, `main.tex:507`): if `s ≻ t` and `s` is irreducible in a convergent
oriented ground TRS `R`, then `QuotModel R ⊨ s ≉ t`. -/
theorem irreducible_gt_neg_realize {L : Language.{u, v}} {O : SimplificationOrder L}
    {R : GroundTRS L} (hO : IsOriented O R) (hconv : Relation.Convergent (RewriteStep R))
    {s t : GroundTerm L} (hgt : O.gt s t) (hirr : Irreducible R s) :
    @Literal.Realize L Empty (QuotCarrier R) (QuotModel R) Empty.elim (Literal.neg s t) := by
  rw [quotModel_neg_iff_normalForm_ne hconv, normalForm_eq_self_of_irreducible hconv hirr]
  intro heq
  have hge : O.ge t (normalForm R hconv t) := reflTransGen_ge hO (reflTransGen_normalForm hconv t)
  rw [← heq] at hge
  exact O.irrefl s (O.gt_of_gt_of_ge hgt hge)

/-! ### Literal term-indexed model construction `I_{≺ l}`, `I_l`, `I_ω` (`main.tex:477-508`) -/

/-- Production condition for the literal term-indexed model construction (`main.tex:482-489`):
`l` is irreducible in `I_lt` and there exist `(l₁ ≈ r₁ ∨ C \ R) ∈ S_ω` and grounding `θ`
satisfying conditions (1)–(5) of `main.tex:483-489`, producing `l → r`. -/
@[expose] def LiteralProduces {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    (I_lt : GroundTRS L) (l r : GroundTerm L) : Prop :=
  Irreducible I_lt l ∧
  ∃ (P : PartialClause L V) (l₁ r₁ : L.Term V) (C₁ : Clause L V) (ρ : V → GroundTerm L),
    P ∈ S.satUnion ∧
    P.clause = Literal.pos l₁ r₁ ::ₘ C₁ ∧
    sel P.clause (Literal.pos l₁ r₁) ∧
    l₁.subst ρ = l ∧
    r₁.subst ρ = r ∧
    T.ord.gt l r ∧
    (∀ lit ∈ C₁, ∀ u ∈ lit.terms, T.ord.gt l (u.subst ρ)) ∧
    ¬ T.GroundModels ρ P.formula ∧
    ¬ @Clause.GroundRealize L (QuotCarrier I_lt) (QuotModel I_lt) (Clause.subst ρ C₁)

/-- Literal term-indexed rewrite system `I_l` defined by well-founded recursion on `T.ord.wf`
(`main.tex:477-493`). -/
noncomputable def literalRulesAt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) : GroundTerm L → GroundTRS L :=
  WellFounded.fix T.ord.wf fun l rec ↦
    let I_lt : GroundTRS L := ⋃ (r : GroundTerm L) (hr : T.ord.lt r l), rec r hr
    @dite _ (∃ r, LiteralProduces sel S I_lt l r) (Classical.propDecidable _)
      (fun h ↦ insert (l, Classical.choose h) I_lt)
      (fun _ ↦ I_lt)

/-- Literal rewrite system `I_{≺ l} = ⋃_{l ≻ r} I_r` (`main.tex:480`). -/
noncomputable def literalRulesLt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) : GroundTRS L :=
  ⋃ (r : GroundTerm L) (_ : T.ord.gt l r), literalRulesAt sel S r

/-- Literal limit rewrite system `I_ω = ⋃_l I_l` (`main.tex:496`). -/
noncomputable def literalRulesOmega {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) : GroundTRS L :=
  ⋃ l : GroundTerm L, literalRulesAt sel S l

theorem literalRulesAt_unfold {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) :
    literalRulesAt sel S l =
      @dite _ (∃ r, LiteralProduces sel S (literalRulesLt sel S l) l r) (Classical.propDecidable _)
        (fun h ↦ insert (l, Classical.choose h) (literalRulesLt sel S l))
        (fun _ ↦ literalRulesLt sel S l) := by
  conv_lhs => rw [literalRulesAt, WellFounded.fix_eq]
  rfl

theorem literalRulesLt_subset_at {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) :
    literalRulesLt sel S l ⊆ literalRulesAt sel S l := by
  classical
  rw [literalRulesAt_unfold]
  split_ifs
  · exact Set.subset_insert _ _
  · exact Set.Subset.rfl

theorem literalRulesAt_subset_of_gt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {s t : GroundTerm L} (h : T.ord.gt s t) :
    literalRulesAt sel S t ⊆ literalRulesAt sel S s := by
  refine Set.Subset.trans ?_ (literalRulesLt_subset_at sel S s)
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨t, h, hx⟩

theorem literalRulesAt_subset_of_ge {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {s t : GroundTerm L} (h : T.ord.ge s t) :
    literalRulesAt sel S t ⊆ literalRulesAt sel S s := by
  rcases h with hgt | rfl
  · exact literalRulesAt_subset_of_gt sel S hgt
  · exact Set.Subset.rfl

theorem literalRulesAt_subset_omega {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) :
    literalRulesAt sel S l ⊆ literalRulesOmega sel S :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨l, hx⟩

/-- Every rule `(a, b) ∈ I_l` satisfies `l ⪰ a`, `a ≻ b`, and `(a, b) ∈ I_a`. -/
theorem literalRulesAt_mem_spec {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) :
    ∀ a b, (a, b) ∈ literalRulesAt sel S l →
      T.ord.ge l a ∧ T.ord.gt a b ∧ LiteralProduces sel S (literalRulesLt sel S a) a b ∧
      (∀ b', (a, b') ∈ literalRulesAt sel S l → b' = b) := by
  classical
  induction l using T.ord.wf.induction with
  | _ l ih =>
    intro a b hab
    rw [literalRulesAt_unfold] at hab
    have hlt_spec : ∀ x y, (x, y) ∈ literalRulesLt sel S l →
        T.ord.gt l x ∧ T.ord.gt x y ∧ LiteralProduces sel S (literalRulesLt sel S x) x y := by
      intro x y hxy
      obtain ⟨r, hr, hmem⟩ := Set.mem_iUnion₂.mp hxy
      obtain ⟨hge, hgt, hprod, _⟩ := ih r hr x y hmem
      exact ⟨T.ord.gt_of_gt_of_ge hr hge, hgt, hprod⟩
    have huniq_lt : ∀ x y₁ y₂, (x, y₁) ∈ literalRulesLt sel S l →
        (x, y₂) ∈ literalRulesLt sel S l → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2
      obtain ⟨r₁, hr₁, hm₁⟩ := Set.mem_iUnion₂.mp h1
      obtain ⟨r₂, hr₂, hm₂⟩ := Set.mem_iUnion₂.mp h2
      rcases T.ord.total r₁ r₂ with rfl | hgt | hlt
      · exact (ih r₁ hr₁ x y₂ hm₂).2.2.2 y₁ hm₁
      · have hm₂' := literalRulesAt_subset_of_gt sel S hgt hm₂
        exact ((ih r₁ hr₁ x y₁ hm₁).2.2.2 y₂ hm₂').symm
      · have hm₁' := literalRulesAt_subset_of_gt sel S hlt hm₁
        exact (ih r₂ hr₂ x y₂ hm₂).2.2.2 y₁ hm₁'
    split_ifs at hab with hex
    · rcases Set.mem_insert_iff.mp hab with hpair | hmem_lt
      · injection hpair with ha hb
        subst ha; subst hb
        have hspec := Classical.choose_spec hex
        have hgt : T.ord.gt a (Classical.choose hex) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, hl, hr, hlr, _, _, _⟩ := hspec
          exact hlr
        refine ⟨T.ord.ge_refl a, hgt, hspec, ?_⟩
        intro b' hb'
        rw [literalRulesAt_unfold] at hb'
        simp only [hex, ↓reduceDIte] at hb'
        rcases Set.mem_insert_iff.mp hb' with hp' | hlt'
        · exact (Prod.mk.inj hp').2
        · exact False.elim (T.ord.irrefl a (hlt_spec a b' hlt').1)
      · obtain ⟨hgt_la, hgt_ab, hprod⟩ := hlt_spec a b hmem_lt
        refine ⟨Or.inl hgt_la, hgt_ab, hprod, ?_⟩
        intro b' hb'
        rw [literalRulesAt_unfold] at hb'
        simp only [hex, ↓reduceDIte] at hb'
        rcases Set.mem_insert_iff.mp hb' with hp' | hlt'
        · injection hp' with ha' _
          exact False.elim (T.ord.irrefl l (ha' ▸ hgt_la))
        · exact huniq_lt a b' b hlt' hmem_lt
    · obtain ⟨hgt_la, hgt_ab, hprod⟩ := hlt_spec a b hab
      refine ⟨Or.inl hgt_la, hgt_ab, hprod, ?_⟩
      intro b' hb'
      rw [literalRulesAt_unfold] at hb'
      simp only [hex, ↓reduceDIte] at hb'
      exact huniq_lt a b' b hb' hab

theorem literalRulesAt_mem_of_omega_ge {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {t a b : GroundTerm L}
    (hab : (a, b) ∈ literalRulesOmega sel S) (hge : T.ord.ge t a) :
    (a, b) ∈ literalRulesAt sel S t := by
  classical
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hab
  obtain ⟨_, _, hprod, _⟩ := literalRulesAt_mem_spec sel S l a b hl
  have hmem_a : (a, b) ∈ literalRulesAt sel S a := by
    have hex : ∃ r, LiteralProduces sel S (literalRulesLt sel S a) a r := ⟨b, hprod⟩
    have hch_mem : (a, Classical.choose hex) ∈ literalRulesAt sel S a := by
      rw [literalRulesAt_unfold]
      simp only [hex, ↓reduceDIte]
      exact Set.mem_insert _ _
    rcases T.ord.total l a with rfl | hgt | hlt
    · have heq := (literalRulesAt_mem_spec sel S l l b hl).2.2.2 _ hch_mem
      rwa [← heq]
    · have hch_in_l := literalRulesAt_subset_of_gt sel S hgt hch_mem
      have heq := (literalRulesAt_mem_spec sel S l a b hl).2.2.2 _ hch_in_l
      rwa [← heq]
    · exact False.elim (T.ord.irrefl l
        (T.ord.gt_of_ge_of_gt (literalRulesAt_mem_spec sel S l a b hl).1 hlt))
  exact literalRulesAt_subset_of_ge sel S hge hmem_a

/-- `I_ω` is oriented by `T.ord`. -/
theorem literalRulesOmega_oriented {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) :
    IsOriented T.ord (literalRulesOmega sel S) := by
  intro a b hab
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hab
  exact (literalRulesAt_mem_spec sel S l a b hl).2.1

/-- `I_ω` is left-reduced (non-overlapping). -/
theorem literalRulesOmega_leftReduced {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) :
    IsLeftReduced (literalRulesOmega sel S) := by
  constructor
  · intro l r₁ r₂ h₁ h₂
    have h1' := literalRulesAt_mem_of_omega_ge sel S h₁ (T.ord.ge_refl l)
    have h2' := literalRulesAt_mem_of_omega_ge sel S h₂ (T.ord.ge_refl l)
    exact (literalRulesAt_mem_spec sel S l l r₂ h2').2.2.2 r₁ h1'
  · intro l₁ r₁ l₂ r₂ h₁ h₂ hstrict
    have hgt : T.ord.gt l₁ l₂ := T.ord.gt_of_isStrictSubterm hstrict
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h₁
    have hirr : Irreducible (literalRulesLt sel S l₁) l₁ :=
      (literalRulesAt_mem_spec sel S m l₁ r₁ hm).2.2.1.1
    have h₂_lt : (l₂, r₂) ∈ literalRulesLt sel S l₁ :=
      Set.mem_iUnion₂.mpr ⟨l₂, hgt,
        literalRulesAt_mem_of_omega_ge sel S h₂ (T.ord.ge_refl l₂)⟩
    obtain ⟨ctx, _, hfill⟩ := hstrict
    exact hirr ⟨ctx.fill r₂, ⟨ctx, l₂, r₂, h₂_lt, hfill, rfl⟩⟩

theorem literalRulesAt_oriented {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) :
    IsOriented T.ord (literalRulesAt sel S l) :=
  fun a b hab ↦ literalRulesOmega_oriented sel S a b (literalRulesAt_subset_omega sel S l hab)

theorem literalRulesAt_leftReduced {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) :
    IsLeftReduced (literalRulesAt sel S l) := by
  have hω := literalRulesOmega_leftReduced sel S
  have hsub := literalRulesAt_subset_omega sel S l
  exact ⟨fun a r₁ r₂ h1 h2 ↦ hω.1 a r₁ r₂ (hsub h1) (hsub h2),
    fun a r₁ b r₂ h1 h2 ↦ hω.2 a r₁ b r₂ (hsub h1) (hsub h2)⟩

/-- Property 1 (`main.tex:502`): `I_ω` is non-overlapping (left-reduced) and terminating, hence
convergent. -/
theorem literalRulesOmega_convergent {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) :
    Relation.Convergent (RewriteStep (literalRulesOmega sel S)) :=
  convergent_of_isOriented_isLeftReduced (literalRulesOmega_oriented sel S)
    (literalRulesOmega_leftReduced sel S)

/-- Each stage `I_l` is convergent. -/
theorem literalRulesAt_convergent {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (l : GroundTerm L) :
    Relation.Convergent (RewriteStep (literalRulesAt sel S l)) :=
  convergent_of_isOriented_isLeftReduced (literalRulesAt_oriented sel S l)
    (literalRulesAt_leftReduced sel S l)

/-- Property 2 (`main.tex:503`): if `s ≻ t` and `t ⪰ r` for every term `r` occurring in `C`, then
`I_s ⊨ C ↔ I_t ⊨ C`. -/
theorem literalModel_agree_of_gt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {s t : GroundTerm L} (hgt : T.ord.gt s t) {C : GroundClause L}
    (hC : ∀ lit ∈ C, ∀ r ∈ lit.terms, T.ord.ge t r) :
    @Clause.GroundRealize L (QuotCarrier (literalRulesAt sel S s))
        (QuotModel (literalRulesAt sel S s)) C ↔
      @Clause.GroundRealize L (QuotCarrier (literalRulesAt sel S t))
        (QuotModel (literalRulesAt sel S t)) C :=
  clause_realize_iff_of_rules_le
    (literalRulesAt_oriented sel S s)
    (literalRulesAt_subset_of_gt sel S hgt)
    (literalRulesAt_convergent sel S t)
    (literalRulesAt_convergent sel S s)
    (fun _ _ hab hge ↦
      literalRulesAt_mem_of_omega_ge sel S (literalRulesAt_subset_omega sel S s hab) hge)
    hC

/-- Property 3 (`main.tex:504`): if `l ⪰ r` for every term `r` occurring in `C`, then
`I_ω ⊨ C ↔ I_l ⊨ C`. -/
theorem literalModel_agree_omega {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {l : GroundTerm L} {C : GroundClause L}
    (hC : ∀ lit ∈ C, ∀ r ∈ lit.terms, T.ord.ge l r) :
    @Clause.GroundRealize L (QuotCarrier (literalRulesOmega sel S))
        (QuotModel (literalRulesOmega sel S)) C ↔
      @Clause.GroundRealize L (QuotCarrier (literalRulesAt sel S l))
        (QuotModel (literalRulesAt sel S l)) C :=
  clause_realize_iff_of_rules_le
    (literalRulesOmega_oriented sel S)
    (literalRulesAt_subset_omega sel S l)
    (literalRulesAt_convergent sel S l)
    (literalRulesOmega_convergent sel S)
    (fun _ _ hab hge ↦ literalRulesAt_mem_of_omega_ge sel S hab hge)
    hC

/-- Property 4 (`main.tex:505-506`): if `s ≻ t`, then `t` is irreducible in `I_t` iff `t` is
irreducible in `I_s` iff `t` is irreducible in `I_ω`. -/
theorem literalModel_irreducible_iff {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {s t : GroundTerm L} (hgt : T.ord.gt s t) :
    (Irreducible (literalRulesAt sel S t) t ↔ Irreducible (literalRulesAt sel S s) t) ∧
    (Irreducible (literalRulesAt sel S s) t ↔ Irreducible (literalRulesOmega sel S) t) := by
  have h1 : Irreducible (literalRulesAt sel S s) t ↔ Irreducible (literalRulesAt sel S t) t :=
    irreducible_iff_of_rules_le
      (literalRulesAt_subset_of_gt sel S hgt)
      (fun a b hab hge ↦
        literalRulesAt_mem_of_omega_ge sel S (literalRulesAt_subset_omega sel S s hab) hge)
      (T.ord.ge_refl t)
  have h2 : Irreducible (literalRulesOmega sel S) t ↔ Irreducible (literalRulesAt sel S t) t :=
    irreducible_iff_of_rules_le
      (literalRulesAt_subset_omega sel S t)
      (fun _ _ hab hge ↦ literalRulesAt_mem_of_omega_ge sel S hab hge)
      (T.ord.ge_refl t)
  exact ⟨h1.symm, h1.trans h2.symm⟩

/-- Property 5 (`main.tex:507`): if `s ≻ t` and `s` is irreducible in `I_ω`, then `I_ω ⊨ s ≉ t`. -/
theorem literalModel_irreducible_gt_neg {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {s t : GroundTerm L} (hgt : T.ord.gt s t) (hirr : Irreducible (literalRulesOmega sel S) s) :
    @Literal.Realize L Empty (QuotCarrier (literalRulesOmega sel S))
      (QuotModel (literalRulesOmega sel S)) Empty.elim (Literal.neg s t) :=
  irreducible_gt_neg_realize (literalRulesOmega_oriented sel S) (literalRulesOmega_convergent sel S)
    hgt hirr

end Papers.arxiv_2505_22213

end
