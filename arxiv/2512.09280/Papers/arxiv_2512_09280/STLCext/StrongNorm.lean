module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Ramos, Anjolina Oliveira, Ruy de
   Queiroz, Tiago de Veras, "A Modular Lean 4 Framework for Confluence and Strong Normalization
   of Lambda Calculi with Products and Sums", arXiv:2512.09280,
   https://arxiv.org/abs/2512.09280. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09280.STLCext.Syntax

/-!
# Extended STLC with Products and Sums: Logical Relations and Strong Normalization

This module formalizes Sections 6.3–6.4 (`main.tex:477-554`) and Appendix B (`app:cr`,
`main.tex:721-767`) of `arXiv:2512.09280`: Tait-Girard reducibility for arrow, product, and sum
types, candidate properties CR1–CR3, reducibility of `lam`, `pair`, `inl`, `inr`, and `case`
(`reducible_case`, `reducible_case_arr`), the fundamental lemma, and strong normalization for
`STLCext`.

It also proves concrete counterexamples (`not_reducible_case_without_sum_reducible`,
`not_reducible_case_arr_without_sum_reducible`) showing that the literal statements of
`reducible_case` (`main.tex:519-528`) and `reducible_case_arr` (`main.tex:751-755`) require
`Reducible (Ty.sum A B) M` rather than merely `SNTerm M`.

## Main definitions

* `SNTerm`: strong normalization under `STLCext.Step` (`Rewriting.SN Step`).
* `IsNeutral`: neutral terms (`main.tex:507-514`).
* `IsNonIntro`: Girard non-introduction terms (variables, applications, projections, and `case`).
* `Reducible`: logical relation on `STLCext.Ty` (`main.tex:484-490`).

## Main results

* `cr1`, `cr2`, `cr3`, `cr3_nonIntro`, `var_reducible`: candidate properties (`main.tex:724-741`).
* `reducible_lam`, `reducible_pair`, `reducible_inl`, `reducible_inr`: reducibility closure for
  introduction forms.
* `reducible_case`, `reducible_case_arr`: repaired reducibility theorems for `case` elimination
  (`main.tex:519-528, 751-766`).
* `fundamental_lemma`, `strong_normalization`: fundamental lemma and strong normalization for
  `STLCext` (`main.tex:551-553`).
* `not_reducible_case_without_sum_reducible`, `not_reducible_case_arr_without_sum_reducible`:
  counterexamples to the unguarded `SN M`-only formulations in `main.tex:519-528, 751-755`.
-/

public section

namespace Papers.arxiv_2512_09280.STLCext

open Papers.arxiv_2512_09280.Rewriting

/-- Strong normalization for `STLCext` terms under `Step`. -/
public abbrev SNTerm (M : Term) : Prop :=
  Rewriting.SN Step M

/-- Neutral terms in `STLCext` (`IsNeutral`, `main.tex:507-514`). -/
@[expose] public def IsNeutral : Term → Prop
  | .var _ => True
  | .app (.lam _) _ => False
  | .app _ _ => True
  | .fst (.pair _ _) => False
  | .fst _ => True
  | .snd (.pair _ _) => False
  | .snd _ => True
  | .case (.inl _) _ _ => False
  | .case (.inr _) _ _ => False
  | .case _ _ _ => True
  | _ => False

/-- Non-introduction terms in `STLCext` (neither `lam`, `pair`, `inl`, nor `inr`). -/
@[expose] public def IsNonIntro : Term → Prop
  | .lam _ => False
  | .pair _ _ => False
  | .inl _ => False
  | .inr _ => False
  | _ => True

/-- Every neutral term is a non-introduction term. -/
public theorem isNeutral_to_isNonIntro {M : Term} (h : IsNeutral M) : IsNonIntro M := by
  cases M <;> first | exact trivial | exact False.elim h

/-- Logical relation `Reducible` for `STLCext` with arrow, product, and sum types
(`main.tex:484-490`). -/
@[expose] public def Reducible : Ty → Term → Prop
  | .base _, M => SNTerm M
  | .arr A B, M => ∀ N, Reducible A N → Reducible B (.app M N)
  | .prod A B, M => Reducible A (.fst M) ∧ Reducible B (.snd M)
  | .sum A B, M =>
    SNTerm M ∧
    (∀ V, Star Step M (.inl V) → Reducible A V) ∧
    (∀ V, Star Step M (.inr V) → Reducible B V)

/-! ### Strong Normalization Helpers -/

private lemma sn_of_map {f : Term → Term}
    (hf : ∀ {x y}, Step x y → Step (f x) (f y)) {M : Term} (h : SNTerm (f M)) :
    SNTerm M := by
  generalize heq : f M = T at h
  induction h generalizing M with
  | intro T _ ih =>
    subst heq
    exact Acc.intro M (fun y hy ↦ ih (f y) (hf hy) rfl)

private lemma sn_of_appL {M N : Term} (h : SNTerm (.app M N)) : SNTerm M :=
  sn_of_map (f := fun X ↦ .app X N) (fun hs ↦ .appL N hs) h

private lemma sn_of_fst {M : Term} (h : SNTerm (.fst M)) : SNTerm M :=
  sn_of_map (f := Term.fst) (fun hs ↦ .fst hs) h

private lemma sn_of_subst0 {M N : Term} (h : SNTerm (subst0 M N)) : SNTerm M :=
  sn_of_map (f := fun X ↦ subst0 X N) (fun hs ↦ step_subst 0 N hs) h

private lemma sn_inl {M : Term} (h : SNTerm M) : SNTerm (.inl M) := by
  induction h with
  | intro M _ ih =>
    refine Acc.intro (Term.inl M) ?_
    intro Q hstep
    cases hstep with
    | inl hM' => exact ih _ hM'

private lemma sn_inr {M : Term} (h : SNTerm M) : SNTerm (.inr M) := by
  induction h with
  | intro M _ ih =>
    refine Acc.intro (Term.inr M) ?_
    intro Q hstep
    cases hstep with
    | inr hM' => exact ih _ hM'

private lemma star_inl_inv {M T : Term} (h : Star Step (.inl M) T) :
    ∃ M', T = .inl M' ∧ Star Step M M' := by
  generalize heq : Term.inl M = S at h
  induction h generalizing M with
  | refl => exact ⟨M, heq.symm, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨M', rfl, hstar⟩ := ih heq
    cases hstep with
    | inl hM' => exact ⟨_, rfl, hstar.tail hM'⟩

private lemma star_inr_inv {M T : Term} (h : Star Step (.inr M) T) :
    ∃ M', T = .inr M' ∧ Star Step M M' := by
  generalize heq : Term.inr M = S at h
  induction h generalizing M with
  | refl => exact ⟨M, heq.symm, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨M', rfl, hstar⟩ := ih heq
    cases hstep with
    | inr hM' => exact ⟨_, rfl, hstar.tail hM'⟩

/-! ### Candidate Properties CR1, CR2, CR3 (`main.tex:721-767`) -/

private lemma cr_all (A : Ty) :
    (∀ M, Reducible A M → SNTerm M) ∧
    (∀ M N, Reducible A M → Step M N → Reducible A N) ∧
    (∀ M, IsNonIntro M → (∀ N, Step M N → Reducible A N) → Reducible A M) := by
  induction A with
  | base n =>
    refine ⟨fun _ h ↦ h, fun _ _ h hstep ↦ h.inv hstep, fun M _ hall ↦ Acc.intro M hall⟩
  | arr A B ihA ihB =>
    rcases ihA with ⟨cr1A, cr2A, cr3A⟩
    rcases ihB with ⟨cr1B, cr2B, cr3B⟩
    have hvarA : Reducible A (.var 0) := cr3A (.var 0) trivial (fun _ h ↦ by cases h)
    refine ⟨?_, ?_, ?_⟩
    · intro M hM
      exact sn_of_appL (cr1B (.app M (.var 0)) (hM (.var 0) hvarA))
    · intro M M' hM hstep N hN
      exact cr2B _ _ (hM N hN) (.appL N hstep)
    · intro M hni hall N hN
      have hSNN : SNTerm N := cr1A N hN
      induction hSNN with
      | intro N _ ihN =>
        refine cr3B (.app M N) trivial ?_
        intro P hstep
        cases hstep with
        | beta _ _ => exact False.elim hni
        | appL _ hM' => exact hall _ hM' N hN
        | appR _ hN' => exact ihN _ hN' (cr2A N _ hN hN')
  | prod A B ihA ihB =>
    rcases ihA with ⟨cr1A, cr2A, cr3A⟩
    rcases ihB with ⟨cr1B, cr2B, cr3B⟩
    refine ⟨?_, ?_, ?_⟩
    · intro M hM
      exact sn_of_fst (cr1A (.fst M) hM.1)
    · intro M M' hM hstep
      exact ⟨cr2A _ _ hM.1 (.fst hstep), cr2B _ _ hM.2 (.snd hstep)⟩
    · intro M hni hall
      constructor
      · refine cr3A (.fst M) trivial ?_
        intro P hstep
        cases hstep with
        | fstPair _ _ => exact False.elim hni
        | fst hM' => exact (hall _ hM').1
      · refine cr3B (.snd M) trivial ?_
        intro P hstep
        cases hstep with
        | sndPair _ _ => exact False.elim hni
        | snd hM' => exact (hall _ hM').2
  | sum A B _ _ =>
    refine ⟨?_, ?_, ?_⟩
    · intro M hM
      exact hM.1
    · intro M M' hM hstep
      refine ⟨hM.1.inv hstep, ?_, ?_⟩
      · intro V hstar
        exact hM.2.1 V (.head hstep hstar)
      · intro V hstar
        exact hM.2.2 V (.head hstep hstar)
    · intro M hni hall
      refine ⟨Acc.intro M (fun M' hstep ↦ (hall M' hstep).1), ?_, ?_⟩
      · intro V hstar
        cases hstar using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim hni
        | head hstep hrest _ => exact (hall _ hstep).2.1 V hrest
      · intro V hstar
        cases hstar using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim hni
        | head hstep hrest _ => exact (hall _ hstep).2.2 V hrest

/-- CR1 for `STLCext` (`cr1`, `main.tex:727-741`): reducible terms are strongly normalizing. -/
public theorem cr1 (A : Ty) (M : Term) (h : Reducible A M) : SNTerm M :=
  (cr_all A).1 M h

/-- CR2 for `STLCext`: reducibility is preserved under single-step reduction. -/
public theorem cr2 (A : Ty) {M N : Term} (h : Reducible A M) (hstep : Step M N) :
    Reducible A N :=
  (cr_all A).2.1 M N h hstep

/-- Reducibility is preserved under multi-step reduction in `STLCext`. -/
public theorem cr2_star (A : Ty) {M N : Term} (h : Reducible A M) (hstar : Star Step M N) :
    Reducible A N := by
  induction hstar with
  | refl => exact h
  | tail _ hstep ih => exact cr2 A ih hstep

/-- Generalized CR3 for all non-introduction terms in `STLCext`. -/
public theorem cr3_nonIntro (A : Ty) (M : Term) (hni : IsNonIntro M)
    (hall : ∀ N, Step M N → Reducible A N) : Reducible A M :=
  (cr_all A).2.2 M hni hall

/-- CR3 for neutral terms in `STLCext` (`main.tex:507-517, 743-766`). -/
public theorem cr3 (A : Ty) (M : Term) (hneut : IsNeutral M)
    (hall : ∀ N, Step M N → Reducible A N) : Reducible A M :=
  cr3_nonIntro A M (isNeutral_to_isNonIntro hneut) hall

/-- Every variable is reducible at every type (`var_reducible`, `main.tex:733`). -/
public theorem var_reducible (n : Nat) (A : Ty) : Reducible A (.var n) :=
  cr3 A (.var n) trivial (fun _ h ↦ by cases h)

/-! ### Closure Lemmas for Introduction Forms and Case Elimination -/

private lemma reducible_app_lam_aux {B : Ty} {M N : Term}
    (hSNM : SNTerm M) (hSNN : SNTerm N)
    (hsub : ∀ M' N', Star Step M M' → Star Step N N' → Reducible B (subst0 M' N')) :
    Reducible B (.app (.lam M) N) := by
  induction hSNM generalizing N with
  | intro M _ ihM =>
    induction hSNN with
    | intro N haccN ihN =>
      refine cr3_nonIntro B (.app (.lam M) N) trivial ?_
      intro Q hstep
      cases hstep with
      | beta => exact hsub M N .refl .refl
      | appL _ hlam =>
        cases hlam with
        | lam hM' =>
          exact ihM _ hM' (Acc.intro N haccN)
            (fun M'' N'' h1 h2 ↦ hsub M'' N'' (.head hM' h1) h2)
      | appR _ hN' =>
        exact ihN _ hN' (fun M'' N'' h1 h2 ↦ hsub M'' N'' h1 (.head hN' h2))

/-- Lambda abstraction preserves reducibility in `STLCext`. -/
public theorem reducible_lam {A B : Ty} {M : Term}
    (h : ∀ N, Reducible A N → Reducible B (subst0 M N)) :
    Reducible (.arr A B) (.lam M) := by
  have hSNM : SNTerm M := sn_of_subst0 (cr1 B _ (h (.var 0) (var_reducible 0 A)))
  intro N hN
  have hSNN : SNTerm N := cr1 A N hN
  refine reducible_app_lam_aux hSNM hSNN ?_
  intro M' N' hM' hN'
  have hN'red : Reducible A N' := cr2_star A hN hN'
  have hstart : Reducible B (subst0 M N') := h N' hN'red
  have hstar : Star Step (subst0 M N') (subst0 M' N') := by
    induction hM' with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (step_subst 0 N' hs)
  exact cr2_star B hstart hstar

private lemma reducible_fst_pair {A : Ty} {M N : Term}
    (hM : Reducible A M) (hSNN : SNTerm N) :
    Reducible A (.fst (.pair M N)) := by
  have hSNM : SNTerm M := cr1 A M hM
  induction hSNM generalizing N with
  | intro M _ ihM =>
    induction hSNN with
    | intro N haccN ihN =>
      refine cr3_nonIntro A (.fst (.pair M N)) trivial ?_
      intro Q hstep
      cases hstep with
      | fstPair => exact hM
      | fst hp =>
        cases hp with
        | pairL _ hM' => exact ihM _ hM' (cr2 A hM hM') (Acc.intro N haccN)
        | pairR _ hN' => exact ihN _ hN'

private lemma reducible_snd_pair {B : Ty} {M N : Term}
    (hSNM : SNTerm M) (hN : Reducible B N) :
    Reducible B (.snd (.pair M N)) := by
  have hSNN : SNTerm N := cr1 B N hN
  induction hSNM generalizing N with
  | intro M _ ihM =>
    induction hSNN with
    | intro N haccN ihN =>
      refine cr3_nonIntro B (.snd (.pair M N)) trivial ?_
      intro Q hstep
      cases hstep with
      | sndPair => exact hN
      | snd hp =>
        cases hp with
        | pairL _ hM' => exact ihM _ hM' hN (Acc.intro N haccN)
        | pairR _ hN' => exact ihN _ hN' (cr2 B hN hN')

/-- Pair formation preserves reducibility (`main.tex:487, 492-494`). -/
public theorem reducible_pair {A B : Ty} {M N : Term}
    (hM : Reducible A M) (hN : Reducible B N) :
    Reducible (.prod A B) (.pair M N) :=
  ⟨reducible_fst_pair hM (cr1 B N hN), reducible_snd_pair (cr1 A M hM) hN⟩

/-- Left injection preserves reducibility (`main.tex:488-489, 496-498`). -/
public theorem reducible_inl {A B : Ty} {M : Term} (hM : Reducible A M) :
    Reducible (.sum A B) (.inl M) := by
  refine ⟨sn_inl (cr1 A M hM), ?_, ?_⟩
  · intro V hstar
    obtain ⟨M', heq, hM'⟩ := star_inl_inv hstar
    injection heq with hEq
    subst hEq
    exact cr2_star A hM hM'
  · intro V hstar
    obtain ⟨M', heq, _⟩ := star_inl_inv hstar
    cases heq

/-- Right injection preserves reducibility (`main.tex:488-489, 496-498`). -/
public theorem reducible_inr {A B : Ty} {M : Term} (hM : Reducible B M) :
    Reducible (.sum A B) (.inr M) := by
  refine ⟨sn_inr (cr1 B M hM), ?_, ?_⟩
  · intro V hstar
    obtain ⟨M', heq, _⟩ := star_inr_inv hstar
    cases heq
  · intro V hstar
    obtain ⟨M', heq, hM'⟩ := star_inr_inv hstar
    injection heq with hEq
    subst hEq
    exact cr2_star B hM hM'

/-- Core case-reducibility theorem with unguarded branch hypotheses (`SNTerm M`, `SNTerm N₁`,
`SNTerm N₂`, and reducibility of `N₁[V]` / `N₂[V]` whenever `M →* inl V` / `M →* inr V`). -/
public theorem reducible_case_core {C : Ty} {M N₁ N₂ : Term}
    (hSNM : SNTerm M) (hSNN1 : SNTerm N₁) (hSNN2 : SNTerm N₂)
    (hInl : ∀ V, Star Step M (.inl V) → Reducible C (subst0 N₁ V))
    (hInr : ∀ V, Star Step M (.inr V) → Reducible C (subst0 N₂ V)) :
    Reducible C (.case M N₁ N₂) := by
  induction hSNM generalizing N₁ N₂ with
  | intro M _ ihM =>
    induction hSNN1 generalizing N₂ with
    | intro N₁ hacc1 ih1 =>
      induction hSNN2 with
      | intro N₂ hacc2 ih2 =>
        refine cr3_nonIntro C (.case M N₁ N₂) trivial ?_
        intro Q hstep
        cases hstep with
        | caseInl V => exact hInl V .refl
        | caseInr V => exact hInr V .refl
        | caseM _ _ hM' =>
          exact ihM _ hM' (Acc.intro N₁ hacc1) (Acc.intro N₂ hacc2)
            (fun V hs ↦ hInl V (.head hM' hs))
            (fun V hs ↦ hInr V (.head hM' hs))
        | caseN1 _ _ hN1' =>
          exact ih1 _ hN1' (Acc.intro N₂ hacc2)
            (fun V hs ↦ cr2 C (hInl V hs) (step_subst 0 V hN1')) hInr
        | caseN2 _ _ hN2' =>
          exact ih2 _ hN2' (fun V hs ↦ cr2 C (hInr V hs) (step_subst 0 V hN2'))

/-- Repaired Theorem `reducible_case` (`main.tex:519-528`): assuming `Reducible (Ty.sum A B) M`
(in place of merely `SNTerm M`), `SNTerm N₁`, `SNTerm N₂`, and branch reducibility for
reducible witnesses `V`, `case M N₁ N₂` is reducible at `C`. -/
public theorem reducible_case {A B C : Ty} {M N₁ N₂ : Term}
    (hM : Reducible (.sum A B) M) (hSNN1 : SNTerm N₁) (hSNN2 : SNTerm N₂)
    (hInl : ∀ V, Star Step M (.inl V) → Reducible A V → Reducible C (subst0 N₁ V))
    (hInr : ∀ V, Star Step M (.inr V) → Reducible B V → Reducible C (subst0 N₂ V)) :
    Reducible C (.case M N₁ N₂) :=
  reducible_case_core hM.1 hSNN1 hSNN2
    (fun V hs ↦ hInl V hs (hM.2.1 V hs))
    (fun V hs ↦ hInr V hs (hM.2.2 V hs))

/-- Repaired Theorem `reducible_case_arr` (`main.tex:751-766`): specialization of
`reducible_case` to arrow result types `C₁ → C₂`. -/
public theorem reducible_case_arr {A B C₁ C₂ : Ty} {M N₁ N₂ : Term}
    (hM : Reducible (.sum A B) M) (hSNN1 : SNTerm N₁) (hSNN2 : SNTerm N₂)
    (hInl : ∀ V, Star Step M (.inl V) → Reducible A V → Reducible (.arr C₁ C₂) (subst0 N₁ V))
    (hInr : ∀ V, Star Step M (.inr V) → Reducible B V → Reducible (.arr C₁ C₂) (subst0 N₂ V)) :
    Reducible (.arr C₁ C₂) (.case M N₁ N₂) :=
  reducible_case hM hSNN1 hSNN2 hInl hInr

/-! ### Fundamental Lemma and Strong Normalization (`main.tex:551-553`) -/

/-- Fundamental lemma of logical relations for `STLCext`. -/
public theorem fundamental_lemma {Γ : List Ty} {M : Term} {A : Ty}
    (ht : HasType Γ M A) {σ : Nat → Term}
    (hσ : ∀ i B, Γ[i]? = some B → Reducible B (σ i)) :
    Reducible A (multiSubst σ M) := by
  induction ht generalizing σ with
  | var hget => exact hσ _ _ hget
  | lam _ ih =>
    rw [multiSubst_lam]
    refine reducible_lam ?_
    intro N hN
    rw [subst0_multiSubst_lift]
    refine ih ?_
    intro i C hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hN
    | succ k =>
      simp only [List.getElem?_cons_succ] at hi
      exact hσ k C hi
  | app _ _ ihM ihN => exact ihM hσ _ (ihN hσ)
  | pair _ _ ihM ihN => exact reducible_pair (ihM hσ) (ihN hσ)
  | fst _ ih => exact (ih hσ).1
  | snd _ ih => exact (ih hσ).2
  | inl _ ih => exact reducible_inl (ih hσ)
  | inr _ ih => exact reducible_inr (ih hσ)
  | @case Γ M N₁ N₂ A B C _ _ _ ihM ih1 ih2 =>
    rw [multiSubst_case]
    have hMred : Reducible (.sum A B) (multiSubst σ M) := ihM hσ
    have hbr1 : ∀ V, Reducible A V → Reducible C (subst0 (multiSubst (liftSubst σ) N₁) V) := by
      intro V hV
      rw [subst0_multiSubst_lift]
      refine ih1 ?_
      intro i D hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; exact hV
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        exact hσ k D hi
    have hbr2 : ∀ V, Reducible B V → Reducible C (subst0 (multiSubst (liftSubst σ) N₂) V) := by
      intro V hV
      rw [subst0_multiSubst_lift]
      refine ih2 ?_
      intro i D hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; exact hV
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        exact hσ k D hi
    have hSN1 : SNTerm (multiSubst (liftSubst σ) N₁) :=
      sn_of_subst0 (cr1 C _ (hbr1 (.var 0) (var_reducible 0 A)))
    have hSN2 : SNTerm (multiSubst (liftSubst σ) N₂) :=
      sn_of_subst0 (cr1 C _ (hbr2 (.var 0) (var_reducible 0 B)))
    exact reducible_case hMred hSN1 hSN2 (fun V _ hV ↦ hbr1 V hV) (fun V _ hV ↦ hbr2 V hV)

/-- Strong normalization for `STLCext` (`strong_normalization`, `main.tex:551-553`): every
well-typed term in STLC extended with products and sums is strongly normalizing. -/
public theorem strong_normalization {Γ : List Ty} {M : Term} {A : Ty}
    (ht : HasType Γ M A) : SNTerm M := by
  have hred : Reducible A (multiSubst Term.var M) :=
    fundamental_lemma ht (fun i B _ ↦ var_reducible i B)
  rw [multiSubst_id] at hred
  exact cr1 A M hred

/-! ### Formalization Note Counterexamples for `reducible_case` (`main.tex:519-528, 751-755`) -/

private def selfAppBody : Term := .app (.var 0) (.var 0)

private def omegaHalf : Term := .lam selfAppBody

private lemma selfAppBody_normal {Q : Term} (h : Step selfAppBody Q) : False := by
  cases h with
  | appL _ h1 => cases h1
  | appR _ h2 => cases h2

private lemma omegaHalf_normal {Q : Term} (h : Step omegaHalf Q) : False := by
  cases h with
  | lam h1 => exact selfAppBody_normal h1

private lemma sn_selfAppBody : SNTerm selfAppBody :=
  Acc.intro selfAppBody (fun _ h ↦ False.elim (selfAppBody_normal h))

private lemma sn_omegaHalf : SNTerm omegaHalf :=
  Acc.intro omegaHalf (fun _ h ↦ False.elim (omegaHalf_normal h))

private lemma not_sn_of_loop {M : Term} (hloop : Step M M) : ¬ SNTerm M := by
  intro hsn
  generalize heq : M = T at hsn
  induction hsn with
  | intro T _ ih =>
    subst heq
    exact ih M hloop rfl

private lemma omega_loops : Step (.app omegaHalf omegaHalf) (.app omegaHalf omegaHalf) :=
  Step.beta selfAppBody omegaHalf

private lemma not_reducible_omegaHalf_arr :
    ¬ Reducible (.arr (.base 0) (.base 0)) omegaHalf := by
  intro hred
  have hsn : SNTerm (.app omegaHalf omegaHalf) := hred omegaHalf sn_omegaHalf
  exact not_sn_of_loop omega_loops hsn

private lemma star_inl_omegaHalf_eq {T : Term} (h : Star Step (.inl omegaHalf) T) :
    T = .inl omegaHalf := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ =>
    cases hstep with
    | inl h1 => exact False.elim (omegaHalf_normal h1)

/-- Counterexample refuting the literal statement of `reducible_case` (`main.tex:519-528`)
when `Reducible (Ty.sum A B) M` is weakened to `SNTerm M`: with `A = base 0 → base 0`,
`B = base 0`, `C = base 0`, `M = inl (λ. 0 0)`, `N₁ = 0 0`, and `N₂ = 0`, all five stated
hypotheses hold, yet `case M N₁ N₂ → (λ. 0 0) (λ. 0 0)` diverges. -/
public theorem not_reducible_case_without_sum_reducible :
    ∃ (A B C : Ty) (M N₁ N₂ : Term),
      SNTerm M ∧ SNTerm N₁ ∧ SNTerm N₂ ∧
      (∀ V, Star Step M (.inl V) → Reducible A V → Reducible C (subst0 N₁ V)) ∧
      (∀ V, Star Step M (.inr V) → Reducible B V → Reducible C (subst0 N₂ V)) ∧
      ¬ Reducible C (.case M N₁ N₂) := by
  refine ⟨.arr (.base 0) (.base 0), .base 0, .base 0,
    .inl omegaHalf, selfAppBody, .var 0,
    sn_inl sn_omegaHalf, sn_selfAppBody,
    Acc.intro (Term.var 0) (fun _ h ↦ by cases h), ?_, ?_, ?_⟩
  · intro V hstar hredV
    have heq := star_inl_omegaHalf_eq hstar
    injection heq with hV
    subst hV
    exact False.elim (not_reducible_omegaHalf_arr hredV)
  · intro V hstar _
    have heq := star_inl_omegaHalf_eq hstar
    cases heq
  · intro hsn
    have hstep : Step (.case (.inl omegaHalf) selfAppBody (.var 0)) (.app omegaHalf omegaHalf) :=
      Step.caseInl omegaHalf selfAppBody (.var 0)
    exact not_sn_of_loop omega_loops (hsn.inv hstep)

/-- Counterexample refuting the literal statement of `reducible_case_arr` (`main.tex:751-755`)
when `Reducible (Ty.sum A B) M` is weakened to `SNTerm M`. -/
public theorem not_reducible_case_arr_without_sum_reducible :
    ∃ (A B C₁ C₂ : Ty) (M N₁ N₂ : Term),
      SNTerm M ∧ SNTerm N₁ ∧ SNTerm N₂ ∧
      (∀ V, Star Step M (.inl V) → Reducible A V → Reducible (.arr C₁ C₂) (subst0 N₁ V)) ∧
      (∀ V, Star Step M (.inr V) → Reducible B V → Reducible (.arr C₁ C₂) (subst0 N₂ V)) ∧
      ¬ Reducible (.arr C₁ C₂) (.case M N₁ N₂) := by
  refine ⟨.arr (.base 0) (.base 0), .base 0, .base 0, .base 0,
    .inl omegaHalf, selfAppBody, .var 0,
    sn_inl sn_omegaHalf, sn_selfAppBody,
    Acc.intro (Term.var 0) (fun _ h ↦ by cases h), ?_, ?_, ?_⟩
  · intro V hstar hredV
    have heq := star_inl_omegaHalf_eq hstar
    injection heq with hV
    subst hV
    exact False.elim (not_reducible_omegaHalf_arr hredV)
  · intro V hstar _
    have heq := star_inl_omegaHalf_eq hstar
    cases heq
  · intro hred
    have hsn : SNTerm (.case (.inl omegaHalf) selfAppBody (.var 0)) := cr1 _ _ hred
    have hstep : Step (.case (.inl omegaHalf) selfAppBody (.var 0)) (.app omegaHalf omegaHalf) :=
      Step.caseInl omegaHalf selfAppBody (.var 0)
    exact not_sn_of_loop omega_loops (hsn.inv hstep)

/-- Non-vacuity witness for `STLCext` `subject_reduction`, `progress`, and
`strong_normalization` exercising arrow, product, sum, and `case` rules simultaneously. -/
public theorem stlcExt_nonvacuity :
    ∃ M N : Term, ∃ A : Ty,
      HasType [] M A ∧ Step M N ∧ HasType [] N A ∧ SNTerm M ∧ (IsValue N ∨ ∃ P, Step N P) := by
  let A : Ty := .arr (.base 0) (.base 0)
  let idT : Term := .lam (.var 0)
  let scrut : Term := .inl (.pair idT idT)
  let M : Term := .case scrut (.fst (.var 0)) (.var 0)
  let N : Term := .fst (.pair idT idT)
  have htId : HasType [] idT A := .lam (.var rfl)
  have htScrut : HasType [] scrut (.sum (.prod A A) A) := .inl (.pair htId htId)
  have htM : HasType [] M A := .case htScrut (.fst (.var rfl)) (.var rfl)
  have hstep : Step M N := Step.caseInl (.pair idT idT) (.fst (.var 0)) (.var 0)
  have htN : HasType [] N A := subject_reduction htM hstep
  exact ⟨M, N, A, htM, hstep, htN, strong_normalization htM, progress htN⟩

end Papers.arxiv_2512_09280.STLCext
