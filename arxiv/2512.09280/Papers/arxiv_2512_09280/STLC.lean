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

public import Papers.arxiv_2512_09280.Lambda

/-!
# Simply Typed Lambda Calculus: Subject Reduction and Strong Normalization

This module formalizes Section 5 (`sec:stlc`, `main.tex:346-425`) of `arXiv:2512.09280`:
simple types (`Ty`), de Bruijn typing derivations (`HasType`), weakening and substitution
lemmas, subject reduction (`subject_reduction`), Tait-Girard reducibility candidates
(`Reducible`, `CR1`, `CR2`, `CR3`), the fundamental lemma (`fundamental_lemma`), and strong
normalization (`strong_normalization`).

## Main definitions

* `Ty`: simple types `base n` and `arr A B`.
* `HasType`: typing relation `Γ ⊢ M : A` on untyped de Bruijn terms (`Lambda.Term`).
* `SNTerm`, `IsNeutral`, `Reducible`: strong normalization (`Rewriting.SN Lambda.BetaStep`),
  neutrality, and Tait's reducibility predicate.

## Main results

* `hasType_subst`: single-variable typing substitution lemma (`main.tex:369-370`).
* `subject_reduction`: type preservation under $\beta$-reduction (`main.tex:365-367`).
* `cr1`, `cr2`, `cr3`: Girard's three reducibility candidate properties (`main.tex:390-403`).
* `fundamental_lemma`: well-typed terms are reducible under reducible substitutions
  (`main.tex:411-415`).
* `strong_normalization`: every well-typed STLC term is strongly normalizing
  (`main.tex:417-424`).
* `not_subject_reduction_substLiteral`: witness showing the literal double-shifting `subst` of
  `main.tex:273-278` breaks `subject_reduction`.
-/

public section

namespace Papers.arxiv_2512_09280.STLC

open Papers.arxiv_2512_09280.Rewriting
open Papers.arxiv_2512_09280.Lambda

/-- Simple types: base types `base n` and function types `arr A B` (`main.tex:350`). -/
public inductive Ty : Type where
  /-- Base (atomic) type indexed by `n : Nat`. -/
  | base (n : Nat) : Ty
  /-- Function type `A → B`. -/
  | arr (A B : Ty) : Ty
  deriving DecidableEq, Repr

/-- Typing judgment `Γ ⊢ M : A` for STLC with de Bruijn indices (`main.tex:358-363`). -/
public inductive HasType : List Ty → Term → Ty → Prop where
  /-- Variable rule: if `Γ[n]? = some A`, then `Γ ⊢ var n : A`. -/
  | var {Γ : List Ty} {n : Nat} {A : Ty} : Γ[n]? = some A → HasType Γ (.var n) A
  /-- Abstraction rule: if `A :: Γ ⊢ M : B`, then `Γ ⊢ λ M : A → B`. -/
  | lam {Γ : List Ty} {M : Term} {A B : Ty} :
      HasType (A :: Γ) M B → HasType Γ (.lam M) (.arr A B)
  /-- Application rule: if `Γ ⊢ M : A → B` and `Γ ⊢ N : A`, then `Γ ⊢ M N : B`. -/
  | app {Γ : List Ty} {M N : Term} {A B : Ty} :
      HasType Γ M (.arr A B) → HasType Γ N A → HasType Γ (.app M N) B

/-! ### Weakening, Substitution, and Subject Reduction (`main.tex:352-371`) -/

private lemma getElem?_append_insert {α : Type*} (Γ₁ Δ Γ₂ : List α) (n : Nat) :
    (Γ₁ ++ Δ ++ Γ₂)[if n < Γ₁.length then n else n + Δ.length]? = (Γ₁ ++ Γ₂)[n]? := by
  by_cases h : n < Γ₁.length
  · simp only [h, ↓reduceIte, List.append_assoc]
    rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · simp only [h, ↓reduceIte, List.append_assoc]
    have h1 : Γ₁.length ≤ n := Nat.le_of_not_lt h
    have h2 : Γ₁.length ≤ n + Δ.length := by omega
    rw [List.getElem?_append_right h2, List.getElem?_append_right h1]
    have h3 : Δ.length ≤ n + Δ.length - Γ₁.length := by omega
    rw [List.getElem?_append_right h3]
    congr 1
    omega

/-- Weakening under de Bruijn shifting into an arbitrary context split `Γ₁ ++ Δ ++ Γ₂`. -/
public theorem hasType_shift_gen {Γ₁ Δ Γ₂ : List Ty} {M : Term} {A : Ty}
    (h : HasType (Γ₁ ++ Γ₂) M A) :
    HasType (Γ₁ ++ Δ ++ Γ₂) (shift Δ.length Γ₁.length M) A := by
  generalize hctx : Γ₁ ++ Γ₂ = Γ at h
  induction h generalizing Γ₁ Γ₂ with
  | var hget =>
    subst hctx
    refine HasType.var ?_
    rw [getElem?_append_insert]
    exact hget
  | lam _ ih =>
    subst hctx
    refine HasType.lam ?_
    exact ih (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) rfl
  | app _ _ ihM ihN =>
    exact HasType.app (ihM hctx) (ihN hctx)

/-- Single-binder weakening: `Γ ⊢ M : A` implies `B :: Γ ⊢ shift 1 0 M : A`. -/
public theorem hasType_weaken {Γ : List Ty} {M : Term} {A B : Ty}
    (h : HasType Γ M A) : HasType (B :: Γ) (shift 1 0 M) A :=
  hasType_shift_gen (Γ₁ := []) (Δ := [B]) (Γ₂ := Γ) h

/-- Generalized typing substitution lemma at arbitrary context split `Γ₁ ++ A :: Γ₂`. -/
public theorem hasType_subst_gen {Γ₁ Γ₂ : List Ty} {M N : Term} {A B : Ty}
    (hM : HasType (Γ₁ ++ A :: Γ₂) M B) (hN : HasType (Γ₁ ++ Γ₂) N A) :
    HasType (Γ₁ ++ Γ₂) (subst Γ₁.length N M) B := by
  generalize hctx : Γ₁ ++ A :: Γ₂ = Γ at hM
  induction hM generalizing Γ₁ Γ₂ N with
  | @var Γ n B hget =>
    subst hctx
    by_cases hlt : n < Γ₁.length
    · rw [subst_var_lt hlt]
      refine HasType.var ?_
      rw [List.getElem?_append_left hlt] at hget ⊢
      exact hget
    · by_cases heq : n = Γ₁.length
      · subst heq
        rw [subst_var_eq]
        rw [List.getElem?_append_right (Nat.le_refl _)] at hget
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact hN
      · have hgt : Γ₁.length < n := by omega
        rw [subst_var_gt hgt]
        refine HasType.var ?_
        have hle1 : Γ₁.length ≤ n := by omega
        have hle2 : Γ₁.length ≤ n - 1 := by omega
        rw [List.getElem?_append_right hle1] at hget
        rw [List.getElem?_append_right hle2]
        have hsub : n - Γ₁.length = (n - 1 - Γ₁.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hget
        exact hget
  | lam _ ih =>
    subst hctx
    refine HasType.lam ?_
    exact ih (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) (hasType_weaken hN) rfl
  | app _ _ ihM ihN =>
    exact HasType.app (ihM hN hctx) (ihN hN hctx)

/-- Typing substitution lemma (`main.tex:369-370`): if `A :: Γ ⊢ M : B` and `Γ ⊢ N : A`,
then `Γ ⊢ M[N] : B`. -/
public theorem hasType_subst {Γ : List Ty} {M N : Term} {A B : Ty}
    (hM : HasType (A :: Γ) M B) (hN : HasType Γ N A) :
    HasType Γ (subst0 M N) B :=
  hasType_subst_gen (Γ₁ := []) (Γ₂ := Γ) hM hN

/-- Subject reduction (`subject_reduction`, `main.tex:365-367`): $\beta$-reduction preserves
typing. -/
public theorem subject_reduction {Γ : List Ty} {M N : Term} {A : Ty}
    (ht : HasType Γ M A) (hstep : BetaStep M N) : HasType Γ N A := by
  induction hstep generalizing Γ A with
  | beta M N =>
    cases ht with
    | app hlam hN =>
      cases hlam with
      | lam hbody => exact hasType_subst hbody hN
  | appL _ _ ih =>
    cases ht with
    | app hM hN => exact HasType.app (ih hM) hN
  | appR _ _ ih =>
    cases ht with
    | app hM hN => exact HasType.app hM (ih hN)
  | lam _ ih =>
    cases ht with
    | lam hM => exact HasType.lam (ih hM)

/-- Counterexample showing that the literal double-shifting `substLiteral` of `main.tex:273-278`
breaks `subject_reduction`: `[base 0] ⊢ (λ. λ. 1) 0 : base 0 → base 0`, whereas its literal
$\beta$-reduct `substLiteral 0 (var 0) (lam (var 1)) = lam (var 2)` is ill-typed in `[base 0]`. -/
public theorem not_subject_reduction_substLiteral :
    HasType [.base 0] (.app (.lam (.lam (.var 1))) (.var 0)) (.arr (.base 0) (.base 0)) ∧
    ¬ HasType [.base 0] (substLiteral 0 (.var 0) (.lam (.var 1))) (.arr (.base 0) (.base 0)) := by
  constructor
  · exact HasType.app (HasType.lam (HasType.lam (HasType.var rfl))) (HasType.var rfl)
  · intro h
    have heq : substLiteral 0 (.var 0) (.lam (.var 1)) = .lam (.var 2) := rfl
    rw [heq] at h
    cases h with
    | lam hbody =>
      cases hbody with
      | var hget => simp at hget

/-! ### Strong Normalization via Tait-Girard Logical Relations (`main.tex:372-425`) -/

/-- Strong normalization for untyped lambda terms under `BetaStep`. -/
public abbrev SNTerm (M : Term) : Prop :=
  Rewriting.SN BetaStep M

/-- Neutral terms in STLC: variables and non-$\beta$-redex applications (consistent with the
formal `IsNeutral` definition in `main.tex:507-514`). -/
@[expose] public def IsNeutral : Term → Prop
  | .var _ => True
  | .app (.lam _) _ => False
  | .app _ _ => True
  | .lam _ => False

/-- Tait's reducibility predicate defined by recursion on types (`Reducible`,
`main.tex:378-381`). -/
@[expose] public def Reducible : Ty → Term → Prop
  | .base _, M => SNTerm M
  | .arr A B, M => ∀ N, Reducible A N → Reducible B (.app M N)

private lemma sn_of_map {f : Term → Term}
    (hf : ∀ {x y}, BetaStep x y → BetaStep (f x) (f y)) {M : Term} (h : SNTerm (f M)) :
    SNTerm M := by
  generalize heq : f M = T at h
  induction h generalizing M with
  | intro T _ ih =>
    subst heq
    exact Acc.intro M (fun y hy ↦ ih (f y) (hf hy) rfl)

private lemma sn_of_appL {M N : Term} (h : SNTerm (.app M N)) : SNTerm M :=
  sn_of_map (f := fun X ↦ .app X N) (fun hs ↦ .appL N hs) h

private lemma sn_of_subst0 {M N : Term} (h : SNTerm (subst0 M N)) : SNTerm M :=
  sn_of_map (f := fun X ↦ subst0 X N) (fun hs ↦ betaStep_subst 0 N hs) h

private lemma cr_all (A : Ty) :
    (∀ M, Reducible A M → SNTerm M) ∧
    (∀ M N, Reducible A M → BetaStep M N → Reducible A N) ∧
    (∀ M, IsNeutral M → (∀ N, BetaStep M N → Reducible A N) → Reducible A M) := by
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
    · intro M hneut hall N hN
      have hSNN : SNTerm N := cr1A N hN
      induction hSNN with
      | intro N _ ihN =>
        have hneutApp : IsNeutral (.app M N) := by
          cases M with
          | lam _ => exact False.elim hneut
          | var _ => trivial
          | app _ _ => trivial
        refine cr3B (.app M N) hneutApp ?_
        intro P hstep
        cases hstep with
        | beta _ _ => exact False.elim hneut
        | appL _ hM' => exact hall _ hM' N hN
        | appR _ hN' => exact ihN _ hN' (cr2A N _ hN hN')

/-- Girard's CR1 (`main.tex:391`): reducible terms are strongly normalizing. -/
public theorem cr1 (A : Ty) (M : Term) (h : Reducible A M) : SNTerm M :=
  (cr_all A).1 M h

/-- Girard's CR2 (`main.tex:395`): reducibility is preserved under single-step reduction. -/
public theorem cr2 (A : Ty) {M N : Term} (h : Reducible A M) (hstep : BetaStep M N) :
    Reducible A N :=
  (cr_all A).2.1 M N h hstep

/-- Reducibility is preserved under multi-step $\beta$-reduction. -/
public theorem cr2_star (A : Ty) {M N : Term} (h : Reducible A M) (hstar : Star BetaStep M N) :
    Reducible A N := by
  induction hstar with
  | refl => exact h
  | tail _ hstep ih => exact cr2 A ih hstep

/-- Girard's CR3 (`main.tex:399-400`): a neutral term whose reducts are all reducible is
reducible. -/
public theorem cr3 (A : Ty) (M : Term) (hneut : IsNeutral M)
    (hall : ∀ N, BetaStep M N → Reducible A N) : Reducible A M :=
  (cr_all A).2.2 M hneut hall

/-- Every variable is reducible at every type (`var_reducible`, `main.tex:422-423, 733`). -/
public theorem var_reducible (n : Nat) (A : Ty) : Reducible A (.var n) :=
  cr3 A (.var n) trivial (fun _ h ↦ by cases h)

private lemma reducible_app_lam_aux {B : Ty} {M N : Term}
    (hSNM : SNTerm M) (hSNN : SNTerm N)
    (hsub : ∀ M' N', Star BetaStep M M' → Star BetaStep N N' → Reducible B (subst0 M' N')) :
    Reducible B (.app (.lam M) N) := by
  cases B with
  | base n =>
    induction hSNM generalizing N with
    | intro M _ ihM =>
      induction hSNN with
      | intro N haccN ihN =>
        refine Acc.intro (Term.app (.lam M) N) ?_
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
  | arr B₁ B₂ =>
    intro P hP
    have hSNP : SNTerm P := cr1 B₁ P hP
    induction hSNM generalizing N P with
    | intro M _ ihM =>
      induction hSNN generalizing P with
      | intro N haccN ihN =>
        induction hSNP with
        | intro P haccP ihP =>
          refine cr3 B₂ (.app (.app (.lam M) N) P) trivial ?_
          intro Q hstep
          cases hstep with
          | appL _ h1 =>
            cases h1 with
            | beta => exact hsub M N .refl .refl P hP
            | appL _ hlam =>
              cases hlam with
              | lam hM' =>
                exact ihM _ hM' (Acc.intro N haccN)
                  (fun M'' N'' h1 h2 ↦ hsub M'' N'' (.head hM' h1) h2) P hP (Acc.intro P haccP)
            | appR _ hN' =>
              exact ihN _ hN'
                (fun M'' N'' h1 h2 ↦ hsub M'' N'' h1 (.head hN' h2)) P hP (Acc.intro P haccP)
          | appR _ hP' =>
            exact ihP _ hP' (cr2 B₁ hP hP')

/-- Abstraction preserves reducibility: if `M[N]` is reducible at `B` for every `N` reducible
at `A`, then `λ M` is reducible at `A → B`. -/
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
  have hstar : Star BetaStep (subst0 M N') (subst0 M' N') := by
    induction hM' with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (betaStep_subst 0 N' hs)
  exact cr2_star B hstart hstar

/-- Fundamental lemma of logical relations for STLC (`fundamental_lemma`, `main.tex:411-415`):
if `Γ ⊢ M : A` and `σ` maps every variable in `Γ` to a reducible term of its declared type,
then `multiSubst σ M` is reducible at `A`. -/
public theorem fundamental_lemma {Γ : List Ty} {M : Term} {A : Ty}
    (ht : HasType Γ M A) {σ : Nat → Term}
    (hσ : ∀ i B, Γ[i]? = some B → Reducible B (σ i)) :
    Reducible A (multiSubst σ M) := by
  induction ht generalizing σ with
  | var hget => exact hσ _ _ hget
  | @lam Γ M A B _ ih =>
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
  | app _ _ ihM ihN =>
    exact ihM hσ _ (ihN hσ)

/-- Strong normalization for STLC (`strong_normalization`, `main.tex:417-424`): every
well-typed term is strongly normalizing under $\beta$-reduction. -/
public theorem strong_normalization {Γ : List Ty} {M : Term} {A : Ty}
    (ht : HasType Γ M A) : SNTerm M := by
  have hred : Reducible A (multiSubst Term.var M) :=
    fundamental_lemma ht (fun i B _ ↦ var_reducible i B)
  rw [multiSubst_id] at hred
  exact cr1 A M hred

/-- Non-vacuity witness for STLC `subject_reduction` and `strong_normalization`: the closed
redex `(λ x. x) (λ y. y)` has type `(base 0 → base 0)`, steps to `λ y. y` of the same type,
and is strongly normalizing. -/
public theorem stlc_nonvacuity :
    ∃ M N : Term, ∃ A : Ty,
      HasType [] M A ∧ BetaStep M N ∧ HasType [] N A ∧ SNTerm M := by
  let idT : Term := .lam (.var 0)
  let A : Ty := .arr (.base 0) (.base 0)
  let M : Term := .app idT idT
  have htId : HasType [] idT A := HasType.lam (HasType.var rfl)
  have htApp : HasType [] M A :=
    HasType.app (HasType.lam (HasType.var rfl)) htId
  have hstep : BetaStep M idT := BetaStep.beta (.var 0) idT
  exact ⟨M, idT, A, htApp, hstep, subject_reduction htApp hstep, strong_normalization htApp⟩

end Papers.arxiv_2512_09280.STLC
