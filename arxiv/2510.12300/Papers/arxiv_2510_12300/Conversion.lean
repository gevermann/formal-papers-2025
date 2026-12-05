module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "On the Formal
   Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple
   Substitutions", arXiv:2510.12300v1, https://arxiv.org/abs/2510.12300v1, DOI:
   https://doi.org/10.4204/EPTCS.431.2. Original paper copyright (c) 2025 Sebastián Urciuoli,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2510_12300.Syntax

/-!
# Alpha-Conversion, Adequacy, and Beta-Conversion Under Multiple Substitutions

This module formalizes $\alpha$-conversion via syntactic equality under fresh variable renaming,
its equivalence with standard inductive $\alpha$-conversion, contextual closure, one-step and
many-step $\beta$-reduction, $\beta$-conversion, and their compatibility with Stoughton's
capture-avoiding multiple substitutions for Church-style $\lambda$-terms with $\Pi$-types from
`arXiv:2510.12300v1` (Sections 2.4, 2.4.1, and 2.5), proved unconditionally in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2510_12300.AlphaConv`: inductive $\alpha$-conversion relation equating binder
  bodies by syntactic equality after renaming bound variables to a common fresh variable.
* `Papers.arxiv_2510_12300.iotaAlpha`, `Papers.arxiv_2510_12300.compatSubAlpha`,
  `Papers.arxiv_2510_12300.alphaConv_iff_sub_idSub_eq`: characterization of $\alpha$-conversion
  via identity-substitution normalization and equalization under arbitrary substitutions.
* `Papers.arxiv_2510_12300.AlphaConvSubOn`, `Papers.arxiv_2510_12300.subAlpha`,
  `Papers.arxiv_2510_12300.equivalence_alphaConv`,
  `Papers.arxiv_2510_12300.composRenUnary`, `Papers.arxiv_2510_12300.exists_composRenUnary_ne`:
  pointwise $\alpha$-conversion on restricted substitutions, equivalence structure of
  $\alpha$-conversion, factorization of updated substitution up to $\alpha$-conversion, and
  sharpness witness showing syntactic inequality.
* `Papers.arxiv_2510_12300.AlphaConvStd`, `Papers.arxiv_2510_12300.iotaAlphaSt`,
  `Papers.arxiv_2510_12300.soundAlpha`, `Papers.arxiv_2510_12300.alphaEq`,
  `Papers.arxiv_2510_12300.completeAlpha`,
  `Papers.arxiv_2510_12300.alphaConv_iff_alphaConvStd`: standard recursive $\alpha$-conversion
  and its soundness and completeness with respect to `AlphaConv`.
* `Papers.arxiv_2510_12300.CtxClosure`, `Papers.arxiv_2510_12300.BetaContr`,
  `Papers.arxiv_2510_12300.BetaRed`, `Papers.arxiv_2510_12300.BetaReds`,
  `Papers.arxiv_2510_12300.BetaConv`: contextual closure, $\beta$-contraction, one-step and
  many-step $\beta$-reduction, and $\beta$-conversion.
* `Papers.arxiv_2510_12300.fv_subset_of_betaRed`, `Papers.arxiv_2510_12300.compatRedSub`,
  `Papers.arxiv_2510_12300.compatRedsSub`, `Papers.arxiv_2510_12300.compatConvSub`: free
  variable monotonicity under one-step $\beta$-reduction and closure of one-step $\beta$-reduction
  (up to $\alpha$-conversion), many-step $\beta$-reduction, and $\beta$-conversion under multiple
  substitutions.

## Source correspondence

* Section 2.4: `AlphaConv`, `AlphaConvSubOn`.
* Lemma 2.7: `iotaAlpha`.
* Lemma 2.8:
  - Lemma 2.8(i): `compatSubAlpha`,
  - Lemma 2.8(ii): `subAlpha`,
  - Lemma 2.8(iii): `alphaConv_refl`, `alphaConv_symm`, `alphaConv_trans`,
    `equivalence_alphaConv`,
  - Lemma 2.8(iv): `composRenUnary`, together with sharpness remark
    `exists_composRenUnary_ne`.
* Section 2.4.1, soundness and completeness of $\alpha$-conversion:
  - `AlphaConvStd`,
  - Lemma 2.9: `iotaAlphaSt`,
  - Theorem 2.10: `soundAlpha`,
  - Lemma 2.11: `alphaEq`,
  - Theorem 2.12: `completeAlpha`, `alphaConv_iff_alphaConvStd`.
* Section 2.5, $\beta$-conversion:
  - `CtxClosure`, `BetaContr`, `BetaRed`, `BetaReds`, `BetaConv`,
  - Lemma 2.13: `compatRedSub`,
  - Lemma 2.14(i): `compatRedsSub`,
  - Lemma 2.14(ii): `compatConvSub`.
-/

@[expose] public section

namespace Papers.arxiv_2510_12300

/-! ### Alpha-conversion -/

/-- Inductive $\alpha$-conversion relation on Church-style $\lambda$-terms with $\Pi$-types,
requiring binder bodies to become syntactically equal upon renaming their bound variables to a
common fresh variable. -/
inductive AlphaConv {C V : Type*} [VarSupply V] : Term C V → Term C V → Prop where
  /-- Every constant symbol is $\alpha$-convertible to itself. -/
  | const {k : C} : AlphaConv (.const k) (.const k)
  /-- Every variable is $\alpha$-convertible to itself. -/
  | var {x : V} : AlphaConv (.var x) (.var x)
  /-- Application preserves $\alpha$-conversion in both function and argument positions. -/
  | app {M M' N N' : Term C V} :
      AlphaConv M M' → AlphaConv N N' → AlphaConv (.app M N) (.app M' N')
  /-- Two $\lambda$-abstractions are $\alpha$-convertible when their domain annotations are
  $\alpha$-convertible and their bodies become syntactically identical after renaming each bound
  variable to a common fresh variable `y`. -/
  | lam {x x' y : V} {A A' M M' : Term C V} :
      AlphaConv A A' →
      y ∉ delVar (fv M) x →
      y ∉ delVar (fv M') x' →
      unarySub M x (.var y) = unarySub M' x' (.var y) →
      AlphaConv (.lam x A M) (.lam x' A' M')
  /-- Two $\Pi$-types are $\alpha$-convertible when their domain annotations are
  $\alpha$-convertible and their codomain bodies become syntactically identical after renaming each
  bound variable to a common fresh variable `y`. -/
  | pi {x x' y : V} {A A' B B' : Term C V} :
      AlphaConv A A' →
      y ∉ delVar (fv B) x →
      y ∉ delVar (fv B') x' →
      unarySub B x (.var y) = unarySub B' x' (.var y) →
      AlphaConv (.pi x A B) (.pi x' A' B')

private lemma not_mem_of_freshForRes_idSub {C V : Type*} [VarSupply V] {y : V} {xs : List V}
    (h : FreshForRes y (idSub (C := C), xs)) : y ∉ xs := by
  intro hy
  have hy' := (freshForRes_iff.mp h) y hy
  simp only [idSub_apply, freshFor_var_iff, ne_eq, not_true_eq_false] at hy'

private lemma chiRes_idSub_not_mem {C V : Type*} [VarSupply V] (xs : List V) :
    chiRes (idSub (C := C), xs) ∉ xs :=
  not_mem_of_freshForRes_idSub (Xfresh idSub xs)

/-- Terms whose identity-substitution normal forms are syntactically equal are
$\alpha$-convertible. -/
theorem iotaAlpha {C V : Type*} [VarSupply V] {M M' : Term C V}
    (h : sub M idSub = sub M' idSub) : AlphaConv M M' := by
  induction M generalizing M' with
  | const k =>
    cases M' <;>
      simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply,
        Term.const.injEq, reduceCtorEq] at h
    subst h
    exact .const
  | var x =>
    cases M' <;>
      simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply,
        Term.var.injEq, reduceCtorEq] at h
    subst h
    exact .var
  | app M N ihM ihN =>
    cases M' with
    | app M' N' =>
      simp only [sub_app, Term.app.injEq] at h
      exact .app (ihM h.1) (ihN h.2)
    | _ =>
      simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply, reduceCtorEq] at h
  | lam x A M ihA _ =>
    cases M' with
    | lam x' A' M' =>
      simp only [sub_lam, ← unarySub_def, Term.lam.injEq] at h
      obtain ⟨hz, hA, hM⟩ := h
      have hz₁ : chiRes (idSub (C := C), delVar (fv M) x) ∉ delVar (fv M) x :=
        chiRes_idSub_not_mem _
      have hz₂ : chiRes (idSub (C := C), delVar (fv M) x) ∉ delVar (fv M') x' := by
        rw [hz]
        exact chiRes_idSub_not_mem _
      rw [← hz] at hM
      exact .lam (ihA hA) hz₁ hz₂ hM
    | _ =>
      simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply, reduceCtorEq] at h
  | pi x A B ihA _ =>
    cases M' with
    | pi x' A' B' =>
      simp only [sub_pi, ← unarySub_def, Term.pi.injEq] at h
      obtain ⟨hz, hA, hB⟩ := h
      have hz₁ : chiRes (idSub (C := C), delVar (fv B) x) ∉ delVar (fv B) x :=
        chiRes_idSub_not_mem _
      have hz₂ : chiRes (idSub (C := C), delVar (fv B) x) ∉ delVar (fv B') x' := by
        rw [hz]
        exact chiRes_idSub_not_mem _
      rw [← hz] at hB
      exact .pi (ihA hA) hz₁ hz₂ hB
    | _ =>
      simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply, reduceCtorEq] at h

/-- Pointwise $\alpha$-conversion between two multiple substitutions restricted to a variable list
`xs`. -/
def AlphaConvSubOn {C V : Type*} [VarSupply V] (σ σ' : Sub C V) (xs : List V) : Prop :=
  ∀ x, x ∈ xs → AlphaConv (σ x) (σ' x)

/-- Definitional unfolding of `AlphaConvSubOn`. -/
lemma alphaConvSubOn_def {C V : Type*} [VarSupply V] (σ σ' : Sub C V) (xs : List V) :
    AlphaConvSubOn σ σ' xs = (∀ x, x ∈ xs → AlphaConv (σ x) (σ' x)) := rfl

/-- Pointwise characterization of `AlphaConvSubOn`. -/
@[simp, grind =]
lemma alphaConvSubOn_iff {C V : Type*} [VarSupply V] {σ σ' : Sub C V} {xs : List V} :
    AlphaConvSubOn σ σ' xs ↔ ∀ x, x ∈ xs → AlphaConv (σ x) (σ' x) := Iff.rfl

private lemma mem_delVar_fv_iff_of_unarySub_eq {C V : Type*} [VarSupply V]
    {M M' : Term C V} {x x' y : V}
    (hy : y ∉ delVar (fv M) x) (hy' : y ∉ delVar (fv M') x')
    (hbody : unarySub M x (.var y) = unarySub M' x' (.var y)) (w : V) :
    w ∈ delVar (fv M) x ↔ w ∈ delVar (fv M') x' := by
  by_cases hwy : w = y
  · subst hwy
    simp [hy, hy']
  · have h₁ : w ∈ fv (unarySub M x (.var y)) ↔ w ∈ delVar (fv M) x := by
      rw [mem_fv_unarySub_iff, fv_var, List.mem_singleton, delIn]
      simp [hwy]
    have h₂ : w ∈ fv (unarySub M' x' (.var y)) ↔ w ∈ delVar (fv M') x' := by
      rw [mem_fv_unarySub_iff, fv_var, List.mem_singleton, delIn]
      simp [hwy]
    rw [← h₁, ← h₂, hbody]

/-- Multiple substitution equalizes $\alpha$-convertible terms into identical $\sigma$-normal
forms. -/
theorem compatSubAlpha {C V : Type*} [VarSupply V] {M M' : Term C V} {σ : Sub C V}
    (h : AlphaConv M M') : sub M σ = sub M' σ := by
  induction h generalizing σ with
  | const => rfl
  | var => rfl
  | app _ _ ihM ihN =>
    simp [ihM, ihN]
  | @lam x x' y A A' M M' _ hy hy' hbody ihA =>
    have hchi : chiRes (σ, delVar (fv M) x) = chiRes (σ, delVar (fv M') x') := by
      apply chiRes_congr
      intro u
      simp only [freeInRes_iff]
      exact exists_congr fun w ↦
        and_congr_left fun _ ↦ mem_delVar_fv_iff_of_unarySub_eq hy hy' hbody w
    simp only [sub_lam, hchi, ihA]
    congr 1
    calc
      sub M (updSub σ x (.var (chiRes (σ, delVar (fv M') x')))) =
          sub (unarySub M x (.var y))
            (updSub σ y (.var (chiRes (σ, delVar (fv M') x')))) := composRenUpd hy
      _ = sub (unarySub M' x' (.var y))
            (updSub σ y (.var (chiRes (σ, delVar (fv M') x')))) := by rw [hbody]
      _ = sub M' (updSub σ x' (.var (chiRes (σ, delVar (fv M') x')))) :=
        (composRenUpd hy').symm
  | @pi x x' y A A' B B' _ hy hy' hbody ihA =>
    have hchi : chiRes (σ, delVar (fv B) x) = chiRes (σ, delVar (fv B') x') := by
      apply chiRes_congr
      intro u
      simp only [freeInRes_iff]
      exact exists_congr fun w ↦
        and_congr_left fun _ ↦ mem_delVar_fv_iff_of_unarySub_eq hy hy' hbody w
    simp only [sub_pi, hchi, ihA]
    congr 1
    calc
      sub B (updSub σ x (.var (chiRes (σ, delVar (fv B') x')))) =
          sub (unarySub B x (.var y))
            (updSub σ y (.var (chiRes (σ, delVar (fv B') x')))) := composRenUpd hy
      _ = sub (unarySub B' x' (.var y))
            (updSub σ y (.var (chiRes (σ, delVar (fv B') x')))) := by rw [hbody]
      _ = sub B' (updSub σ x' (.var (chiRes (σ, delVar (fv B') x')))) :=
        (composRenUpd hy').symm

/-- Two terms are $\alpha$-convertible if and only if their identity-substitution normal forms are
syntactically equal. -/
lemma alphaConv_iff_sub_idSub_eq {C V : Type*} [VarSupply V] {M N : Term C V} :
    AlphaConv M N ↔ sub M idSub = sub N idSub :=
  ⟨compatSubAlpha, iotaAlpha⟩

/-- Applying substitutions that are pointwise $\alpha$-convertible on the free variables of `M`
yields $\alpha$-convertible results. -/
theorem subAlpha {C V : Type*} [VarSupply V] {M : Term C V} {σ σ' : Sub C V}
    (h : AlphaConvSubOn σ σ' (fv M)) : AlphaConv (sub M σ) (sub M σ') := by
  apply iotaAlpha
  rw [subComp, subComp]
  apply subEqRes
  rw [eqSubOn_iff]
  intro x hx
  simp only [compSub_apply]
  exact compatSubAlpha (alphaConvSubOn_iff.mp h x hx)

/-- Reflexivity of $\alpha$-conversion. -/
theorem alphaConv_refl {C V : Type*} [VarSupply V] (M : Term C V) : AlphaConv M M :=
  iotaAlpha rfl

/-- Symmetry of $\alpha$-conversion. -/
theorem alphaConv_symm {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : AlphaConv M N) : AlphaConv N M :=
  iotaAlpha (compatSubAlpha h).symm

/-- Transitivity of $\alpha$-conversion. -/
theorem alphaConv_trans {C V : Type*} [VarSupply V] {M N P : Term C V}
    (h₁ : AlphaConv M N) (h₂ : AlphaConv N P) : AlphaConv M P :=
  iotaAlpha ((compatSubAlpha h₁).trans (compatSubAlpha h₂))

/-- $\alpha$-conversion is an equivalence relation on terms. -/
theorem equivalence_alphaConv (C V : Type*) [VarSupply V] :
    Equivalence (AlphaConv (C := C) (V := V)) :=
  ⟨alphaConv_refl, alphaConv_symm, alphaConv_trans⟩

/-- Factoring an updated substitution `updSub σ x N` through a variable `y` fresh for the
restriction `(σ, delVar (fv M) x)` followed by unary substitution at `y` yields an
$\alpha$-convertible term. -/
theorem composRenUnary {C V : Type*} [VarSupply V] {x y : V} {σ : Sub C V} {M N : Term C V}
    (hy : FreshForRes y (σ, delVar (fv M) x)) :
    AlphaConv (unarySub (sub M (updSub σ x (.var y))) y N) (sub M (updSub σ x N)) := by
  apply iotaAlpha
  rw [unarySub_def, subComp, subComp]
  conv_rhs => rw [subComp]
  apply subEqRes
  rw [eqSubOn_iff]
  intro w hw
  by_cases hxw : x = w
  · subst hxw
    simp
  · have hwdel : w ∈ delVar (fv M) x := delIn.mpr ⟨Ne.symm hxw, hw⟩
    have hyw : FreshFor y (σ w) := (freshForRes_iff.mp hy) w hwdel
    simp only [compSub_apply, updSub_of_ne hxw]
    rw [← subComp, updFresh hyw, sub_idSub_sub_idSub]

/-! ### Downstream $\alpha$-conversion API and sharpness -/

/-- Every term is $\alpha$-convertible to its identity-substitution normal form. -/
lemma alphaConv_sub_idSub {C V : Type*} [VarSupply V] (M : Term C V) :
    AlphaConv M (sub M idSub) :=
  iotaAlpha (sub_idSub_sub_idSub M).symm

/-- $\alpha$-convertible terms have identical sets of free variables. -/
lemma mem_fv_iff_of_alphaConv {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : AlphaConv M N) {w : V} : w ∈ fv M ↔ w ∈ fv N := by
  rw [← mem_fv_sub_idSub_iff (M := M), ← mem_fv_sub_idSub_iff (M := N), compatSubAlpha h]

/-- Congruence of $\alpha$-conversion under $\lambda$-abstraction with a common bound variable. -/
theorem AlphaConv.lam_congr {C V : Type*} [VarSupply V] {x : V} {A A' M M' : Term C V}
    (hA : AlphaConv A A') (hM : AlphaConv M M') :
    AlphaConv (.lam x A M) (.lam x A' M') := by
  apply iotaAlpha
  have hchi : chiRes (idSub (C := C), delVar (fv M) x) =
      chiRes (idSub (C := C), delVar (fv M') x) := by
    apply chiRes_congr
    intro u
    simp only [freeInRes_iff, delIn]
    exact exists_congr fun w ↦
      and_congr_left fun _ ↦ and_congr_right fun _ ↦ mem_fv_iff_of_alphaConv hM
  simp only [sub_lam, hchi, compatSubAlpha hA, compatSubAlpha hM]

/-- Congruence of $\alpha$-conversion under $\Pi$-type formation with a common bound variable. -/
theorem AlphaConv.pi_congr {C V : Type*} [VarSupply V] {x : V} {A A' B B' : Term C V}
    (hA : AlphaConv A A') (hB : AlphaConv B B') :
    AlphaConv (.pi x A B) (.pi x A' B') := by
  apply iotaAlpha
  have hchi : chiRes (idSub (C := C), delVar (fv B) x) =
      chiRes (idSub (C := C), delVar (fv B') x) := by
    apply chiRes_congr
    intro u
    simp only [freeInRes_iff, delIn]
    exact exists_congr fun w ↦
      and_congr_left fun _ ↦ and_congr_right fun _ ↦ mem_fv_iff_of_alphaConv hB
  simp only [sub_pi, hchi, compatSubAlpha hA, compatSubAlpha hB]

/-- Congruence of unary substitution with respect to $\alpha$-conversion in both arguments. -/
theorem AlphaConv.unarySub_congr {C V : Type*} [VarSupply V] {x : V} {M M' N N' : Term C V}
    (hM : AlphaConv M M') (hN : AlphaConv N N') :
    AlphaConv (unarySub M x N) (unarySub M' x N') := by
  rw [unarySub_def, unarySub_def, compatSubAlpha hM]
  apply subAlpha
  rw [alphaConvSubOn_iff]
  intro w _
  by_cases hxw : x = w
  · subst hxw
    simpa using hN
  · simp [updSub_of_ne hxw, alphaConv_refl]

/-- Inversion of $\alpha$-conversion when the left-hand term is a constant. -/
theorem AlphaConv.eq_of_const_left {C V : Type*} [VarSupply V] {k : C} {N : Term C V}
    (h : AlphaConv (.const k) N) : N = .const k := by
  cases h
  rfl

/-- Inversion of $\alpha$-conversion when the right-hand term is a constant. -/
theorem AlphaConv.eq_of_const_right {C V : Type*} [VarSupply V] {M : Term C V} {k : C}
    (h : AlphaConv M (.const k)) : M = .const k := by
  cases h
  rfl

/-- Inversion of $\alpha$-conversion when the left-hand term is a variable. -/
theorem AlphaConv.eq_of_var_left {C V : Type*} [VarSupply V] {x : V} {N : Term C V}
    (h : AlphaConv (.var x) N) : N = .var x := by
  cases h
  rfl

/-- Inversion of $\alpha$-conversion when the right-hand term is a variable. -/
theorem AlphaConv.eq_of_var_right {C V : Type*} [VarSupply V] {M : Term C V} {x : V}
    (h : AlphaConv M (.var x)) : M = .var x := by
  cases h
  rfl

/-- Inversion of $\alpha$-conversion between two application terms. -/
theorem AlphaConv.app_inv {C V : Type*} [VarSupply V] {M M' N N' : Term C V}
    (h : AlphaConv (.app M N) (.app M' N')) : AlphaConv M M' ∧ AlphaConv N N' := by
  cases h with
  | app hM hN => exact ⟨hM, hN⟩

/-- Inversion of $\alpha$-conversion between two $\lambda$-abstractions. -/
theorem AlphaConv.lam_inv {C V : Type*} [VarSupply V] {x x' : V} {A A' M M' : Term C V}
    (h : AlphaConv (.lam x A M) (.lam x' A' M')) :
    AlphaConv A A' ∧
      ∃ y, y ∉ delVar (fv M) x ∧ y ∉ delVar (fv M') x' ∧
        unarySub M x (.var y) = unarySub M' x' (.var y) := by
  cases h with
  | lam hA hy hy' hbody => exact ⟨hA, _, hy, hy', hbody⟩

/-- Inversion of $\alpha$-conversion between two $\Pi$-types. -/
theorem AlphaConv.pi_inv {C V : Type*} [VarSupply V] {x x' : V} {A A' B B' : Term C V}
    (h : AlphaConv (.pi x A B) (.pi x' A' B')) :
    AlphaConv A A' ∧
      ∃ y, y ∉ delVar (fv B) x ∧ y ∉ delVar (fv B') x' ∧
        unarySub B x (.var y) = unarySub B' x' (.var y) := by
  cases h with
  | pi hA hy hy' hbody => exact ⟨hA, _, hy, hy', hbody⟩

/-- If `.lam x A M` and `.lam x' A' M'` are $\alpha$-convertible, substituting any term `T` for the
respective bound variables produces syntactically identical bodies. -/
theorem AlphaConv.unarySub_eq_of_lam {C V : Type*} [VarSupply V] {x x' : V}
    {A A' M M' : Term C V} (h : AlphaConv (.lam x A M) (.lam x' A' M')) (T : Term C V) :
    unarySub M x T = unarySub M' x' T := by
  obtain ⟨_, y, hy, hy', hbody⟩ := h.lam_inv
  calc
    unarySub M x T = unarySub (unarySub M x (.var y)) y T := (unarySub_unarySub_var hy).symm
    _ = unarySub (unarySub M' x' (.var y)) y T := by rw [hbody]
    _ = unarySub M' x' T := unarySub_unarySub_var hy'

/-- If `.pi x A B` and `.pi x' A' B'` are $\alpha$-convertible, substituting any term `T` for the
respective bound variables produces syntactically identical codomains. -/
theorem AlphaConv.unarySub_eq_of_pi {C V : Type*} [VarSupply V] {x x' : V}
    {A A' B B' : Term C V} (h : AlphaConv (.pi x A B) (.pi x' A' B')) (T : Term C V) :
    unarySub B x T = unarySub B' x' T := by
  obtain ⟨_, y, hy, hy', hbody⟩ := h.pi_inv
  calc
    unarySub B x T = unarySub (unarySub B x (.var y)) y T := (unarySub_unarySub_var hy).symm
    _ = unarySub (unarySub B' x' (.var y)) y T := by rw [hbody]
    _ = unarySub B' x' T := unarySub_unarySub_var hy'

/-- Sharpness of `composRenUnary`: the $\alpha$-conversion cannot in general be strengthened to
syntactic equality because unary substitution on the left-hand side $\iota$-normalizes images of
`σ` at variables distinct from `x`, whereas the right-hand side leaves `σ` unnormalized. -/
theorem exists_composRenUnary_ne :
    ∃ (x y : ℕ) (σ : Sub Unit ℕ) (M N : Term Unit ℕ),
      FreshForRes y (σ, delVar (fv M) x) ∧
        unarySub (sub M (updSub σ x (.var y))) y N ≠ sub M (updSub σ x N) := by
  let z₀ : ℕ := chiRes (idSub (C := Unit) (V := ℕ), [])
  let b : ℕ := z₀ + 1
  let σ : Sub Unit ℕ := fun _ ↦ .lam b (.const ()) (.var b)
  refine ⟨0, 2, σ, .var 1, .const (), ?_, ?_⟩
  · rw [freshForRes_iff]
    intro w _
    rw [freshFor_iff]
    simp only [σ, fv_lam, fv_const, fv_var, delVar_cons_self, delVar_nil, List.nil_append,
      List.not_mem_nil, not_false_eq_true]
  · have h₀₁ : (0 : ℕ) ≠ 1 := by decide
    have hfresh : FreshFor 2 (σ 1) := by
      rw [freshFor_iff]
      simp only [σ, fv_lam, fv_const, fv_var, delVar_cons_self, delVar_nil, List.nil_append,
        List.not_mem_nil, not_false_eq_true]
    rw [sub_var, sub_var, updSub_of_ne h₀₁, updSub_of_ne h₀₁, unarySub_fresh hfresh]
    simp only [σ, sub_lam, fv_var, delVar_cons_self, delVar_nil, ne_eq, Term.lam.injEq]
    rintro ⟨hz, _, _⟩
    exact Nat.ne_of_lt (Nat.lt_succ_self z₀) hz

/-! ### Soundness and completeness of $\alpha$-conversion -/

/-- Standard recursive $\alpha$-conversion relation in which binder bodies are related recursively
by $\alpha$-conversion after renaming bound variables to a common fresh variable. -/
inductive AlphaConvStd {C V : Type*} [VarSupply V] : Term C V → Term C V → Prop where
  /-- Every constant symbol is $\alpha_s$-convertible to itself. -/
  | const {k : C} : AlphaConvStd (.const k) (.const k)
  /-- Every variable is $\alpha_s$-convertible to itself. -/
  | var {x : V} : AlphaConvStd (.var x) (.var x)
  /-- Application preserves $\alpha_s$-conversion in both positions. -/
  | app {M M' N N' : Term C V} :
      AlphaConvStd M M' → AlphaConvStd N N' → AlphaConvStd (.app M N) (.app M' N')
  /-- Two $\lambda$-abstractions are $\alpha_s$-convertible when their domain annotations are
  $\alpha_s$-convertible and their bodies are $\alpha_s$-convertible after renaming each bound
  variable to a common fresh variable `y`. -/
  | lam {x x' y : V} {A A' M M' : Term C V} :
      AlphaConvStd A A' →
      y ∉ delVar (fv M) x →
      y ∉ delVar (fv M') x' →
      AlphaConvStd (unarySub M x (.var y)) (unarySub M' x' (.var y)) →
      AlphaConvStd (.lam x A M) (.lam x' A' M')
  /-- Two $\Pi$-types are $\alpha_s$-convertible when their domain annotations are
  $\alpha_s$-convertible and their codomains are $\alpha_s$-convertible after renaming each bound
  variable to a common fresh variable `y`. -/
  | pi {x x' y : V} {A A' B B' : Term C V} :
      AlphaConvStd A A' →
      y ∉ delVar (fv B) x →
      y ∉ delVar (fv B') x' →
      AlphaConvStd (unarySub B x (.var y)) (unarySub B' x' (.var y)) →
      AlphaConvStd (.pi x A B) (.pi x' A' B')

private lemma iotaAlphaSt_aux {C V : Type*} [VarSupply V] :
    ∀ (n : ℕ) {M M' : Term C V},
      termSize M = n → sub M idSub = sub M' idSub → AlphaConvStd M M' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M M' hsz h
    cases M with
    | const k =>
      cases M' <;>
        simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply,
          Term.const.injEq, reduceCtorEq] at h
      subst h
      exact .const
    | var x =>
      cases M' <;>
        simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply,
          Term.var.injEq, reduceCtorEq] at h
      subst h
      exact .var
    | app M₁ M₂ =>
      cases M' with
      | app M₁' M₂' =>
        rw [termSize_app] at hsz
        simp only [sub_app, Term.app.injEq] at h
        have h₁ := ih (termSize M₁) (by omega) rfl h.1
        have h₂ := ih (termSize M₂) (by omega) rfl h.2
        exact .app h₁ h₂
      | _ =>
        simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply, reduceCtorEq] at h
    | lam x A M₀ =>
      cases M' with
      | lam x' A' M₀' =>
        rw [termSize_lam] at hsz
        simp only [sub_lam, ← unarySub_def, Term.lam.injEq] at h
        obtain ⟨hz, hA, hM₀⟩ := h
        set z := chiRes (idSub (C := C), delVar (fv M₀) x)
        have hz₁ : z ∉ delVar (fv M₀) x := chiRes_idSub_not_mem _
        have hz₂ : z ∉ delVar (fv M₀') x' := by
          rw [hz]
          exact chiRes_idSub_not_mem _
        rw [← hz] at hM₀
        have hA' := ih (termSize A) (by omega) rfl hA
        have hM₀' :=
          ih (termSize M₀) (by omega) (termSize_unarySub_var M₀ x z)
            (congrArg (fun T ↦ sub T idSub) hM₀)
        exact .lam hA' hz₁ hz₂ hM₀'
      | _ =>
        simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply, reduceCtorEq] at h
    | pi x A B₀ =>
      cases M' with
      | pi x' A' B₀' =>
        rw [termSize_pi] at hsz
        simp only [sub_pi, ← unarySub_def, Term.pi.injEq] at h
        obtain ⟨hz, hA, hB₀⟩ := h
        set z := chiRes (idSub (C := C), delVar (fv B₀) x)
        have hz₁ : z ∉ delVar (fv B₀) x := chiRes_idSub_not_mem _
        have hz₂ : z ∉ delVar (fv B₀') x' := by
          rw [hz]
          exact chiRes_idSub_not_mem _
        rw [← hz] at hB₀
        have hA' := ih (termSize A) (by omega) rfl hA
        have hB₀' :=
          ih (termSize B₀) (by omega) (termSize_unarySub_var B₀ x z)
            (congrArg (fun T ↦ sub T idSub) hB₀)
        exact .pi hA' hz₁ hz₂ hB₀'
      | _ =>
        simp only [sub_const, sub_var, sub_app, sub_lam, sub_pi, idSub_apply, reduceCtorEq] at h

/-- Terms with syntactically identical identity-substitution normal forms are related by standard
recursive $\alpha$-conversion. -/
theorem iotaAlphaSt {C V : Type*} [VarSupply V] {M M' : Term C V}
    (h : sub M idSub = sub M' idSub) : AlphaConvStd M M' :=
  iotaAlphaSt_aux (termSize M) rfl h

/-- Soundness of `AlphaConv` with respect to standard recursive $\alpha$-conversion
`AlphaConvStd`. -/
theorem soundAlpha {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : AlphaConv M N) : AlphaConvStd M N :=
  iotaAlphaSt (compatSubAlpha h)

/-- Two variable-renamed terms `unarySub M x (.var y)` and `unarySub M' x' (.var y)` that are
$\alpha$-convertible are already syntactically equal because unary variable substitution outputs
$\iota$-normal terms. -/
theorem alphaEq {C V : Type*} [VarSupply V] {M M' : Term C V} {x x' y : V}
    (h : AlphaConv (unarySub M x (.var y)) (unarySub M' x' (.var y))) :
    unarySub M x (.var y) = unarySub M' x' (.var y) := by
  calc
    unarySub M x (.var y) = sub (unarySub M x (.var y)) idSub :=
      (sub_unarySub_var_idSub M x y).symm
    _ = sub (unarySub M' x' (.var y)) idSub := compatSubAlpha h
    _ = unarySub M' x' (.var y) := sub_unarySub_var_idSub M' x' y

/-- Completeness of `AlphaConv` with respect to standard recursive $\alpha$-conversion
`AlphaConvStd`. -/
theorem completeAlpha {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : AlphaConvStd M N) : AlphaConv M N := by
  induction h with
  | const => exact .const
  | var => exact .var
  | app _ _ ihM ihN => exact .app ihM ihN
  | lam _ hy hy' _ ihA ihM => exact .lam ihA hy hy' (alphaEq ihM)
  | pi _ hy hy' _ ihA ihB => exact .pi ihA hy hy' (alphaEq ihB)

/-- Extensional equivalence between `AlphaConv` and standard recursive $\alpha$-conversion
`AlphaConvStd`. -/
theorem alphaConv_iff_alphaConvStd {C V : Type*} [VarSupply V] {M N : Term C V} :
    AlphaConv M N ↔ AlphaConvStd M N :=
  ⟨soundAlpha, completeAlpha⟩

/-! ### Contextual closure and $\beta$-conversion -/

/-- Compatible contextual closure of an arbitrary binary relation `S` on Church-style
$\lambda$-terms with $\Pi$-types. -/
inductive CtxClosure {C V : Type*} (S : Term C V → Term C V → Prop) :
    Term C V → Term C V → Prop where
  /-- Base step embedding the underlying relation `S` at the root. -/
  | cxt {M N : Term C V} : S M N → CtxClosure S M N
  /-- Contextual step in the body of a $\lambda$-abstraction. -/
  | lamR {x : V} {M M' A : Term C V} :
      CtxClosure S M M' → CtxClosure S (.lam x A M) (.lam x A M')
  /-- Contextual step in the codomain body of a $\Pi$-type. -/
  | piR {x : V} {B B' A : Term C V} :
      CtxClosure S B B' → CtxClosure S (.pi x A B) (.pi x A B')
  /-- Contextual step in the domain annotation of a $\lambda$-abstraction. -/
  | lamL {x : V} {M A A' : Term C V} :
      CtxClosure S A A' → CtxClosure S (.lam x A M) (.lam x A' M)
  /-- Contextual step in the domain annotation of a $\Pi$-type. -/
  | piL {x : V} {B A A' : Term C V} :
      CtxClosure S A A' → CtxClosure S (.pi x A B) (.pi x A' B)
  /-- Contextual step in the function position of an application. -/
  | appL {M N P : Term C V} : CtxClosure S M N → CtxClosure S (.app M P) (.app N P)
  /-- Contextual step in the argument position of an application. -/
  | appR {M N P : Term C V} : CtxClosure S M N → CtxClosure S (.app P M) (.app P N)

/-- Root $\beta$-contraction contracting `(.app (.lam x A M) N)` to `unarySub M x N`. -/
inductive BetaContr {C V : Type*} [VarSupply V] : Term C V → Term C V → Prop where
  /-- Root $\beta$-redex contraction rule. -/
  | beta {x : V} {A M N : Term C V} : BetaContr (.app (.lam x A M) N) (unarySub M x N)

/-- One-step $\beta$-reduction, defined as the contextual closure of root $\beta$-contraction. -/
def BetaRed {C V : Type*} [VarSupply V] : Term C V → Term C V → Prop :=
  CtxClosure BetaContr

/-- Definitional unfolding of `BetaRed`. -/
lemma betaRed_def {C V : Type*} [VarSupply V] :
    BetaRed (C := C) (V := V) = CtxClosure BetaContr := rfl

/-- Pointwise characterization of `BetaRed` via `CtxClosure BetaContr`. -/
@[simp, grind =]
lemma betaRed_iff {C V : Type*} [VarSupply V] {M N : Term C V} :
    BetaRed M N ↔ CtxClosure BetaContr M N := Iff.rfl

/-- Many-step $\beta$-reduction modulo $\alpha$-conversion, defined as the reflexive-transitive
closure of the union of `AlphaConv` and `BetaRed`. -/
def BetaReds {C V : Type*} [VarSupply V] : Term C V → Term C V → Prop :=
  Relation.ReflTransGen (fun M N ↦ AlphaConv M N ∨ BetaRed M N)

/-- Definitional unfolding of `BetaReds`. -/
lemma betaReds_def {C V : Type*} [VarSupply V] :
    BetaReds (C := C) (V := V) =
      Relation.ReflTransGen (fun M N ↦ AlphaConv M N ∨ BetaRed M N) := rfl

/-- Reflexivity of many-step $\beta$-reduction. -/
theorem betaReds_refl {C V : Type*} [VarSupply V] (M : Term C V) : BetaReds M M :=
  Relation.ReflTransGen.refl

/-- Transitivity of many-step $\beta$-reduction. -/
theorem betaReds_trans {C V : Type*} [VarSupply V] {M N P : Term C V}
    (h₁ : BetaReds M N) (h₂ : BetaReds N P) : BetaReds M P :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Every $\alpha$-conversion step embeds into many-step $\beta$-reduction. -/
theorem BetaReds.of_alphaConv {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : AlphaConv M N) : BetaReds M N :=
  Relation.ReflTransGen.single (Or.inl h)

/-- Every one-step $\beta$-reduction embeds into many-step $\beta$-reduction. -/
theorem BetaReds.of_betaRed {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : BetaRed M N) : BetaReds M N :=
  Relation.ReflTransGen.single (Or.inr h)

/-- $\beta$-conversion, defined as the equivalence closure of the union of `AlphaConv` and
`BetaRed`. -/
def BetaConv {C V : Type*} [VarSupply V] : Term C V → Term C V → Prop :=
  Relation.EqvGen (fun M N ↦ AlphaConv M N ∨ BetaRed M N)

/-- Definitional unfolding of `BetaConv`. -/
lemma betaConv_def {C V : Type*} [VarSupply V] :
    BetaConv (C := C) (V := V) =
      Relation.EqvGen (fun M N ↦ AlphaConv M N ∨ BetaRed M N) := rfl

/-- Reflexivity of $\beta$-conversion. -/
theorem betaConv_refl {C V : Type*} [VarSupply V] (M : Term C V) : BetaConv M M :=
  Relation.EqvGen.refl M

/-- Symmetry of $\beta$-conversion. -/
theorem betaConv_symm {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : BetaConv M N) : BetaConv N M :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of $\beta$-conversion. -/
theorem betaConv_trans {C V : Type*} [VarSupply V] {M N P : Term C V}
    (h₁ : BetaConv M N) (h₂ : BetaConv N P) : BetaConv M P :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- $\beta$-conversion is an equivalence relation on terms. -/
theorem equivalence_betaConv (C V : Type*) [VarSupply V] :
    Equivalence (BetaConv (C := C) (V := V)) :=
  ⟨betaConv_refl, betaConv_symm, betaConv_trans⟩

/-- Every $\alpha$-conversion step embeds into $\beta$-conversion. -/
theorem BetaConv.of_alphaConv {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : AlphaConv M N) : BetaConv M N :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Every one-step $\beta$-reduction embeds into $\beta$-conversion. -/
theorem BetaConv.of_betaRed {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : BetaRed M N) : BetaConv M N :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Every many-step $\beta$-reduction embeds into $\beta$-conversion. -/
theorem BetaConv.of_betaReds {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : BetaReds M N) : BetaConv M N := by
  induction h with
  | refl => exact betaConv_refl _
  | tail _ hstep ih => exact betaConv_trans ih (Relation.EqvGen.rel _ _ hstep)

private lemma betaConv_map {C V : Type*} [VarSupply V] {M N : Term C V}
    (f : Term C V → Term C V)
    (hα : ∀ {P Q}, AlphaConv P Q → AlphaConv (f P) (f Q))
    (hβ : ∀ {P Q}, BetaRed P Q → BetaRed (f P) (f Q))
    (h : BetaConv M N) : BetaConv (f M) (f N) := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with h₁ | h₂
    · exact .of_alphaConv (hα h₁)
    · exact .of_betaRed (hβ h₂)
  | refl _ => exact betaConv_refl _
  | symm _ _ _ ih => exact betaConv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact betaConv_trans ih₁ ih₂

/-- Congruence of $\beta$-conversion under $\lambda$-abstraction with a common bound variable. -/
theorem BetaConv.lam_congr {C V : Type*} [VarSupply V] {x : V} {A A' M M' : Term C V}
    (hA : BetaConv A A') (hM : BetaConv M M') :
    BetaConv (.lam x A M) (.lam x A' M') :=
  betaConv_trans
    (betaConv_map (fun T ↦ .lam x T M)
      (fun h ↦ AlphaConv.lam_congr h (alphaConv_refl M))
      (fun h ↦ betaRed_iff.mpr (.lamL (betaRed_iff.mp h))) hA)
    (betaConv_map (fun T ↦ .lam x A' T)
      (fun h ↦ AlphaConv.lam_congr (alphaConv_refl A') h)
      (fun h ↦ betaRed_iff.mpr (.lamR (betaRed_iff.mp h))) hM)

/-- Congruence of $\beta$-conversion under $\Pi$-type formation with a common bound variable. -/
theorem BetaConv.pi_congr {C V : Type*} [VarSupply V] {x : V} {A A' B B' : Term C V}
    (hA : BetaConv A A') (hB : BetaConv B B') :
    BetaConv (.pi x A B) (.pi x A' B') :=
  betaConv_trans
    (betaConv_map (fun T ↦ .pi x T B)
      (fun h ↦ AlphaConv.pi_congr h (alphaConv_refl B))
      (fun h ↦ betaRed_iff.mpr (.piL (betaRed_iff.mp h))) hA)
    (betaConv_map (fun T ↦ .pi x A' T)
      (fun h ↦ AlphaConv.pi_congr (alphaConv_refl A') h)
      (fun h ↦ betaRed_iff.mpr (.piR (betaRed_iff.mp h))) hB)

/-- Congruence of $\beta$-conversion under application in both positions. -/
theorem BetaConv.app_congr {C V : Type*} [VarSupply V] {M M' N N' : Term C V}
    (hM : BetaConv M M') (hN : BetaConv N N') :
    BetaConv (.app M N) (.app M' N') :=
  betaConv_trans
    (betaConv_map (fun T ↦ .app T N)
      (fun h ↦ .app h (alphaConv_refl N))
      (fun h ↦ betaRed_iff.mpr (.appL (betaRed_iff.mp h))) hM)
    (betaConv_map (fun T ↦ .app M' T)
      (fun h ↦ .app (alphaConv_refl M') h)
      (fun h ↦ betaRed_iff.mpr (.appR (betaRed_iff.mp h))) hN)

/-! ### Compatibility of $\beta$-reduction and $\beta$-conversion with substitutions -/

private lemma delVar_subset_delVar {V : Type*} [DecidableEq V] {xs ys : List V}
    (h : xs ⊆ ys) (x : V) : delVar xs x ⊆ delVar ys x := by
  intro w hw
  obtain ⟨hne, hmem⟩ := delIn.mp hw
  exact delIn.mpr ⟨hne, h hmem⟩

/-- One-step $\beta$-reduction never introduces new free variables: `fv N ⊆ fv M` whenever
`BetaRed M N`. -/
lemma fv_subset_of_betaRed {C V : Type*} [VarSupply V] {M N : Term C V}
    (h : BetaRed M N) : fv N ⊆ fv M := by
  rw [betaRed_iff] at h
  induction h with
  | cxt hβ =>
    cases hβ with
    | beta =>
      intro w hw
      rw [fv_app, fv_lam, appIn, appIn, delIn]
      rcases mem_fv_unarySub_iff.mp hw with ⟨_, hwN⟩ | ⟨hwx, hwM⟩
      · exact Or.inr hwN
      · exact Or.inl (Or.inr ⟨hwx, hwM⟩)
  | lamR _ ih =>
    intro w hw
    rw [fv_lam, appIn] at hw ⊢
    exact hw.imp id (fun hwM ↦ delVar_subset_delVar ih _ hwM)
  | piR _ ih =>
    intro w hw
    rw [fv_pi, appIn] at hw ⊢
    exact hw.imp id (fun hwB ↦ delVar_subset_delVar ih _ hwB)
  | lamL _ ih =>
    intro w hw
    rw [fv_lam, appIn] at hw ⊢
    exact hw.imp (fun hwA ↦ ih hwA) id
  | piL _ ih =>
    intro w hw
    rw [fv_pi, appIn] at hw ⊢
    exact hw.imp (fun hwA ↦ ih hwA) id
  | appL _ ih =>
    intro w hw
    rw [fv_app, appIn] at hw ⊢
    exact hw.imp (fun hwM ↦ ih hwM) id
  | appR _ ih =>
    intro w hw
    rw [fv_app, appIn] at hw ⊢
    exact hw.imp id (fun hwN ↦ ih hwN)

private lemma exists_fresh_unarySub_eq_of_freshForRes {C V : Type*} [VarSupply V]
    {x y₁ y₂ : V} {σ : Sub C V} {B : Term C V}
    (hy₁ : FreshForRes y₁ (σ, delVar (fv B) x))
    (hy₂ : FreshForRes y₂ (σ, delVar (fv B) x)) :
    ∃ z,
      z ∉ delVar (fv (sub B (updSub σ x (.var y₁)))) y₁ ∧
      z ∉ delVar (fv (sub B (updSub σ x (.var y₂)))) y₂ ∧
      unarySub (sub B (updSub σ x (.var y₁))) y₁ (.var z) =
        unarySub (sub B (updSub σ x (.var y₂))) y₂ (.var z) := by
  let xs₁ := delVar (fv (sub B (updSub σ x (.var y₁)))) y₁
  let xs₂ := delVar (fv (sub B (updSub σ x (.var y₂)))) y₂
  let z := chiVar (xs₁ ++ xs₂)
  obtain ⟨hz₁, hz₂⟩ := appNotIn.mp (Xpfresh (xs₁ ++ xs₂))
  have hα₁ := composRenUnary (N := .var z) hy₁
  have hα₂ := composRenUnary (N := .var z) hy₂
  exact ⟨z, hz₁, hz₂, alphaEq (alphaConv_trans hα₁ (alphaConv_symm hα₂))⟩

/-- Compatibility of one-step $\beta$-reduction with multiple substitution up to
$\alpha$-conversion: if `BetaRed M N`, then `sub M σ` reduces in one $\beta$-step to some term `P`
that is $\alpha$-convertible to `sub N σ`. -/
theorem compatRedSub {C V : Type*} [VarSupply V] {M N : Term C V} {σ : Sub C V}
    (h : BetaRed M N) : ∃ P, BetaRed (sub M σ) P ∧ AlphaConv P (sub N σ) := by
  rw [betaRed_iff] at h
  induction h generalizing σ with
  | @cxt M N hβ =>
    cases hβ with
    | @beta x A M₀ N₀ =>
      set y := chiRes (σ, delVar (fv M₀) x)
      refine ⟨unarySub (sub M₀ (updSub σ x (.var y))) y (sub N₀ σ), ?_, ?_⟩
      · rw [betaRed_iff, sub_app, sub_lam]
        exact .cxt .beta
      · rw [← subDistribUpd]
        exact composRenUnary (Xfresh σ (delVar (fv M₀) x))
  | @lamR x M₀ M₀' A hM ih =>
    set y₁ := chiRes (σ, delVar (fv M₀) x)
    set y₂ := chiRes (σ, delVar (fv M₀') x)
    obtain ⟨P₀, hred₀, hα₀⟩ := ih (σ := updSub σ x (.var y₁))
    refine ⟨.lam y₁ (sub A σ) P₀, ?_, ?_⟩
    · rw [betaRed_iff, sub_lam]
      exact .lamR (betaRed_iff.mp hred₀)
    · rw [sub_lam]
      have hsub : delVar (fv M₀') x ⊆ delVar (fv M₀) x :=
        delVar_subset_delVar (fv_subset_of_betaRed (betaRed_iff.mpr hM)) x
      have hy₁ : FreshForRes y₁ (σ, delVar (fv M₀') x) :=
        freshForRes_iff.mpr fun w hw ↦
          (freshForRes_iff.mp (Xfresh σ (delVar (fv M₀) x))) w (hsub hw)
      have hy₂ : FreshForRes y₂ (σ, delVar (fv M₀') x) := Xfresh σ (delVar (fv M₀') x)
      obtain ⟨z, hz₁, hz₂, hbody⟩ := exists_fresh_unarySub_eq_of_freshForRes hy₁ hy₂
      exact alphaConv_trans
        (AlphaConv.lam_congr (alphaConv_refl _) hα₀)
        (.lam (alphaConv_refl _) hz₁ hz₂ hbody)
  | @piR x B₀ B₀' A hB ih =>
    set y₁ := chiRes (σ, delVar (fv B₀) x)
    set y₂ := chiRes (σ, delVar (fv B₀') x)
    obtain ⟨P₀, hred₀, hα₀⟩ := ih (σ := updSub σ x (.var y₁))
    refine ⟨.pi y₁ (sub A σ) P₀, ?_, ?_⟩
    · rw [betaRed_iff, sub_pi]
      exact .piR (betaRed_iff.mp hred₀)
    · rw [sub_pi]
      have hsub : delVar (fv B₀') x ⊆ delVar (fv B₀) x :=
        delVar_subset_delVar (fv_subset_of_betaRed (betaRed_iff.mpr hB)) x
      have hy₁ : FreshForRes y₁ (σ, delVar (fv B₀') x) :=
        freshForRes_iff.mpr fun w hw ↦
          (freshForRes_iff.mp (Xfresh σ (delVar (fv B₀) x))) w (hsub hw)
      have hy₂ : FreshForRes y₂ (σ, delVar (fv B₀') x) := Xfresh σ (delVar (fv B₀') x)
      obtain ⟨z, hz₁, hz₂, hbody⟩ := exists_fresh_unarySub_eq_of_freshForRes hy₁ hy₂
      exact alphaConv_trans
        (AlphaConv.pi_congr (alphaConv_refl _) hα₀)
        (.pi (alphaConv_refl _) hz₁ hz₂ hbody)
  | @lamL x M₀ A A' _ ih =>
    obtain ⟨PA, hredA, hαA⟩ := ih (σ := σ)
    refine ⟨.lam (chiRes (σ, delVar (fv M₀) x)) PA
        (sub M₀ (updSub σ x (.var (chiRes (σ, delVar (fv M₀) x))))), ?_, ?_⟩
    · rw [betaRed_iff, sub_lam]
      exact .lamL (betaRed_iff.mp hredA)
    · rw [sub_lam]
      exact AlphaConv.lam_congr hαA (alphaConv_refl _)
  | @piL x B₀ A A' _ ih =>
    obtain ⟨PA, hredA, hαA⟩ := ih (σ := σ)
    refine ⟨.pi (chiRes (σ, delVar (fv B₀) x)) PA
        (sub B₀ (updSub σ x (.var (chiRes (σ, delVar (fv B₀) x))))), ?_, ?_⟩
    · rw [betaRed_iff, sub_pi]
      exact .piL (betaRed_iff.mp hredA)
    · rw [sub_pi]
      exact AlphaConv.pi_congr hαA (alphaConv_refl _)
  | @appL M₀ N₀ Q _ ih =>
    obtain ⟨P₀, hred₀, hα₀⟩ := ih (σ := σ)
    refine ⟨.app P₀ (sub Q σ), ?_, ?_⟩
    · rw [betaRed_iff, sub_app]
      exact .appL (betaRed_iff.mp hred₀)
    · rw [sub_app]
      exact .app hα₀ (alphaConv_refl _)
  | @appR M₀ N₀ Q _ ih =>
    obtain ⟨P₀, hred₀, hα₀⟩ := ih (σ := σ)
    refine ⟨.app (sub Q σ) P₀, ?_, ?_⟩
    · rw [betaRed_iff, sub_app]
      exact .appR (betaRed_iff.mp hred₀)
    · rw [sub_app]
      exact .app (alphaConv_refl _) hα₀

/-- Many-step $\beta$-reduction is closed under multiple substitution. -/
theorem compatRedsSub {C V : Type*} [VarSupply V] {M N : Term C V} {σ : Sub C V}
    (h : BetaReds M N) : BetaReds (sub M σ) (sub N σ) := by
  induction h with
  | refl => exact betaReds_refl _
  | tail _ hstep ih =>
    rcases hstep with hα | hβ
    · rw [← compatSubAlpha hα]
      exact ih
    · obtain ⟨P, hredP, hαP⟩ := compatRedSub (σ := σ) hβ
      exact betaReds_trans ih (betaReds_trans (.of_betaRed hredP) (.of_alphaConv hαP))

/-- $\beta$-conversion is closed under multiple substitution. -/
theorem compatConvSub {C V : Type*} [VarSupply V] {M N : Term C V} {σ : Sub C V}
    (h : BetaConv M N) : BetaConv (sub M σ) (sub N σ) := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with hα | hβ
    · rw [compatSubAlpha hα]
      exact betaConv_refl _
    · obtain ⟨P, hredP, hαP⟩ := compatRedSub (σ := σ) hβ
      exact betaConv_trans (.of_betaRed hredP) (.of_alphaConv hαP)
  | refl _ => exact betaConv_refl _
  | symm _ _ _ ih => exact betaConv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact betaConv_trans ih₁ ih₂

end Papers.arxiv_2510_12300

end
