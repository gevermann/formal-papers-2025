module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.PrimePowerSubquotients
public import Papers.arxiv_2506_12341.TrivialActionChar

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cyclic Trivial Left Brace Socle Actions and Prime-Power Cohomology Bridge

Explicit classification of admissible socle extension actions $(\blackdiamond, 0)$ on
$H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/d\mathbb{Z})$, standard cocycle parameterization
$(\alpha_\gamma, -f_{\mathfrak{f}_0})$, canonical isomorphism
$(\ker T_1 \cap \ker T_2) / \mathrm{im}\,S \simeq_+ \mathrm{Ho}^2_{\blackdiamond}(H, I)$,
and prime-power Case (a) and Case (b) cohomology equivalences on $I = \mathbb{Z}/p^r\mathbb{Z}$.

## Main declarations

- **Cyclic trivial socle actions**:
  `cyclicTrivialAddEquiv`, `cyclicTrivialBd`, `isExtensionAction_cyclicTrivialBd`,
  `cyclicTrivialEnd`, `cyclicTrivialEnd_pow_eq_one`, `eq_cyclicTrivialBd_cyclicTrivialEnd`,
  `cyclicTrivialActionEndEquiv`, `zmodMulActionBd`, `isExtensionAction_zmodMulActionBd`,
  `cyclicTrivialActionZModEquiv`, `cyclicTrivialEnd_eq_mulLeft`.
- **Standard cocycles and second cohomology isomorphism**:
  `cyclicStdSymmCocycle`, `cyclicTrivialF`, `cyclicTrivialF_mulLeft_apply`,
  `cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff`, `eq_cyclicTrivialF_of_mem_twoCocycles`,
  `cyclicStdSymmCocycle_pair_neg_mem_range_totalDiff₁_iff`, `cyclicTrivialCocycleHom`,
  `cyclicTrivialCohomologyEquiv`, `IsCyclicCocycleParam`, `isCyclicCocycleParam_of_equiv`,
  `exists_nontrivial_isCyclicCocycleParam`, `exists_nontrivial_not_isCyclicCocycleParam`.
- **Prime-power master cohomology bridge**:
  `exists_unique_prime_pow_mul_not_dvd`, `nat_one_add_prime_pow_mul_inj`,
  `two_pow_signed_one_add_inj`, `one_add_pow_eq_sum_choose`, `cyclicCaseACohomEquiv`,
  `cyclicCaseACohomEquiv_apply_intCast`, `cyclicCaseBCohomEquiv`,
  `cyclicCaseBCohomEquiv_apply_intCast`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`:
- Section 3.3, `[3.15]` (`\label{zazaza1}`, line 1483) and Example `\label{ejemplo}`
  (lines 1523–1577):
  `cyclicTrivialF`, `cyclicTrivialF_mulLeft_apply`, `cyclicTrivialCohomologyEquiv`,
  `cyclicCaseACohomEquiv`, `cyclicCaseBCohomEquiv`.
- Section 4 preamble and Note (`\label{section 4}`, lines 1579–1591):
  `cyclicTrivialActionEndEquiv`, `cyclicTrivialActionZModEquiv`, `IsCyclicCocycleParam`,
  `isCyclicCocycleParam_of_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

/-! ### 1. Cyclic trivial left brace actions and second cohomology bridge -/

section CyclicTrivialBridge

/-- Canonical additive equivalence `(Fin 1 → ZMod d) ≃+ TrivialLeftBrace (ZMod d)`. -/
def cyclicTrivialAddEquiv (d : ℕ) : (Fin 1 → ZMod d) ≃+ TrivialLeftBrace (ZMod d) where
  toFun x := TrivialLeftBrace.ofAdd (x 0)
  invFun h _ := h.toAdd
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := TrivialLeftBrace.ext rfl
  map_add' _ _ := rfl

/-- Unfolding equation for `cyclicTrivialAddEquiv`. -/
theorem cyclicTrivialAddEquiv_def (d : ℕ) :
    ⇑(cyclicTrivialAddEquiv d) = fun x ↦ TrivialLeftBrace.ofAdd (x 0) := rfl

@[simp, grind =]
theorem cyclicTrivialAddEquiv_apply (d : ℕ) (x : Fin 1 → ZMod d) :
    cyclicTrivialAddEquiv d x = TrivialLeftBrace.ofAdd (x 0) := rfl

@[simp, grind =]
theorem cyclicTrivialAddEquiv_symm_apply (d : ℕ) (h : TrivialLeftBrace (ZMod d)) (i : Fin 1) :
    (cyclicTrivialAddEquiv d).symm h i = h.toAdd := rfl

/-- Left action `h ⬝ y = (A ^ h.toAdd.val) y` of `TrivialLeftBrace (ZMod d)` on `I`. -/
def cyclicTrivialBd (d : ℕ) {I : Type*} [AddCommGroup I] (A : AddMonoid.End I)
    (h : TrivialLeftBrace (ZMod d)) (y : I) : I :=
  (A ^ h.toAdd.val) y

/-- Unfolding equation for `cyclicTrivialBd`. -/
theorem cyclicTrivialBd_def (d : ℕ) {I : Type*} [AddCommGroup I] (A : AddMonoid.End I) :
    cyclicTrivialBd d A = fun h y ↦ (A ^ h.toAdd.val) y := rfl

@[simp, grind =]
theorem cyclicTrivialBd_apply (d : ℕ) {I : Type*} [AddCommGroup I] (A : AddMonoid.End I)
    (h : TrivialLeftBrace (ZMod d)) (y : I) :
    cyclicTrivialBd d A h y = (A ^ h.toAdd.val) y := rfl

private lemma trivialActionBd_cyclic_eq (d : ℕ) {I : Type*} [AddCommGroup I]
    (A : AddMonoid.End I) :
    trivialActionBd (cyclicTrivialAddEquiv d) (fun _ ↦ A) = cyclicTrivialBd d A := by
  ext h y
  rw [trivialActionBd_apply, cyclicTrivialBd_apply, orderedEndProd_succ, orderedEndProd_zero,
    mul_one, cyclicTrivialAddEquiv_symm_apply]

private lemma trivialActionYl_zero_eq (d : ℕ) {I : Type*} [AddCommGroup I] :
    trivialActionYl (cyclicTrivialAddEquiv d) (0 : Fin 1 → AddMonoid.End I) =
      (0 : I → TrivialLeftBrace (ZMod d) → I) := by
  ext y h; simp [trivialActionYl_apply]

private lemma isTrivialActionEndos_cyclic_zero {d : ℕ} {I : Type*} [AddCommGroup I]
    {A : AddMonoid.End I} (hAd : A ^ d = 1) :
    IsTrivialActionEndos (fun _ : Fin 1 ↦ d) (fun _ ↦ A) 0 := by
  rw [isTrivialActionEndos_iff]
  refine ⟨fun _ ↦ hAd, fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij.ne,
    fun _ ↦ by simp, fun _ ↦ by simpa using hAd,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij.ne,
    fun _ ↦ by simp, fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij.ne⟩

/-- Whenever `A ^ d = 1` and `d ≠ 0`, `cyclicTrivialBd d A` with `yl = 0` is an admissible
extension action on `TrivialLeftBrace (ZMod d)`. -/
theorem isExtensionAction_cyclicTrivialBd {d : ℕ} [NeZero d] {I : Type*} [AddCommGroup I]
    {A : AddMonoid.End I} (hAd : A ^ d = 1) :
    LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I (cyclicTrivialBd d A) 0 := by
  rw [← trivialActionBd_cyclic_eq, ← trivialActionYl_zero_eq]
  exact isExtensionAction_trivialAction TrivialLeftBrace.isTrivial (cyclicTrivialAddEquiv d)
    (isTrivialActionEndos_cyclic_zero hAd)

/-- Underlying generator endomorphism `A(y) = (ofAdd 1) ⬝ y` of an admissible socle action on
`TrivialLeftBrace (ZMod d)`. -/
def cyclicTrivialEnd {d : ℕ} {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) :
    AddMonoid.End I :=
  endA (cyclicTrivialAddEquiv d) hAct 0

/-- Unfolding equation for `cyclicTrivialEnd`. -/
theorem cyclicTrivialEnd_def {d : ℕ} {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) :
    cyclicTrivialEnd hAct = endA (cyclicTrivialAddEquiv d) hAct 0 := rfl

@[simp, grind =]
theorem cyclicTrivialEnd_apply {d : ℕ} {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) (y : I) :
    cyclicTrivialEnd hAct y = bd (TrivialLeftBrace.ofAdd 1) y := by
  rw [cyclicTrivialEnd_def, endA_apply, addBasis_apply, cyclicTrivialAddEquiv_apply,
    Pi.single_eq_same]

/-- The generator endomorphism `cyclicTrivialEnd hAct` satisfies `A ^ d = 1`. -/
theorem cyclicTrivialEnd_pow_eq_one {d : ℕ} {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) :
    cyclicTrivialEnd hAct ^ d = 1 :=
  (isTrivialActionEndos_of_isExtensionAction TrivialLeftBrace.isTrivial
    (cyclicTrivialAddEquiv d) hAct).pow_eq_one 0

/-- Every admissible socle action on `TrivialLeftBrace (ZMod d)` (`d ≠ 0`) is recovered from
`cyclicTrivialEnd hAct` via `cyclicTrivialBd`. -/
theorem eq_cyclicTrivialBd_cyclicTrivialEnd {d : ℕ} [NeZero d] {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) :
    bd = cyclicTrivialBd d (cyclicTrivialEnd hAct) := by
  have hrec := trivialActionBd_endA TrivialLeftBrace.isTrivial (cyclicTrivialAddEquiv d) hAct
  have hfun : endA (cyclicTrivialAddEquiv d) hAct = fun _ : Fin 1 ↦ cyclicTrivialEnd hAct := by
    ext i y; fin_cases i; rfl
  rw [hfun, trivialActionBd_cyclic_eq] at hrec
  exact hrec.symm

/-- Pointwise evaluation `bd h y = (cyclicTrivialEnd hAct ^ h.toAdd.val) y` (`d ≠ 0`). -/
theorem bd_eq_cyclicTrivialEnd_pow {d : ℕ} [NeZero d] {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (h : TrivialLeftBrace (ZMod d)) (y : I) :
    bd h y = (cyclicTrivialEnd hAct ^ h.toAdd.val) y :=
  congrFun (congrFun (eq_cyclicTrivialBd_cyclicTrivialEnd hAct) h) y

/-- `cyclicTrivialEnd` recovers `A` from `isExtensionAction_cyclicTrivialBd hAd`. -/
@[simp, grind =]
theorem cyclicTrivialEnd_cyclicTrivialBd {d : ℕ} [NeZero d] {I : Type*} [AddCommGroup I]
    {A : AddMonoid.End I} (hAd : A ^ d = 1) :
    cyclicTrivialEnd (isExtensionAction_cyclicTrivialBd hAd) = A := by
  have hA := endA_trivialActionBd TrivialLeftBrace.isTrivial (cyclicTrivialAddEquiv d)
    (isTrivialActionEndos_cyclic_zero hAd)
  ext y
  have hy := congrArg (fun f : Fin 1 → AddMonoid.End I ↦ f 0 y) hA
  rw [endA_apply, trivialActionBd_cyclic_eq, cyclicTrivialBd_apply, addBasis_apply,
    cyclicTrivialAddEquiv_apply, Pi.single_eq_same] at hy
  rw [cyclicTrivialEnd_apply, cyclicTrivialBd_apply]
  exact hy

/-- Bijection between endomorphisms `A : End(I)` with `A ^ d = 1` and admissible socle actions
`(bd, 0)` of `TrivialLeftBrace (ZMod d)` on `I`. -/
def cyclicTrivialActionEndEquiv (d : ℕ) [NeZero d] (I : Type*) [AddCommGroup I] :
    {A : AddMonoid.End I // A ^ d = 1} ≃
      {bd : TrivialLeftBrace (ZMod d) → I → I //
        LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0} where
  toFun A := ⟨cyclicTrivialBd d A.1, isExtensionAction_cyclicTrivialBd A.2⟩
  invFun q := ⟨cyclicTrivialEnd q.2, cyclicTrivialEnd_pow_eq_one q.2⟩
  left_inv A := Subtype.ext (cyclicTrivialEnd_cyclicTrivialBd A.2)
  right_inv q := Subtype.ext (eq_cyclicTrivialBd_cyclicTrivialEnd q.2).symm

/-- Unfolding equation for `cyclicTrivialActionEndEquiv`. -/
theorem cyclicTrivialActionEndEquiv_def (d : ℕ) [NeZero d] (I : Type*) [AddCommGroup I] :
    ⇑(cyclicTrivialActionEndEquiv d I) =
      fun A ↦ ⟨cyclicTrivialBd d A.1, isExtensionAction_cyclicTrivialBd A.2⟩ := rfl

@[simp, grind =]
theorem cyclicTrivialActionEndEquiv_apply (d : ℕ) [NeZero d] (I : Type*) [AddCommGroup I]
    (A : {A : AddMonoid.End I // A ^ d = 1}) :
    (cyclicTrivialActionEndEquiv d I A).1 = cyclicTrivialBd d A.1 := rfl

@[simp, grind =]
theorem cyclicTrivialActionEndEquiv_symm_apply (d : ℕ) [NeZero d] (I : Type*) [AddCommGroup I]
    (q : {bd : TrivialLeftBrace (ZMod d) → I → I //
      LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0}) :
    ((cyclicTrivialActionEndEquiv d I).symm q).1 = cyclicTrivialEnd q.2 := rfl

/-- Left action `h ⬝ y = a ^ h.toAdd.val * y` of `TrivialLeftBrace (ZMod d)` on `ZMod m`. -/
def zmodMulActionBd (d m : ℕ) (a : ZMod m) (h : TrivialLeftBrace (ZMod d)) (y : ZMod m) : ZMod m :=
  a ^ h.toAdd.val * y

/-- Unfolding equation for `zmodMulActionBd`. -/
theorem zmodMulActionBd_def (d m : ℕ) (a : ZMod m) :
    zmodMulActionBd d m a = fun h y ↦ a ^ h.toAdd.val * y := rfl

@[simp, grind =]
theorem zmodMulActionBd_apply (d m : ℕ) (a : ZMod m) (h : TrivialLeftBrace (ZMod d)) (y : ZMod m) :
    zmodMulActionBd d m a h y = a ^ h.toAdd.val * y := rfl

/-- `cyclicTrivialBd` for `AddMonoid.End.mulLeft a` coincides with `zmodMulActionBd`. -/
theorem cyclicTrivialBd_mulLeft_eq_zmodMulActionBd (d m : ℕ) (a : ZMod m) :
    cyclicTrivialBd d (AddMonoid.End.mulLeft a) = zmodMulActionBd d m a := by
  ext h y
  rw [cyclicTrivialBd_apply, zmodMulActionBd_apply, addMonoidEndZMod_pow_apply]
  change (a * 1) ^ h.toAdd.val * y = a ^ h.toAdd.val * y
  rw [mul_one]

/-- Whenever `a ^ d = 1` in `ZMod m` and `d ≠ 0`, `zmodMulActionBd d m a` is an admissible socle
action on `TrivialLeftBrace (ZMod d)`. -/
theorem isExtensionAction_zmodMulActionBd {d m : ℕ} [NeZero d] {a : ZMod m} (ha : a ^ d = 1) :
    LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) (zmodMulActionBd d m a) 0 := by
  rw [← cyclicTrivialBd_mulLeft_eq_zmodMulActionBd]
  refine isExtensionAction_cyclicTrivialBd ?_
  rw [addMonoidEndZMod_pow_eq_one_iff]
  change (a * 1) ^ d = 1
  rw [mul_one]
  exact ha

/-- Bijection between elements `a : ZMod m` with `a ^ d = 1` and admissible socle actions of
`TrivialLeftBrace (ZMod d)` on `ZMod m`. -/
def cyclicTrivialActionZModEquiv (d m : ℕ) [NeZero d] :
    {a : ZMod m // a ^ d = 1} ≃
      {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m //
        LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0} :=
  { toFun := fun a ↦ ⟨zmodMulActionBd d m a.1, isExtensionAction_zmodMulActionBd a.2⟩
    invFun := fun q ↦ ⟨cyclicTrivialEnd q.2 1,
      (addMonoidEndZMod_pow_eq_one_iff (cyclicTrivialEnd q.2) d).mp
        (cyclicTrivialEnd_pow_eq_one q.2)⟩
    left_inv := fun a ↦ Subtype.ext <| by
      change cyclicTrivialEnd (isExtensionAction_zmodMulActionBd a.2) 1 = a.1
      have hAd : (AddMonoid.End.mulLeft a.1 : AddMonoid.End (ZMod m)) ^ d = 1 := by
        rw [addMonoidEndZMod_pow_eq_one_iff]
        change (a.1 * 1) ^ d = 1
        rw [mul_one]
        exact a.2
      have hEq : zmodMulActionBd d m a.1 = cyclicTrivialBd d (AddMonoid.End.mulLeft a.1) :=
        (cyclicTrivialBd_mulLeft_eq_zmodMulActionBd d m a.1).symm
      have hEnd : cyclicTrivialEnd (isExtensionAction_zmodMulActionBd (d := d) a.2) =
          AddMonoid.End.mulLeft a.1 := by
        have h1 := cyclicTrivialEnd_cyclicTrivialBd (d := d) hAd
        have h2 : ∀ (bd₁ bd₂ : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m) (hbd : bd₁ = bd₂)
            (h₁ : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd₁ 0)
            (h₂ : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd₂ 0),
            cyclicTrivialEnd h₁ = cyclicTrivialEnd h₂ := by
          rintro bd₁ _ rfl h₁ h₂; rfl
        exact (h2 _ _ hEq _ _).trans h1
      rw [hEnd]
      exact mul_one a.1
    right_inv := fun q ↦ Subtype.ext <| by
      change zmodMulActionBd d m (cyclicTrivialEnd q.2 1) = q.1
      have hmul : cyclicTrivialEnd q.2 = AddMonoid.End.mulLeft (cyclicTrivialEnd q.2 1) := by
        ext x; exact addMonoidEndZMod_apply (cyclicTrivialEnd q.2) x
      rw [← cyclicTrivialBd_mulLeft_eq_zmodMulActionBd, ← hmul,
        ← eq_cyclicTrivialBd_cyclicTrivialEnd q.2] }

/-- Unfolding equation for `cyclicTrivialActionZModEquiv`. -/
theorem cyclicTrivialActionZModEquiv_def (d m : ℕ) [NeZero d] :
    ⇑(cyclicTrivialActionZModEquiv d m) =
      fun a ↦ ⟨zmodMulActionBd d m a.1, isExtensionAction_zmodMulActionBd a.2⟩ := rfl

@[simp, grind =]
theorem cyclicTrivialActionZModEquiv_apply (d m : ℕ) [NeZero d]
    (a : {a : ZMod m // a ^ d = 1}) :
    (cyclicTrivialActionZModEquiv d m a).1 = zmodMulActionBd d m a.1 := rfl

@[simp, grind =]
theorem cyclicTrivialActionZModEquiv_symm_apply (d m : ℕ) [NeZero d]
    (q : {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m //
      LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0}) :
    ((cyclicTrivialActionZModEquiv d m).symm q).1 = cyclicTrivialEnd q.2 1 := rfl

/-- When `bd = zmodMulActionBd d m a` (`a ^ d = 1`), `cyclicTrivialEnd hAct` is `mulLeft a`. -/
theorem cyclicTrivialEnd_eq_mulLeft {d m : ℕ} [NeZero d] {a : ZMod m} (ha : a ^ d = 1)
    {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m}
    (hbd : bd = zmodMulActionBd d m a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0) :
    cyclicTrivialEnd hAct = AddMonoid.End.mulLeft a := by
  subst hbd
  have hsymm := (cyclicTrivialActionZModEquiv d m).left_inv ⟨a, ha⟩
  have hval : cyclicTrivialEnd hAct 1 = a := congrArg Subtype.val hsymm
  ext x
  rw [addMonoidEndZMod_apply (cyclicTrivialEnd hAct) x, hval]
  rfl

/-! #### Standard cocycles and `CohomologyH2Socle` equivalence for `n = 1`, `yl = 0` -/

private lemma if_true_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma if_false_eq {α : Type*} {p : Prop} [Decidable p] (hnp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hnp

private lemma zmod_val_add_lt_or_ge {d : ℕ} [NeZero d] (x y : ZMod d) :
    (x.val + y.val < d ∧ (x + y).val = x.val + y.val) ∨
      (d ≤ x.val + y.val ∧ (x + y).val + d = x.val + y.val) := by
  rcases lt_or_ge (x.val + y.val) d with hlt | hge
  · exact Or.inl ⟨hlt, by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]⟩
  · refine Or.inr ⟨hge, ?_⟩
    have hlt2 : x.val + y.val - d < d := by
      have hx := x.val_lt; have hy := y.val_lt; omega
    have hmod : (x.val + y.val) % d = x.val + y.val - d := by
      conv_lhs => rw [show x.val + y.val = (x.val + y.val - d) + d by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [ZMod.val_add, hmod]; omega

private lemma normEnd_add {I : Type*} [AddCommGroup I] (A : AddMonoid.End I) (u v : ℕ) :
    normEnd A (v + u) = normEnd A v + A ^ v * normEnd A u := by
  induction u with
  | zero => simp [normEnd_def]
  | succ u ih =>
    rw [show v + (u + 1) = (v + u) + 1 by omega, normEnd_def A (v + u + 1), Finset.sum_range_succ,
      ← normEnd_def, ih, normEnd_def A (u + 1), Finset.sum_range_succ, ← normEnd_def, mul_add,
      ← pow_add, add_assoc]

/-- Standard symmetric Harrison `2`-cocycle `α_γ` on `TrivialLeftBrace (ZMod d)` (`2 ≤ d`). -/
def cyclicStdSymmCocycle {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] :
    I →+ AddGroup.harrisonTwoCocycles (TrivialLeftBrace (ZMod d)) I :=
  (stdSymmCocycleOn (cyclicTrivialAddEquiv d) (fun _ ↦ hd)).comp
    { toFun := fun γ _ ↦ γ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- Unfolding equation for `cyclicStdSymmCocycle`. -/
theorem cyclicStdSymmCocycle_def {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] (γ : I) :
    cyclicStdSymmCocycle hd γ =
      stdSymmCocycleOn (cyclicTrivialAddEquiv d) (fun _ ↦ hd) (fun _ ↦ γ) := rfl

@[simp, grind =]
theorem cyclicStdSymmCocycle_apply {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] (γ : I)
    (h l : TrivialLeftBrace (ZMod d)) :
    (cyclicStdSymmCocycle hd γ).1.1 (h, l) =
      if d ≤ h.toAdd.val + l.toAdd.val then γ else 0 := by
  rw [cyclicStdSymmCocycle_def, stdSymmCocycleOn_apply, Fin.sum_univ_one,
    cyclicTrivialAddEquiv_symm_apply, cyclicTrivialAddEquiv_symm_apply]

/-- Standard horizontal `2`-cochain `f_{𝔣₀}(h, l) = l.toAdd.val • normEnd A h.toAdd.val 𝔣₀` on
`TrivialLeftBrace (ZMod d)`. -/
def cyclicTrivialF (d : ℕ) {I : Type*} [AddCommGroup I] (A : AddMonoid.End I) :
    I →+ AddGroup.pointedTwoCochains (TrivialLeftBrace (ZMod d)) I where
  toFun 𝔣₀ :=
    ⟨fun p ↦ p.2.toAdd.val • normEnd A p.1.toAdd.val 𝔣₀,
      AddGroup.mem_pointedTwoCochains_iff.mpr fun x ↦ ⟨by simp, by simp⟩⟩
  map_zero' := Subtype.ext <| funext fun p ↦ by simp
  map_add' x y := Subtype.ext <| funext fun p ↦ by
    change p.2.toAdd.val • normEnd A p.1.toAdd.val (x + y) =
      p.2.toAdd.val • normEnd A p.1.toAdd.val x + p.2.toAdd.val • normEnd A p.1.toAdd.val y
    rw [map_add, smul_add]

/-- Unfolding equation for `cyclicTrivialF`. -/
theorem cyclicTrivialF_def (d : ℕ) {I : Type*} [AddCommGroup I] (A : AddMonoid.End I) (𝔣₀ : I) :
    (cyclicTrivialF d A 𝔣₀).1 = fun p ↦ p.2.toAdd.val • normEnd A p.1.toAdd.val 𝔣₀ := rfl

@[simp, grind =]
theorem cyclicTrivialF_apply (d : ℕ) {I : Type*} [AddCommGroup I] (A : AddMonoid.End I)
    (𝔣₀ : I) (h l : TrivialLeftBrace (ZMod d)) :
    (cyclicTrivialF d A 𝔣₀).1 (h, l) = l.toAdd.val • normEnd A h.toAdd.val 𝔣₀ := rfl

/-- Evaluation of `cyclicTrivialF` on `I = ZMod m` for `A = AddMonoid.End.mulLeft a`. -/
theorem cyclicTrivialF_mulLeft_apply (d m : ℕ) (a 𝔣₀ : ZMod m)
    (h l : TrivialLeftBrace (ZMod d)) :
    (cyclicTrivialF d (AddMonoid.End.mulLeft a) 𝔣₀).1 (h, l) =
      (∑ j ∈ Finset.range h.toAdd.val, a ^ j) * 𝔣₀ * (l.toAdd.val : ZMod m) := by
  rw [cyclicTrivialF_apply, normEnd_apply, nsmul_eq_mul]
  have hpow : ∀ j : ℕ, ((AddMonoid.End.mulLeft a : AddMonoid.End (ZMod m)) ^ j) 𝔣₀ =
      a ^ j * 𝔣₀ := fun j ↦ by
    rw [addMonoidEndZMod_pow_apply]; change (a * 1) ^ j * 𝔣₀ = a ^ j * 𝔣₀; rw [mul_one]
  simp_rw [hpow, ← Finset.sum_mul]
  ring

private lemma trivialLeftBrace_sigma_eq {G : Type*} [AddCommGroup G] (a b : TrivialLeftBrace G) :
    sigma a b = b :=
  (LeftBrace.isTrivial_iff_forall_sigma_eq _).mp TrivialLeftBrace.isTrivial a b

private lemma zmod_val_one_of_two_le {d : ℕ} (hd : 2 ≤ d) : (1 : ZMod d).val = 1 := by
  have : NeZero d := ⟨by omega⟩
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_one_add_pred_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    (1 : ZMod d) + ((d - 1 : ℕ) : ZMod d) = 0 := by
  rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (d - 1) = d by omega, ZMod.natCast_self]

private lemma cyclicTrivialF_one_one {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    (A : AddMonoid.End I) (𝔣₀ : I) :
    (cyclicTrivialF d A 𝔣₀).1 (TrivialLeftBrace.ofAdd 1, TrivialLeftBrace.ofAdd 1) = 𝔣₀ := by
  rw [cyclicTrivialF_apply, zmod_val_one_of_two_le hd, one_smul, normEnd_apply,
    Finset.range_one, Finset.sum_singleton, pow_zero, AddMonoid.End.one_apply]

/-- Total `2`-cocycle characterization for `(α_γ, -f_{𝔣₀})` on `TrivialLeftBrace (ZMod d)`
(`2 ≤ d`) with `yl = 0`: it is a total `2`-cocycle iff `(γ, 𝔣₀) ∈ ker T₁ ⊓ ker T₂`. -/
theorem cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) (γ 𝔣₀ : I) :
    ((cyclicStdSymmCocycle hd γ).1, -cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀) ∈
        twoCocycles hAct ↔
      (γ, 𝔣₀) ∈ (cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
        (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker := by
  have : NeZero d := ⟨by omega⟩
  set A := cyclicTrivialEnd hAct
  have hAd : A ^ d = 1 := cyclicTrivialEnd_pow_eq_one hAct
  have hbd : bd = cyclicTrivialBd d A := eq_cyclicTrivialBd_cyclicTrivialEnd hAct
  have hval_pred : ((d - 1 : ℕ) : ZMod d).val = d - 1 := ZMod.val_natCast_of_lt (by omega)
  rw [cyclicStdSymmCocycle_def,
    stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct (cyclicTrivialAddEquiv d) (fun _ ↦ hd)
      (fun _ ↦ γ) (cyclicTrivialF d A 𝔣₀),
    ← cyclicStdSymmCocycle_def]
  constructor
  · rintro ⟨haql, hhor⟩
    refine ⟨?_, ?_⟩
    · have h1 := haql (TrivialLeftBrace.ofAdd 1) (TrivialLeftBrace.ofAdd 1)
        (TrivialLeftBrace.ofAdd ((d - 1 : ℕ) : ZMod d))
      simp only [trivialLeftBrace_sigma_eq, cyclicTrivialF_apply, cyclicStdSymmCocycle_apply, hbd,
        cyclicTrivialBd_apply, TrivialLeftBrace.toAdd_add, zmod_val_one_of_two_le hd,
        hval_pred, zmod_one_add_pred_eq_zero hd] at h1
      rw [ZMod.val_zero, zero_smul, if_true_eq (by omega : d ≤ 1 + (d - 1)), pow_one,
        normEnd_apply, Finset.range_one, Finset.sum_singleton, pow_zero, AddMonoid.End.one_apply,
        one_smul] at h1
      change d • 𝔣₀ + (γ - A γ) = 0
      have hd_smul : 𝔣₀ + (d - 1) • 𝔣₀ = d • 𝔣₀ := by
        nth_rw 1 [← one_smul ℕ 𝔣₀]
        rw [← add_nsmul, show 1 + (d - 1) = d by omega]
      have hsum1 : d • 𝔣₀ + (γ - A γ) = 𝔣₀ + (d - 1) • 𝔣₀ + γ - A γ := by
        rw [← hd_smul]; abel
      rw [hsum1, ← h1]
    · have h2 := hhor (TrivialLeftBrace.ofAdd 1)
        (TrivialLeftBrace.ofAdd ((d - 1 : ℕ) : ZMod d)) (TrivialLeftBrace.ofAdd 1)
      simp only [trivialLeftBrace_sigma_eq, Pi.zero_apply, cyclicTrivialF_apply, hbd,
        cyclicTrivialBd_apply, TrivialLeftBrace.toAdd_add, zmod_val_one_of_two_le hd, hval_pred,
        zmod_one_add_pred_eq_zero hd, one_smul, add_zero, sub_zero] at h2
      have hN0 : normEnd A 0 𝔣₀ = 0 := by simp [normEnd_apply]
      rw [ZMod.val_zero, hN0] at h2
      have hN : normEnd A (d - 1) 𝔣₀ + (A ^ (d - 1)) (normEnd A 1 𝔣₀) = normEnd A d 𝔣₀ := by
        have hadd := congrArg (fun f : AddMonoid.End I ↦ f 𝔣₀) (normEnd_add A 1 (d - 1))
        change normEnd A (d - 1 + 1) 𝔣₀ =
          normEnd A (d - 1) 𝔣₀ + (A ^ (d - 1)) (normEnd A 1 𝔣₀) at hadd
        rw [show d - 1 + 1 = d by omega] at hadd
        exact hadd.symm
      change normEnd A d 𝔣₀ = 0
      rw [← hN, ← h2]
  · rintro ⟨hT1, hT2⟩
    have hT1' : d • 𝔣₀ = (A - 1) γ := by
      have h0 : d • 𝔣₀ + (γ - A γ) = 0 := hT1
      change d • 𝔣₀ = A γ - γ
      exact eq_of_sub_eq_zero (by rw [← h0]; abel)
    have hT2' : normEnd A d 𝔣₀ = 0 := hT2
    refine ⟨fun h l m ↦ ?_, fun h l m ↦ ?_⟩
    · simp only [trivialLeftBrace_sigma_eq, cyclicTrivialF_apply, cyclicStdSymmCocycle_apply, hbd,
        cyclicTrivialBd_apply, TrivialLeftBrace.toAdd_add]
      rcases zmod_val_add_lt_or_ge l.toAdd m.toAdd with ⟨hlt, hval⟩ | ⟨hge, hval⟩
      · rw [hval, if_false_eq (not_le.mpr hlt), map_zero, add_zero, sub_zero, add_nsmul]
      · have hnorm_d : d • normEnd A h.toAdd.val 𝔣₀ = (A ^ h.toAdd.val) γ - γ := by
          rw [← map_nsmul, hT1']
          exact congrArg (fun f : AddMonoid.End I ↦ f γ) (normEnd_mul_sub_one A h.toAdd.val)
        have hsplit : (l.toAdd.val + m.toAdd.val) • normEnd A h.toAdd.val 𝔣₀ =
            (l.toAdd + m.toAdd).val • normEnd A h.toAdd.val 𝔣₀ +
              d • normEnd A h.toAdd.val 𝔣₀ := by
          rw [← hval, add_nsmul]
        rw [if_true_eq hge, ← add_nsmul, hsplit, hnorm_d]; abel
    · simp only [trivialLeftBrace_sigma_eq, Pi.zero_apply, cyclicTrivialF_apply, hbd,
        cyclicTrivialBd_apply, TrivialLeftBrace.toAdd_add, add_zero, sub_zero]
      rw [map_nsmul (A ^ l.toAdd.val), ← smul_add]
      have hcomb : normEnd A l.toAdd.val 𝔣₀ + (A ^ l.toAdd.val) (normEnd A h.toAdd.val 𝔣₀) =
          normEnd A (l.toAdd.val + h.toAdd.val) 𝔣₀ := by
        have hadd := congrArg (fun f : AddMonoid.End I ↦ f 𝔣₀)
          (normEnd_add A h.toAdd.val l.toAdd.val)
        exact hadd.symm
      rw [hcomb, add_comm l.toAdd.val h.toAdd.val]
      rcases zmod_val_add_lt_or_ge h.toAdd l.toAdd with ⟨_, hval⟩ | ⟨_, hval⟩
      · rw [hval]
      · rw [← hval, add_comm _ d]
        have hsplit := congrArg (fun f : AddMonoid.End I ↦ f 𝔣₀)
          (normEnd_add A (h.toAdd + l.toAdd).val d)
        change normEnd A (d + (h.toAdd + l.toAdd).val) 𝔣₀ =
          normEnd A d 𝔣₀ + (A ^ d) (normEnd A (h.toAdd + l.toAdd).val 𝔣₀) at hsplit
        rw [hsplit, hT2', hAd, zero_add, AddMonoid.End.one_apply]

/-- Every total `2`-cocycle `(α_γ, -f)` on `TrivialLeftBrace (ZMod d)` (`2 ≤ d`) with `yl = 0` has
`(γ, f(1, 1)) ∈ ker T₁ ⊓ ker T₂` and `f = cyclicTrivialF d (cyclicTrivialEnd hAct) (f(1, 1))`. -/
theorem eq_cyclicTrivialF_of_mem_twoCocycles {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {γ : I} {f : AddGroup.pointedTwoCochains (TrivialLeftBrace (ZMod d)) I}
    (hcoc : ((cyclicStdSymmCocycle hd γ).1, -f) ∈ twoCocycles hAct) :
    let e₁ : TrivialLeftBrace (ZMod d) := TrivialLeftBrace.ofAdd 1
    (γ, f.1 (e₁, e₁)) ∈ (cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
        (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker ∧
      f = cyclicTrivialF d (cyclicTrivialEnd hAct) (f.1 (e₁, e₁)) := by
  have : NeZero d := ⟨by omega⟩
  let e₁ : TrivialLeftBrace (ZMod d) := TrivialLeftBrace.ofAdd 1
  set 𝔣₀ := f.1 (e₁, e₁)
  have he₁_basis : addBasis (cyclicTrivialAddEquiv d) 0 = e₁ := by
    rw [addBasis_apply, cyclicTrivialAddEquiv_apply, Pi.single_eq_same]
  have he₁_pow : ∀ k : ℕ, e₁ ^ k = TrivialLeftBrace.ofAdd (k : ZMod d) := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, LeftBrace.one_eq_zero, Nat.cast_zero]; rfl
    | succ k ih =>
      rw [pow_succ, ih]
      exact TrivialLeftBrace.ext (by simp [e₁, Nat.cast_add])
  have hcoc0 : ((stdSymmCocycleOn (cyclicTrivialAddEquiv d) (fun _ ↦ hd) (fun _ ↦ γ)).1, -f) ∈
      twoCocycles hAct := by rwa [← cyclicStdSymmCocycle_def]
  obtain ⟨haql, hhor⟩ :=
    (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct (cyclicTrivialAddEquiv d)
      (fun _ ↦ hd) (fun _ ↦ γ) f).mp hcoc0
  have hmem : (γ, 𝔣₀) ∈ (cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker := by
    refine ⟨?_, ?_⟩
    · have hord := isAlphaQuasiLinear_d_nsmul_addBasis_eq_zero hAct (cyclicTrivialAddEquiv d)
        (fun _ ↦ hd) haql e₁ 0
      rw [he₁_basis, trivialLeftBrace_sigma_eq, ← cyclicStdSymmCocycle_def] at hord
      have hsum : ∑ ℓ ∈ Finset.Ico 1 d, (cyclicStdSymmCocycle hd γ).1.1 (e₁, ℓ • e₁) = γ := by
        rw [Finset.sum_eq_single (d - 1)]
        · have hns : (d - 1) • e₁ = TrivialLeftBrace.ofAdd ((d - 1 : ℕ) : ZMod d) :=
            TrivialLeftBrace.ext (by
              change (d - 1) • (1 : ZMod d) = ((d - 1 : ℕ) : ZMod d)
              simp [nsmul_eq_mul])
          rw [hns, cyclicStdSymmCocycle_apply, zmod_val_one_of_two_le hd,
            ZMod.val_natCast_of_lt (by omega), if_true_eq (by omega)]
        · intro ℓ hℓ hne
          rw [Finset.mem_Ico] at hℓ
          have hns : ℓ • e₁ = TrivialLeftBrace.ofAdd (ℓ : ZMod d) :=
            TrivialLeftBrace.ext (by
              change ℓ • (1 : ZMod d) = (ℓ : ZMod d); simp [nsmul_eq_mul])
          rw [hns, cyclicStdSymmCocycle_apply, zmod_val_one_of_two_le hd,
            ZMod.val_natCast_of_lt hℓ.2, if_false_eq (by omega)]
        · intro hmem0; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem0
      rw [hsum] at hord
      have hAγ : bd e₁ γ = cyclicTrivialEnd hAct γ := (cyclicTrivialEnd_apply hAct γ).symm
      rw [hAγ] at hord
      change d • 𝔣₀ + (γ - cyclicTrivialEnd hAct γ) = 0
      have hord' : d • 𝔣₀ + (γ - cyclicTrivialEnd hAct γ) =
          d • 𝔣₀ + γ - cyclicTrivialEnd hAct γ := by abel
      rw [hord', hord]
    · have hf0 : ∀ y, f.1 (0, y) = 0 := fun y ↦ (AddGroup.mem_pointedTwoCochains_iff.mp f.2 y).1
      have hpow := horizontalCocycleCond_pow_left hAct hhor hf0 d e₁ e₁
      have hed : e₁ ^ d = 0 := by rw [he₁_pow d, ZMod.natCast_self]; rfl
      simp only [hed, hf0, trivialLeftBrace_sigma_eq, Pi.zero_apply, Finset.sum_const_zero,
        add_zero, sub_zero] at hpow
      change normEnd (cyclicTrivialEnd hAct) d 𝔣₀ = 0
      rw [normEnd_apply, ← Finset.sum_range_reflect]
      have hterm : ∀ x ∈ Finset.range d,
          (cyclicTrivialEnd hAct ^ (d - 1 - x)) 𝔣₀ = bd (e₁ ^ (d - x - 1)) 𝔣₀ := by
        intro x hx
        have hlt : d - 1 - x < d := by have := Finset.mem_range.mp hx; omega
        rw [bd_eq_cyclicTrivialEnd_pow hAct, he₁_pow,
          show d - x - 1 = d - 1 - x by omega, ZMod.val_natCast_of_lt hlt]
      rw [Finset.sum_congr rfl hterm, ← hpow]
  have hcoc' : ((cyclicStdSymmCocycle hd γ).1,
      -cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀) ∈ twoCocycles hAct :=
    (cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct γ 𝔣₀).mpr hmem
  have hcoc0' :
      ((stdSymmCocycleOn (cyclicTrivialAddEquiv d) (fun _ ↦ hd) (fun _ ↦ γ)).1,
        -cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀) ∈ twoCocycles hAct := by
    rwa [← cyclicStdSymmCocycle_def]
  refine ⟨hmem, ?_⟩
  ext ⟨h, l⟩
  have hpow_h : e₁ ^ h.toAdd.val = h := by rw [he₁_pow, ZMod.natCast_zmod_val]
  rw [← hpow_h]
  refine mem_twoCocycles_pow_left_eq_of_addBasis (cyclicTrivialAddEquiv d) (fun _ ↦ hd)
    hcoc0 hcoc0' (fun i ↦ ?_) h.toAdd.val l
  fin_cases i; dsimp only
  rw [Fin.zero_eta, he₁_basis, cyclicTrivialF_one_one hd]

/-- Coboundary characterization for `(α_γ, -f_{𝔣₀})` on `TrivialLeftBrace (ZMod d)` (`2 ≤ d`) with
`yl = 0`: it is a total `1`-coboundary iff `(γ, 𝔣₀) ∈ im S`. -/
theorem cyclicStdSymmCocycle_pair_neg_mem_range_totalDiff₁_iff {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) (γ 𝔣₀ : I) :
    ((cyclicStdSymmCocycle hd γ).1, -cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀) ∈
        (totalDiff₁ hAct).range ↔
      (γ, 𝔣₀) ∈ (cyclicCohomS (cyclicTrivialEnd hAct) d).range := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · rintro ⟨t, ht⟩
    let e₁ : TrivialLeftBrace (ZMod d) := TrivialLeftBrace.ofAdd 1
    set t₀ := t.1 e₁
    refine ⟨t₀, ?_⟩
    have hfst := congrArg Prod.fst ht
    have hsnd := congrArg Prod.snd ht
    dsimp only [totalDiff₁_apply] at hfst hsnd
    have ht_eval : ∀ k < d, t.1 (TrivialLeftBrace.ofAdd (k : ZMod d)) = k • t₀ := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.cast_zero, zero_smul]
        exact AddGroup.mem_pointedOneCochains_iff.mp t.2
      | succ k ih =>
        intro hkd
        have hpt := congrFun (congrArg Subtype.val hfst)
          (e₁, TrivialLeftBrace.ofAdd (k : ZMod d))
        rw [AddGroup.trivialCoboundary₁ToSymm_apply, cyclicStdSymmCocycle_apply,
          zmod_val_one_of_two_le hd, ZMod.val_natCast_of_lt (by omega : k < d),
          if_false_eq (by omega)] at hpt
        have hadd : e₁ + TrivialLeftBrace.ofAdd (k : ZMod d) =
            TrivialLeftBrace.ofAdd (((k + 1 : ℕ) : ZMod d)) :=
          TrivialLeftBrace.ext (by simp [e₁, Nat.cast_add, add_comm])
        rw [hadd, ih (by omega)] at hpt
        have hpt' : k • t₀ + t.1 e₁ - t.1 (TrivialLeftBrace.ofAdd (((k + 1 : ℕ) : ZMod d))) = 0 :=
          by rw [← hpt]; abel
        rw [succ_nsmul]
        exact (sub_eq_zero.mp hpt').symm
    have hγ : d • t₀ = γ := by
      have hpt := congrFun (congrArg Subtype.val hfst)
        (e₁, TrivialLeftBrace.ofAdd ((d - 1 : ℕ) : ZMod d))
      rw [AddGroup.trivialCoboundary₁ToSymm_apply, cyclicStdSymmCocycle_apply,
        zmod_val_one_of_two_le hd, ZMod.val_natCast_of_lt (by omega), if_true_eq (by omega),
        ht_eval (d - 1) (by omega)] at hpt
      have hsum0 : e₁ + TrivialLeftBrace.ofAdd ((d - 1 : ℕ) : ZMod d) = 0 :=
        TrivialLeftBrace.ext (zmod_one_add_pred_eq_zero hd)
      rw [hsum0, AddGroup.mem_pointedOneCochains_iff.mp t.2, sub_zero] at hpt
      have hd_smul : (d - 1) • t₀ + t₀ = d • t₀ := by
        nth_rw 2 [← one_smul ℕ t₀]
        rw [← add_nsmul, show d - 1 + 1 = d by omega]
      exact hd_smul.symm.trans hpt
    have h𝔣 : (cyclicTrivialEnd hAct - 1) t₀ = 𝔣₀ := by
      have hpt := congrFun (congrArg Subtype.val hsnd) (e₁, e₁)
      change (dhD11 hAct t).1 (e₁, e₁) =
        -(cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀).1 (e₁, e₁) at hpt
      rw [dhD11_apply, trivialLeftBrace_sigma_eq, Pi.zero_apply, Pi.zero_apply, sub_zero,
        cyclicTrivialF_one_one hd] at hpt
      have hAt : bd e₁ t₀ = cyclicTrivialEnd hAct t₀ := (cyclicTrivialEnd_apply hAct t₀).symm
      change t₀ - bd e₁ t₀ = -𝔣₀ at hpt
      rw [hAt] at hpt
      change cyclicTrivialEnd hAct t₀ - t₀ = 𝔣₀
      exact neg_inj.mp (by rw [← hpt]; abel)
    rw [cyclicCohomS_apply, hγ, h𝔣]
  · rintro ⟨t₀, ht₀⟩
    have hγ : d • t₀ = γ := congrArg Prod.fst ht₀
    have h𝔣 : (cyclicTrivialEnd hAct - 1) t₀ = 𝔣₀ := congrArg Prod.snd ht₀
    let t : AddGroup.pointedOneCochains (TrivialLeftBrace (ZMod d)) I :=
      ⟨fun h ↦ h.toAdd.val • t₀, by simp [AddGroup.mem_pointedOneCochains_iff]⟩
    refine ⟨t, Prod.ext ?_ ?_⟩
    · ext ⟨h, l⟩
      change (AddGroup.trivialCoboundary₁ToSymm _ _ t).1 (h, l) =
        (cyclicStdSymmCocycle hd γ).1.1 (h, l)
      rw [AddGroup.trivialCoboundary₁ToSymm_apply, cyclicStdSymmCocycle_apply]
      change l.toAdd.val • t₀ - (h.toAdd + l.toAdd).val • t₀ + h.toAdd.val • t₀ = _
      rcases zmod_val_add_lt_or_ge h.toAdd l.toAdd with ⟨hlt, hval⟩ | ⟨hge, hval⟩
      · rw [hval, if_false_eq (not_le.mpr hlt), add_nsmul]; abel
      · rw [if_true_eq hge, ← hγ]
        have hsplit : (h.toAdd.val + l.toAdd.val) • t₀ = (h.toAdd + l.toAdd).val • t₀ + d • t₀ := by
          rw [← hval, add_nsmul]
        have hcomm : l.toAdd.val • t₀ + h.toAdd.val • t₀ = (h.toAdd.val + l.toAdd.val) • t₀ := by
          rw [add_nsmul, add_comm]
        calc l.toAdd.val • t₀ - (h.toAdd + l.toAdd).val • t₀ + h.toAdd.val • t₀
            = (l.toAdd.val • t₀ + h.toAdd.val • t₀) - (h.toAdd + l.toAdd).val • t₀ := by abel
          _ = d • t₀ := by rw [hcomm, hsplit, add_sub_cancel_left]
    · ext ⟨h, l⟩
      change (dhD11 hAct t).1 (h, l) =
        -(cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l)
      rw [dhD11_apply, trivialLeftBrace_sigma_eq, Pi.zero_apply, Pi.zero_apply, sub_zero,
        cyclicTrivialF_apply, bd_eq_cyclicTrivialEnd_pow hAct, ← h𝔣]
      change l.toAdd.val • t₀ - (cyclicTrivialEnd hAct ^ h.toAdd.val) (l.toAdd.val • t₀) =
        -(l.toAdd.val • normEnd (cyclicTrivialEnd hAct) h.toAdd.val
          ((cyclicTrivialEnd hAct - 1) t₀))
      have htel := congrArg (fun f : AddMonoid.End I ↦ f t₀)
        (normEnd_mul_sub_one (cyclicTrivialEnd hAct) h.toAdd.val)
      change normEnd (cyclicTrivialEnd hAct) h.toAdd.val ((cyclicTrivialEnd hAct - 1) t₀) =
        (cyclicTrivialEnd hAct ^ h.toAdd.val) t₀ - t₀ at htel
      rw [htel, map_nsmul, smul_sub]; abel

/-- Additive homomorphism `(γ, 𝔣₀) ↦ ⟨(α_γ, -f_{𝔣₀}), _⟩` from `ker T₁ ⊓ ker T₂` into
`twoCocycles hAct`. -/
def cyclicTrivialCocycleHom {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) :
    ↥((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker) →+ twoCocycles hAct where
  toFun p := ⟨((cyclicStdSymmCocycle hd p.1.1).1,
      -cyclicTrivialF d (cyclicTrivialEnd hAct) p.1.2),
    (cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct p.1.1 p.1.2).mpr p.2⟩
  map_zero' := Subtype.ext <| Prod.ext (by simp) (by simp)
  map_add' p q := Subtype.ext <| Prod.ext
    (by
      change (cyclicStdSymmCocycle hd (p.1.1 + q.1.1)).1 =
        (cyclicStdSymmCocycle hd p.1.1).1 + (cyclicStdSymmCocycle hd q.1.1).1
      rw [map_add]; rfl)
    (by
      change -cyclicTrivialF d (cyclicTrivialEnd hAct) (p.1.2 + q.1.2) =
        -cyclicTrivialF d (cyclicTrivialEnd hAct) p.1.2 +
          -cyclicTrivialF d (cyclicTrivialEnd hAct) q.1.2
      rw [map_add, neg_add])

/-- Unfolding equation for `cyclicTrivialCocycleHom`. -/
theorem cyclicTrivialCocycleHom_def {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (p : ↥((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker)) :
    (cyclicTrivialCocycleHom hd hAct p).1 =
      ((cyclicStdSymmCocycle hd p.1.1).1, -cyclicTrivialF d (cyclicTrivialEnd hAct) p.1.2) := rfl

@[simp, grind =]
theorem cyclicTrivialCocycleHom_fst {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (p : ↥((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker)) :
    (cyclicTrivialCocycleHom hd hAct p).1.1 = (cyclicStdSymmCocycle hd p.1.1).1 := rfl

@[simp, grind =]
theorem cyclicTrivialCocycleHom_snd {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (p : ↥((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker)) :
    (cyclicTrivialCocycleHom hd hAct p).1.2 =
      -cyclicTrivialF d (cyclicTrivialEnd hAct) p.1.2 := rfl

/-- Canonical additive isomorphism `(ker T₁ ∩ ker T₂) / im S ≃+ CohomologyH2Socle hAct` for
`H = TrivialLeftBrace (ZMod d)` (`2 ≤ d`) and `yl = 0`. -/
noncomputable def cyclicTrivialCohomologyEquiv {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0) :
    (↥((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
        (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker) ⧸
      (cyclicCohomS (cyclicTrivialEnd hAct) d).range.addSubgroupOf
        ((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
          (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker)) ≃+
      CohomologyH2Socle hAct :=
  let K := (cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
    (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker
  let S_sub := (cyclicCohomS (cyclicTrivialEnd hAct) d).range.addSubgroupOf K
  let φ : ↥K →+ CohomologyH2Socle hAct :=
    (CohomologyH2.mk (hAct := hAct)).comp (cyclicTrivialCocycleHom hd hAct)
  let Φ : ↥K ⧸ S_sub →+ CohomologyH2Socle hAct :=
    QuotientAddGroup.lift S_sub φ fun p hp ↦ by
      rw [AddMonoidHom.mem_ker]
      exact (CohomologyH2.mk_eq_zero_iff _).mpr
        ((cyclicStdSymmCocycle_pair_neg_mem_range_totalDiff₁_iff hd hAct p.1.1 p.1.2).mpr hp)
  AddEquiv.ofBijective Φ <| by
    refine ⟨(injective_iff_map_eq_zero Φ).mpr fun q hq ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hmk : CohomologyH2.mk (cyclicTrivialCocycleHom hd hAct p) = 0 := hq
      rw [CohomologyH2.mk_eq_zero_iff] at hmk
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact (cyclicStdSymmCocycle_pair_neg_mem_range_totalDiff₁_iff hd hAct p.1.1 p.1.2).mp hmk
    · obtain ⟨γ_fn, f, hcoc, rfl⟩ :=
        CohomologyH2.exists_mk_eq_stdSymmCocycleOn hAct (cyclicTrivialAddEquiv d) (fun _ ↦ hd) c
      have hγ_eq : stdSymmCocycleOn (cyclicTrivialAddEquiv d) (fun _ ↦ hd) γ_fn =
          cyclicStdSymmCocycle hd (γ_fn 0) := by
        rw [cyclicStdSymmCocycle_def]; congr 1; ext i; fin_cases i; rfl
      have hcoc' : ((cyclicStdSymmCocycle hd (γ_fn 0)).1, -f) ∈ twoCocycles hAct := by
        rwa [← hγ_eq]
      obtain ⟨hmem, hfeq⟩ := eq_cyclicTrivialF_of_mem_twoCocycles hd hAct hcoc'
      refine ⟨QuotientAddGroup.mk ⟨(γ_fn 0, f.1 (TrivialLeftBrace.ofAdd 1,
          TrivialLeftBrace.ofAdd 1)), hmem⟩, ?_⟩
      change CohomologyH2.mk (cyclicTrivialCocycleHom hd hAct _) = _
      congr 1
      exact Subtype.ext <| Prod.ext (congrArg Subtype.val hγ_eq.symm) (congrArg Neg.neg hfeq.symm)

@[simp, grind =]
theorem cyclicTrivialCohomologyEquiv_mk {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (p : ↥((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker)) :
    cyclicTrivialCohomologyEquiv hd hAct (QuotientAddGroup.mk p) =
      CohomologyH2.mk (cyclicTrivialCocycleHom hd hAct p) := rfl

@[simp, grind =]
theorem cyclicTrivialCohomologyEquiv_symm_mk {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (p : ↥((cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker)) :
    (cyclicTrivialCohomologyEquiv hd hAct).symm
        (CohomologyH2.mk (cyclicTrivialCocycleHom hd hAct p)) =
      QuotientAddGroup.mk p := by
  apply (cyclicTrivialCohomologyEquiv hd hAct).injective
  rw [AddEquiv.apply_symm_apply, cyclicTrivialCohomologyEquiv_mk]

/-- Predicate that `param : ℕ → ℕ → I × I` on `[0, N₁) × [0, N₂)` parameterizes a complete
irredundant set of total `2`-cocycle representatives `(α_γ, -f_{𝔣₀})` modulo coboundaries in
`CohomologyH2Socle hAct`. -/
def IsCyclicCocycleParam {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (N₁ N₂ : ℕ) (param : ℕ → ℕ → I × I) : Prop :=
  (∀ z₁ < N₁, ∀ z₂ < N₂,
    ((cyclicStdSymmCocycle hd (param z₁ z₂).1).1,
      -cyclicTrivialF d (cyclicTrivialEnd hAct) (param z₁ z₂).2) ∈ twoCocycles hAct) ∧
    ∀ c : CohomologyH2Socle hAct, ∃! z : ℕ × ℕ, z.1 < N₁ ∧ z.2 < N₂ ∧
      ∃ hcoc : ((cyclicStdSymmCocycle hd (param z.1 z.2).1).1,
          -cyclicTrivialF d (cyclicTrivialEnd hAct) (param z.1 z.2).2) ∈ twoCocycles hAct,
        c = CohomologyH2.mk ⟨_, hcoc⟩

/-- Unfolding equation for `IsCyclicCocycleParam`. -/
theorem isCyclicCocycleParam_def {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (N₁ N₂ : ℕ) (param : ℕ → ℕ → I × I) :
    IsCyclicCocycleParam hd hAct N₁ N₂ param =
      ((∀ z₁ < N₁, ∀ z₂ < N₂,
        ((cyclicStdSymmCocycle hd (param z₁ z₂).1).1,
          -cyclicTrivialF d (cyclicTrivialEnd hAct) (param z₁ z₂).2) ∈ twoCocycles hAct) ∧
        ∀ c : CohomologyH2Socle hAct, ∃! z : ℕ × ℕ, z.1 < N₁ ∧ z.2 < N₂ ∧
          ∃ hcoc : ((cyclicStdSymmCocycle hd (param z.1 z.2).1).1,
              -cyclicTrivialF d (cyclicTrivialEnd hAct) (param z.1 z.2).2) ∈ twoCocycles hAct,
            c = CohomologyH2.mk ⟨_, hcoc⟩) := rfl

@[simp, grind =]
theorem isCyclicCocycleParam_iff {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (N₁ N₂ : ℕ) (param : ℕ → ℕ → I × I) :
    IsCyclicCocycleParam hd hAct N₁ N₂ param ↔
      (∀ z₁ < N₁, ∀ z₂ < N₂,
        ((cyclicStdSymmCocycle hd (param z₁ z₂).1).1,
          -cyclicTrivialF d (cyclicTrivialEnd hAct) (param z₁ z₂).2) ∈ twoCocycles hAct) ∧
        ∀ c : CohomologyH2Socle hAct, ∃! z : ℕ × ℕ, z.1 < N₁ ∧ z.2 < N₂ ∧
          ∃ hcoc : ((cyclicStdSymmCocycle hd (param z.1 z.2).1).1,
              -cyclicTrivialF d (cyclicTrivialEnd hAct) (param z.1 z.2).2) ∈ twoCocycles hAct,
            c = CohomologyH2.mk ⟨_, hcoc⟩ := Iff.rfl

/-- Transferring an additive equivalence `e : ZMod N₁ × ZMod N₂ ≃+ CohomologyH2Socle hAct` whose
values on `(z₁, z₂)` match `(α_{γ(z₁,z₂)}, -f_{𝔣₀(z₁,z₂)})` yields `IsCyclicCocycleParam`. -/
theorem isCyclicCocycleParam_of_equiv {d N₁ N₂ : ℕ} (hd : 2 ≤ d) [NeZero N₁] [NeZero N₂]
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (e : ZMod N₁ × ZMod N₂ ≃+ CohomologyH2Socle hAct) (param : ℕ → ℕ → I × I)
    (heval : ∀ z₁ < N₁, ∀ z₂ < N₂,
      ∃ hcoc : ((cyclicStdSymmCocycle hd (param z₁ z₂).1).1,
          -cyclicTrivialF d (cyclicTrivialEnd hAct) (param z₁ z₂).2) ∈ twoCocycles hAct,
        e ((z₁ : ZMod N₁), (z₂ : ZMod N₂)) = CohomologyH2.mk ⟨_, hcoc⟩) :
    IsCyclicCocycleParam hd hAct N₁ N₂ param := by
  refine ⟨fun z₁ hz₁ z₂ hz₂ ↦ (heval z₁ hz₁ z₂ hz₂).choose, fun c ↦ ?_⟩
  obtain ⟨p, ⟨hp1, hp2, hpEq⟩, huniq⟩ := paramReprExistsUnique e c
  obtain ⟨hcoc, heEq⟩ := heval p.1 hp1 p.2 hp2
  refine ⟨p, ⟨hp1, hp2, hcoc, hpEq.symm.trans heEq⟩, ?_⟩
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂, _, hcEq⟩
  obtain ⟨hcoc', heEq'⟩ := heval z₁ hz₁ z₂ hz₂
  exact huniq (z₁, z₂) ⟨hz₁, hz₂, heEq'.trans hcEq.symm⟩

end CyclicTrivialBridge

/-! ### 2. Prime-power master cohomology equivalences and shared arithmetic helpers -/

section PrimePowerMasterBridge

/-- Binomial expansion `(1 + x) ^ m = ∑ i ∈ range (m + 1), C(m, i) * x ^ i` in any
`CommSemiring`. -/
theorem one_add_pow_eq_sum_choose {R : Type*} [CommSemiring R] (x : R) (m : ℕ) :
    (1 + x) ^ m = ∑ i ∈ Finset.range (m + 1), (m.choose i : R) * x ^ i := by
  rw [add_comm 1 x, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, mul_comm]

/-- Unique `p`-adic factorization `k = p ^ u * s` (`u < m`, `¬ p ∣ s`) of any `0 < k < p ^ m`. -/
theorem exists_unique_prime_pow_mul_not_dvd {p m k : ℕ} (hp : p.Prime) (hk0 : k ≠ 0)
    (hkm : k < p ^ m) :
    ∃! us : ℕ × ℕ, us.1 < m ∧ ¬ p ∣ us.2 ∧ k = p ^ us.1 * us.2 := by
  set u := k.factorization p
  have hdvd : p ^ u ∣ k := Nat.ordProj_dvd k p
  set s := k / p ^ u
  have hkeq : k = p ^ u * s := (Nat.mul_div_cancel' hdvd).symm
  have hs0 : s ≠ 0 := fun h0 ↦ hk0 (by simp [hkeq, h0])
  have hndvd : ¬ p ∣ s := fun ⟨q, hq⟩ ↦ by
    have h1 : p ^ (u + 1) ∣ k := ⟨q, by rw [hkeq, hq, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hk0).mp h1
    omega
  have hult : u < m := by
    have hpu : p ^ u ≤ k := hkeq ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hs0)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hpu.trans_lt hkm)
  refine ⟨(u, s), ⟨hult, hndvd, hkeq⟩, ?_⟩
  rintro ⟨u', s'⟩ ⟨-, hndvd', hkeq'⟩
  have hs'0 : s' ≠ 0 := fun h0 ↦ hk0 (by simp [hkeq', h0])
  have hu' : u' = u := by
    have hf : k.factorization p = u' := by
      rw [hkeq', Nat.factorization_mul (pow_ne_zero u' hp.ne_zero) hs'0, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd', add_zero]
    exact hf.symm
  subst hu'
  have hs' : s' = s := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos u) (hkeq'.symm.trans hkeq)
  exact Prod.ext rfl hs'

/-- Injectivity of `k ↦ ((1 + p ^ e * k : ℕ) : ZMod (p ^ r))` on `k < p ^ (r - e)` for `1 ≤ e ≤ r`.
-/
theorem nat_one_add_prime_pow_mul_inj {p r e k₁ k₂ : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (her : e ≤ r)
    (hk₁ : k₁ < p ^ (r - e)) (hk₂ : k₂ < p ^ (r - e))
    (heq : ((1 + p ^ e * k₁ : ℕ) : ZMod (p ^ r)) = (1 + p ^ e * k₂ : ℕ)) :
    k₁ = k₂ := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hpe2 : 2 ≤ p ^ e := (show 2 ≤ p ^ 1 by simpa using hp.two_le).trans
    (Nat.pow_le_pow_right hp.pos he1)
  have hlt : ∀ {k : ℕ}, k < p ^ (r - e) → 1 + p ^ e * k < p ^ r := fun {k} hk ↦ by
    have hmul : p ^ e * (k + 1) ≤ p ^ r := by
      rw [show p ^ r = p ^ e * p ^ (r - e) by rw [← pow_add, Nat.add_sub_of_le her]]
      exact Nat.mul_le_mul_left _ hk
    nlinarith
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (hlt hk₁), ZMod.val_natCast_of_lt (hlt hk₂)] at hv
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) (by omega)

/-- Injectivity of `(sign, k) ↦ ±(1 + 2 ^ e * k)` in `ZMod (2 ^ r)` for `3 ≤ r`, `2 ≤ e ≤ r`, and
`k < 2 ^ (r - e)`. -/
theorem two_pow_signed_one_add_inj {r e : ℕ} (hr : 3 ≤ r) (he2 : 2 ≤ e) (her : e ≤ r)
    {s₁ s₂ : Bool} {k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ (r - e)) (hk₂ : k₂ < 2 ^ (r - e))
    (heq : (if s₁ then ((1 + 2 ^ e * k₁ : ℕ) : ZMod (2 ^ r))
        else -((1 + 2 ^ e * k₁ : ℕ) : ZMod (2 ^ r))) =
      (if s₂ then ((1 + 2 ^ e * k₂ : ℕ) : ZMod (2 ^ r))
        else -((1 + 2 ^ e * k₂ : ℕ) : ZMod (2 ^ r)))) :
    s₁ = s₂ ∧ k₁ = k₂ := by
  have hnot_opp : ∀ {a b : ℕ},
      ((1 + 2 ^ e * a : ℕ) : ZMod (2 ^ r)) ≠ -((1 + 2 ^ e * b : ℕ) : ZMod (2 ^ r)) := by
    intro a b hab
    have hzero : ((2 + 2 ^ e * (a + b) : ℕ) : ZMod (2 ^ r)) = 0 := by
      push_cast at hab ⊢; linear_combination hab
    have hdvd : 2 ^ r ∣ 2 + 2 ^ e * (a + b) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have h4r : 4 ∣ 2 ^ r := by
      change 2 ^ 2 ∣ 2 ^ r; exact pow_dvd_pow 2 (by omega : 2 ≤ r)
    have h4e : 4 ∣ 2 ^ e * (a + b) :=
      dvd_mul_of_dvd_left (by change 2 ^ 2 ∣ 2 ^ e; exact pow_dvd_pow 2 he2) (a + b)
    have h42 : 4 ∣ 2 := (Nat.dvd_add_iff_left h4e).mpr (h4r.trans hdvd)
    omega
  cases s₁ <;> cases s₂
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_inj, true_and] at heq ⊢
    exact nat_one_add_prime_pow_mul_inj Nat.prime_two (by omega) her hk₁ hk₂ heq
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    exact absurd heq.symm hnot_opp
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    exact absurd heq hnot_opp
  · simp only [↓reduceIte, true_and] at heq ⊢
    exact nat_one_add_prime_pow_mul_inj Nat.prime_two (by omega) her hk₁ hk₂ heq

/-- Identification of `(cyclicTrivialEnd hAct - 1 : ZMod m →+ ZMod m)` with `mulLeft (a - 1)`. -/
theorem cyclicTrivialEnd_sub_one_eq_mulLeft {d m : ℕ} [NeZero d] {a : ZMod m} (ha : a ^ d = 1)
    {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m} (hbd : bd = zmodMulActionBd d m a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0) :
    ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod m)) : ZMod m →+ ZMod m) =
      AddMonoidHom.mulLeft (a - 1) := by
  rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, addMonoidEndZMod_sub_one_eq_mulLeft]
  congr 1; change a * 1 - 1 = a - 1; rw [mul_one]

/-- Identification of `(normEnd (cyclicTrivialEnd hAct) d : ZMod m →+ ZMod m)` with
`mulLeft (∑ j ∈ range d, a ^ j)`. -/
theorem normEnd_cyclicTrivialEnd_eq_mulLeft {d m : ℕ} [NeZero d] {a : ZMod m} (ha : a ^ d = 1)
    {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m} (hbd : bd = zmodMulActionBd d m a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0) :
    (normEnd (cyclicTrivialEnd hAct) d : ZMod m →+ ZMod m) =
      AddMonoidHom.mulLeft (∑ j ∈ Finset.range d, a ^ j) := by
  rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, normEnd_def, addMonoidEndZMod_sum_pow_eq_mulLeft]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (a * 1) ^ j = a ^ j; rw [mul_one]

/-- Identification of `(c • normEnd (cyclicTrivialEnd hAct) d : ZMod m →+ ZMod m)` with
`mulLeft (c * ∑ j ∈ range d, a ^ j)`. -/
theorem zsmul_normEnd_cyclicTrivialEnd_eq_mulLeft {d m : ℕ} [NeZero d] {a : ZMod m}
    (ha : a ^ d = 1) {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m}
    (hbd : bd = zmodMulActionBd d m a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0) (c : ℤ) :
    ((c • normEnd (cyclicTrivialEnd hAct) d : AddMonoid.End (ZMod m)) : ZMod m →+ ZMod m) =
      AddMonoidHom.mulLeft ((c : ZMod m) * ∑ j ∈ Finset.range d, a ^ j) := by
  ext x
  change c • normEnd (cyclicTrivialEnd hAct) d x = (c : ZMod m) * (∑ j ∈ Finset.range d, a ^ j) * x
  have hN := congrArg (fun f : ZMod m →+ ZMod m ↦ f x)
    (normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct)
  change normEnd (cyclicTrivialEnd hAct) d x = (∑ j ∈ Finset.range d, a ^ j) * x at hN
  rw [hN, zsmul_eq_mul, mul_assoc]

/-- Identification of `(d • (1 : AddMonoid.End (ZMod m)))` as an `AddMonoidHom` with `mulLeft d`. -/
theorem nsmul_one_endZMod_eq_mulLeft (d m : ℕ) :
    ((d • (1 : AddMonoid.End (ZMod m))) : ZMod m →+ ZMod m) =
      AddMonoidHom.mulLeft (d : ZMod m) := by
  rw [addMonoidEndZMod_eq_mulLeft (d • (1 : AddMonoid.End (ZMod m)))]
  congr 1
  rw [← addMonoidEndZModRingEquiv_apply m, map_nsmul, addMonoidEndZModRingEquiv_apply,
    AddMonoid.End.one_apply, nsmul_eq_mul, mul_one]

/-- Case (a) shear equation `c • (A - 1) = d • 1` on `ZMod m` from `(c : ZMod m) * (a - 1) = d`. -/
theorem zsmul_sub_one_eq_nsmul_one_of_eq {d m : ℕ} [NeZero d] {a : ZMod m} (ha : a ^ d = 1)
    {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m} (hbd : bd = zmodMulActionBd d m a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0) {c : ℤ}
    (hc : (c : ZMod m) * (a - 1) = (d : ZMod m)) :
    c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End (ZMod m)) := by
  apply (addMonoidEndZModRingEquiv m).injective
  rw [map_zsmul, map_sub, map_nsmul, map_one, cyclicTrivialEnd_eq_mulLeft ha hbd hAct,
    addMonoidEndZModRingEquiv_apply]
  change c • (a * 1 - 1) = d • (1 : ZMod m)
  rw [mul_one, zsmul_eq_mul, nsmul_eq_mul, mul_one, hc]

/-- Case (b) shear equation `A - 1 = c • (d • 1)` on `ZMod m` from `a - 1 = (c : ZMod m) * d`. -/
theorem sub_one_eq_zsmul_nsmul_one_of_eq {d m : ℕ} [NeZero d] {a : ZMod m} (ha : a ^ d = 1)
    {bd : TrivialLeftBrace (ZMod d) → ZMod m → ZMod m} (hbd : bd = zmodMulActionBd d m a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod m) bd 0) {c : ℤ}
    (hc : a - 1 = (c : ZMod m) * (d : ZMod m)) :
    cyclicTrivialEnd hAct - 1 = c • (d • (1 : AddMonoid.End (ZMod m))) := by
  apply (addMonoidEndZModRingEquiv m).injective
  rw [map_sub, map_zsmul, map_nsmul, map_one, cyclicTrivialEnd_eq_mulLeft ha hbd hAct,
    addMonoidEndZModRingEquiv_apply]
  change a * 1 - 1 = c • d • (1 : ZMod m)
  rw [mul_one, nsmul_eq_mul, mul_one, zsmul_eq_mul, hc]

/-- Kernel of `mulLeft 0` on `ZMod (p ^ r)` as `range (mulLeft (p ^ 0))`. -/
theorem ker_mulLeft_zero_eq_range_pow_zero (p r : ℕ) :
    (AddMonoidHom.mulLeft (0 : ZMod (p ^ r))).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - r))).range := by
  ext x; simp only [Nat.sub_self, pow_zero, AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  exact ⟨fun _ ↦ ⟨x, one_mul x⟩, fun _ ↦ zero_mul x⟩

/-- Range of `mulLeft 0` on `ZMod (p ^ r)` as `range (mulLeft (p ^ r))`. -/
theorem range_mulLeft_zero_eq_range_pow_self (p r : ℕ) :
    (AddMonoidHom.mulLeft (0 : ZMod (p ^ r))).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - 0))).range := by
  have hz : (p : ZMod (p ^ r)) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [Nat.sub_zero, hz]

/-- Case (a) additive equivalence `ZMod (p ^ k₁) × ZMod (p ^ k₂) ≃+ CohomologyH2Socle hAct` on
`H = TrivialLeftBrace (ZMod d)` (`2 ≤ d`) and `I = ZMod (p ^ r)`. -/
noncomputable def cyclicCaseACohomEquiv {p r d k₁ k₂ m n : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    {bd : TrivialLeftBrace (ZMod d) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod (p ^ r)) bd 0)
    {c : ℤ} (hc : c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End (ZMod (p ^ r))))
    (hk₁ : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k₁))).range)
    (hk₂ : (normEnd (cyclicTrivialEnd hAct) d : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range)
    (hrng : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) :
        ZMod (p ^ r) →+ _).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range)
    (hk1r : k₁ ≤ r) (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s)
    (hk2eq : k₂ = n - m) :
    ZMod (p ^ k₁) × ZMod (p ^ k₂) ≃+ CohomologyH2Socle hAct :=
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := cyclicTrivialEnd hAct
  let e₁ : ZMod (p ^ k₁) ≃+ ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker :=
    (primePowRangeAddEquiv p hk1r).trans (AddEquiv.addSubgroupCongr hk₁.symm)
  let e₂ : ZMod (p ^ k₂) ≃+ ((normEnd A d : ZMod (p ^ r) →+ _).ker ⧸
      ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range.addSubgroupOf
        (normEnd A d : ZMod (p ^ r) →+ _).ker) :=
    (ZMod.ringEquivCongr (congrArg (p ^ ·) hk2eq)).toAddEquiv.trans <|
      (primePowSubquotientAddEquiv p hp hmn hnr s hs).trans
        (QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₂.symm)
  ((e₁.prodCongr e₂).trans (cyclicCohomCaseAAddEquiv A d hc)).trans
    (cyclicTrivialCohomologyEquiv hd hAct)

/-- Evaluation of `cyclicCaseACohomEquiv` on integer-cast pairs `(z₁, z₂)`. -/
theorem cyclicCaseACohomEquiv_apply_intCast {p r d k₁ k₂ m n : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    {bd : TrivialLeftBrace (ZMod d) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod (p ^ r)) bd 0)
    {c : ℤ} (hc : c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End (ZMod (p ^ r))))
    (hk₁ : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k₁))).range)
    (hk₂ : (normEnd (cyclicTrivialEnd hAct) d : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range)
    (hrng : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) :
        ZMod (p ^ r) →+ _).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range)
    (hk1r : k₁ ≤ r) (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s)
    (hk2eq : k₂ = n - m) (z₁ z₂ : ℤ) :
    let γ : ZMod (p ^ r) := (((p : ℤ) ^ (r - k₁) * z₁ + c * ((p : ℤ) ^ (r - n) * s * z₂) : ℤ) :
      ZMod (p ^ r))
    let 𝔣₀ : ZMod (p ^ r) := (((p : ℤ) ^ (r - n) * s * z₂ : ℤ) : ZMod (p ^ r))
    ∃ hcoc : ((cyclicStdSymmCocycle hd γ).1,
        -cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀) ∈ twoCocycles hAct,
      cyclicCaseACohomEquiv hp hd hAct hc hk₁ hk₂ hrng hk1r hmn hnr s hs hk2eq
        ((z₁ : ZMod (p ^ k₁)), (z₂ : ZMod (p ^ k₂))) = CohomologyH2.mk ⟨_, hcoc⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := cyclicTrivialEnd hAct
  let x_val : ZMod (p ^ r) := (((p : ℤ) ^ (r - k₁) * z₁ : ℤ) : ZMod (p ^ r))
  let y_val : ZMod (p ^ r) := (((p : ℤ) ^ (r - n) * s * z₂ : ℤ) : ZMod (p ^ r))
  have hx_mem : x_val ∈ ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker := by
    rw [hk₁]; refine ⟨z₁, ?_⟩
    change (p : ZMod (p ^ r)) ^ (r - k₁) * z₁ = x_val
    dsimp only [x_val]; push_cast; rfl
  have hy_mem : y_val ∈ (normEnd A d : ZMod (p ^ r) →+ _).ker := by
    rw [hk₂]; refine ⟨(s : ZMod (p ^ r)) * z₂, ?_⟩
    change (p : ZMod (p ^ r)) ^ (r - n) * ((s : ZMod (p ^ r)) * z₂) = y_val
    dsimp only [y_val]; push_cast; ring
  have hpair : (x_val + c • y_val, y_val) ∈ (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker := by
    refine ⟨?_, hy_mem⟩
    change cyclicCohomT1 A d (shearLeftAddEquiv c (x_val, y_val)) = 0
    rw [cyclicCohomT1_shearLeftAddEquiv hc]
    have hx0 : (A - 1) x_val = 0 := hx_mem
    change x_val - A x_val = 0
    change A x_val - x_val = 0 at hx0
    exact neg_eq_zero.mp (by rw [← hx0]; abel)
  have hγ_eq : x_val + c • y_val =
      (((p : ℤ) ^ (r - k₁) * z₁ + c * ((p : ℤ) ^ (r - n) * s * z₂) : ℤ) : ZMod (p ^ r)) := by
    rw [zsmul_eq_mul]; dsimp only [x_val, y_val]; push_cast; ring
  have hcoc : ((cyclicStdSymmCocycle hd (x_val + c • y_val)).1,
      -cyclicTrivialF d A y_val) ∈ twoCocycles hAct :=
    (cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct _ _).mpr hpair
  refine ⟨by simpa only [hγ_eq] using hcoc, ?_⟩
  let e₁ : ZMod (p ^ k₁) ≃+ ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker :=
    (primePowRangeAddEquiv p hk1r).trans (AddEquiv.addSubgroupCongr hk₁.symm)
  let e₂ : ZMod (p ^ k₂) ≃+ ((normEnd A d : ZMod (p ^ r) →+ _).ker ⧸
      ((A - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range.addSubgroupOf
        (normEnd A d : ZMod (p ^ r) →+ _).ker) :=
    (ZMod.ringEquivCongr (congrArg (p ^ ·) hk2eq)).toAddEquiv.trans <|
      (primePowSubquotientAddEquiv p hp hmn hnr s hs).trans
        (QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₂.symm)
  have he₁ : e₁ (z₁ : ZMod (p ^ k₁)) = ⟨x_val, hx_mem⟩ := by
    ext; change (primePowRangeAddEquiv p hk1r (z₁ : ZMod (p ^ k₁)) : ZMod (p ^ r)) = x_val
    exact primePowRangeAddEquiv_apply_intCast p hk1r z₁
  have he₂ : e₂ (z₂ : ZMod (p ^ k₂)) = QuotientAddGroup.mk ⟨y_val, hy_mem⟩ := by
    change QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₂.symm
      (primePowSubquotientAddEquiv p hp hmn hnr s hs
        (ZMod.ringEquivCongr (congrArg (p ^ ·) hk2eq) (z₂ : ZMod (p ^ k₂)))) = _
    rw [ZMod.ringEquivCongr_intCast, primePowSubquotientAddEquiv_apply_intCast]
    rfl
  change cyclicTrivialCohomologyEquiv hd hAct
    (cyclicCohomCaseAAddEquiv A d hc (e₁ (z₁ : ZMod (p ^ k₁)), e₂ (z₂ : ZMod (p ^ k₂)))) = _
  rw [he₁, he₂, cyclicCohomCaseAAddEquiv_apply A d hc ⟨x_val, hx_mem⟩ ⟨y_val, hy_mem⟩ hpair,
    cyclicTrivialCohomologyEquiv_mk]
  congr 1
  exact Subtype.ext <| Prod.ext
    (congrArg Subtype.val (congrArg (cyclicStdSymmCocycle hd) hγ_eq)) rfl

/-- Case (b) additive equivalence `ZMod (p ^ k₁) × ZMod (p ^ k₂) ≃+ CohomologyH2Socle hAct` on
`H = TrivialLeftBrace (ZMod d)` (`2 ≤ d`) and `I = ZMod (p ^ r)`. -/
noncomputable def cyclicCaseBCohomEquiv {p r d k₁ k₂ m n : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    {bd : TrivialLeftBrace (ZMod d) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod (p ^ r)) bd 0)
    {c : ℤ} (hc : cyclicTrivialEnd hAct - 1 = c • (d • (1 : AddMonoid.End (ZMod (p ^ r)))))
    (hk₁ : ((c • normEnd (cyclicTrivialEnd hAct) d : AddMonoid.End (ZMod (p ^ r))) :
        ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range)
    (hrng : ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range)
    (hk₂ : ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k₂))).range)
    (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s)
    (hk1eq : k₁ = n - m) (hk2r : k₂ ≤ r) :
    ZMod (p ^ k₁) × ZMod (p ^ k₂) ≃+ CohomologyH2Socle hAct :=
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := cyclicTrivialEnd hAct
  let e₁ : ZMod (p ^ k₁) ≃+
      (((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker ⧸
        ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range.addSubgroupOf
          ((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker) :=
    (ZMod.ringEquivCongr (congrArg (p ^ ·) hk1eq)).toAddEquiv.trans <|
      (primePowSubquotientAddEquiv p hp hmn hnr s hs).trans
        (QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₁.symm)
  let e₂ : ZMod (p ^ k₂) ≃+
      ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker :=
    (primePowRangeAddEquiv p hk2r).trans (AddEquiv.addSubgroupCongr hk₂.symm)
  ((e₁.prodCongr e₂).trans (cyclicCohomCaseBAddEquiv A d hc)).trans
    (cyclicTrivialCohomologyEquiv hd hAct)

/-- Evaluation of `cyclicCaseBCohomEquiv` on integer-cast pairs `(z₁, z₂)`. -/
theorem cyclicCaseBCohomEquiv_apply_intCast {p r d k₁ k₂ m n : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    {bd : TrivialLeftBrace (ZMod d) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) (ZMod (p ^ r)) bd 0)
    {c : ℤ} (hc : cyclicTrivialEnd hAct - 1 = c • (d • (1 : AddMonoid.End (ZMod (p ^ r)))))
    (hk₁ : ((c • normEnd (cyclicTrivialEnd hAct) d : AddMonoid.End (ZMod (p ^ r))) :
        ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - n))).range)
    (hrng : ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - m))).range)
    (hk₂ : ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - k₂))).range)
    (hmn : m ≤ n) (hnr : n ≤ r) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s)
    (hk1eq : k₁ = n - m) (hk2r : k₂ ≤ r) (z₁ z₂ : ℤ) :
    let γ : ZMod (p ^ r) := (((p : ℤ) ^ (r - n) * s * z₁ : ℤ) : ZMod (p ^ r))
    let 𝔣₀ : ZMod (p ^ r) := (((p : ℤ) ^ (r - k₂) * z₂ + c * ((p : ℤ) ^ (r - n) * s * z₁) : ℤ) :
      ZMod (p ^ r))
    ∃ hcoc : ((cyclicStdSymmCocycle hd γ).1,
        -cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀) ∈ twoCocycles hAct,
      cyclicCaseBCohomEquiv hp hd hAct hc hk₁ hrng hk₂ hmn hnr s hs hk1eq hk2r
        ((z₁ : ZMod (p ^ k₁)), (z₂ : ZMod (p ^ k₂))) = CohomologyH2.mk ⟨_, hcoc⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := cyclicTrivialEnd hAct
  let x_val : ZMod (p ^ r) := (((p : ℤ) ^ (r - n) * s * z₁ : ℤ) : ZMod (p ^ r))
  let y_val : ZMod (p ^ r) := (((p : ℤ) ^ (r - k₂) * z₂ : ℤ) : ZMod (p ^ r))
  have hx_mem : x_val ∈
      ((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker := by
    rw [hk₁]; refine ⟨(s : ZMod (p ^ r)) * z₁, ?_⟩
    change (p : ZMod (p ^ r)) ^ (r - n) * ((s : ZMod (p ^ r)) * z₁) = x_val
    dsimp only [x_val]; push_cast; ring
  have hy_mem : y_val ∈
      ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker := by
    rw [hk₂]; refine ⟨z₂, ?_⟩
    change (p : ZMod (p ^ r)) ^ (r - k₂) * z₂ = y_val
    dsimp only [y_val]; push_cast; rfl
  have hy_nsmul : d • y_val = 0 := by
    have hy' : (d • (1 : AddMonoid.End (ZMod (p ^ r)))) y_val = 0 := hy_mem
    have hd1 : ∀ (k : ℕ) (w : ZMod (p ^ r)),
        (k • (1 : AddMonoid.End (ZMod (p ^ r)))) w = k • w := fun k w ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, succ_nsmul]
        change (k • (1 : AddMonoid.End (ZMod (p ^ r)))) w + w = k • w + w
        rw [ih]
    exact (hd1 d y_val).symm.trans hy'
  have hpair : (x_val, y_val + c • x_val) ∈ (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker := by
    refine ⟨?_, ?_⟩
    · change cyclicCohomT1 A d (shearRightAddEquiv c (x_val, y_val)) = 0
      rw [cyclicCohomT1_shearRightAddEquiv hc, hy_nsmul]
    · change normEnd A d (y_val + c • x_val) = 0
      rw [map_add, normEnd_eq_zero_of_nsmul_eq_zero hc hy_nsmul, map_zsmul, zero_add]
      exact hx_mem
  have h𝔣_eq : y_val + c • x_val =
      (((p : ℤ) ^ (r - k₂) * z₂ + c * ((p : ℤ) ^ (r - n) * s * z₁) : ℤ) : ZMod (p ^ r)) := by
    rw [zsmul_eq_mul]; dsimp only [x_val, y_val]; push_cast; ring
  have hcoc : ((cyclicStdSymmCocycle hd x_val).1,
      -cyclicTrivialF d A (y_val + c • x_val)) ∈ twoCocycles hAct :=
    (cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct _ _).mpr hpair
  refine ⟨by simpa only [h𝔣_eq] using hcoc, ?_⟩
  let e₁ : ZMod (p ^ k₁) ≃+
      (((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker ⧸
        ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range.addSubgroupOf
          ((c • normEnd A d : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker) :=
    (ZMod.ringEquivCongr (congrArg (p ^ ·) hk1eq)).toAddEquiv.trans <|
      (primePowSubquotientAddEquiv p hp hmn hnr s hs).trans
        (QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₁.symm)
  let e₂ : ZMod (p ^ k₂) ≃+
      ((d • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker :=
    (primePowRangeAddEquiv p hk2r).trans (AddEquiv.addSubgroupCongr hk₂.symm)
  have he₁ : e₁ (z₁ : ZMod (p ^ k₁)) = QuotientAddGroup.mk ⟨x_val, hx_mem⟩ := by
    change QuotientAddGroup.equivQuotientAddSubgroupOfOfEq hrng.symm hk₁.symm
      (primePowSubquotientAddEquiv p hp hmn hnr s hs
        (ZMod.ringEquivCongr (congrArg (p ^ ·) hk1eq) (z₁ : ZMod (p ^ k₁)))) = _
    rw [ZMod.ringEquivCongr_intCast, primePowSubquotientAddEquiv_apply_intCast]
    rfl
  have he₂ : e₂ (z₂ : ZMod (p ^ k₂)) = ⟨y_val, hy_mem⟩ := by
    ext; change (primePowRangeAddEquiv p hk2r (z₂ : ZMod (p ^ k₂)) : ZMod (p ^ r)) = y_val
    exact primePowRangeAddEquiv_apply_intCast p hk2r z₂
  change cyclicTrivialCohomologyEquiv hd hAct
    (cyclicCohomCaseBAddEquiv A d hc (e₁ (z₁ : ZMod (p ^ k₁)), e₂ (z₂ : ZMod (p ^ k₂)))) = _
  rw [he₁, he₂, cyclicCohomCaseBAddEquiv_apply A d hc ⟨x_val, hx_mem⟩ ⟨y_val, hy_mem⟩ hpair,
    cyclicTrivialCohomologyEquiv_mk]
  congr 1
  exact Subtype.ext <| Prod.ext rfl (congrArg Neg.neg (congrArg (cyclicTrivialF d A) h𝔣_eq))

/-! #### Nontrivial positive and negative witnesses for `IsCyclicCocycleParam` -/

/-- Positive non-vacuity witness for `IsCyclicCocycleParam` on nontrivial carriers
`TrivialLeftBrace (ZMod 2)` and `ZMod 2`. -/
theorem exists_nontrivial_isCyclicCocycleParam :
    ∃ (d : ℕ) (hd : 2 ≤ d) (I : Type) (instI : AddCommGroup I)
      (bd : TrivialLeftBrace (ZMod d) → I → I)
      (hAct : @LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I _ instI bd 0)
      (N₁ N₂ : ℕ) (param : ℕ → ℕ → I × I),
      Nontrivial (TrivialLeftBrace (ZMod d)) ∧ Nontrivial I ∧
        @IsCyclicCocycleParam d hd I instI bd hAct N₁ N₂ param := by
  have hd : 2 ≤ 2 ^ 1 := by decide
  have ha : (1 : ZMod (2 ^ 1)) ^ (2 ^ 1) = 1 := one_pow _
  let bd := zmodMulActionBd (2 ^ 1) (2 ^ 1) 1
  let hAct := isExtensionAction_zmodMulActionBd (d := 2 ^ 1) (m := 2 ^ 1) ha
  have hc : (0 : ℤ) • (cyclicTrivialEnd hAct - 1) =
      (2 ^ 1) • (1 : AddMonoid.End (ZMod (2 ^ 1))) :=
    zsmul_sub_one_eq_nsmul_one_of_eq ha rfl hAct (by decide)
  have hsub : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ 1))) : ZMod (2 ^ 1) →+ _) =
      AddMonoidHom.mulLeft 0 := by
    simpa using cyclicTrivialEnd_sub_one_eq_mulLeft ha rfl hAct
  have : Nontrivial (ZMod (2 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
  have hsum0 : ∑ j ∈ Finset.range (2 ^ 1), (1 : ZMod (2 ^ 1)) ^ j = 0 := by decide
  have hN : (normEnd (cyclicTrivialEnd hAct) (2 ^ 1) : ZMod (2 ^ 1) →+ _) =
      AddMonoidHom.mulLeft 0 := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha rfl hAct, hsum0]
  let e := cyclicCaseACohomEquiv (k₁ := 1) (k₂ := 1) (m := 0) (n := 1) Nat.prime_two hd hAct hc
    (hsub ▸ ker_mulLeft_zero_eq_range_pow_zero 2 1)
    (hN ▸ ker_mulLeft_zero_eq_range_pow_zero 2 1)
    (hsub ▸ range_mulLeft_zero_eq_range_pow_self 2 1)
    le_rfl (Nat.zero_le 1) le_rfl 1 (by decide) rfl
  refine ⟨2 ^ 1, hd, ZMod (2 ^ 1), inferInstance, bd, hAct, 2 ^ 1, 2 ^ 1,
    fun z₁ z₂ ↦ ((z₁ : ZMod (2 ^ 1)), (z₂ : ZMod (2 ^ 1))),
    TrivialLeftBrace.instNontrivial, this,
    isCyclicCocycleParam_of_equiv hd hAct e _ fun z₁ _ z₂ _ ↦ ?_⟩
  simpa using cyclicCaseACohomEquiv_apply_intCast (k₁ := 1) (k₂ := 1) (m := 0) (n := 1)
    Nat.prime_two hd hAct hc
    (hsub ▸ ker_mulLeft_zero_eq_range_pow_zero 2 1)
    (hN ▸ ker_mulLeft_zero_eq_range_pow_zero 2 1)
    (hsub ▸ range_mulLeft_zero_eq_range_pow_self 2 1)
    le_rfl (Nat.zero_le 1) le_rfl 1 (by decide) rfl z₁ z₂

/-- Negative witness for `IsCyclicCocycleParam` on nontrivial carriers (`0`-bounds leave cohomology
classes unrepresented). -/
theorem exists_nontrivial_not_isCyclicCocycleParam :
    ∃ (d : ℕ) (hd : 2 ≤ d) (I : Type) (instI : AddCommGroup I)
      (bd : TrivialLeftBrace (ZMod d) → I → I)
      (hAct : @LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I _ instI bd 0)
      (N₁ N₂ : ℕ) (param : ℕ → ℕ → I × I),
      Nontrivial (TrivialLeftBrace (ZMod d)) ∧ Nontrivial I ∧
        ¬ @IsCyclicCocycleParam d hd I instI bd hAct N₁ N₂ param := by
  have hd : 2 ≤ 2 := le_rfl
  let bd := zmodMulActionBd 2 2 1
  let hAct := isExtensionAction_zmodMulActionBd (d := 2) (m := 2) (one_pow 2)
  refine ⟨2, hd, ZMod 2, inferInstance, bd, hAct, 0, 0, fun _ _ ↦ (0, 0),
    TrivialLeftBrace.instNontrivial, ⟨⟨0, 1, by decide⟩⟩, fun hparam ↦ ?_⟩
  obtain ⟨z, ⟨hz₁, -⟩, -⟩ := hparam.2 0
  exact Nat.not_lt_zero z.1 hz₁

end PrimePowerMasterBridge

end Papers.arxiv_2506_12341
