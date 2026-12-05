module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "On the first-order theory
   of the remainder", arXiv:2506.03204, https://arxiv.org/abs/2506.03204. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03204.RobinsonDefinability

/-!
# Undecidability of the First-Order Theory of the Remainder `(ℕ, mod)`

This module completes the formalization of Mihai Prunescu's *On the first-order theory of the
remainder* (`arXiv:2506.03204`, lines 98–143):

1. First-order definability of `x = 0` (`isZeroFormula`), the positive-integer domain `ℕ+`
   (`x ≠ 0`), strict order `<` (`a # b = a`), and divisibility `b ∣ a` (`a # b = 0`) inside
   `(ℕ, #)` for any remainder-like operation `op : ℕ → ℕ → ℕ` (`IsRemLike op`), yielding the
   syntactic interpretation `remToOrderDvdInterp` of `(ℕ+, <, ∣)` in `(ℕ, #)`.
2. The unnumbered Lemma (`lemma_rem_undecidable`): for every `op : ℕ → ℕ → ℕ`
   satisfying `IsRemLike op`, the complete first-order theory of `(ℕ, op)` is undecidable.
3. Verification that Lean's Euclidean remainder `Nat.mod` (with `n % 0 = n`) satisfies
   `IsRemLike Nat.mod` (`natMod_isRemLike`), yielding the unnumbered Corollary
   (`corollary_mod_undecidable`): the first-order theory of `(ℕ, mod)` is
   undecidable.
4. Concrete arithmetic evaluations and a sharpness check showing why defining `n mod 0 := 0`
   violates condition (3) of `IsRemLike`.

## Main declarations

- `Papers.arxiv_2506_03204.isZeroFormula`, `Papers.arxiv_2506_03204.realize_isZeroFormula`:
  definability of `x = 0` in `(ℕ, #)`.
- `Papers.arxiv_2506_03204.remToOrderDvdInterp`,
  `Papers.arxiv_2506_03204.remToOrderDvdInterp_interprets`: syntactic interpretation of
  `(ℕ+, <, ∣)` in `(ℕ, #)` for any `IsRemLike op`.
- `Papers.arxiv_2506_03204.lemma_rem_undecidable`: unnumbered Lemma.
- `Papers.arxiv_2506_03204.natMod_isRemLike`,
  `Papers.arxiv_2506_03204.corollary_mod_undecidable`: unnumbered Corollary.
- `Papers.arxiv_2506_03204.natMod_paper_examples`,
  `Papers.arxiv_2506_03204.natMod_zero_choice_sharpness`: concrete paper examples and
  totalization-choice sharpness check.

## Source correspondence

- `modundecidable.tex` (`arXiv:2506.03204`):
  - Lines 98–108: `natMod_paper_examples`, `natMod_zero_choice_sharpness`.
  - Lines 112–121 (unnumbered Lemma): `lemma_rem_undecidable`.
  - Lines 127–134: `isZeroFormula`, `remToOrderDvdInterp`, `remToOrderDvdInterp_interprets`,
    `pnat_lt_iff_coe_lt`, `pnat_dvd_iff_coe_dvd`.
  - Lines 138–142 (unnumbered Corollary): `natMod_isRemLike`, `corollary_mod_undecidable`.
-/

public section

namespace Papers.arxiv_2506_03204

open FirstOrder FirstOrder.Language BoundedFormula

/-! ### 1. Interpreting `(ℕ+, <, ∣)` inside `(ℕ, #)` -/

private abbrev remFvar {α : Type*} {k : ℕ} (a : α) : remLanguage.Term (α ⊕ Fin k) :=
  Term.var (Sum.inl a)

private abbrev remBvar {α : Type*} {k : ℕ} (i : Fin k) : remLanguage.Term (α ⊕ Fin k) :=
  Term.var (Sum.inr i)

/-- First-order formula in `remLanguage` defining `x = 0` (`∃ y, y # y = x`, free variable
`0 ↦ x`). -/
def isZeroFormula : remLanguage.BoundedFormula (Fin 1) 0 :=
  (remOpTerm (remBvar 0) (remBvar 0) =' remFvar 0).ex

/-- Under condition (1) of `IsRemLike op`, `isZeroFormula` defines `x = 0` in `(ℕ, op)`. -/
theorem realize_isZeroFormula {op : ℕ → ℕ → ℕ} (hop : IsRemLike op) (x : ℕ) :
    @BoundedFormula.Realize remLanguage ℕ (remStructureOfOp op) _ 0
        isZeroFormula (fun _ ↦ x) default ↔ x = 0 := by
  let _ := remStructureOfOp op
  rw [isZeroFormula, realize_ex]
  simp only [realize_bdEqual, realize_remOpTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero]
  exact (hop.1 x).symm

/-- Canonical projection `ℕ → ℕ+` mapping positive integers to themselves and `0` to `1`. -/
@[expose]
def natToPNat (n : ℕ) : ℕ+ :=
  if h : n = 0 then 1 else ⟨n, Nat.pos_of_ne_zero h⟩

/-- Definitional unfolding of `natToPNat`. -/
lemma natToPNat_def (n : ℕ) :
    natToPNat n = if h : n = 0 then 1 else ⟨n, Nat.pos_of_ne_zero h⟩ := rfl

/-- On nonzero inputs `n ≠ 0`, `(natToPNat n : ℕ) = n`. -/
@[simp, grind =]
lemma natToPNat_coe_of_ne_zero {n : ℕ} (hn : n ≠ 0) : (natToPNat n : ℕ) = n := by
  simp [natToPNat, hn]

/-- On `p : ℕ+`, `natToPNat (p : ℕ) = p`. -/
@[simp, grind =]
lemma natToPNat_coe_pnat (p : ℕ+) : natToPNat (p : ℕ) = p :=
  PNat.eq (by simp [natToPNat, p.ne_zero])

/-- On `ℕ+`, strict order `<` coincides with the restriction of `<` on `ℕ`. -/
theorem pnat_lt_iff_coe_lt (a b : ℕ+) : a < b ↔ (a : ℕ) < (b : ℕ) :=
  Iff.rfl

/-- On `ℕ+`, divisibility `∣` coincides with the restriction of `∣` on `ℕ`. -/
theorem pnat_dvd_iff_coe_dvd (a b : ℕ+) : a ∣ b ↔ (a : ℕ) ∣ (b : ℕ) :=
  PNat.dvd_iff

/-- Syntactic interpretation of `(ℕ+, <, ∣)` inside `(ℕ, #)`:
domain `x ≠ 0` (`∼isZeroFormula`), equality `x₀ = x₁`, strict order `a # b = a`, and
divisibility `b ∣ a` via `a # b = 0`. -/
def remToOrderDvdInterp : remLanguage.SyntacticInterpretation orderDvdLanguage where
  domFormula := ∼isZeroFormula
  eqFormula := remFvar 0 =' remFvar 1
  funFormula f := f.elim
  relFormula {m} R := match m, R with
    | 2, .lt => remOpTerm (remFvar 0) (remFvar 1) =' remFvar 0
    | 2, .dvd => (remOpTerm (remBvar 0) (remBvar 0) =' remOpTerm (remFvar 1) (remFvar 0)).ex

/-- Membership in `remToOrderDvdInterp.domSet ℕ` under `IsRemLike op` means `x ≠ 0`. -/
theorem mem_remToOrderDvdInterp_domSet_iff {op : ℕ → ℕ → ℕ} (hop : IsRemLike op) (x : ℕ) :
    x ∈ @SyntacticInterpretation.domSet remLanguage orderDvdLanguage
        remToOrderDvdInterp ℕ (remStructureOfOp op) ↔ x ≠ 0 := by
  let _ := remStructureOfOp op
  rw [SyntacticInterpretation.mem_domSet_iff, remToOrderDvdInterp, realize_not]
  exact not_congr (realize_isZeroFormula hop x)

attribute [local instance] orderDvdStructurePNat in
private lemma remToOrderDvdInterp_interprets_aux {op : ℕ → ℕ → ℕ} (hop : IsRemLike op) :
    @SyntacticInterpretation.Interprets remLanguage orderDvdLanguage
      remToOrderDvdInterp ℕ (remStructureOfOp op) ℕ+ orderDvdStructurePNat natToPNat := by
  let _ := remStructureOfOp op
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ?_, fun {a₁ a₂} ha₁ ha₂ ↦ ?_, fun f ↦ f.elim, fun {m} R zs hzs ↦ ?_⟩
  · refine ⟨(b : ℕ), ?_, natToPNat_coe_pnat b⟩
    exact (mem_remToOrderDvdInterp_domSet_iff hop (b : ℕ)).mpr b.ne_zero
  · have ha₁' : a₁ ≠ 0 := (mem_remToOrderDvdInterp_domSet_iff hop a₁).mp ha₁
    have ha₂' : a₂ ≠ 0 := (mem_remToOrderDvdInterp_domSet_iff hop a₂).mp ha₂
    have h1 : @Fin.cases 1 (fun _ ↦ ℕ) a₁ (fun _ ↦ a₂) 1 = a₂ := rfl
    simp only [remToOrderDvdInterp, realize_bdEqual, Term.realize_var, Sum.elim_inl,
      Fin.cases_zero, h1]
    constructor
    · intro heq; rw [heq]
    · intro hpi
      have hcoe := congrArg PNat.val hpi
      simpa [natToPNat_coe_of_ne_zero ha₁', natToPNat_coe_of_ne_zero ha₂'] using hcoe
  · cases R with
    | lt =>
      have hz₀ : zs 0 ≠ 0 := (mem_remToOrderDvdInterp_domSet_iff hop (zs 0)).mp (hzs 0)
      have hz₁ : zs 1 ≠ 0 := (mem_remToOrderDvdInterp_domSet_iff hop (zs 1)).mp (hzs 1)
      simp only [remToOrderDvdInterp, realize_bdEqual, realize_remOpTerm, Term.realize_var,
        Sum.elim_inl, relMap_orderDvd_lt, Function.comp_apply, pnat_lt_iff_coe_lt,
        natToPNat_coe_of_ne_zero hz₀, natToPNat_coe_of_ne_zero hz₁]
      rw [hop.2.1 (zs 0) (zs 1)]
      simp [hz₀, hz₁]
    | dvd =>
      have hz₀ : zs 0 ≠ 0 := (mem_remToOrderDvdInterp_domSet_iff hop (zs 0)).mp (hzs 0)
      have hz₁ : zs 1 ≠ 0 := (mem_remToOrderDvdInterp_domSet_iff hop (zs 1)).mp (hzs 1)
      simp only [remToOrderDvdInterp, realize_ex, realize_bdEqual, realize_remOpTerm,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero, relMap_orderDvd_dvd,
        Function.comp_apply, pnat_dvd_iff_coe_dvd,
        natToPNat_coe_of_ne_zero hz₀, natToPNat_coe_of_ne_zero hz₁]
      rw [(hop.1 (op (zs 1) (zs 0))).symm, hop.2.2 (zs 1) (zs 0)]
      simp [hz₁]

/-- For every remainder-like operation `op : ℕ → ℕ → ℕ`, `remToOrderDvdInterp` interprets
`(ℕ+, <, ∣)` inside `(ℕ, op)` along `natToPNat`. -/
theorem remToOrderDvdInterp_interprets {op : ℕ → ℕ → ℕ} (hop : IsRemLike op) :
    @SyntacticInterpretation.Interprets remLanguage orderDvdLanguage
      remToOrderDvdInterp ℕ (remStructureOfOp op) ℕ+ orderDvdStructurePNat natToPNat :=
  remToOrderDvdInterp_interprets_aux hop

/-! ### 2. Main Lemma and Corollary -/

/-- Prunescu's unnumbered Lemma: for every binary operation `op : ℕ → ℕ → ℕ` satisfying
`IsRemLike op`, the complete first-order theory of `(ℕ, op)` is undecidable. -/
theorem lemma_rem_undecidable (op : ℕ → ℕ → ℕ) (hop : IsRemLike op) :
    (@remLanguage.completeTheory ℕ (remStructureOfOp op)).IsUndecidable :=
  @Theory.isUndecidable_completeTheory_of_interprets_of_finite
    remLanguage orderDvdLanguage instComputableLanguageRem instComputableLanguageOrderDvd
    instFiniteOrderDvdFunctions instFiniteOrderDvdRelations
    ℕ ℕ+ inferInstance inferInstance (remStructureOfOp op) orderDvdStructurePNat
    remToOrderDvdInterp natToPNat
    (remToOrderDvdInterp_interprets hop)
    tarski_mostowski_robinson_orderDvd_undecidable

/-- Euclidean remainder `Nat.mod` on `ℕ` (with `n % 0 = n`) satisfies all three conditions of
`IsRemLike`. -/
theorem natMod_isRemLike : IsRemLike Nat.mod := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isRemLike_cond1_iff_forall_self]
    exact Nat.mod_self
  · intro x y
    constructor
    · intro hlt
      have hy0 : y ≠ 0 := by omega
      by_cases hx0 : x = 0
      · exact Or.inl ⟨hx0, hy0⟩
      · exact Or.inr ⟨hx0, hy0, Nat.mod_eq_of_lt hlt⟩
    · rintro (⟨rfl, hy0⟩ | ⟨_, hy0, hmod⟩)
      · exact Nat.pos_of_ne_zero hy0
      · have hlt := Nat.mod_lt x (Nat.pos_of_ne_zero hy0)
        change x % y = x at hmod
        rwa [hmod] at hlt
  · intro x y
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · simp only [hx0, false_or, true_and, ne_eq, not_false_eq_true]
      exact Nat.dvd_iff_mod_eq_zero

/-- Unnumbered Corollary: the complete first-order theory of `(ℕ, mod)` is
undecidable. -/
theorem corollary_mod_undecidable :
    (@remLanguage.completeTheory ℕ (remStructureOfOp Nat.mod)).IsUndecidable :=
  lemma_rem_undecidable Nat.mod natMod_isRemLike

/-! ### 3. Paper Examples and Sharpness Check -/

/-- Concrete remainder identities cited in `modundecidable.tex:100, 107–108`. -/
theorem natMod_paper_examples :
    5 % 2 = 1 ∧ 5 % 3 = 2 ∧ 6 % 3 = 0 ∧ 0 % 0 = 0 ∧ ∀ n : ℕ, n % 0 = n :=
  ⟨rfl, rfl, rfl, rfl, Nat.mod_zero⟩

/-- Sharpness check: defining `n # 0 := 0` instead of `n # 0 := n` violates condition (3) of
`IsRemLike` (at `x = 1, y = 0`), since `0 ∤ 1` while `op 1 0 = 0`. -/
theorem natMod_zero_choice_sharpness :
    ¬ IsRemLike (fun x y : ℕ ↦ if y = 0 then 0 else x % y) := by
  intro h
  have h3 := (h.2.2 1 0).mpr (Or.inr ⟨by decide, rfl⟩)
  exact absurd (zero_dvd_iff.mp h3) (by decide)

end Papers.arxiv_2506_03204
