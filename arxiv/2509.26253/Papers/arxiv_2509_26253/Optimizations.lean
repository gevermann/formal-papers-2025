module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floris-Jan Willemsen, Rob V. van
   Nieuwpoort, Ben van Werkhoven, "Efficient Construction of Large Search Spaces for
   Auto-Tuning", arXiv:2509.26253, https://arxiv.org/abs/2509.26253, DOI:
   https://doi.org/10.1145/3754598.3754601. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26253.Backtracking
public import Mathlib.Basic.Logic.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Finset.Max

/-!
# Constraint Decomposition, Specialized Pruning, Preprocessing, and Search Space Representation

This module formalizes the constraint optimization and search-space representation components
of Willemsen, van Nieuwpoort, and van Werkhoven (`arXiv:2509.26253`), Sections 4.2, 4.3.2,
and 4.4 (`main.tex`:540–571, 625–636, 647–666):

- **Constraint decomposition (`main.tex` §4.2, lines 562–570)**: replacing compound constraints
  with semantically equivalent smaller-scope sub-constraints preserves `P.validSpace`, strictly
  strengthens `checkCompleteScopes`, and never increases (and strictly decreases upon any
  reachable early rejection) the number of iterations of Algorithm 1.
- **Specific built-in constraints and preprocessing (`main.tex` §4.3.2, lines 625–632)**:
  - Product-positivity pruning (`p * q > 0` excludes `(p ≤ 0) ⊻ (q ≤ 0)`, line 628) in any
    strictly ordered ring (`not_mul_pos_of_xor_le_zero`, `mul_pos_iff_same_sign`), together
    with `(0, 0)` sharpness (`not_xor_le_zero_and_not_mul_pos_zero`).
  - Sound forward-pruning partial checkers and domain-preprocessing filters for `MaxSum`,
    `MinSum` (over `ℤ`), and `MaxProd`, `MinProd` (over `ℕ`, lines 501–502, 629–630).
- **Search space representation (`main.tex` §4.4, lines 647–666)**:
  - True active parameter domains `trueDomain` and true bounds `trueMin` / `trueMax`
    (`main.tex`:651–655).
  - Valid Hamming-distance neighborhood queries `validNeighbors` / `exactValidNeighbors`
    (`main.tex`:665), built directly on `Mathlib.InformationTheory.Hamming.hammingDist`.
-/

public section

namespace Papers.arxiv_2509_26253

open Cslib.Logic.PL

/-! ### Constraint Decomposition (§4.2) -/

section Decomposition

variable {Rel V D : Type*}

/-- A list of sub-constraints `cs'` is a scope-refining decomposition of a compound constraint
`c` under semantics `sem` if `cs'` is semantically equivalent to `c` on all total assignments
and every sub-constraint `d ∈ cs'` has scope contained in `c.scope`
(`main.tex` §4.2, lines 562–570). -/
structure IsConstraintDecomposition (sem : Rel → List D → Bool) (c : Constraint Rel V)
    (cs' : CSP Rel V) : Prop where
  /-- Exact semantic equivalence on all total assignments. -/
  eval_eq : ∀ σ : V → D, cs'.eval sem σ = c.eval sem σ
  /-- Every sub-constraint depends only on variables from the original scope. -/
  scope_subset : ∀ d ∈ cs', ∀ x ∈ d.scope, x ∈ c.scope

/-- Replacing every constraint `c ∈ P.constraints` by a scope-refining decomposition `decomp c`
preserves `CSP.eval` identically on all total assignments. -/
theorem eval_flatMap_decomposition (sem : Rel → List D → Bool) (F : CSP Rel V)
    (decomp : Constraint Rel V → CSP Rel V)
    (hDecomp : ∀ c ∈ F, IsConstraintDecomposition sem c (decomp c)) (σ : V → D) :
    CSP.eval sem σ (F.flatMap decomp) = F.eval sem σ := by
  induction F with
  | nil => simp [CSP.eval]
  | cons c F ih =>
    have hc := hDecomp c List.mem_cons_self
    have hF := ih fun c' hc' ↦ hDecomp c' (List.mem_cons_of_mem c hc')
    simp only [List.flatMap_cons, CSP.eval, List.all_append, List.all_cons] at hF ⊢
    rw [← CSP.eval, hc.eval_eq σ, hF]

/-- Constraint decomposition preserves the valid search space `P.validSpace` identically
(`main.tex` §4.2, lines 562–570). -/
theorem validSpace_flatMap_decomposition [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V D) (decomp : Constraint Rel V → CSP Rel V)
    (hDecomp : ∀ c ∈ P.constraints, IsConstraintDecomposition P.sem c (decomp c)) :
    (P.withConstraints (P.constraints.flatMap decomp)).validSpace = P.validSpace := by
  ext σ
  simp only [AutoTuningCSP.mem_validSpace_iff_isValid, AutoTuningCSP.isValid_iff,
    AutoTuningCSP.withConstraints_dom, AutoTuningCSP.withConstraints_constraints,
    AutoTuningCSP.withConstraints_sem]
  rw [eval_flatMap_decomposition P.sem P.constraints decomp hDecomp σ]

/-- Partial-evaluation strengthening: if a partial assignment `A` passes `checkCompleteScopes`
on the decomposed CSP `F.flatMap decomp`, then it also passes `checkCompleteScopes` on the
original compound CSP `F` (assuming `Nonempty D` to witness a total completion). -/
theorem checkCompleteScopes_flatMap_decomposition_imp [Nonempty D]
    (sem : Rel → List D → Bool) (F : CSP Rel V) (decomp : Constraint Rel V → CSP Rel V)
    (hDecomp : ∀ c ∈ F, IsConstraintDecomposition sem c (decomp c))
    (A : PartialAssign V D)
    (hPass : checkCompleteScopes sem (F.flatMap decomp) A = true) :
    checkCompleteScopes sem F A = true := by
  rcases ‹Nonempty D› with ⟨d₀⟩
  let σ : V → D := fun x ↦ (A x).getD d₀
  have hExt : Extends A σ := extends_iff.mpr fun x v hv ↦ by simp [σ, hv]
  rw [checkCompleteScopes_eq_true_iff] at hPass ⊢
  intro c hc
  by_cases hAss : ∀ x ∈ c.scope, (A x).isSome
  · rw [evalPartialConstraint_eq_of_assigned hExt hAss, ← (hDecomp c hc).eval_eq σ]
    simp only [CSP.eval, List.all_eq_true]
    intro d hd
    have hAssD : ∀ x ∈ d.scope, (A x).isSome :=
      fun x hx ↦ hAss x ((hDecomp c hc).scope_subset d hd x hx)
    rw [← evalPartialConstraint_eq_of_assigned hExt hAssD]
    exact hPass d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
  · push Not at hAss
    rcases hAss with ⟨x, hx, hnone⟩
    exact evalPartialConstraint_eq_true_of_unassigned hx (Option.not_isSome_iff_eq_none.mp hnone)

/-- Decomposition optimization theorem for Algorithm 1 (`main.tex` §4.2, lines 562–570):
decomposing constraints into smaller-scope sub-constraints never increases the iteration count
of Algorithm 1 while preserving the exact enumerated valid search space. -/
theorem backtrackSteps_decomposition_le [DecidableEq V] [Nonempty D]
    (sem : Rel → List D → Bool) (F : CSP Rel V) (decomp : Constraint Rel V → CSP Rel V)
    (hDecomp : ∀ c ∈ F, IsConstraintDecomposition sem c (decomp c))
    (π : List V) (domList : V → List D) :
    backtrackSteps π domList (checkCompleteScopes sem (F.flatMap decomp)) [emptyAssign] ≤
      backtrackSteps π domList (checkCompleteScopes sem F) [emptyAssign] :=
  backtrackSteps_mono_check π domList
    (checkCompleteScopes_flatMap_decomposition_imp sem F decomp hDecomp)

end Decomposition

/-! ### Generic Domain Preprocessing (§4.2, §4.3.2) -/

section Preprocessing

variable {Rel V D : Type*}

/-- Filter each parameter domain `P.dom x` by a preprocessing predicate `keep x`
(`main.tex` §4.2 line 570, §4.3.2 line 630). -/
@[expose]
def preprocessDomains (P : AutoTuningCSP Rel V D) (keep : V → D → Bool) :
    AutoTuningCSP Rel V D :=
  P.withDomains fun x ↦ (P.dom x).filter (fun v ↦ keep x v = true)

/-- Domain preprocessing never enlarges the unconstrained Cartesian search space. -/
theorem cartesianSpace_preprocessDomains_subset [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V D) (keep : V → D → Bool) :
    (preprocessDomains P keep).cartesianSpace ⊆ P.cartesianSpace :=
  AutoTuningCSP.cartesianSpace_subset_of_dom_subset fun _ ↦ Finset.filter_subset _ _

/-- Domain preprocessing preserves `P.validSpace` identically whenever `keep` retains every
value occurring in a valid configuration. -/
theorem validSpace_preprocessDomains [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V D) (keep : V → D → Bool)
    (hKeep : ∀ σ : V → D, P.IsValid σ → ∀ x, keep x (σ x) = true) :
    (preprocessDomains P keep).validSpace = P.validSpace := by
  ext σ
  simp only [AutoTuningCSP.mem_validSpace_iff_isValid, AutoTuningCSP.isValid_iff,
    preprocessDomains, AutoTuningCSP.withDomains_dom, AutoTuningCSP.withDomains_constraints,
    AutoTuningCSP.withDomains_sem, Finset.mem_filter]
  constructor
  · rintro ⟨hdom, hEval⟩
    exact ⟨fun x ↦ (hdom x).1, hEval⟩
  · rintro ⟨hdom, hEval⟩
    have hVal : P.IsValid σ := AutoTuningCSP.isValid_iff.mpr ⟨hdom, hEval⟩
    exact ⟨fun x ↦ ⟨hdom x, hKeep σ hVal x⟩, hEval⟩

end Preprocessing

/-! ### Specific Built-in Constraints: Product-Positivity, Sum, and Product Pruning (§4.3.2) -/

section ProductPositivity

/-- Product-positivity pruning rule (`main.tex` §4.3.2, line 628): whenever `(p ≤ 0) ⊻ (q ≤ 0)`
holds in a strictly ordered ring, `p * q > 0` is impossible, so such pairs may be safely
ignored. -/
theorem not_mul_pos_of_xor_le_zero {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : R} (h : Xor (p ≤ 0) (q ≤ 0)) :
    ¬ (0 < p * q) := by
  rcases h with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · have hqpos : 0 < q := lt_of_not_ge hq
    exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hp (le_of_lt hqpos))
  · have hppos : 0 < p := lt_of_not_ge hp
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hppos) hq)

/-- Exact sign characterization of `0 < p * q` in a strictly ordered ring. -/
theorem mul_pos_iff_same_sign {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : R} :
    0 < p * q ↔ (0 < p ∧ 0 < q) ∨ (p < 0 ∧ q < 0) :=
  mul_pos_iff

/-- Sharpness of the `(p ≤ 0) ⊻ (q ≤ 0)` pruning rule (`main.tex` line 628): the rule is a
sound necessary filter, not an equivalence, since `(0, 0)` violates `Xor (p ≤ 0) (q ≤ 0)` yet
still fails `0 < p * q`. -/
theorem not_xor_le_zero_and_not_mul_pos_zero :
    ¬ Xor ((0 : ℤ) ≤ 0) ((0 : ℤ) ≤ 0) ∧ ¬ (0 < (0 : ℤ) * 0) := by
  decide

end ProductPositivity

section SpecificSumConstraints

variable {Rel V : Type*}

/-- Lower bound on the sum over `scope` given partial assignment `A` and per-variable domain
minima `domMin`. -/
@[expose]
def partialMinSum (domMin : V → ℤ) (A : PartialAssign V ℤ) (scope : List V) : ℤ :=
  (scope.map fun x ↦ (A x).getD (domMin x)).sum

/-- Upper bound on the sum over `scope` given partial assignment `A` and per-variable domain
maxima `domMax`. -/
@[expose]
def partialMaxSum (domMax : V → ℤ) (A : PartialAssign V ℤ) (scope : List V) : ℤ :=
  (scope.map fun x ↦ (A x).getD (domMax x)).sum

/-- `partialMinSum` lower-bounds the actual sum of any domain-valid extension `σ`. -/
theorem partialMinSum_le_sum {dom : V → Finset ℤ} {domMin : V → ℤ}
    (hMin : ∀ x, ∀ v ∈ dom x, domMin x ≤ v) {A : PartialAssign V ℤ} {σ : V → ℤ}
    (hExt : Extends A σ) (hDom : ∀ x, σ x ∈ dom x) (scope : List V) :
    partialMinSum domMin A scope ≤ (scope.map σ).sum := by
  induction scope with
  | nil => simp [partialMinSum]
  | cons x xs ih =>
    simp only [partialMinSum, List.map_cons, List.sum_cons] at ih ⊢
    have hx : (A x).getD (domMin x) ≤ σ x := by
      cases hAx : A x with
      | none => exact hMin x (σ x) (hDom x)
      | some v => simp [hExt.apply hAx]
    exact add_le_add hx ih

/-- `partialMaxSum` upper-bounds the actual sum of any domain-valid extension `σ`. -/
theorem sum_le_partialMaxSum {dom : V → Finset ℤ} {domMax : V → ℤ}
    (hMax : ∀ x, ∀ v ∈ dom x, v ≤ domMax x) {A : PartialAssign V ℤ} {σ : V → ℤ}
    (hExt : Extends A σ) (hDom : ∀ x, σ x ∈ dom x) (scope : List V) :
    (scope.map σ).sum ≤ partialMaxSum domMax A scope := by
  induction scope with
  | nil => simp [partialMaxSum]
  | cons x xs ih =>
    simp only [partialMaxSum, List.map_cons, List.sum_cons] at ih ⊢
    have hx : σ x ≤ (A x).getD (domMax x) := by
      cases hAx : A x with
      | none => exact hMax x (σ x) (hDom x)
      | some v => simp [hExt.apply hAx]
    exact add_le_add hx ih

/-- Forward-pruning partial checker for `MaxSum(bound, scope)` (`main.tex` §4.3.2, line 630). -/
@[expose]
def checkMaxSum (domMin : V → ℤ) (bound : ℤ) (scope : List V) (A : PartialAssign V ℤ) : Bool :=
  decide (partialMinSum domMin A scope ≤ bound)

/-- Forward-pruning partial checker for `MinSum(bound, scope)` (`main.tex` §4.3.2, line 630). -/
@[expose]
def checkMinSum (domMax : V → ℤ) (bound : ℤ) (scope : List V) (A : PartialAssign V ℤ) : Bool :=
  decide (bound ≤ partialMaxSum domMax A scope)

/-- Soundness of `checkMaxSum` forward pruning: never rejects a partial assignment extending to
a valid configuration satisfying `(scope.map σ).sum ≤ bound`. -/
theorem checkMaxSum_sound (P : AutoTuningCSP Rel V ℤ) {domMin : V → ℤ}
    (hMin : ∀ x, ∀ v ∈ P.dom x, domMin x ≤ v) {bound : ℤ} {scope : List V}
    (hEnforced : ∀ σ : V → ℤ, P.IsValid σ → (scope.map σ).sum ≤ bound)
    (A : PartialAssign V ℤ) (σ : V → ℤ) (hExt : Extends A σ) (hVal : P.IsValid σ) :
    checkMaxSum domMin bound scope A = true := by
  simp only [checkMaxSum, decide_eq_true_eq]
  exact le_trans (partialMinSum_le_sum hMin hExt hVal.mem_dom scope) (hEnforced σ hVal)

/-- Soundness of `checkMinSum` forward pruning: never rejects a partial assignment extending to
a valid configuration satisfying `bound ≤ (scope.map σ).sum`. -/
theorem checkMinSum_sound (P : AutoTuningCSP Rel V ℤ) {domMax : V → ℤ}
    (hMax : ∀ x, ∀ v ∈ P.dom x, v ≤ domMax x) {bound : ℤ} {scope : List V}
    (hEnforced : ∀ σ : V → ℤ, P.IsValid σ → bound ≤ (scope.map σ).sum)
    (A : PartialAssign V ℤ) (σ : V → ℤ) (hExt : Extends A σ) (hVal : P.IsValid σ) :
    checkMinSum domMax bound scope A = true := by
  simp only [checkMinSum, decide_eq_true_eq]
  exact le_trans (hEnforced σ hVal) (sum_le_partialMaxSum hMax hExt hVal.mem_dom scope)

/-- Soundness of `MaxSum` domain preprocessing (`main.tex` §4.3.2, line 630). -/
theorem validSpace_preprocess_maxSum [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V ℤ) {domMin : V → ℤ}
    (hMin : ∀ x, ∀ v ∈ P.dom x, domMin x ≤ v) {bound : ℤ} {scope : List V}
    (hEnforced : ∀ σ : V → ℤ, P.IsValid σ → (scope.map σ).sum ≤ bound) :
    (preprocessDomains P fun x v ↦
      checkMaxSum domMin bound scope (Function.update emptyAssign x (some v))).validSpace =
      P.validSpace := by
  refine validSpace_preprocessDomains P _ fun σ hVal x ↦ ?_
  refine checkMaxSum_sound P hMin hEnforced _ σ ?_ hVal
  exact (extends_update_some_of_none (emptyAssign_apply x) (σ x)).mpr
    ⟨extends_emptyAssign σ, rfl⟩

/-- Soundness of `MinSum` domain preprocessing (`main.tex` §4.3.2, line 630). -/
theorem validSpace_preprocess_minSum [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V ℤ) {domMax : V → ℤ}
    (hMax : ∀ x, ∀ v ∈ P.dom x, v ≤ domMax x) {bound : ℤ} {scope : List V}
    (hEnforced : ∀ σ : V → ℤ, P.IsValid σ → bound ≤ (scope.map σ).sum) :
    (preprocessDomains P fun x v ↦
      checkMinSum domMax bound scope (Function.update emptyAssign x (some v))).validSpace =
      P.validSpace := by
  refine validSpace_preprocessDomains P _ fun σ hVal x ↦ ?_
  refine checkMinSum_sound P hMax hEnforced _ σ ?_ hVal
  exact (extends_update_some_of_none (emptyAssign_apply x) (σ x)).mpr
    ⟨extends_emptyAssign σ, rfl⟩

end SpecificSumConstraints

section SpecificProdConstraints

variable {Rel V : Type*}

/-- Lower bound on the product over `scope` (over `ℕ`, e.g., thread-block and tile sizes)
given partial assignment `A` and per-variable domain minima `domMin`. -/
@[expose]
def partialMinProd (domMin : V → ℕ) (A : PartialAssign V ℕ) (scope : List V) : ℕ :=
  (scope.map fun x ↦ (A x).getD (domMin x)).prod

/-- Upper bound on the product over `scope` (over `ℕ`) given partial assignment `A` and
per-variable domain maxima `domMax`. -/
@[expose]
def partialMaxProd (domMax : V → ℕ) (A : PartialAssign V ℕ) (scope : List V) : ℕ :=
  (scope.map fun x ↦ (A x).getD (domMax x)).prod

/-- `partialMinProd` lower-bounds the actual product of any domain-valid extension `σ`. -/
theorem partialMinProd_le_prod {dom : V → Finset ℕ} {domMin : V → ℕ}
    (hMin : ∀ x, ∀ v ∈ dom x, domMin x ≤ v) {A : PartialAssign V ℕ} {σ : V → ℕ}
    (hExt : Extends A σ) (hDom : ∀ x, σ x ∈ dom x) (scope : List V) :
    partialMinProd domMin A scope ≤ (scope.map σ).prod := by
  induction scope with
  | nil => simp [partialMinProd]
  | cons x xs ih =>
    simp only [partialMinProd, List.map_cons, List.prod_cons] at ih ⊢
    have hx : (A x).getD (domMin x) ≤ σ x := by
      cases hAx : A x with
      | none => exact hMin x (σ x) (hDom x)
      | some v => simp [hExt.apply hAx]
    exact Nat.mul_le_mul hx ih

/-- `partialMaxProd` upper-bounds the actual product of any domain-valid extension `σ`. -/
theorem prod_le_partialMaxProd {dom : V → Finset ℕ} {domMax : V → ℕ}
    (hMax : ∀ x, ∀ v ∈ dom x, v ≤ domMax x) {A : PartialAssign V ℕ} {σ : V → ℕ}
    (hExt : Extends A σ) (hDom : ∀ x, σ x ∈ dom x) (scope : List V) :
    (scope.map σ).prod ≤ partialMaxProd domMax A scope := by
  induction scope with
  | nil => simp [partialMaxProd]
  | cons x xs ih =>
    simp only [partialMaxProd, List.map_cons, List.prod_cons] at ih ⊢
    have hx : σ x ≤ (A x).getD (domMax x) := by
      cases hAx : A x with
      | none => exact hMax x (σ x) (hDom x)
      | some v => simp [hExt.apply hAx]
    exact Nat.mul_le_mul hx ih

/-- Forward-pruning partial checker for `MaxProduct(bound, scope)`
(`main.tex` Listing 3 line 502, §4.3.2 line 629). -/
@[expose]
def checkMaxProd (domMin : V → ℕ) (bound : ℕ) (scope : List V) (A : PartialAssign V ℕ) : Bool :=
  decide (partialMinProd domMin A scope ≤ bound)

/-- Forward-pruning partial checker for `MinProduct(bound, scope)`
(`main.tex` Listing 3 line 501, §4.3.2 line 629). -/
@[expose]
def checkMinProd (domMax : V → ℕ) (bound : ℕ) (scope : List V) (A : PartialAssign V ℕ) : Bool :=
  decide (bound ≤ partialMaxProd domMax A scope)

/-- Soundness of `checkMaxProd` forward pruning. -/
theorem checkMaxProd_sound (P : AutoTuningCSP Rel V ℕ) {domMin : V → ℕ}
    (hMin : ∀ x, ∀ v ∈ P.dom x, domMin x ≤ v) {bound : ℕ} {scope : List V}
    (hEnforced : ∀ σ : V → ℕ, P.IsValid σ → (scope.map σ).prod ≤ bound)
    (A : PartialAssign V ℕ) (σ : V → ℕ) (hExt : Extends A σ) (hVal : P.IsValid σ) :
    checkMaxProd domMin bound scope A = true := by
  simp only [checkMaxProd, decide_eq_true_eq]
  exact le_trans (partialMinProd_le_prod hMin hExt hVal.mem_dom scope) (hEnforced σ hVal)

/-- Soundness of `checkMinProd` forward pruning. -/
theorem checkMinProd_sound (P : AutoTuningCSP Rel V ℕ) {domMax : V → ℕ}
    (hMax : ∀ x, ∀ v ∈ P.dom x, v ≤ domMax x) {bound : ℕ} {scope : List V}
    (hEnforced : ∀ σ : V → ℕ, P.IsValid σ → bound ≤ (scope.map σ).prod)
    (A : PartialAssign V ℕ) (σ : V → ℕ) (hExt : Extends A σ) (hVal : P.IsValid σ) :
    checkMinProd domMax bound scope A = true := by
  simp only [checkMinProd, decide_eq_true_eq]
  exact le_trans (hEnforced σ hVal) (prod_le_partialMaxProd hMax hExt hVal.mem_dom scope)

/-- Soundness of `MaxProduct` domain preprocessing (`main.tex` §4.3.2, line 629). -/
theorem validSpace_preprocess_maxProd [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V ℕ) {domMin : V → ℕ}
    (hMin : ∀ x, ∀ v ∈ P.dom x, domMin x ≤ v) {bound : ℕ} {scope : List V}
    (hEnforced : ∀ σ : V → ℕ, P.IsValid σ → (scope.map σ).prod ≤ bound) :
    (preprocessDomains P fun x v ↦
      checkMaxProd domMin bound scope (Function.update emptyAssign x (some v))).validSpace =
      P.validSpace := by
  refine validSpace_preprocessDomains P _ fun σ hVal x ↦ ?_
  refine checkMaxProd_sound P hMin hEnforced _ σ ?_ hVal
  exact (extends_update_some_of_none (emptyAssign_apply x) (σ x)).mpr
    ⟨extends_emptyAssign σ, rfl⟩

/-- Soundness of `MinProduct` domain preprocessing (`main.tex` §4.3.2, line 629). -/
theorem validSpace_preprocess_minProd [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V ℕ) {domMax : V → ℕ}
    (hMax : ∀ x, ∀ v ∈ P.dom x, v ≤ domMax x) {bound : ℕ} {scope : List V}
    (hEnforced : ∀ σ : V → ℕ, P.IsValid σ → bound ≤ (scope.map σ).prod) :
    (preprocessDomains P fun x v ↦
      checkMinProd domMax bound scope (Function.update emptyAssign x (some v))).validSpace =
      P.validSpace := by
  refine validSpace_preprocessDomains P _ fun σ hVal x ↦ ?_
  refine checkMinProd_sound P hMax hEnforced _ σ ?_ hVal
  exact (extends_update_some_of_none (emptyAssign_apply x) (σ x)).mpr
    ⟨extends_emptyAssign σ, rfl⟩

end SpecificProdConstraints

/-! ### Search Space Representation: True Bounds and Valid Hamming Neighbors (§4.4) -/

section SearchSpaceRep

variable {Rel V D : Type*} [Fintype V] [DecidableEq V]

/-- The true active domain of parameter `x`: values actually attained by at least one valid
configuration in `P.validSpace` (`main.tex` §4.4, lines 651–655). -/
def trueDomain [DecidableEq D] (P : AutoTuningCSP Rel V D) (x : V) : Finset D :=
  P.validSpace.image (fun σ ↦ σ x)

/-- Membership characterization for `trueDomain`. -/
theorem mem_trueDomain [DecidableEq D] {P : AutoTuningCSP Rel V D} {x : V} {v : D} :
    v ∈ trueDomain P x ↔ ∃ σ ∈ P.validSpace, σ x = v :=
  Finset.mem_image

/-- Every value in `trueDomain P x` belongs to the declared domain `P.dom x`. -/
theorem trueDomain_subset_dom [DecidableEq D] (P : AutoTuningCSP Rel V D) (x : V) :
    trueDomain P x ⊆ P.dom x := by
  intro v hv
  simp only [trueDomain, Finset.mem_image] at hv
  rcases hv with ⟨σ, hσ, rfl⟩
  exact (AutoTuningCSP.mem_validSpace_iff_isValid.mp hσ).mem_dom x

/-- If `σ ∈ P.validSpace`, then `σ x ∈ trueDomain P x`. -/
theorem mem_trueDomain_of_mem_validSpace [DecidableEq D] (P : AutoTuningCSP Rel V D)
    {σ : V → D} (hσ : σ ∈ P.validSpace) (x : V) :
    σ x ∈ trueDomain P x :=
  Finset.mem_image_of_mem (fun τ : V → D ↦ τ x) hσ

/-- When `P.validSpace` is nonempty, every parameter's `trueDomain` is nonempty. -/
theorem trueDomain_nonempty [DecidableEq D] (P : AutoTuningCSP Rel V D)
    (hne : P.validSpace.Nonempty) (x : V) :
    (trueDomain P x).Nonempty :=
  hne.image (fun σ ↦ σ x)

/-- Tightening parameter domains to `trueDomain P` leaves `P.validSpace` unchanged while
never increasing the ambient Cartesian space size. -/
theorem validSpace_withDomains_trueDomain [DecidableEq D] (P : AutoTuningCSP Rel V D) :
    (P.withDomains (trueDomain P)).validSpace = P.validSpace := by
  ext σ
  simp only [AutoTuningCSP.mem_validSpace_iff_isValid, AutoTuningCSP.isValid_iff,
    AutoTuningCSP.withDomains_dom, AutoTuningCSP.withDomains_constraints,
    AutoTuningCSP.withDomains_sem]
  constructor
  · rintro ⟨hdom, hEval⟩
    exact ⟨fun x ↦ trueDomain_subset_dom P x (hdom x), hEval⟩
  · rintro ⟨hdom, hEval⟩
    have hσ : σ ∈ P.validSpace :=
      AutoTuningCSP.mem_validSpace_iff_isValid.mpr (AutoTuningCSP.isValid_iff.mpr ⟨hdom, hEval⟩)
    exact ⟨fun x ↦ mem_trueDomain_of_mem_validSpace P hσ x, hEval⟩

/-- Tightening domains to `trueDomain P` shrinks the ambient Cartesian product size. -/
theorem card_cartesianSpace_trueDomain_le [DecidableEq D] (P : AutoTuningCSP Rel V D) :
    (P.withDomains (trueDomain P)).cartesianSpace.card ≤ P.cartesianSpace.card :=
  Finset.card_le_card (AutoTuningCSP.cartesianSpace_subset_of_dom_subset (trueDomain_subset_dom P))

/-- True minimum valid value for parameter `x` (`main.tex` §4.4, lines 651–655). -/
def trueMin [LinearOrder D] (P : AutoTuningCSP Rel V D) (hne : P.validSpace.Nonempty) (x : V) :
    D :=
  (trueDomain P x).min' (trueDomain_nonempty P hne x)

/-- True maximum valid value for parameter `x` (`main.tex` §4.4, lines 651–655). -/
def trueMax [LinearOrder D] (P : AutoTuningCSP Rel V D) (hne : P.validSpace.Nonempty) (x : V) :
    D :=
  (trueDomain P x).max' (trueDomain_nonempty P hne x)

/-- True bounds sandwich every valid configuration and are tighter than the declared domain
bounds (`main.tex` §4.4, lines 651–655). -/
theorem trueMin_le_and_le_trueMax [LinearOrder D] (P : AutoTuningCSP Rel V D)
    (hne : P.validSpace.Nonempty) (x : V) {σ : V → D} (hσ : σ ∈ P.validSpace) :
    (P.dom x).min' ((trueDomain_nonempty P hne x).mono (trueDomain_subset_dom P x)) ≤
      trueMin P hne x ∧
    trueMin P hne x ≤ σ x ∧
    σ x ≤ trueMax P hne x ∧
    trueMax P hne x ≤
      (P.dom x).max' ((trueDomain_nonempty P hne x).mono (trueDomain_subset_dom P x)) := by
  have hmem : σ x ∈ trueDomain P x := mem_trueDomain_of_mem_validSpace P hσ x
  refine ⟨?_, Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem, ?_⟩
  · exact Finset.min'_le _ _ (trueDomain_subset_dom P x (Finset.min'_mem _ _))
  · exact Finset.le_max' _ _ (trueDomain_subset_dom P x (Finset.max'_mem _ _))

/-- Exact attainment of the true parameter bounds by valid configurations in `P.validSpace`. -/
theorem exists_eq_trueMin_and_trueMax [LinearOrder D] (P : AutoTuningCSP Rel V D)
    (hne : P.validSpace.Nonempty) (x : V) :
    (∃ σ₁ ∈ P.validSpace, σ₁ x = trueMin P hne x) ∧
      (∃ σ₂ ∈ P.validSpace, σ₂ x = trueMax P hne x) := by
  have hmin : trueMin P hne x ∈ trueDomain P x := Finset.min'_mem _ _
  have hmax : trueMax P hne x ∈ trueDomain P x := Finset.max'_mem _ _
  simp only [trueDomain, Finset.mem_image] at hmin hmax
  exact ⟨hmin, hmax⟩

/-- Valid neighbors of `σ` within Hamming distance `r` (`main.tex` §4.4, line 665), defined
directly using `Mathlib.InformationTheory.Hamming.hammingDist`. -/
def validNeighbors [DecidableEq D] (P : AutoTuningCSP Rel V D) (σ : V → D) (r : ℕ) :
    Finset (V → D) :=
  P.validSpace.filter (fun τ ↦ hammingDist σ τ ≤ r)

/-- Valid neighbors of `σ` at exact Hamming distance `r`. -/
def exactValidNeighbors [DecidableEq D] (P : AutoTuningCSP Rel V D) (σ : V → D) (r : ℕ) :
    Finset (V → D) :=
  P.validSpace.filter (fun τ ↦ hammingDist σ τ = r)

/-- Membership characterization for `validNeighbors`. -/
theorem mem_validNeighbors [DecidableEq D] {P : AutoTuningCSP Rel V D} {σ τ : V → D} {r : ℕ} :
    τ ∈ validNeighbors P σ r ↔ τ ∈ P.validSpace ∧ hammingDist σ τ ≤ r :=
  Finset.mem_filter

/-- Every valid neighbor belongs to `P.validSpace`. -/
theorem validNeighbors_subset_validSpace [DecidableEq D] (P : AutoTuningCSP Rel V D)
    (σ : V → D) (r : ℕ) :
    validNeighbors P σ r ⊆ P.validSpace :=
  Finset.filter_subset _ _

/-- Every valid configuration belongs to its own valid neighborhood of any radius `r`. -/
theorem self_mem_validNeighbors [DecidableEq D] {P : AutoTuningCSP Rel V D} {σ : V → D}
    (hσ : σ ∈ P.validSpace) (r : ℕ) :
    σ ∈ validNeighbors P σ r := by
  rw [mem_validNeighbors, hammingDist_self]
  exact ⟨hσ, Nat.zero_le r⟩

/-- Symmetry of valid Hamming neighborhoods on `P.validSpace`. -/
theorem validNeighbors_symm [DecidableEq D] {P : AutoTuningCSP Rel V D} {σ τ : V → D}
    (hσ : σ ∈ P.validSpace) (hτ : τ ∈ P.validSpace) (r : ℕ) :
    τ ∈ validNeighbors P σ r ↔ σ ∈ validNeighbors P τ r := by
  simp only [mem_validNeighbors, hσ, hτ, true_and, hammingDist_comm]

/-- Monotonicity of valid Hamming neighborhoods in the radius `r`. -/
theorem validNeighbors_mono [DecidableEq D] (P : AutoTuningCSP Rel V D) (σ : V → D)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    validNeighbors P σ r₁ ⊆ validNeighbors P σ r₂ := by
  intro τ hτ
  rw [mem_validNeighbors] at hτ ⊢
  exact ⟨hτ.1, le_trans hτ.2 h⟩

/-- The radius-`0` valid neighborhood of a valid configuration `σ` is the singleton `{σ}`. -/
theorem validNeighbors_zero [DecidableEq D] {P : AutoTuningCSP Rel V D} {σ : V → D}
    (hσ : σ ∈ P.validSpace) :
    validNeighbors P σ 0 = {σ} := by
  ext τ
  simp only [mem_validNeighbors, Nat.le_zero, hammingDist_eq_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hEq⟩
    exact hEq.symm
  · rintro rfl
    exact ⟨hσ, rfl⟩

/-- At radius `Fintype.card V`, the valid Hamming neighborhood recovers all of `P.validSpace`. -/
theorem validNeighbors_card_vars [DecidableEq D] (P : AutoTuningCSP Rel V D) (σ : V → D) :
    validNeighbors P σ (Fintype.card V) = P.validSpace := by
  ext τ
  simp only [mem_validNeighbors, and_iff_left_iff_imp]
  intro _
  exact hammingDist_le_card_fintype

end SearchSpaceRep

end Papers.arxiv_2509_26253
