module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.BLPAffine
public import Papers.arxiv_2509_26248.LayeredHardness
public import Papers.arxiv_2509_26248.PositivePTF
public import Papers.arxiv_2509_26248.PTFHardness
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Dichotomy for Boolean PCSPs with Positive PTF Polymorphisms

This module assembles the main complexity dichotomy (**Theorem 1.20** and **Theorem 1.20
Extended**, `s.introduction.tex:265-267`, `s.positive_polynomials.tex:37-44`) from:

* `proposition_regularity_gives_thresholds` (**Proposition 3.4**) +
  `theorem_blpAffine_symmetric_polyTime` (**Theorem 1.16**), yielding tractability
  (`PCSP T ∈ PromiseP`) in the regular regime; and
* `proposition_irregularity_layeredChoice` (**Proposition 3.9**) + `pcsp_mem_promiseNP` +
  `theorem_layeredChoice_npHard` (**Theorem 1.11**), yielding NP-completeness
  (`PCSP T ∈ PromiseNP ∧ PromiseProblem.NPHard ... (PCSP T)`) in the irregular regime.

It also formalizes the `k = 0` degree case (`theorem_positivePTF_dichotomy_zero`), documents the
`k = 0` boundary behavior of `RegularityCondition 0` (`not_regularityCondition_zero` and the
non-degenerate `k = 0` template `constFalseTemplate`), verifies **Examples 1.1 & 1.2** (`3-SAT`
and `3-COLORING`), and supplies unconditional non-degenerate joint-hypothesis non-vacuity
witnesses for both the tractable and NP-complete branches (`orClonedTemplate` and
`threeSATTemplate`).

## Main results

* `theorem_positivePTF_dichotomy_extended`: **Theorem 1.20 Extended** (`1 ≤ k`).
* `theorem_positivePTF_dichotomy_zero`: `k = 0` tractability case of **Theorem 1.20**.
* `theorem_positivePTF_dichotomy`: **Theorem 1.20** (for all `k : ℕ`).
* `not_regularityCondition_zero`: witness that `RegularityCondition 0 M` fails for every minion.
* `example_3sat_hom_iff`, `example_3coloring_hom_iff`: **Examples 1.1 & 1.2**.
* `witness_tractable_positivePTF`, `witness_npComplete_positivePTF`: joint-hypothesis
  non-vacuity witnesses on non-degenerate Boolean PCSP templates.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Theorem 1.20 & Theorem 1.20 Extended -/

/-- **Theorem 1.20 Extended** (`theorem:dichotomy_for_positive_ptfs_extended`,
`s.positive_polynomials.tex:37-44`, for `k ≥ 1`): if `(A, B)` is a finite-signature Boolean PCSP
template with `Pol(A, B) ⊆ PTF_k^+` (`k ≥ 1`), then either `Pol(A, B)` satisfies the
`k`-regularity condition and `PCSP(A, B) ∈ PromiseP`, or `Pol(A, B)` does not satisfy the
`k`-regularity condition and `PCSP(A, B)` is `PromiseNP`-complete. -/
theorem theorem_positivePTF_dichotomy_extended {Rel : Type} {arity : Rel → ℕ} [Finite Rel]
    (T : PCSPTemplate Rel arity Bool Bool) (encRel : Rel ↪ List Bool)
    {k : ℕ} (hk : 1 ≤ k)
    (hPTF : ∀ n f, f ∈ (Pol T.left T.right).ops n → IsPositivePTF k f) :
    (RegularityCondition k (Pol T.left T.right) ∧
      PCSP T ∈ PromiseP (encCSP encRel encNat)) ∨
    (¬ RegularityCondition k (Pol T.left T.right) ∧
      PCSP T ∈ PromiseNP (encCSP encRel encNat) ∧
      PromiseProblem.NPHard (encCSP encRel encNat) (PCSP T)) := by
  by_cases hreg : RegularityCondition k (Pol T.left T.right)
  · left
    refine ⟨hreg, theorem_blpAffine_symmetric_polyTime encRel T fun L₀ ↦ ?_⟩
    obtain ⟨L, f, hL, hf, hthr⟩ := proposition_regularity_gives_thresholds hk hPTF hreg L₀
    exact ⟨L, hL, f, hf, hthr.isSymmetric⟩
  · right
    exact ⟨hreg, pcsp_mem_promiseNP T encRel,
      theorem_layeredChoice_npHard T encRel
        (proposition_irregularity_layeredChoice hk hPTF hreg)⟩

/-- Degree-`0` case of **Theorem 1.20**: if `Pol(A, B) ⊆ PTF_0^+`, then every polymorphism is
constant (hence symmetric), so `PCSP(A, B) ∈ PromiseP`. -/
theorem theorem_positivePTF_dichotomy_zero {Rel : Type} {arity : Rel → ℕ} [Finite Rel]
    (T : PCSPTemplate Rel arity Bool Bool) (encRel : Rel ↪ List Bool)
    (hPTF : ∀ n f, f ∈ (Pol T.left T.right).ops n → IsPositivePTF 0 f) :
    PCSP T ∈ PromiseP (encCSP encRel encNat) := by
  refine theorem_blpAffine_symmetric_polyTime encRel T fun L₀ ↦ ?_
  let L : ℕ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  obtain ⟨f₁, hf₁⟩ := minion_isNonempty_iff.1 T.pol_isNonempty
  let f : (Fin L → Bool) → Bool := minor f₁ (fun _ : Fin 1 ↦ ⟨0, hL_pos⟩)
  have hfM : f ∈ (Pol T.left T.right).ops L :=
    (Pol T.left T.right).minor_closed Nat.zero_lt_one hL_pos _ hf₁
  obtain ⟨Q, t, hub, _, hdeg, _, hfeq⟩ := isPositivePTF_iff.1 (hPTF L f hfM)
  have hQ0 : ∀ x : Fin L → Bool, polyEval Q x = 0 := fun x ↦ by
    rw [polyEval_eq_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : S = ∅
    · subst hS; rw [isUnbiased_iff.1 hub, zero_mul]
    · rw [polyDegreeLE_iff.1 hdeg S (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)),
        zero_mul]
  refine ⟨L, le_max_left _ _, f, hfM, isSymmetricFun_iff.2 fun σ x ↦ ?_⟩
  rw [hfeq, polyThreshold_apply, polyThreshold_apply, hQ0, hQ0]

/-- **Theorem 1.20** (`theorem:dichotomy_for_positive_polynomials`, `s.introduction.tex:265-267`):
if `(A, B)` is a finite-signature Boolean PCSP template whose polymorphism minion consists of
positive polynomial threshold functions of bounded degree `k`, then `PCSP(A, B)` is either in
`PromiseP` or `PromiseNP`-complete. -/
theorem theorem_positivePTF_dichotomy {Rel : Type} {arity : Rel → ℕ} [Finite Rel]
    (T : PCSPTemplate Rel arity Bool Bool) (encRel : Rel ↪ List Bool)
    {k : ℕ} (hPTF : ∀ n f, f ∈ (Pol T.left T.right).ops n → IsPositivePTF k f) :
    PCSP T ∈ PromiseP (encCSP encRel encNat) ∨
    (PCSP T ∈ PromiseNP (encCSP encRel encNat) ∧
      PromiseProblem.NPHard (encCSP encRel encNat) (PCSP T)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl (theorem_positivePTF_dichotomy_zero T encRel hPTF)
  · rcases theorem_positivePTF_dichotomy_extended T encRel hk hPTF with
      ⟨_, hP⟩ | ⟨_, hNP, hHard⟩
    · exact Or.inl hP
    · exact Or.inr ⟨hNP, hHard⟩

/-- Witness for `## Formalization Notes` on Theorem 1.20 Extended (`k = 0`): no unbiased
degree-`0` polynomial is normalized (`∑ S, Q S = 0 ≠ 1`), so `RegularityCondition 0 M` fails for
every Boolean minion `M`. -/
theorem not_regularityCondition_zero (M : Minion Bool Bool) : ¬ RegularityCondition 0 M := by
  intro hreg
  obtain ⟨n, Q, t, _, hrep, _, _⟩ := regularityCondition_iff.1 hreg 1 one_pos
  obtain ⟨hub, _, hnorm, hdeg, _, _⟩ := isNormalizedPosRep_iff.1 hrep
  have hsum0 : ∑ S : Finset (Fin n), Q S = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : S = ∅
    · subst hS; exact isUnbiased_iff.1 hub
    · exact polyDegreeLE_iff.1 hdeg S (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS))
  have hsum1 : ∑ S : Finset (Fin n), Q S = 1 := isNormalized_iff.1 hnorm
  linarith

/-! ### Examples 1.1 & 1.2 (`3-SAT`, `3-COLORING`, and Approximate Graph Coloring) -/

/-- **Example 1.1** (`example:3-SAT`, `s.introduction.tex:21-23`): a `ThreeSATRel` instance maps
homomorphically to `threeSATStructure` iff it is well-formed and admits a Boolean assignment
satisfying every clause and every disequality constraint. -/
theorem example_3sat_hom_iff (F : CSP ThreeSATRel ℕ) :
    (F.WellFormed threeSATArity ∧ CSPHasHom threeSATStructure F) ↔
      F.WellFormed threeSATArity ∧
      ∃ φ : ℕ → Bool, ∀ c ∈ F, match c.rel with
        | .clause => c.scope.length = 3 →
            φ (c.scope.getD 0 0) = true ∨ φ (c.scope.getD 1 0) = true ∨
              φ (c.scope.getD 2 0) = true
        | .neq => c.scope.length = 2 → φ (c.scope.getD 0 0) ≠ φ (c.scope.getD 1 0) := by
  rw [cspHasHom_iff]
  refine and_congr_right fun _ ↦ exists_congr fun φ ↦ forall₂_congr fun c _ ↦ ?_
  cases hr : c.rel
  · simp only [threeSATArity_clause, threeSATStructure_rel_clause]
    constructor
    · intro h hlen
      rw [List.getD_eq_getElem _ 0 (by omega : 0 < c.scope.length),
        List.getD_eq_getElem _ 0 (by omega : 1 < c.scope.length),
        List.getD_eq_getElem _ 0 (by omega : 2 < c.scope.length)]
      exact h hlen
    · intro h hlen
      have h3 := h hlen
      rw [List.getD_eq_getElem _ 0 (by omega : 0 < c.scope.length),
        List.getD_eq_getElem _ 0 (by omega : 1 < c.scope.length),
        List.getD_eq_getElem _ 0 (by omega : 2 < c.scope.length)] at h3
      exact h3
  · simp only [threeSATArity_neq, threeSATStructure_rel_neq]
    constructor
    · intro h hlen
      rw [List.getD_eq_getElem _ 0 (by omega : 0 < c.scope.length),
        List.getD_eq_getElem _ 0 (by omega : 1 < c.scope.length)]
      exact h hlen
    · intro h hlen
      have h2 := h hlen
      rw [List.getD_eq_getElem _ 0 (by omega : 0 < c.scope.length),
        List.getD_eq_getElem _ 0 (by omega : 1 < c.scope.length)] at h2
      exact h2

/-- **Example 1.2** (`example:3-colouring`, `s.introduction.tex:25-27`): a binary-relation CSP
instance maps homomorphically to `completeGraphStructure 3` iff it is well-formed and admits a
proper 3-coloring assigning distinct colors in `Fin 3` to every edge. -/
theorem example_3coloring_hom_iff (F : CSP Unit ℕ) :
    (F.WellFormed (fun _ ↦ 2) ∧ CSPHasHom (completeGraphStructure 3) F) ↔
      F.WellFormed (fun _ ↦ 2) ∧
      ∃ φ : ℕ → Fin 3, ∀ c ∈ F, c.scope.length = 2 →
        φ (c.scope.getD 0 0) ≠ φ (c.scope.getD 1 0) := by
  rw [cspHasHom_iff]
  refine and_congr_right fun _ ↦ exists_congr fun φ ↦ forall₂_congr fun c _ ↦ ?_
  simp only [completeGraphStructure_rel]
  constructor
  · intro h hlen
    rw [List.getD_eq_getElem _ 0 (by omega : 0 < c.scope.length),
      List.getD_eq_getElem _ 0 (by omega : 1 < c.scope.length)]
    exact h hlen
  · intro h hlen
    have h2 := h hlen
    rw [List.getD_eq_getElem _ 0 (by omega : 0 < c.scope.length),
      List.getD_eq_getElem _ 0 (by omega : 1 < c.scope.length)] at h2
    exact h2

/-- Witness for Example 1.2: a triangle `K_3` is 3-colorable, while `K_4` is not 3-colorable. -/
theorem example_3coloring_instances :
    let T3 : PCSPTemplate Unit (fun _ ↦ 2) (Fin 3) (Fin 3) :=
      ⟨completeGraphStructure 3, completeGraphStructure 3, ⟨⟨id, fun _ _ h ↦ h⟩⟩⟩
    ([⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 2]⟩] ∈ (PCSP T3).yes) ∧
    ([⟨(), [0, 1]⟩, ⟨(), [0, 2]⟩, ⟨(), [0, 3]⟩,
      ⟨(), [1, 2]⟩, ⟨(), [1, 3]⟩, ⟨(), [2, 3]⟩] ∈ (PCSP T3).no) := by
  dsimp only
  constructor
  · rw [mem_pcsp_yes_iff]
    refine (example_3coloring_hom_iff _).2 ⟨?_, fun v ↦ ⟨v % 3, Nat.mod_lt v (by norm_num)⟩, ?_⟩
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
    · intro c hc _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
  · rw [mem_pcsp_no_iff]
    right
    intro hhom
    have hwf : CSP.WellFormed (fun _ ↦ 2)
        ([⟨(), [0, 1]⟩, ⟨(), [0, 2]⟩, ⟨(), [0, 3]⟩,
          ⟨(), [1, 2]⟩, ⟨(), [1, 3]⟩, ⟨(), [2, 3]⟩] : CSP Unit ℕ) := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨_, φ, hφ⟩ := (example_3coloring_hom_iff _).1 ⟨hwf, hhom⟩
    have h01 : φ 0 ≠ φ 1 := hφ ⟨(), [0, 1]⟩ (by simp) rfl
    have h02 : φ 0 ≠ φ 2 := hφ ⟨(), [0, 2]⟩ (by simp) rfl
    have h03 : φ 0 ≠ φ 3 := hφ ⟨(), [0, 3]⟩ (by simp) rfl
    have h12 : φ 1 ≠ φ 2 := hφ ⟨(), [1, 2]⟩ (by simp) rfl
    have h13 : φ 1 ≠ φ 3 := hφ ⟨(), [1, 3]⟩ (by simp) rfl
    have h23 : φ 2 ≠ φ 3 := hφ ⟨(), [2, 3]⟩ (by simp) rfl
    have hinj : Function.Injective (fun i : Fin 4 ↦ φ i.1) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard

/-! ### Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- A non-degenerate degree-`0` Boolean PCSP template (`left` has unary `{false, true}` and `∅`;
`right` has unary `{false}` and `∅`), whose polymorphisms are precisely the constant-`false`
functions (`IsPositivePTF 0`). -/
def constFalseTemplate : PCSPTemplate Bool (fun _ ↦ 1) Bool Bool where
  left := ⟨fun r ↦ if r then ∅ else Set.univ⟩
  right := ⟨fun r ↦ if r then ∅ else {t : Fin 1 → Bool | t 0 = false}⟩
  hom := ⟨⟨fun _ ↦ false, fun r t ht ↦ by cases r <;> simp at ht ⊢⟩⟩

/-- Every polymorphism of `constFalseTemplate` is constant `false`, hence in `PTF_0^+`. -/
theorem constFalseTemplate_pol_positivePTF_zero (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hf : f ∈ (Pol constFalseTemplate.left constFalseTemplate.right).ops n) :
    IsPositivePTF 0 f := by
  have hpol := isRelPolymorphism_iff.1 (mem_pol_iff.1 hf).2
  have hf0 : ∀ x : Fin n → Bool, f x = false := fun x ↦ by
    have h := hpol false (fun j _ ↦ x j) (fun _ ↦ trivial)
    simpa [constFalseTemplate] using h
  refine isPositivePTF_iff.2 ⟨fun _ ↦ 0, 1, isUnbiased_iff.2 rfl,
    isPositivePoly_iff.2 fun _ _ ↦ le_rfl, polyDegreeLE_iff.2 fun _ _ ↦ rfl, by norm_num, ?_⟩
  funext x
  rw [hf0 x, polyThreshold_apply, polyEval_eq_sum]
  simp

/-- `constFalseTemplate` has both `yes` and `no` instances, belongs to `PromiseP`, and fails
`RegularityCondition 0` (witnessing the `k = 0` boundary note for Theorem 1.20 Extended). -/
theorem constFalseTemplate_witness :
    ([⟨false, [0]⟩] ∈ (PCSP constFalseTemplate).yes) ∧
    ([⟨true, [0]⟩] ∈ (PCSP constFalseTemplate).no) ∧
    PCSP constFalseTemplate ∈ PromiseP (encCSP encBool encNat) ∧
    ¬ RegularityCondition 0 (Pol constFalseTemplate.left constFalseTemplate.right) := by
  refine ⟨?_, ?_,
    theorem_positivePTF_dichotomy_zero constFalseTemplate encBool
      constFalseTemplate_pol_positivePTF_zero,
    not_regularityCondition_zero _⟩
  · rw [mem_pcsp_yes_iff, cspHasHom_iff]
    refine ⟨fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; rfl,
      fun _ ↦ false, fun c hc _ ↦ ?_⟩
    simp only [List.mem_singleton] at hc; subst hc; trivial
  · rw [mem_pcsp_no_iff]
    right
    rw [cspHasHom_iff]
    rintro ⟨φ, hφ⟩
    exact hφ ⟨true, [0]⟩ (List.mem_singleton_self _) rfl

/-- Signature for the monotone disjunction clone template (`rel 0` = ternary `a || b = c`,
`rel 1` = unary `{false}`, `rel 2` = unary `{true}`). -/
@[expose] def orClonedArity (r : Fin 3) : ℕ :=
  match r.1 with
  | 0 => 3
  | _ => 1

/-- Boolean relational structure `(Bool; {(a, b, c) | a || b = c}, {false}, {true})`, whose
polymorphism clone consists precisely of all nonempty disjunctions `OR_S` (`S ⊆ Fin n`, `S ≠ ∅`),
a non-degenerate regular `PTF_1^+` minion. -/
def orClonedStructure : RelStructure (Fin 3) orClonedArity Bool where
  rel
    | ⟨0, _⟩ => {t : Fin 3 → Bool | (t 0 || t 1) = t 2}
    | ⟨1, _⟩ => {t : Fin 1 → Bool | t 0 = false}
    | ⟨2, _⟩ => {t : Fin 1 → Bool | t 0 = true}

/-- PCSP template `(orClonedStructure, orClonedStructure)`. -/
def orClonedTemplate : PCSPTemplate (Fin 3) orClonedArity Bool Bool where
  left := orClonedStructure
  right := orClonedStructure
  hom := ⟨⟨id, fun _ _ h ↦ h⟩⟩

private theorem orClonedTemplate_pol_eq_or {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : f ∈ (Pol orClonedTemplate.left orClonedTemplate.right).ops n) :
    ∃ S : Finset (Fin n), S.Nonempty ∧
      ∀ x : Fin n → Bool, f x = decide (∃ i ∈ S, x i = true) := by
  have hpol := isRelPolymorphism_iff.1 (mem_pol_iff.1 hf).2
  have hf_false : f (fun _ ↦ false) = false :=
    hpol 1 (fun _ _ ↦ false) (fun _ ↦ rfl)
  have hf_true : f (fun _ ↦ true) = true :=
    hpol 2 (fun _ _ ↦ true) (fun _ ↦ rfl)
  have hf_or : ∀ x y : Fin n → Bool, f (fun i ↦ x i || y i) = (f x || f y) := by
    intro x y
    let M : Fin n → Fin 3 → Bool := fun j idx ↦
      match idx with
      | ⟨0, _⟩ => x j
      | ⟨1, _⟩ => y j
      | ⟨2, _⟩ => x j || y j
    have hM : ∀ j, M j ∈ orClonedTemplate.left.rel 0 := fun _ ↦ rfl
    have h : (f x || f y) = f (fun j ↦ x j || y j) := hpol 0 M hM
    exact h.symm
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ f (fun j ↦ decide (j = i)) = true
  have hind : ∀ T : Finset (Fin n),
      f (fun j ↦ decide (j ∈ T)) = decide (∃ i ∈ S, i ∈ T) := by
    intro T
    induction T using Finset.induction with
    | empty => simp [hf_false]
    | @insert a T ha ih =>
      have hfun : (fun j : Fin n ↦ decide (j ∈ insert a T)) =
          fun j ↦ decide (j = a) || decide (j ∈ T) := by
        funext j; simp [Finset.mem_insert]
      rw [hfun, hf_or, ih]
      by_cases hfa : f (fun j ↦ decide (j = a)) = true
      · have haS : a ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ a, hfa⟩
        rw [hfa, Bool.true_or]
        symm
        exact decide_eq_true ⟨a, haS, Finset.mem_insert_self a T⟩
      · have hfa0 : f (fun j ↦ decide (j = a)) = false := Bool.eq_false_iff.2 hfa
        have haS : a ∉ S := fun h ↦ hfa (Finset.mem_filter.1 h).2
        rw [hfa0, Bool.false_or]
        congr 1
        refine propext ⟨fun ⟨i, hiS, hiT⟩ ↦ ⟨i, hiS, Finset.mem_insert_of_mem hiT⟩, ?_⟩
        rintro ⟨i, hiS, hiIT⟩
        rcases Finset.mem_insert.1 hiIT with rfl | hiT
        · exact absurd hiS haS
        · exact ⟨i, hiS, hiT⟩
  have hfeq : ∀ x : Fin n → Bool, f x = decide (∃ i ∈ S, x i = true) := fun x ↦ by
    let T := Finset.univ.filter fun j : Fin n ↦ x j = true
    have hx : x = fun j ↦ decide (j ∈ T) := by
      funext j; simp [T]
    rw [hx, hind T]
    congr 1
    simp [T]
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := hfeq (fun _ ↦ true)
    rw [hf_true, hemp] at h1
    simp at h1
  exact ⟨S, hSne, hfeq⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the tractable branch of
**Theorem 1.20**, **Theorem 1.20 Extended**, **Proposition 3.4**, and **Theorem 1.16**:
`orClonedTemplate` has nontrivial `yes`/`no` instances, satisfies `Pol ⊆ PTF_1^+`, and satisfies
`RegularityCondition 1`. -/
theorem witness_tractable_positivePTF :
    ([⟨0, [0, 1, 2]⟩, ⟨1, [0]⟩, ⟨2, [2]⟩] ∈ (PCSP orClonedTemplate).yes) ∧
    ([⟨1, [0]⟩, ⟨2, [0]⟩] ∈ (PCSP orClonedTemplate).no) ∧
    (∀ n f, f ∈ (Pol orClonedTemplate.left orClonedTemplate.right).ops n → IsPositivePTF 1 f) ∧
    RegularityCondition 1 (Pol orClonedTemplate.left orClonedTemplate.right) ∧
    PCSP orClonedTemplate ∈ PromiseP (encCSP (encFinEnum (Fin 3)) encNat) := by
  have hPTF : ∀ n f, f ∈ (Pol orClonedTemplate.left orClonedTemplate.right).ops n →
      IsPositivePTF 1 f := by
    intro n f hf
    obtain ⟨S, _, hfeq⟩ := orClonedTemplate_pol_eq_or hf
    let Q : MultilinearPoly n := fun T ↦ if ∃ i ∈ S, T = {i} then 1 else 0
    refine isPositivePTF_iff.2 ⟨Q, 1, ?_, ?_, ?_, by norm_num, ?_⟩
    · refine isUnbiased_iff.2 ?_
      simp [Q]
    · refine isPositivePoly_iff.2 fun T _ ↦ ?_
      dsimp only [Q]; split_ifs <;> norm_num
    · refine polyDegreeLE_iff.2 fun T hT ↦ ?_
      have hne : ¬ ∃ i ∈ S, T = {i} := by
        rintro ⟨i, _, rfl⟩
        simp at hT
      simp only [Q, hne, ↓reduceIte]
    · funext x
      rw [hfeq x, polyThreshold_apply, polyEval_eq_sum]
      have hsum : ∑ T : Finset (Fin n), Q T * ∏ i ∈ T, bitVal ℝ (x i) =
          ((S.filter fun i ↦ x i = true).card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T ↦ ∃ i ∈ S, T = {i})]
        have h0 : ∑ T ∈ Finset.univ.filter (fun T ↦ ¬ ∃ i ∈ S, T = {i}),
            Q T * ∏ i ∈ T, bitVal ℝ (x i) = 0 :=
          Finset.sum_eq_zero fun T hT ↦ by simp [Q, (Finset.mem_filter.1 hT).2]
        rw [h0, add_zero]
        have hbij : ∑ T ∈ Finset.univ.filter (fun T ↦ ∃ i ∈ S, T = {i}),
              Q T * ∏ i ∈ T, bitVal ℝ (x i) =
            ∑ i ∈ S, bitVal ℝ (x i) := by
          refine (Finset.sum_bij (fun i _ ↦ ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
          · intro i hi; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, hi, rfl⟩⟩
          · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
          · intro T hT
            obtain ⟨i, hi, rfl⟩ := (Finset.mem_filter.1 hT).2
            exact ⟨i, hi, rfl⟩
          · intro i hi
            have hex : ∃ j ∈ S, ({i} : Finset (Fin n)) = {j} := ⟨i, hi, rfl⟩
            simp only [Q, hex, ↓reduceIte, one_mul, Finset.prod_singleton]
        rw [hbij, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases x i <;> simp [bitVal]
      rw [hsum]
      congr 1
      refine propext ⟨fun ⟨i, hiS, hxi⟩ ↦ ?_, fun h ↦ ?_⟩
      · have h1 : 1 ≤ (S.filter fun j ↦ x j = true).card :=
          Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hiS, hxi⟩⟩
        exact_mod_cast h1
      · have hpos : (0 : ℝ) < ((S.filter fun j ↦ x j = true).card : ℝ) := by linarith
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hpos)
        exact ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
  have hreg : RegularityCondition 1 (Pol orClonedTemplate.left orClonedTemplate.right) := by
    refine regularityCondition_iff.2 fun ε hε ↦ ?_
    let n : ℕ := Nat.floor (1 / ε) + 1
    have hn : 0 < n := Nat.succ_pos _
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hinv_lt : 1 / (n : ℝ) < ε := by
      have hlt : 1 / ε < (n : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (1 / ε)
      rw [div_lt_iff₀ hnR_pos]
      have := (div_lt_iff₀ hε).1 hlt
      linarith
    let Q : MultilinearPoly n := fun T ↦ if T.card = 1 then 1 / (n : ℝ) else 0
    have hQ_eval : ∀ x : Fin n → Bool, polyEval Q x = (weight x : ℝ) / (n : ℝ) := fun x ↦ by
      rw [polyEval_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun T : Finset (Fin n) ↦ T.card = 1)]
      have h0 : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ ¬ T.card = 1),
          Q T * ∏ i ∈ T, bitVal ℝ (x i) = 0 :=
        Finset.sum_eq_zero fun T hT ↦ by simp [Q, (Finset.mem_filter.1 hT).2]
      rw [h0, add_zero]
      have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = 1),
            Q T * ∏ i ∈ T, bitVal ℝ (x i) =
          ∑ i : Fin n, (1 / (n : ℝ)) * bitVal ℝ (x i) := by
        refine (Finset.sum_bij (fun i _ ↦ ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
        · intro i _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_singleton i⟩
        · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
        · intro T hT
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hT).2
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro i _; simp [Q]
      rw [hbij, ← Finset.mul_sum, weight, Finset.card_filter, Nat.cast_sum]
      have hsum : ∑ i : Fin n, bitVal ℝ (x i) =
          ∑ i : Fin n, ((if x i = true then (1 : ℕ) else 0 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by cases x i <;> simp [bitVal]
      rw [hsum]; ring
    have hf_or : ∀ x : Fin n → Bool,
        polyThreshold Q (1 / (2 * (n : ℝ))) x = decide (∃ i : Fin n, x i = true) := fun x ↦ by
      rw [polyThreshold_apply, hQ_eval]
      congr 1
      refine propext ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · have hpos : 0 < weight x := by
          by_contra h0
          have hw0 : weight x = 0 := by omega
          rw [hw0, Nat.cast_zero, zero_div] at h
          have : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
          linarith
        obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
        exact ⟨i, (Finset.mem_filter.1 hi).2⟩
      · have h1 : (1 : ℝ) ≤ (weight x : ℝ) := by
          exact_mod_cast Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
        rw [div_le_div_iff₀ (by positivity) hnR_pos]
        nlinarith
    have hfPol : polyThreshold Q (1 / (2 * (n : ℝ))) ∈
        (Pol orClonedTemplate.left orClonedTemplate.right).ops n := by
      refine mem_pol_iff.2 ⟨hn, isRelPolymorphism_iff.2 fun r ↦ ?_⟩
      match r with
      | ⟨0, _⟩ =>
        dsimp only [orClonedArity]
        intro M hM
        change (polyThreshold Q (1 / (2 * (n : ℝ))) (fun j ↦ M j 0) ||
            polyThreshold Q (1 / (2 * (n : ℝ))) (fun j ↦ M j 1)) =
          polyThreshold Q (1 / (2 * (n : ℝ))) (fun j ↦ M j 2)
        simp only [hf_or]
        by_cases h0 : ∃ j : Fin n, M j 0 = true
        · obtain ⟨j, hj⟩ := h0
          have h2 : ∃ j : Fin n, M j 2 = true := ⟨j, by
            have hMj : (M j 0 || M j 1) = M j 2 := hM j
            rw [← hMj, hj, Bool.true_or]⟩
          simp [decide_eq_true (⟨j, hj⟩ : ∃ j : Fin n, M j 0 = true), decide_eq_true h2]
        · by_cases h1 : ∃ j : Fin n, M j 1 = true
          · obtain ⟨j, hj⟩ := h1
            have h2 : ∃ j : Fin n, M j 2 = true := ⟨j, by
              have hMj : (M j 0 || M j 1) = M j 2 := hM j
              rw [← hMj, hj, Bool.or_true]⟩
            simp [decide_eq_true (⟨j, hj⟩ : ∃ j : Fin n, M j 1 = true), decide_eq_true h2]
          · have h2 : ¬ ∃ j : Fin n, M j 2 = true := by
              rintro ⟨j, hj2⟩
              have hMj : (M j 0 || M j 1) = M j 2 := hM j
              rw [← hMj, Bool.or_eq_true] at hj2
              rcases hj2 with hj0 | hj1
              · exact h0 ⟨j, hj0⟩
              · exact h1 ⟨j, hj1⟩
            simp [decide_eq_false h0, decide_eq_false h1, decide_eq_false h2]
      | ⟨1, _⟩ =>
        dsimp only [orClonedArity]
        intro M hM
        change polyThreshold Q (1 / (2 * (n : ℝ))) (fun j ↦ M j 0) = false
        rw [hf_or]
        refine decide_eq_false fun ⟨j, hj⟩ ↦ ?_
        have hMj : M j 0 = false := hM j
        rw [hMj] at hj; exact Bool.noConfusion hj
      | ⟨2, _⟩ =>
        dsimp only [orClonedArity]
        intro M hM
        change polyThreshold Q (1 / (2 * (n : ℝ))) (fun j ↦ M j 0) = true
        rw [hf_or]
        exact decide_eq_true ⟨⟨0, hn⟩, hM ⟨0, hn⟩⟩
    refine ⟨n, Q, 1 / (2 * (n : ℝ)), hn, isNormalizedPosRep_iff.2 ⟨?_, ?_, ?_, ?_, by positivity,
      rfl⟩, hfPol, fun i ↦ ?_⟩
    · refine isUnbiased_iff.2 ?_; simp [Q]
    · refine isPositivePoly_iff.2 fun T _ ↦ ?_; dsimp only [Q]; split_ifs <;> positivity
    · refine isNormalized_iff.2 ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) ↦ T.card = 1)]
      have h0 : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ ¬ T.card = 1), Q T = 0 :=
        Finset.sum_eq_zero fun T hT ↦ by simp [Q, (Finset.mem_filter.1 hT).2]
      rw [h0, add_zero]
      have hcard : (Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = 1)).card = n := by
        rw [show Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = 1) =
            Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) by
          ext T
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.card_eq_one]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩]
        rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
          Fintype.card_fin]
      have hsum : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = 1), Q T =
          ∑ _T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = 1), (1 / (n : ℝ)) :=
        Finset.sum_congr rfl fun T hT ↦ by simp [Q, (Finset.mem_filter.1 hT).2]
      rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div_cancel hnR_pos.ne']
    · refine polyDegreeLE_iff.2 fun T hT ↦ ?_
      have hne : T.card ≠ 1 := by omega
      simp [Q, hne]
    · rw [coordWeight_eq_sum, Finset.sum_eq_single ({i} : Finset (Fin n))]
      · simpa [Q] using hinv_lt
      · intro T hT hne
        have hiT : i ∈ T := (Finset.mem_filter.1 hT).2
        have hcard_ne : T.card ≠ 1 := fun hc ↦ by
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hc
          rw [Finset.mem_singleton] at hiT
          exact hne (by subst hiT; rfl)
        simp [Q, hcard_ne]
      · intro hnot
        exact absurd
          (Finset.mem_filter.2 ⟨Finset.mem_univ ({i} : Finset (Fin n)),
            Finset.mem_singleton_self i⟩) hnot
  refine ⟨?_, ?_, hPTF, hreg, ?_⟩
  · rw [mem_pcsp_yes_iff, cspHasHom_iff]
    refine ⟨fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> rfl,
      fun v ↦ decide (v ≠ 0), fun c hc _ ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  · rw [mem_pcsp_no_iff]
    right
    rw [cspHasHom_iff]
    rintro ⟨φ, hφ⟩
    have h0 : φ 0 = false := hφ ⟨1, [0]⟩ (by simp) rfl
    have h1 : φ 0 = true := hφ ⟨2, [0]⟩ (by simp) rfl
    rw [h0] at h1; exact Bool.noConfusion h1
  · rcases theorem_positivePTF_dichotomy_extended orClonedTemplate (encFinEnum (Fin 3)) le_rfl
      hPTF with ⟨_, hP⟩ | ⟨hnot, _, _⟩
    · exact hP
    · exact absurd hreg hnot

/-- The `3-SAT` PCSP template `(threeSATStructure, threeSATStructure)`. -/
def threeSATTemplate : PCSPTemplate ThreeSATRel threeSATArity Bool Bool where
  left := threeSATStructure
  right := threeSATStructure
  hom := ⟨⟨id, fun _ _ h ↦ h⟩⟩

/-- Every polymorphism of `threeSATTemplate` is a coordinate projection `x ↦ x i₀`. -/
theorem threeSATTemplate_pol_eq_proj {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : f ∈ (Pol threeSATTemplate.left threeSATTemplate.right).ops n) :
    ∃ i₀ : Fin n, f = fun x ↦ x i₀ := by
  have hpol := isRelPolymorphism_iff.1 (mem_pol_iff.1 hf).2
  have hselfdual : ∀ x : Fin n → Bool, f (fun i ↦ !x i) = !f x := by
    intro x
    let M : Fin n → Fin 2 → Bool := fun j idx ↦ if idx = 0 then x j else !x j
    have hM : ∀ j, M j ∈ threeSATTemplate.left.rel .neq := fun j ↦ by
      rw [show threeSATTemplate.left.rel .neq = {t : Fin 2 → Bool | t 0 ≠ t 1} from
        threeSATStructure_rel_neq]
      change M j 0 ≠ M j 1
      simp [M]
    have h := hpol .neq M hM
    rw [show threeSATTemplate.right.rel .neq = {t : Fin 2 → Bool | t 0 ≠ t 1} from
      threeSATStructure_rel_neq] at h
    change f (fun j ↦ M j 0) ≠ f (fun j ↦ M j 1) at h
    simp only [M, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h
    cases hf1 : f x <;> cases hf2 : f (fun j ↦ !x j) <;> simp_all
  have hclause : ∀ x y z : Fin n → Bool, (∀ j, x j = true ∨ y j = true ∨ z j = true) →
      f x = true ∨ f y = true ∨ f z = true := by
    intro x y z hxyz
    let M : Fin n → Fin 3 → Bool := fun j idx ↦
      match idx with
      | ⟨0, _⟩ => x j
      | ⟨1, _⟩ => y j
      | ⟨2, _⟩ => z j
    have hM : ∀ j, M j ∈ threeSATTemplate.left.rel .clause := fun j ↦ by
      rw [show threeSATTemplate.left.rel .clause =
          {t : Fin 3 → Bool | t 0 = true ∨ t 1 = true ∨ t 2 = true} from
        threeSATStructure_rel_clause]
      exact hxyz j
    have h := hpol .clause M hM
    rw [show threeSATTemplate.right.rel .clause =
        {t : Fin 3 → Bool | t 0 = true ∨ t 1 = true ∨ t 2 = true} from
      threeSATStructure_rel_clause] at h
    exact h
  have hf_true : f (fun _ ↦ true) = true := by
    have h := hclause (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ Or.inl rfl)
    tauto
  have hf_false : f (fun _ ↦ false) = false := by
    have h := hselfdual (fun _ ↦ true)
    simpa [hf_true] using h
  have hmono : ∀ x y : Fin n → Bool, (∀ j, x j = true → y j = true) →
      f x = true → f y = true := by
    intro x y hxy hfx
    have h := hclause (fun j ↦ !x j) y (fun _ ↦ false) fun j ↦ by
      cases hx : x j
      · left; rfl
      · right; left; exact hxy j hx
    rw [hselfdual, hfx, hf_false] at h
    simpa using h
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S ↦ f (fun j ↦ decide (j ∈ S)) = true
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ F := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa using hf_true
  have hnot_empty : (∅ : Finset (Fin n)) ∉ F := by
    intro h
    have h1 := (Finset.mem_filter.1 h).2
    simp [hf_false] at h1
  have hcompl_not : ∀ S ∈ F, Sᶜ ∉ F := by
    intro S hS hSc
    have h1 := (Finset.mem_filter.1 hS).2
    have h2 := (Finset.mem_filter.1 hSc).2
    have heq : (fun j : Fin n ↦ decide (j ∈ Sᶜ)) = fun j ↦ !(decide (j ∈ S)) := by
      funext j; simp
    rw [heq, hselfdual, h1] at h2
    exact Bool.noConfusion h2
  have hinter_mem : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F := by
    intro A hA B hB
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h := hclause (fun j ↦ decide (j ∈ Aᶜ)) (fun j ↦ decide (j ∈ Bᶜ))
      (fun j ↦ decide (j ∈ A ∩ B)) fun j ↦ by
        by_cases hjA : j ∈ A
        · by_cases hjB : j ∈ B
          · right; right; simp [hjA, hjB]
          · right; left; simp [hjB]
        · left; simp [hjA]
    have hAc : f (fun j ↦ decide (j ∈ Aᶜ)) ≠ true := fun ht ↦
      hcompl_not A hA (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
    have hBc : f (fun j ↦ decide (j ∈ Bᶜ)) ≠ true := fun ht ↦
      hcompl_not B hB (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
    tauto
  have hinf_mem : ∀ G : Finset (Finset (Fin n)), G.Nonempty → G ⊆ F →
      G.inf id ∈ F := by
    intro G hG
    induction hG using Finset.Nonempty.cons_induction with
    | singleton S => intro hsub; simpa using hsub (Finset.mem_singleton_self S)
    | cons S G hSG hGne ih =>
      intro hsub
      rw [Finset.inf_cons]
      exact hinter_mem S (hsub (Finset.mem_cons_self S G)) _
        (ih ((Finset.subset_cons _).trans hsub))
  let S₀ : Finset (Fin n) := F.inf id
  have hS₀_mem : S₀ ∈ F := hinf_mem F ⟨Finset.univ, huniv_mem⟩ Finset.Subset.rfl
  have hS₀_ne : S₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hnot_empty (hemp ▸ hS₀_mem)
  obtain ⟨i₀, hi₀⟩ := hS₀_ne
  have hsing_mem : ({i₀} : Finset (Fin n)) ∈ F := by
    by_contra hnot
    have hnot_t : f (fun j ↦ decide (j ∈ ({i₀} : Finset (Fin n)))) = false :=
      Bool.eq_false_iff.2 fun ht ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
    have hcompl_t : ({i₀} : Finset (Fin n))ᶜ ∈ F := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have heq : (fun j : Fin n ↦ decide (j ∈ ({i₀} : Finset (Fin n))ᶜ)) =
          fun j ↦ !(decide (j ∈ ({i₀} : Finset (Fin n)))) := by
        funext j; simp
      rw [heq, hselfdual, hnot_t]; rfl
    have hsub : S₀ ⊆ ({i₀} : Finset (Fin n))ᶜ := Finset.inf_le (f := id) hcompl_t
    have := hsub hi₀
    simp at this
  refine ⟨i₀, funext fun x ↦ ?_⟩
  let T : Finset (Fin n) := Finset.univ.filter fun j ↦ x j = true
  have hx : x = fun j ↦ decide (j ∈ T) := by funext j; simp [T]
  rw [hx]
  dsimp only
  by_cases hxi : i₀ ∈ T
  · rw [decide_eq_true hxi]
    exact hmono (fun j ↦ decide (j ∈ ({i₀} : Finset (Fin n)))) (fun j ↦ decide (j ∈ T))
      (fun j hj ↦ by
        simp only [Finset.mem_singleton, decide_eq_true_eq] at hj ⊢
        subst hj; exact hxi)
      (Finset.mem_filter.1 hsing_mem).2
  · rw [decide_eq_false hxi]
    refine Bool.eq_false_iff.2 fun ht ↦ hxi ?_
    have hTF : T ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
    exact (Finset.inf_le (f := id) hTF) hi₀

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the NP-complete branch
of **Theorem 1.20**, **Theorem 1.20 Extended**, **Proposition 3.9**, **Theorem 1.11**,
**Proposition 4.14**, **Theorem 1.21**, **Theorem 1.14**, and **Proposition 2.2**:
`threeSATTemplate` has nontrivial `yes`/`no` instances, satisfies `Pol ⊆ PTF_1^+ ⊆ PTF_1`, fails
`RegularityCondition 1`, has coordinate influence `1/4` for every polymorphism, and is
NP-complete. -/
theorem witness_npComplete_positivePTF (encRel : ThreeSATRel ↪ List Bool) :
    ([⟨.clause, [0, 1, 2]⟩, ⟨.neq, [0, 1]⟩] ∈ (PCSP threeSATTemplate).yes) ∧
    ([⟨.clause, [0, 0, 0]⟩, ⟨.clause, [1, 1, 1]⟩, ⟨.neq, [0, 1]⟩] ∈ (PCSP threeSATTemplate).no) ∧
    (∀ n f, f ∈ (Pol threeSATTemplate.left threeSATTemplate.right).ops n → IsPositivePTF 1 f) ∧
    (∀ n f, f ∈ (Pol threeSATTemplate.left threeSATTemplate.right).ops n → IsPTFDeg 1 f) ∧
    (∀ (n : ℕ) (_hn : 0 < n) (f : (Fin n → Bool) → Bool),
      f ∈ (Pol threeSATTemplate.left threeSATTemplate.right).ops n →
      ∃ i : Fin n, (1 / 4 : ℝ) ≤ biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (f x)) i) ∧
    ¬ RegularityCondition 1 (Pol threeSATTemplate.left threeSATTemplate.right) ∧
    PCSP threeSATTemplate ∈ PromiseNP (encCSP encRel encNat) ∧
    PromiseProblem.NPHard (encCSP encRel encNat) (PCSP threeSATTemplate) := by
  have hPTFpos : ∀ n f, f ∈ (Pol threeSATTemplate.left threeSATTemplate.right).ops n →
      IsPositivePTF 1 f := by
    intro n f hf
    obtain ⟨i₀, rfl⟩ := threeSATTemplate_pol_eq_proj hf
    let Q : MultilinearPoly n := fun S ↦ if S = {i₀} then 1 else 0
    refine isPositivePTF_iff.2 ⟨Q, 1, isUnbiased_iff.2 (by simp [Q]),
      isPositivePoly_iff.2 fun S _ ↦ by dsimp only [Q]; split_ifs <;> norm_num,
      polyDegreeLE_iff.2 fun S hS ↦ by
        have hne : S ≠ {i₀} := by rintro rfl; simp at hS
        simp only [Q, hne, ↓reduceIte], by norm_num, ?_⟩
    funext x
    rw [polyThreshold_apply, polyEval_eq_sum, Finset.sum_eq_single ({i₀} : Finset (Fin n))]
    · cases hxi : x i₀ <;> simp [hxi, Q, bitVal]
    · intro S _ hne; simp [Q, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPTF : ∀ n f, f ∈ (Pol threeSATTemplate.left threeSATTemplate.right).ops n →
      IsPTFDeg 1 f := fun n f hf ↦ by
    obtain ⟨Q, t, hub, _, hdeg, _, rfl⟩ := isPositivePTF_iff.1 (hPTFpos n f hf)
    refine isPTFDeg_iff.2 ⟨fun S ↦ if S = ∅ then -t else Q S,
      polyDegreeLE_iff.2 fun S hS ↦ by
        have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.1 (Finset.card_pos.1 (by omega))
        simp [hne, polyDegreeLE_iff.1 hdeg S hS], ?_⟩
    funext x
    rw [polyThreshold_apply, polyThreshold_apply, polyEval_eq_sum, polyEval_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    have hrest : ∑ S ∈ Finset.univ.erase ∅,
        (if S = ∅ then -t else Q S) * ∏ i ∈ S, bitVal ℝ (x i) =
        ∑ S ∈ Finset.univ.erase ∅, Q S * ∏ i ∈ S, bitVal ℝ (x i) :=
      Finset.sum_congr rfl fun S hS ↦ by simp [Finset.ne_of_mem_erase hS]
    rw [hrest, isUnbiased_iff.1 hub]
    simp only [↓reduceIte, Finset.prod_empty, mul_one, zero_add]
    congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hinf : ∀ (n : ℕ) (_hn : 0 < n) (f : (Fin n → Bool) → Bool),
      f ∈ (Pol threeSATTemplate.left threeSATTemplate.right).ops n →
      ∃ i : Fin n, (1 / 4 : ℝ) ≤ biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (f x)) i := by
    intro n _ f hf
    obtain ⟨i₀, rfl⟩ := threeSATTemplate_pol_eq_proj hf
    refine ⟨i₀, ?_⟩
    rw [biasedInfluence_bool_eq_mul_prob_flip]
    have hall : ∀ x : Fin n → Bool,
        (if x i₀ ≠ Function.update x i₀ (!x i₀) i₀ then (1 : ℝ) else 0) = 1 := fun x ↦ by
      simp
    simp only [hall, bernoulliAverage_const]
    norm_num
  have hnotreg : ¬ RegularityCondition 1 (Pol threeSATTemplate.left threeSATTemplate.right) := by
    intro hreg
    obtain ⟨n, Q, t, _, hrep, hfPol, hw_lt⟩ := regularityCondition_iff.1 hreg (1 / 2) (by norm_num)
    obtain ⟨i₀, hproj⟩ := threeSATTemplate_pol_eq_proj hfPol
    obtain ⟨hub, hpos, hnorm, _, _, _⟩ := isNormalizedPosRep_iff.1 hrep
    have hQnn : ∀ S, 0 ≤ Q S := fun S ↦ by
      by_cases hS : S = ∅
      · subst hS; rw [isUnbiased_iff.1 hub]
      · exact isPositivePoly_iff.1 hpos S hS
    let e : Fin n → Bool := fun j ↦ decide (j = i₀)
    let ec : Fin n → Bool := fun j ↦ decide (j ≠ i₀)
    have hfe : polyThreshold Q t e = true := by rw [hproj]; simp [e]
    have hfec : polyThreshold Q t ec = false := by rw [hproj]; simp [ec]
    have hte : t ≤ polyEval Q e := of_decide_eq_true (by simpa [polyThreshold_apply] using hfe)
    have htec : polyEval Q ec < t :=
      not_le.1 (of_decide_eq_false (by simpa [polyThreshold_apply] using hfec))
    have he_le : polyEval Q e ≤ coordWeight Q i₀ := by
      rw [polyEval_eq_sum, coordWeight_eq_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hi : i₀ ∈ S
      · simp only [hi, ↓reduceIte]
        have hprod : ∏ j ∈ S, bitVal ℝ (e j) ≤ 1 := by
          by_cases hall : ∀ l ∈ S, e l = true
          · rw [Finset.prod_eq_one fun l hl ↦ by simp [hall l hl, bitVal]]
          · push Not at hall
            obtain ⟨l, hlS, hlf⟩ := hall
            have h0 : ∏ j ∈ S, bitVal ℝ (e j) = 0 :=
              Finset.prod_eq_zero hlS (by simp [Bool.eq_false_iff.2 hlf, bitVal])
            linarith
        nlinarith [hQnn S]
      · simp only [hi, ↓reduceIte]
        by_cases hS : S = ∅
        · subst hS; rw [isUnbiased_iff.1 hub, zero_mul]
        · obtain ⟨j, hjS⟩ := Finset.nonempty_iff_ne_empty.2 hS
          have hji : j ≠ i₀ := fun h ↦ hi (h ▸ hjS)
          have hprod0 : ∏ l ∈ S, bitVal ℝ (e l) = 0 :=
            Finset.prod_eq_zero hjS (by simp [e, hji, bitVal])
          rw [hprod0, mul_zero]
    have hec_eq : polyEval Q ec = 1 - coordWeight Q i₀ := by
      rw [polyEval_eq_sum, coordWeight_eq_sum, ← isNormalized_iff.1 hnorm,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) ↦ i₀ ∈ S)]
      have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i₀ ∈ S),
          Q S * ∏ j ∈ S, bitVal ℝ (ec j) = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          have h0 : ∏ j ∈ S, bitVal ℝ (ec j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_filter.1 hS).2 (by simp [ec, bitVal])
          rw [h0, mul_zero]
      have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ i₀ ∈ S),
          Q S * ∏ j ∈ S, bitVal ℝ (ec j) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ i₀ ∈ S), Q S :=
        Finset.sum_congr rfl fun S hS ↦ by
          have hprod1 : ∏ j ∈ S, bitVal ℝ (ec j) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              have hne : j ≠ i₀ := fun h ↦ (Finset.mem_filter.1 hS).2 (h ▸ hj)
              simp [ec, hne, bitVal]
          rw [hprod1, mul_one]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) ↦ i₀ ∈ S),
        h1, zero_add, h2]
      ring
    have hw := hw_lt i₀
    linarith
  rcases theorem_positivePTF_dichotomy_extended threeSATTemplate encRel le_rfl hPTFpos with
    ⟨hreg, _⟩ | ⟨_, hNP, hHard⟩
  · exact absurd hreg hnotreg
  · refine ⟨?_, ?_, hPTFpos, hPTF, hinf, hnotreg, hNP, hHard⟩
    · rw [mem_pcsp_yes_iff]
      refine (example_3sat_hom_iff _).2 ⟨fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> rfl,
        fun v ↦ decide (v = 0), fun c hc ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> intro _ <;> decide
    · rw [mem_pcsp_no_iff]
      right
      intro hhom
      have hwf : CSP.WellFormed threeSATArity
          ([⟨.clause, [0, 0, 0]⟩, ⟨.clause, [1, 1, 1]⟩,
            ⟨.neq, [0, 1]⟩] : CSP ThreeSATRel ℕ) := by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> rfl
      obtain ⟨_, φ, hφ⟩ := (example_3sat_hom_iff _).1 ⟨hwf, hhom⟩
      have h0 : φ 0 = true := by
        have := hφ ⟨.clause, [0, 0, 0]⟩ (by simp) rfl
        simpa using this
      have h1 : φ 1 = true := by
        have := hφ ⟨.clause, [1, 1, 1]⟩ (by simp) rfl
        simpa using this
      have h01 : φ 0 ≠ φ 1 := hφ ⟨.neq, [0, 1]⟩ (by simp) rfl
      exact h01 (h0.trans h1.symm)

end Papers.arxiv_2509_26248
