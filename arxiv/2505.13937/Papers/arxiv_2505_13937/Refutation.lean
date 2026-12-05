module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merina Aruja, Lisa Mathew, Jayakrishna
   Vijayakumar, "On Quantum Context-Free Grammars", arXiv:2505.13937,
   https://arxiv.org/abs/2505.13937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13937.FiniteSupport

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standing-Hypothesis Non-Vacuity and Backward Refutation of Theorem 1 (`arXiv:2505.13937`)

Theorem 1 (`main.tex:236-243`) asserts that a quantum context-free
grammar is unitary (Definition 7, `main.tex:207-209`) if and only if it satisfies the
well-formedness conditions (1), (2a), and (2b) (`main.tex:218-234`).

This file proves under standard Lean axioms:

* **Non-vacuity (`unitaryWitnessGrammar`, `standing_hypotheses_nonvacuous`)**: a non-degenerate
  2D QCFG satisfying *both* `IsUnitary` / `IsUnitaryLeftmost` and `SatisfiesStrongWellFormedness`.
* **Failure of `WellFormedness → Unitarity`**:
  - `branchingCounterexample` (`dim = 2`, single terminal): satisfies `IsNonDegenerate` and
    `SatisfiesStrongWellFormedness`, yet `U_a` has column norm² `1/2 ≠ 1` (neither `IsUnitary` nor
    `IsUnitaryLeftmost`).
  - `scalarBranchingCounterexample` (`dim = 1`, single terminal): satisfies `IsNonDegenerate` and
    `SatisfiesWellFormedness`, yet `U_a` has column norm² `1/2 ≠ 1` (neither `IsUnitary` nor
    `IsUnitaryLeftmost`).
  - `twoTerminalCounterexample` (`dim = 2`, two terminals, one rule per nonterminal): satisfies
    `IsNonDegenerate` and `SatisfiesStrongWellFormedness`, yet row `I` of `U_b` is identically zero.
-/

public section

namespace Papers.arxiv_2505_13937

open scoped InnerProductSpace Matrix

/-! ### Local Arithmetic Helpers -/

private lemma norm_sq_vec2 (z₀ z₁ : ℂ) :
    ‖(WithLp.toLp 2 ![z₀, z₁] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma inner_vec2 (z₀ z₁ w₀ w₁ : ℂ) :
    inner ℂ (WithLp.toLp 2 ![z₀, z₁] : EuclideanSpace ℂ (Fin 2))
      (WithLp.toLp 2 ![w₀, w₁] : EuclideanSpace ℂ (Fin 2)) =
      starRingEnd ℂ z₀ * w₀ + starRingEnd ℂ z₁ * w₁ := by
  rw [inner_eq_sum_conj_mul, Fin.sum_univ_two]
  rfl

private lemma norm_sq_vec1 (z : ℂ) :
    ‖(WithLp.toLp 2 ![z] : EuclideanSpace ℂ (Fin 1))‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  rfl

private lemma inner_vec1 (z w : ℂ) :
    inner ℂ (WithLp.toLp 2 ![z] : EuclideanSpace ℂ (Fin 1))
      (WithLp.toLp 2 ![w] : EuclideanSpace ℂ (Fin 1)) =
      starRingEnd ℂ z * w := by
  rw [inner_eq_sum_conj_mul, Fin.sum_univ_one]
  rfl

private lemma norm_sq_inv_sqrt_two : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private lemma conj_inv_sqrt_two_mul :
    starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ### 1. Positive Non-Vacuity Witness: Both Unitary and Well-Formed -/

/-- Production `I → a A` of `unitaryWitnessGrammar`. -/
def witnessRule₁ : ContextFreeRule Unit Bool :=
  ⟨false, [Symbol.terminal (), Symbol.nonterminal true]⟩

/-- Production `A → a` of `unitaryWitnessGrammar`. -/
def witnessRule₂ : ContextFreeRule Unit Bool :=
  ⟨true, [Symbol.terminal ()]⟩

/-- Non-degenerate 2D QCFG (`I → a A`, `A → a`) with orthonormal amplitudes `⟨1/√2, 1/√2⟩` and
`⟨1/√2, -1/√2⟩` satisfying *both* `IsUnitary` / `IsUnitaryLeftmost` and
`SatisfiesStrongWellFormedness`. -/
noncomputable def unitaryWitnessGrammar : QuantumCFG Unit Bool 2 where
  initial := false
  rules := {witnessRule₁, witnessRule₂}
  amp := fun r ↦
    if r = witnessRule₁ then
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
    else if r = witnessRule₂ then
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹)]
    else 0

private lemma witness_rules_ne : witnessRule₁ ≠ witnessRule₂ := by decide

private lemma witness_mem_rules {r : ContextFreeRule Unit Bool} :
    r ∈ unitaryWitnessGrammar.rules ↔ r = witnessRule₁ ∨ r = witnessRule₂ := by
  change r ∈ ({witnessRule₁, witnessRule₂} : Finset _) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma witness_amp_r1 :
    unitaryWitnessGrammar.amp witnessRule₁ =
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹] := by
  simp only [unitaryWitnessGrammar, ite_true]

private lemma witness_amp_r2 :
    unitaryWitnessGrammar.amp witnessRule₂ =
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹)] := by
  simp only [unitaryWitnessGrammar, witness_rules_ne.symm, ite_false, ite_true]

private lemma witness_generates_iff (s : List (Symbol Unit Bool)) :
    unitaryWitnessGrammar.Generates s ↔
      s = [Symbol.nonterminal false] ∨
      s = [Symbol.terminal (), Symbol.nonterminal true] ∨
      s = [Symbol.terminal (), Symbol.terminal ()] := by
  constructor
  · intro hs
    refine generates_mem_of_closed (S := { s | s = [Symbol.nonterminal false] ∨
      s = [Symbol.terminal (), Symbol.nonterminal true] ∨
      s = [Symbol.terminal (), Symbol.terminal ()] }) (Or.inl rfl) ?_ hs
    intro u hu v ⟨r, hr, hrw⟩
    rw [witness_mem_rules] at hr
    rcases hu with rfl | rfl | rfl
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl
      · exact Or.inr (Or.inl hrw.2)
      · simp [witnessRule₂] at hrw
    · rw [rewrites_term_nt_iff] at hrw
      rcases hr with rfl | rfl
      · simp [witnessRule₁] at hrw
      · exact Or.inr (Or.inr hrw.2)
    · have hterm : ([Symbol.terminal (), Symbol.terminal ()] : List (Symbol Unit Bool)) =
          ([(), ()] : List Unit).map Symbol.terminal := rfl
      rw [hterm] at hrw
      exact (not_rewrites_map_terminal hrw).elim
  · rintro (rfl | rfl | rfl)
    · exact ContextFreeGrammar.Derives.refl _
    · exact ContextFreeGrammar.Produces.single ⟨witnessRule₁, witness_mem_rules.mpr (Or.inl rfl),
        rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · refine ContextFreeGrammar.Derives.trans_produces
        (ContextFreeGrammar.Produces.single ⟨witnessRule₁, witness_mem_rules.mpr (Or.inl rfl),
          rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩)
        ⟨witnessRule₂, witness_mem_rules.mpr (Or.inr rfl), rewrites_term_nt_iff.mpr ⟨rfl, rfl⟩⟩

/-- `unitaryWitnessGrammar` satisfies all standing non-degeneracy assumptions. -/
theorem unitaryWitnessGrammar_isNonDegenerate : unitaryWitnessGrammar.IsNonDegenerate where
  dim_pos := by decide
  nonempty_term := ⟨()⟩
  term_used := fun () ↦ ⟨[(), ()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((witness_generates_iff _).mpr (Or.inr (Or.inr rfl))), by simp⟩
  nt_reachable := fun A ↦ by
    cases A
    · exact ⟨[Symbol.nonterminal false], (witness_generates_iff _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨[Symbol.terminal (), Symbol.nonterminal true],
        (witness_generates_iff _).mpr (Or.inr (Or.inl rfl)), by simp⟩
  nt_productive := fun A ↦ by
    cases A
    · exact ⟨[(), ()], (witness_generates_iff _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨[()], ContextFreeGrammar.Produces.single
        ⟨witnessRule₂, witness_mem_rules.mpr (Or.inr rfl), rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
  no_epsilon := fun r hr ↦ by
    rw [witness_mem_rules] at hr
    rcases hr with rfl | rfl <;> simp [witnessRule₁, witnessRule₂]
  nonempty_lang := ⟨[(), ()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((witness_generates_iff _).mpr (Or.inr (Or.inr rfl)))⟩
  finite_sentential := by
    have heq : { s | unitaryWitnessGrammar.Generates s } =
        {[Symbol.nonterminal false], [Symbol.terminal (), Symbol.nonterminal true],
          [Symbol.terminal (), Symbol.terminal ()]} := by
      ext s
      simp only [Set.mem_ofPred_eq, witness_generates_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
    rw [heq]
    exact (Set.finite_singleton _).insert _ |>.insert _

/-- `unitaryWitnessGrammar` satisfies the strongest well-formedness criteria. -/
theorem unitaryWitnessGrammar_satisfiesStrongWellFormedness :
    unitaryWitnessGrammar.SatisfiesStrongWellFormedness := by
  refine ⟨?_, ?_, ?_⟩
  · rw [QuantumCFG.satisfiesRowNorm_iff]
    intro A
    cases A
    · have hfilt : unitaryWitnessGrammar.rules.filter (fun r ↦ r.input = false) =
          {witnessRule₁} := by
        ext r
        simp only [Finset.mem_filter, witness_mem_rules, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · simp [witnessRule₂] at h
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton, witness_amp_r1, norm_sq_vec2, norm_sq_inv_sqrt_two]
      norm_num
    · have hfilt : unitaryWitnessGrammar.rules.filter (fun r ↦ r.input = true) =
          {witnessRule₂} := by
        ext r
        simp only [Finset.mem_filter, witness_mem_rules, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · simp [witnessRule₁] at h
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton, witness_amp_r2, norm_sq_vec2, norm_neg,
        norm_sq_inv_sqrt_two]
      norm_num
  · rw [QuantumCFG.satisfiesStrongSeparabilityA_iff]
    intro r₁ hr₁ r₂ hr₂ hne
    rw [witness_mem_rules] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact (hne rfl).elim
    · rw [areOrthogonal_iff, witness_amp_r1, witness_amp_r2, inner_vec2]
      ring
    · rw [areOrthogonal_iff, witness_amp_r2, witness_amp_r1, inner_vec2, map_neg]
      ring
    · exact (hne rfl).elim
  · rw [QuantumCFG.satisfiesPairwiseSeparabilityB_iff]
    intro A r₁ r₂ hr₁ hr₂ hi₁ hi₂ hlen
    rw [witness_mem_rules] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;>
      simp_all [witnessRule₁, witnessRule₂]

private def witnessRow₀ : RowIndex unitaryWitnessGrammar :=
  ⟨[Symbol.nonterminal false], (witness_generates_iff _).mpr (Or.inl rfl), ⟨false, by simp⟩⟩

private def witnessRow₁ : RowIndex unitaryWitnessGrammar :=
  ⟨[Symbol.terminal (), Symbol.nonterminal true],
    (witness_generates_iff _).mpr (Or.inr (Or.inl rfl)), ⟨true, by simp⟩⟩

private def witnessCol₀ : ColIndex unitaryWitnessGrammar () :=
  ⟨[Symbol.terminal (), Symbol.nonterminal true], witnessRule₁,
    witness_mem_rules.mpr (Or.inl rfl), by simp,
    ⟨witnessRow₀, rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩

private def witnessCol₁ : ColIndex unitaryWitnessGrammar () :=
  ⟨[Symbol.terminal (), Symbol.terminal ()], witnessRule₂,
    witness_mem_rules.mpr (Or.inr rfl), by simp,
    ⟨witnessRow₁, rewrites_term_nt_iff.mpr ⟨rfl, rfl⟩⟩⟩

private lemma witness_row_cases (i : RowIndex unitaryWitnessGrammar) :
    i = witnessRow₀ ∨ i = witnessRow₁ := by
  rcases (witness_generates_iff i.form).mp i.generates with h | h | h
  · exact Or.inl (RowIndex.ext h)
  · exact Or.inr (RowIndex.ext h)
  · rcases i.hasNonterminal with ⟨A, hA⟩
    rw [h] at hA
    simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at hA

private lemma witness_col_cases (j : ColIndex unitaryWitnessGrammar ()) :
    j = witnessCol₀ ∨ j = witnessCol₁ := by
  rcases j.derived with ⟨s, hs⟩
  have hrm := witness_mem_rules.mp j.rule_mem
  rcases witness_row_cases s with rfl | rfl
  · rw [witnessRow₀, rewrites_singleton_iff] at hs
    rcases hrm with hr | hr
    · rw [hr] at hs; exact Or.inl (ColIndex.ext hs.2 hr)
    · rw [hr] at hs; simp [witnessRule₂] at hs
  · rw [witnessRow₁, rewrites_term_nt_iff] at hs
    rcases hrm with hr | hr
    · rw [hr] at hs; simp [witnessRule₁] at hs
    · rw [hr] at hs; exact Or.inr (ColIndex.ext hs.2 hr)

private lemma witness_row₀_ne_row₁ : witnessRow₀ ≠ witnessRow₁ := by
  intro h
  have := congrArg (fun r ↦ r.form.length) h
  simp only [witnessRow₀, witnessRow₁, List.length_cons, List.length_nil] at this
  omega

private lemma witness_inner_amp_self_one :
    inner ℂ (unitaryWitnessGrammar.amp witnessRule₁)
      (unitaryWitnessGrammar.amp witnessRule₁) = 1 ∧
    inner ℂ (unitaryWitnessGrammar.amp witnessRule₂)
      (unitaryWitnessGrammar.amp witnessRule₂) = 1 := by
  constructor
  · rw [witness_amp_r1, inner_vec2, conj_inv_sqrt_two_mul]
    norm_num
  · rw [witness_amp_r2, inner_vec2, map_neg, mul_neg, neg_mul, neg_neg, conj_inv_sqrt_two_mul]
    norm_num

/-- `unitaryWitnessGrammar` is unitary (`QuantumCFG.IsUnitary`). -/
theorem unitaryWitnessGrammar_isUnitary : unitaryWitnessGrammar.IsUnitary := by
  rw [QuantumCFG.isUnitary_iff]
  intro ()
  have hdiag := isUnitary_two_diag (unitaryWitnessGrammar.evolutionMatrix ())
    witnessRow₀ witnessRow₁ witness_row₀_ne_row₁ witness_row_cases
    witnessCol₀ witnessCol₁ (fun h ↦ witness_rules_ne (congrArg ColIndex.rule h))
    witness_col_cases
    (by
      rw [unitaryWitnessGrammar.evolutionMatrix_of_rewrites () witnessRow₀ witnessCol₀
        (rewrites_singleton_iff.mpr ⟨rfl, rfl⟩)]
      exact witness_inner_amp_self_one.1)
    (unitaryWitnessGrammar.evolutionMatrix_of_not_rewrites () witnessRow₀ witnessCol₁ (by
      rw [witnessRow₀, witnessCol₁, rewrites_singleton_iff]; simp [witnessRule₂]))
    (unitaryWitnessGrammar.evolutionMatrix_of_not_rewrites () witnessRow₁ witnessCol₀ (by
      rw [witnessRow₁, witnessCol₀, rewrites_term_nt_iff]; simp [witnessRule₁]))
    (by
      rw [unitaryWitnessGrammar.evolutionMatrix_of_rewrites () witnessRow₁ witnessCol₁
        (rewrites_term_nt_iff.mpr ⟨rfl, rfl⟩)]
      exact witness_inner_amp_self_one.2)
  exact ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2⟩

private def witnessLCol₀ : LeftmostColIndex unitaryWitnessGrammar () :=
  ⟨[Symbol.terminal (), Symbol.nonterminal true], witnessRule₁,
    witness_mem_rules.mpr (Or.inl rfl), by simp,
    ⟨witnessRow₀, leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩

private def witnessLCol₁ : LeftmostColIndex unitaryWitnessGrammar () :=
  ⟨[Symbol.terminal (), Symbol.terminal ()], witnessRule₂,
    witness_mem_rules.mpr (Or.inr rfl), by simp,
    ⟨witnessRow₁, leftmostRewrites_iff.mpr ⟨[()], [], rfl, rfl⟩⟩⟩

private lemma witness_lcol_cases (j : LeftmostColIndex unitaryWitnessGrammar ()) :
    j = witnessLCol₀ ∨ j = witnessLCol₁ := by
  rcases j.derived with ⟨s, hs⟩
  have hrm := witness_mem_rules.mp j.rule_mem
  have hrw := hs.toRewrites
  rcases witness_row_cases s with rfl | rfl
  · rw [witnessRow₀, rewrites_singleton_iff] at hrw
    rcases hrm with hr | hr
    · rw [hr] at hrw; exact Or.inl (LeftmostColIndex.ext hrw.2 hr)
    · rw [hr] at hrw; simp [witnessRule₂] at hrw
  · rw [witnessRow₁, rewrites_term_nt_iff] at hrw
    rcases hrm with hr | hr
    · rw [hr] at hrw; simp [witnessRule₁] at hrw
    · rw [hr] at hrw; exact Or.inr (LeftmostColIndex.ext hrw.2 hr)

/-- `unitaryWitnessGrammar` is also unitary under leftmost evolution matrices. -/
theorem unitaryWitnessGrammar_isUnitaryLeftmost : unitaryWitnessGrammar.IsUnitaryLeftmost := by
  rw [QuantumCFG.isUnitaryLeftmost_iff]
  intro ()
  have hdiag := isUnitary_two_diag (unitaryWitnessGrammar.leftmostEvolutionMatrix ())
    witnessRow₀ witnessRow₁ witness_row₀_ne_row₁ witness_row_cases
    witnessLCol₀ witnessLCol₁ (fun h ↦ witness_rules_ne (congrArg LeftmostColIndex.rule h))
    witness_lcol_cases
    (by
      rw [unitaryWitnessGrammar.leftmostEvolutionMatrix_of_rewrites () witnessRow₀ witnessLCol₀
        (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)]
      exact witness_inner_amp_self_one.1)
    (unitaryWitnessGrammar.leftmostEvolutionMatrix_of_not_rewrites () witnessRow₀
      witnessLCol₁ (fun h ↦ by
        have := (rewrites_singleton_iff.mp h.toRewrites).1
        simp [witnessLCol₁, witnessRule₂] at this))
    (unitaryWitnessGrammar.leftmostEvolutionMatrix_of_not_rewrites () witnessRow₁
      witnessLCol₀ (fun h ↦ by
        have := (rewrites_term_nt_iff.mp h.toRewrites).1
        simp [witnessLCol₀, witnessRule₁] at this))
    (by
      rw [unitaryWitnessGrammar.leftmostEvolutionMatrix_of_rewrites () witnessRow₁ witnessLCol₁
        (leftmostRewrites_iff.mpr ⟨[()], [], rfl, rfl⟩)]
      exact witness_inner_amp_self_one.2)
  exact ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2⟩

/-- Standing-hypothesis non-vacuity: there exists a non-degenerate QCFG satisfying *both*
unitarity (unrestricted and leftmost) and the strongest well-formedness conditions. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (N : Type) (n : ℕ) (G : QuantumCFG Unit N n),
      G.IsNonDegenerate ∧ G.IsUnitary ∧ G.IsUnitaryLeftmost ∧
      G.SatisfiesStrongWellFormedness ∧ G.SatisfiesWellFormedness ∧
      G.SatisfiesWeakWellFormedness :=
  ⟨Bool, 2, unitaryWitnessGrammar,
    unitaryWitnessGrammar_isNonDegenerate,
    unitaryWitnessGrammar_isUnitary,
    unitaryWitnessGrammar_isUnitaryLeftmost,
    unitaryWitnessGrammar_satisfiesStrongWellFormedness,
    unitaryWitnessGrammar_satisfiesStrongWellFormedness.toWellFormedness,
    unitaryWitnessGrammar_satisfiesStrongWellFormedness.toWellFormedness.toWeakWellFormedness⟩

/-! ### 2. Refutation of Theorem 1 (`←`): Strongest Well-Formedness Does Not Imply Unitarity -/

/-- Rule `I → a` of `branchingCounterexample`. -/
def branchRule₁ : ContextFreeRule Unit Unit :=
  ⟨(), [Symbol.terminal ()]⟩

/-- Rule `I → a a` of `branchingCounterexample`. -/
def branchRule₂ : ContextFreeRule Unit Unit :=
  ⟨(), [Symbol.terminal (), Symbol.terminal ()]⟩

/-- Non-degenerate 2D QCFG on a single terminal `T = {a}` (`I → a`, `I → aa`) satisfying
`SatisfiesStrongWellFormedness`, yet `U_a` has 1 row and 2 columns with column norm² `1/2 ≠ 1`. -/
noncomputable def branchingCounterexample : QuantumCFG Unit Unit 2 where
  initial := ()
  rules := {branchRule₁, branchRule₂}
  amp := fun r ↦
    if r = branchRule₁ then
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, 0]
    else if r = branchRule₂ then
      WithLp.toLp 2 ![0, (Real.sqrt 2 : ℂ)⁻¹]
    else 0

private lemma branch_rules_ne : branchRule₁ ≠ branchRule₂ := by decide

private lemma branch_mem_rules {r : ContextFreeRule Unit Unit} :
    r ∈ branchingCounterexample.rules ↔ r = branchRule₁ ∨ r = branchRule₂ := by
  change r ∈ ({branchRule₁, branchRule₂} : Finset _) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma branch_amp_r1 :
    branchingCounterexample.amp branchRule₁ = WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, 0] := by
  simp only [branchingCounterexample, ite_true]

private lemma branch_amp_r2 :
    branchingCounterexample.amp branchRule₂ = WithLp.toLp 2 ![0, (Real.sqrt 2 : ℂ)⁻¹] := by
  simp only [branchingCounterexample, branch_rules_ne.symm, ite_false, ite_true]

private lemma branch_generates_iff (s : List (Symbol Unit Unit)) :
    branchingCounterexample.Generates s ↔
      s = [Symbol.nonterminal ()] ∨
      s = [Symbol.terminal ()] ∨
      s = [Symbol.terminal (), Symbol.terminal ()] := by
  constructor
  · intro hs
    refine generates_mem_of_closed (S := { s | s = [Symbol.nonterminal ()] ∨
      s = [Symbol.terminal ()] ∨ s = [Symbol.terminal (), Symbol.terminal ()] })
      (Or.inl rfl) ?_ hs
    intro u hu v ⟨r, hr, hrw⟩
    rw [branch_mem_rules] at hr
    rcases hu with rfl | rfl | rfl
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl
      · exact Or.inr (Or.inl hrw.2)
      · exact Or.inr (Or.inr hrw.2)
    · have ht : ([Symbol.terminal ()] : List (Symbol Unit Unit)) =
          ([()] : List Unit).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
    · have ht : ([Symbol.terminal (), Symbol.terminal ()] : List (Symbol Unit Unit)) =
          ([(), ()] : List Unit).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
  · rintro (rfl | rfl | rfl)
    · exact ContextFreeGrammar.Derives.refl _
    · exact ContextFreeGrammar.Produces.single ⟨branchRule₁, branch_mem_rules.mpr (Or.inl rfl),
        rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · exact ContextFreeGrammar.Produces.single ⟨branchRule₂, branch_mem_rules.mpr (Or.inr rfl),
        rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩

/-- `branchingCounterexample` satisfies `IsNonDegenerate`. -/
theorem branchingCounterexample_isNonDegenerate : branchingCounterexample.IsNonDegenerate where
  dim_pos := by decide
  nonempty_term := ⟨()⟩
  term_used := fun () ↦ ⟨[()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((branch_generates_iff _).mpr (Or.inr (Or.inl rfl))), by simp⟩
  nt_reachable := fun () ↦ ⟨[Symbol.nonterminal ()],
    (branch_generates_iff _).mpr (Or.inl rfl), by simp⟩
  nt_productive := fun () ↦ ⟨[()], (branch_generates_iff _).mpr (Or.inr (Or.inl rfl))⟩
  no_epsilon := fun r hr ↦ by
    rw [branch_mem_rules] at hr
    rcases hr with rfl | rfl <;> simp [branchRule₁, branchRule₂]
  nonempty_lang := ⟨[()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((branch_generates_iff _).mpr (Or.inr (Or.inl rfl)))⟩
  finite_sentential := by
    have heq : { s | branchingCounterexample.Generates s } =
        {[Symbol.nonterminal ()], [Symbol.terminal ()],
          [Symbol.terminal (), Symbol.terminal ()]} := by
      ext s
      simp only [Set.mem_ofPred_eq, branch_generates_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [heq]
    exact (Set.finite_singleton _).insert _ |>.insert _

/-- `branchingCounterexample` satisfies the strongest well-formedness criteria. -/
theorem branchingCounterexample_satisfiesStrongWellFormedness :
    branchingCounterexample.SatisfiesStrongWellFormedness := by
  refine ⟨?_, ?_, ?_⟩
  · rw [QuantumCFG.satisfiesRowNorm_iff]
    intro ()
    have hfilt : branchingCounterexample.rules.filter (fun r ↦ r.input = ()) =
        {branchRule₁, branchRule₂} := by
      ext r
      simp only [Finset.mem_filter, branch_mem_rules, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
    rw [hfilt, Finset.sum_pair branch_rules_ne, branch_amp_r1, branch_amp_r2]
    simp only [norm_sq_vec2, norm_zero, zero_pow two_ne_zero, add_zero, zero_add,
      norm_sq_inv_sqrt_two]
    norm_num
  · rw [QuantumCFG.satisfiesStrongSeparabilityA_iff]
    intro r₁ hr₁ r₂ hr₂ hne
    rw [branch_mem_rules] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact (hne rfl).elim
    · rw [areOrthogonal_iff, branch_amp_r1, branch_amp_r2, inner_vec2, map_zero]; ring
    · rw [areOrthogonal_iff, branch_amp_r2, branch_amp_r1, inner_vec2, map_zero]; ring
    · exact (hne rfl).elim
  · rw [QuantumCFG.satisfiesPairwiseSeparabilityB_iff]
    intro _ r₁ r₂ hr₁ hr₂ _ _ hlen
    rw [branch_mem_rules] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact (hlen rfl).elim
    · rw [areOrthogonal_iff, branch_amp_r1, branch_amp_r2, inner_vec2, map_zero]; ring
    · rw [areOrthogonal_iff, branch_amp_r2, branch_amp_r1, inner_vec2, map_zero]; ring
    · exact (hlen rfl).elim

private def branchRow₀ : RowIndex branchingCounterexample :=
  ⟨[Symbol.nonterminal ()], (branch_generates_iff _).mpr (Or.inl rfl), ⟨(), by simp⟩⟩

private lemma branch_row_unique (i : RowIndex branchingCounterexample) : i = branchRow₀ := by
  rcases (branch_generates_iff i.form).mp i.generates with h | h | h
  · exact RowIndex.ext h
  · rcases i.hasNonterminal with ⟨A, hA⟩
    rw [h] at hA; simp only [List.mem_singleton, reduceCtorEq] at hA
  · rcases i.hasNonterminal with ⟨A, hA⟩
    rw [h] at hA; simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at hA

/-- `branchingCounterexample` is NOT unitary (`U_a` has column norm² `1/2 ≠ 1`). -/
theorem branchingCounterexample_not_isUnitary : ¬ branchingCounterexample.IsUnitary := by
  intro hU
  let col₁ : ColIndex branchingCounterexample () :=
    ⟨[Symbol.terminal ()], branchRule₁, branch_mem_rules.mpr (Or.inl rfl), by simp,
      ⟨branchRow₀, rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
  have hcol := (branchingCounterexample.isUnitary_iff.mp hU ()).col_norm col₁
  have htsum :
      ∑' i : RowIndex branchingCounterexample,
        inner ℂ (branchingCounterexample.evolutionMatrix () i col₁)
          (branchingCounterexample.evolutionMatrix () i col₁) =
      inner ℂ (branchingCounterexample.evolutionMatrix () branchRow₀ col₁)
        (branchingCounterexample.evolutionMatrix () branchRow₀ col₁) :=
    tsum_eq_single branchRow₀ fun i hi ↦ (hi (branch_row_unique i)).elim
  rw [htsum, branchingCounterexample.evolutionMatrix_of_rewrites () branchRow₀ col₁
    (rewrites_singleton_iff.mpr ⟨rfl, rfl⟩)] at hcol
  change inner ℂ (branchingCounterexample.amp branchRule₁)
      (branchingCounterexample.amp branchRule₁) = 1 at hcol
  rw [branch_amp_r1, inner_vec2, map_zero, mul_zero, add_zero, conj_inv_sqrt_two_mul] at hcol
  norm_num at hcol

/-- `branchingCounterexample` is also NOT unitary under leftmost evolution matrices. -/
theorem branchingCounterexample_not_isUnitaryLeftmost :
    ¬ branchingCounterexample.IsUnitaryLeftmost := by
  intro hU
  let col₁ : LeftmostColIndex branchingCounterexample () :=
    ⟨[Symbol.terminal ()], branchRule₁, branch_mem_rules.mpr (Or.inl rfl), by simp,
      ⟨branchRow₀, leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩
  have hcol := (branchingCounterexample.isUnitaryLeftmost_iff.mp hU ()).col_norm col₁
  have htsum :
      ∑' i : RowIndex branchingCounterexample,
        inner ℂ (branchingCounterexample.leftmostEvolutionMatrix () i col₁)
          (branchingCounterexample.leftmostEvolutionMatrix () i col₁) =
      inner ℂ (branchingCounterexample.leftmostEvolutionMatrix () branchRow₀ col₁)
        (branchingCounterexample.leftmostEvolutionMatrix () branchRow₀ col₁) :=
    tsum_eq_single branchRow₀ fun i hi ↦ (hi (branch_row_unique i)).elim
  rw [htsum, branchingCounterexample.leftmostEvolutionMatrix_of_rewrites () branchRow₀ col₁
    (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)] at hcol
  change inner ℂ (branchingCounterexample.amp branchRule₁)
      (branchingCounterexample.amp branchRule₁) = 1 at hcol
  rw [branch_amp_r1, inner_vec2, map_zero, mul_zero, add_zero, conj_inv_sqrt_two_mul] at hcol
  norm_num at hcol

/-! ### 3. Scalar (`dim = 1`) Refutation of Theorem 1 (`←`) -/

/-- Rule `0 → a 1` of `scalarBranchingCounterexample`. -/
def scalarRule₁ : ContextFreeRule Unit (Fin 3) :=
  ⟨0, [Symbol.terminal (), Symbol.nonterminal 1]⟩

/-- Rule `0 → a 2` of `scalarBranchingCounterexample`. -/
def scalarRule₂ : ContextFreeRule Unit (Fin 3) :=
  ⟨0, [Symbol.terminal (), Symbol.nonterminal 2]⟩

/-- Rule `1 → a a` of `scalarBranchingCounterexample`. -/
def scalarRule₃ : ContextFreeRule Unit (Fin 3) :=
  ⟨1, [Symbol.terminal (), Symbol.terminal ()]⟩

/-- Rule `2 → a a a` of `scalarBranchingCounterexample`. -/
def scalarRule₄ : ContextFreeRule Unit (Fin 3) :=
  ⟨2, [Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()]⟩

/-- Non-degenerate scalar (`dim = 1`) QCFG on `T = {a}` satisfying `SatisfiesWellFormedness`,
yet `U_a` is `3 × 4` with column norm² `1/2 ≠ 1`. -/
noncomputable def scalarBranchingCounterexample : QuantumCFG Unit (Fin 3) 1 where
  initial := 0
  rules := {scalarRule₁, scalarRule₂, scalarRule₃, scalarRule₄}
  amp := fun r ↦
    if r = scalarRule₁ ∨ r = scalarRule₂ then
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹]
    else
      WithLp.toLp 2 ![1]

private lemma scalar_mem_rules {r : ContextFreeRule Unit (Fin 3)} :
    r ∈ scalarBranchingCounterexample.rules ↔
      r = scalarRule₁ ∨ r = scalarRule₂ ∨ r = scalarRule₃ ∨ r = scalarRule₄ := by
  change r ∈ ({scalarRule₁, scalarRule₂, scalarRule₃, scalarRule₄} : Finset _) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma scalar_amp_r1 :
    scalarBranchingCounterexample.amp scalarRule₁ = WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹] := by
  simp only [scalarBranchingCounterexample, true_or, ite_true]

private lemma scalar_amp_r2 :
    scalarBranchingCounterexample.amp scalarRule₂ = WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹] := by
  simp only [scalarBranchingCounterexample, or_true, ite_true]

private lemma scalar_amp_r3 :
    scalarBranchingCounterexample.amp scalarRule₃ = WithLp.toLp 2 ![1] := by
  have h1 : scalarRule₃ ≠ scalarRule₁ := by decide
  have h2 : scalarRule₃ ≠ scalarRule₂ := by decide
  simp only [scalarBranchingCounterexample, h1, h2, or_self, ite_false]

private lemma scalar_amp_r4 :
    scalarBranchingCounterexample.amp scalarRule₄ = WithLp.toLp 2 ![1] := by
  have h1 : scalarRule₄ ≠ scalarRule₁ := by decide
  have h2 : scalarRule₄ ≠ scalarRule₂ := by decide
  simp only [scalarBranchingCounterexample, h1, h2, or_self, ite_false]

private lemma scalar_generates_iff (s : List (Symbol Unit (Fin 3))) :
    scalarBranchingCounterexample.Generates s ↔
      s = [Symbol.nonterminal 0] ∨
      s = [Symbol.terminal (), Symbol.nonterminal 1] ∨
      s = [Symbol.terminal (), Symbol.nonterminal 2] ∨
      s = [Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] ∨
      s = [Symbol.terminal (), Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] := by
  constructor
  · intro hs
    refine generates_mem_of_closed (S := { s |
      s = [Symbol.nonterminal 0] ∨
      s = [Symbol.terminal (), Symbol.nonterminal 1] ∨
      s = [Symbol.terminal (), Symbol.nonterminal 2] ∨
      s = [Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] ∨
      s = [Symbol.terminal (), Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] })
      (Or.inl rfl) ?_ hs
    intro u hu v ⟨r, hr, hrw⟩
    rw [scalar_mem_rules] at hr
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hrw.2)
      · exact Or.inr (Or.inr (Or.inl hrw.2))
      · simp [scalarRule₃] at hrw
      · simp [scalarRule₄] at hrw
    · rw [rewrites_term_nt_iff] at hrw
      rcases hr with rfl | rfl | rfl | rfl
      · simp [scalarRule₁] at hrw
      · simp [scalarRule₂] at hrw
      · exact Or.inr (Or.inr (Or.inr (Or.inl hrw.2)))
      · simp [scalarRule₄] at hrw
    · rw [rewrites_term_nt_iff] at hrw
      rcases hr with rfl | rfl | rfl | rfl
      · simp [scalarRule₁] at hrw
      · simp [scalarRule₂] at hrw
      · simp [scalarRule₃] at hrw
      · exact Or.inr (Or.inr (Or.inr (Or.inr hrw.2)))
    · have ht : ([Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] :
          List (Symbol Unit (Fin 3))) = ([(), (), ()] : List Unit).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
    · have ht : ([Symbol.terminal (), Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] :
          List (Symbol Unit (Fin 3))) = ([(), (), (), ()] : List Unit).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ContextFreeGrammar.Derives.refl _
    · exact ContextFreeGrammar.Produces.single ⟨scalarRule₁, scalar_mem_rules.mpr (Or.inl rfl),
        rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · exact ContextFreeGrammar.Produces.single ⟨scalarRule₂,
        scalar_mem_rules.mpr (Or.inr (Or.inl rfl)), rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · refine ContextFreeGrammar.Derives.trans_produces
        (ContextFreeGrammar.Produces.single ⟨scalarRule₁, scalar_mem_rules.mpr (Or.inl rfl),
          rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩)
        ⟨scalarRule₃, scalar_mem_rules.mpr (Or.inr (Or.inr (Or.inl rfl))),
          rewrites_term_nt_iff.mpr ⟨rfl, rfl⟩⟩
    · refine ContextFreeGrammar.Derives.trans_produces
        (ContextFreeGrammar.Produces.single ⟨scalarRule₂,
          scalar_mem_rules.mpr (Or.inr (Or.inl rfl)), rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩)
        ⟨scalarRule₄, scalar_mem_rules.mpr (Or.inr (Or.inr (Or.inr rfl))),
          rewrites_term_nt_iff.mpr ⟨rfl, rfl⟩⟩

/-- `scalarBranchingCounterexample` satisfies `IsNonDegenerate`. -/
theorem scalarBranchingCounterexample_isNonDegenerate :
    scalarBranchingCounterexample.IsNonDegenerate where
  dim_pos := by decide
  nonempty_term := ⟨()⟩
  term_used := fun () ↦ ⟨[(), (), ()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((scalar_generates_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp⟩
  nt_reachable := fun A ↦ by
    fin_cases A
    · exact ⟨[Symbol.nonterminal 0], (scalar_generates_iff _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨[Symbol.terminal (), Symbol.nonterminal 1],
        (scalar_generates_iff _).mpr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨[Symbol.terminal (), Symbol.nonterminal 2],
        (scalar_generates_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
  nt_productive := fun A ↦ by
    fin_cases A
    · exact ⟨[(), (), ()], (scalar_generates_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨[(), ()], ContextFreeGrammar.Produces.single ⟨scalarRule₃,
        scalar_mem_rules.mpr (Or.inr (Or.inr (Or.inl rfl))),
        rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨[(), (), ()], ContextFreeGrammar.Produces.single ⟨scalarRule₄,
        scalar_mem_rules.mpr (Or.inr (Or.inr (Or.inr rfl))),
        rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
  no_epsilon := fun r hr ↦ by
    rw [scalar_mem_rules] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [scalarRule₁, scalarRule₂, scalarRule₃,
      scalarRule₄]
  nonempty_lang := ⟨[(), (), ()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((scalar_generates_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  finite_sentential := by
    have heq : { s | scalarBranchingCounterexample.Generates s } =
        {[Symbol.nonterminal 0], [Symbol.terminal (), Symbol.nonterminal 1],
          [Symbol.terminal (), Symbol.nonterminal 2],
          [Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()],
          [Symbol.terminal (), Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()]} := by
      ext s
      simp only [Set.mem_ofPred_eq, scalar_generates_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [heq]
    exact (Set.finite_singleton _).insert _ |>.insert _ |>.insert _ |>.insert _

private lemma scalar_rule_of_rewrites {s w : List (Symbol Unit (Fin 3))}
    {r : ContextFreeRule Unit (Fin 3)}
    (hs : scalarBranchingCounterexample.Generates s)
    (hr : r ∈ scalarBranchingCounterexample.rules)
    (hrw : r.Rewrites s w) :
    (r = scalarRule₁ ∧ s = [Symbol.nonterminal 0] ∧
      w = [Symbol.terminal (), Symbol.nonterminal 1]) ∨
    (r = scalarRule₂ ∧ s = [Symbol.nonterminal 0] ∧
      w = [Symbol.terminal (), Symbol.nonterminal 2]) ∨
    (r = scalarRule₃ ∧ s = [Symbol.terminal (), Symbol.nonterminal 1] ∧
      w = [Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()]) ∨
    (r = scalarRule₄ ∧ s = [Symbol.terminal (), Symbol.nonterminal 2] ∧
      w = [Symbol.terminal (), Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()]) := by
  rw [scalar_mem_rules] at hr
  rcases (scalar_generates_iff s).mp hs with rfl | rfl | rfl | rfl | rfl
  · rw [rewrites_singleton_iff] at hrw
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl, hrw.2⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hrw.2⟩)
    · simp [scalarRule₃] at hrw
    · simp [scalarRule₄] at hrw
  · rw [rewrites_term_nt_iff] at hrw
    rcases hr with rfl | rfl | rfl | rfl
    · simp [scalarRule₁] at hrw
    · simp [scalarRule₂] at hrw
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hrw.2⟩))
    · simp [scalarRule₄] at hrw
  · rw [rewrites_term_nt_iff] at hrw
    rcases hr with rfl | rfl | rfl | rfl
    · simp [scalarRule₁] at hrw
    · simp [scalarRule₂] at hrw
    · simp [scalarRule₃] at hrw
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hrw.2⟩))
  · have ht : ([Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] :
        List (Symbol Unit (Fin 3))) = ([(), (), ()] : List Unit).map Symbol.terminal := rfl
    rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
  · have ht : ([Symbol.terminal (), Symbol.terminal (), Symbol.terminal (), Symbol.terminal ()] :
        List (Symbol Unit (Fin 3))) = ([(), (), (), ()] : List Unit).map Symbol.terminal := rfl
    rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim

/-- `scalarBranchingCounterexample` satisfies `SatisfiesWellFormedness`. -/
theorem scalarBranchingCounterexample_satisfiesWellFormedness :
    scalarBranchingCounterexample.SatisfiesWellFormedness := by
  refine ⟨?_, ?_, ?_⟩
  · rw [QuantumCFG.satisfiesRowNorm_iff]
    intro A
    fin_cases A
    · have hfilt : scalarBranchingCounterexample.rules.filter (fun r ↦ r.input = 0) =
          {scalarRule₁, scalarRule₂} := by
        ext r
        simp only [Finset.mem_filter, scalar_mem_rules, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [scalarRule₃] at h
          · simp [scalarRule₄] at h
        · rintro (rfl | rfl) <;> exact ⟨by simp, rfl⟩
      have hne : scalarRule₁ ≠ scalarRule₂ := by decide
      dsimp only
      change ∑ r ∈ scalarBranchingCounterexample.rules with r.input = 0,
        ‖scalarBranchingCounterexample.amp r‖ ^ 2 = 1
      rw [hfilt, Finset.sum_pair hne, scalar_amp_r1, scalar_amp_r2, norm_sq_vec1,
        norm_sq_inv_sqrt_two]
      norm_num
    · have hfilt : scalarBranchingCounterexample.rules.filter (fun r ↦ r.input = 1) =
          {scalarRule₃} := by
        ext r
        simp only [Finset.mem_filter, scalar_mem_rules, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h⟩
          · simp [scalarRule₁] at h
          · simp [scalarRule₂] at h
          · rfl
          · simp [scalarRule₄] at h
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      dsimp only
      change ∑ r ∈ scalarBranchingCounterexample.rules with r.input = 1,
        ‖scalarBranchingCounterexample.amp r‖ ^ 2 = 1
      rw [hfilt, Finset.sum_singleton, scalar_amp_r3, norm_sq_vec1, norm_one, one_pow]
    · have hfilt : scalarBranchingCounterexample.rules.filter (fun r ↦ r.input = 2) =
          {scalarRule₄} := by
        ext r
        simp only [Finset.mem_filter, scalar_mem_rules, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h⟩
          · simp [scalarRule₁] at h
          · simp [scalarRule₂] at h
          · simp [scalarRule₃] at h
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      dsimp only
      change ∑ r ∈ scalarBranchingCounterexample.rules with r.input = 2,
        ‖scalarBranchingCounterexample.amp r‖ ^ 2 = 1
      rw [hfilt, Finset.sum_singleton, scalar_amp_r4, norm_sq_vec1, norm_one, one_pow]
  · rw [QuantumCFG.satisfiesSeparabilityA_iff]
    intro w s₁ s₂ r₁ r₂ hs₁ hs₂ hr₁ hr₂ hne hw₁ hw₂
    rcases scalar_rule_of_rewrites hs₁ hr₁ hw₁ with
      ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases scalar_rule_of_rewrites hs₂ hr₂ hw₂ with
      ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;>
    first | exact (hne rfl).elim | simp at h
  · rw [QuantumCFG.satisfiesPairwiseSeparabilityB_iff]
    intro A r₁ r₂ hr₁ hr₂ hi₁ hi₂ hlen
    rw [scalar_mem_rules] at hr₁ hr₂
    have heq : r₁.input = r₂.input := hi₁.trans hi₂.symm
    rcases hr₁ with rfl | rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl | rfl <;>
      simp [scalarRule₁, scalarRule₂, scalarRule₃, scalarRule₄] at heq hlen

private def scalarRow₀ : RowIndex scalarBranchingCounterexample :=
  ⟨[Symbol.nonterminal 0], (scalar_generates_iff _).mpr (Or.inl rfl), ⟨0, by simp⟩⟩

/-- `scalarBranchingCounterexample` is NOT unitary (`dim = 1`, column norm² = `1/2 ≠ 1`). -/
theorem scalarBranchingCounterexample_not_isUnitary :
    ¬ scalarBranchingCounterexample.IsUnitary := by
  intro hU
  let col₁ : ColIndex scalarBranchingCounterexample () :=
    ⟨[Symbol.terminal (), Symbol.nonterminal 1], scalarRule₁,
      scalar_mem_rules.mpr (Or.inl rfl), by simp,
      ⟨scalarRow₀, rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
  have hcol := (scalarBranchingCounterexample.isUnitary_iff.mp hU ()).col_norm col₁
  have htsum :
      ∑' i : RowIndex scalarBranchingCounterexample,
        inner ℂ (scalarBranchingCounterexample.evolutionMatrix () i col₁)
          (scalarBranchingCounterexample.evolutionMatrix () i col₁) =
      inner ℂ (scalarBranchingCounterexample.evolutionMatrix () scalarRow₀ col₁)
        (scalarBranchingCounterexample.evolutionMatrix () scalarRow₀ col₁) := by
    refine tsum_eq_single scalarRow₀ fun i hi ↦ ?_
    have hnot : ¬ col₁.rule.Rewrites i.form col₁.form := by
      intro hrw
      rcases scalar_rule_of_rewrites i.generates col₁.rule_mem hrw with
        ⟨_, hs, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact hi (RowIndex.ext hs)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    rw [scalarBranchingCounterexample.evolutionMatrix_of_not_rewrites () i col₁ hnot,
      inner_zero_left]
  rw [htsum, scalarBranchingCounterexample.evolutionMatrix_of_rewrites () scalarRow₀ col₁
    (rewrites_singleton_iff.mpr ⟨rfl, rfl⟩)] at hcol
  change inner ℂ (scalarBranchingCounterexample.amp scalarRule₁)
      (scalarBranchingCounterexample.amp scalarRule₁) = 1 at hcol
  rw [scalar_amp_r1, inner_vec1, conj_inv_sqrt_two_mul] at hcol
  norm_num at hcol

/-- `scalarBranchingCounterexample` is also NOT unitary under leftmost evolution matrices. -/
theorem scalarBranchingCounterexample_not_isUnitaryLeftmost :
    ¬ scalarBranchingCounterexample.IsUnitaryLeftmost := by
  intro hU
  let col₁ : LeftmostColIndex scalarBranchingCounterexample () :=
    ⟨[Symbol.terminal (), Symbol.nonterminal 1], scalarRule₁,
      scalar_mem_rules.mpr (Or.inl rfl), by simp,
      ⟨scalarRow₀, leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩
  have hcol := (scalarBranchingCounterexample.isUnitaryLeftmost_iff.mp hU ()).col_norm col₁
  have htsum :
      ∑' i : RowIndex scalarBranchingCounterexample,
        inner ℂ (scalarBranchingCounterexample.leftmostEvolutionMatrix () i col₁)
          (scalarBranchingCounterexample.leftmostEvolutionMatrix () i col₁) =
      inner ℂ (scalarBranchingCounterexample.leftmostEvolutionMatrix () scalarRow₀ col₁)
        (scalarBranchingCounterexample.leftmostEvolutionMatrix () scalarRow₀ col₁) := by
    refine tsum_eq_single scalarRow₀ fun i hi ↦ ?_
    have hnot : ¬ LeftmostRewrites col₁.rule i.form col₁.form := by
      intro hrw
      rcases scalar_rule_of_rewrites i.generates col₁.rule_mem hrw.toRewrites with
        ⟨_, hs, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact hi (RowIndex.ext hs)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    rw [scalarBranchingCounterexample.leftmostEvolutionMatrix_of_not_rewrites () i col₁ hnot,
      inner_zero_left]
  rw [htsum, scalarBranchingCounterexample.leftmostEvolutionMatrix_of_rewrites () scalarRow₀ col₁
    (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)] at hcol
  change inner ℂ (scalarBranchingCounterexample.amp scalarRule₁)
      (scalarBranchingCounterexample.amp scalarRule₁) = 1 at hcol
  rw [scalar_amp_r1, inner_vec1, conj_inv_sqrt_two_mul] at hcol
  norm_num at hcol

/-! ### 4. Two-Terminal Zero-Row Obstruction (`twoTerminalCounterexample`) -/

/-- Rule `I → a B` of `twoTerminalCounterexample`. -/
def twoTermRule₁ : ContextFreeRule Bool Bool :=
  ⟨false, [Symbol.terminal false, Symbol.nonterminal true]⟩

/-- Rule `B → b` of `twoTerminalCounterexample`. -/
def twoTermRule₂ : ContextFreeRule Bool Bool :=
  ⟨true, [Symbol.terminal true]⟩

/-- Deterministic 2D QCFG on two terminals `{a, b}` (`I → a B`, `B → b`) with one rule per
nonterminal. Satisfies `IsNonDegenerate` and `SatisfiesStrongWellFormedness`, yet row `I` of `U_b`
is identically zero. -/
noncomputable def twoTerminalCounterexample : QuantumCFG Bool Bool 2 where
  initial := false
  rules := {twoTermRule₁, twoTermRule₂}
  amp := fun r ↦
    if r = twoTermRule₁ then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]

private lemma twoTerm_mem_rules {r : ContextFreeRule Bool Bool} :
    r ∈ twoTerminalCounterexample.rules ↔ r = twoTermRule₁ ∨ r = twoTermRule₂ := by
  change r ∈ ({twoTermRule₁, twoTermRule₂} : Finset _) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma twoTerm_amp_r1 :
    twoTerminalCounterexample.amp twoTermRule₁ = WithLp.toLp 2 ![1, 0] := by
  simp only [twoTerminalCounterexample, ite_true]

private lemma twoTerm_amp_r2 :
    twoTerminalCounterexample.amp twoTermRule₂ = WithLp.toLp 2 ![0, 1] := by
  have hne : twoTermRule₂ ≠ twoTermRule₁ := by decide
  simp only [twoTerminalCounterexample, hne, ite_false]

private lemma twoTerm_generates_iff (s : List (Symbol Bool Bool)) :
    twoTerminalCounterexample.Generates s ↔
      s = [Symbol.nonterminal false] ∨
      s = [Symbol.terminal false, Symbol.nonterminal true] ∨
      s = [Symbol.terminal false, Symbol.terminal true] := by
  constructor
  · intro hs
    refine generates_mem_of_closed (S := { s |
      s = [Symbol.nonterminal false] ∨
      s = [Symbol.terminal false, Symbol.nonterminal true] ∨
      s = [Symbol.terminal false, Symbol.terminal true] }) (Or.inl rfl) ?_ hs
    intro u hu v ⟨r, hr, hrw⟩
    rw [twoTerm_mem_rules] at hr
    rcases hu with rfl | rfl | rfl
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl
      · exact Or.inr (Or.inl hrw.2)
      · simp [twoTermRule₂] at hrw
    · rw [rewrites_term_nt_iff] at hrw
      rcases hr with rfl | rfl
      · simp [twoTermRule₁] at hrw
      · exact Or.inr (Or.inr hrw.2)
    · have ht : ([Symbol.terminal false, Symbol.terminal true] : List (Symbol Bool Bool)) =
          ([false, true] : List Bool).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
  · rintro (rfl | rfl | rfl)
    · exact ContextFreeGrammar.Derives.refl _
    · exact ContextFreeGrammar.Produces.single ⟨twoTermRule₁,
        twoTerm_mem_rules.mpr (Or.inl rfl), rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · refine ContextFreeGrammar.Derives.trans_produces
        (ContextFreeGrammar.Produces.single ⟨twoTermRule₁,
          twoTerm_mem_rules.mpr (Or.inl rfl), rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩)
        ⟨twoTermRule₂, twoTerm_mem_rules.mpr (Or.inr rfl), rewrites_term_nt_iff.mpr ⟨rfl, rfl⟩⟩

/-- `twoTerminalCounterexample` satisfies `IsNonDegenerate`. -/
theorem twoTerminalCounterexample_isNonDegenerate :
    twoTerminalCounterexample.IsNonDegenerate where
  dim_pos := by decide
  nonempty_term := ⟨false⟩
  term_used := fun a ↦ ⟨[false, true], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((twoTerm_generates_iff _).mpr (Or.inr (Or.inr rfl))), by cases a <;> simp⟩
  nt_reachable := fun A ↦ by
    cases A
    · exact ⟨[Symbol.nonterminal false], (twoTerm_generates_iff _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨[Symbol.terminal false, Symbol.nonterminal true],
        (twoTerm_generates_iff _).mpr (Or.inr (Or.inl rfl)), by simp⟩
  nt_productive := fun A ↦ by
    cases A
    · exact ⟨[false, true], (twoTerm_generates_iff _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨[true], ContextFreeGrammar.Produces.single ⟨twoTermRule₂,
        twoTerm_mem_rules.mpr (Or.inr rfl), rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
  no_epsilon := fun r hr ↦ by
    rw [twoTerm_mem_rules] at hr
    rcases hr with rfl | rfl <;> simp [twoTermRule₁, twoTermRule₂]
  nonempty_lang := ⟨[false, true], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((twoTerm_generates_iff _).mpr (Or.inr (Or.inr rfl)))⟩
  finite_sentential := by
    have heq : { s | twoTerminalCounterexample.Generates s } =
        {[Symbol.nonterminal false], [Symbol.terminal false, Symbol.nonterminal true],
          [Symbol.terminal false, Symbol.terminal true]} := by
      ext s
      simp only [Set.mem_ofPred_eq, twoTerm_generates_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
    rw [heq]
    exact (Set.finite_singleton _).insert _ |>.insert _

/-- `twoTerminalCounterexample` satisfies the strongest well-formedness criteria. -/
theorem twoTerminalCounterexample_satisfiesStrongWellFormedness :
    twoTerminalCounterexample.SatisfiesStrongWellFormedness := by
  refine ⟨?_, ?_, ?_⟩
  · rw [QuantumCFG.satisfiesRowNorm_iff]
    intro A
    cases A
    · have hfilt : twoTerminalCounterexample.rules.filter (fun r ↦ r.input = false) =
          {twoTermRule₁} := by
        ext r
        simp only [Finset.mem_filter, twoTerm_mem_rules, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · simp [twoTermRule₂] at h
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton, twoTerm_amp_r1, norm_sq_vec2]
      norm_num
    · have hfilt : twoTerminalCounterexample.rules.filter (fun r ↦ r.input = true) =
          {twoTermRule₂} := by
        ext r
        simp only [Finset.mem_filter, twoTerm_mem_rules, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · simp [twoTermRule₁] at h
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton, twoTerm_amp_r2, norm_sq_vec2]
      norm_num
  · rw [QuantumCFG.satisfiesStrongSeparabilityA_iff]
    intro r₁ hr₁ r₂ hr₂ hne'
    rw [twoTerm_mem_rules] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact (hne' rfl).elim
    · rw [areOrthogonal_iff, twoTerm_amp_r1, twoTerm_amp_r2, inner_vec2]; norm_num
    · rw [areOrthogonal_iff, twoTerm_amp_r2, twoTerm_amp_r1, inner_vec2]; norm_num
    · exact (hne' rfl).elim
  · rw [QuantumCFG.satisfiesPairwiseSeparabilityB_iff]
    intro A r₁ r₂ hr₁ hr₂ hi₁ hi₂ hlen
    rw [twoTerm_mem_rules] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;>
      simp_all [twoTermRule₁, twoTermRule₂]

/-- Row `I` of `U_b` in `twoTerminalCounterexample` is identically zero, so `U_b` is not unitary. -/
theorem twoTerminalCounterexample_not_isUnitaryEvolution_b :
    ¬ twoTerminalCounterexample.IsUnitaryEvolution true := by
  intro hU
  let row₀ : RowIndex twoTerminalCounterexample :=
    ⟨[Symbol.nonterminal false], (twoTerm_generates_iff _).mpr (Or.inl rfl), ⟨false, by simp⟩⟩
  have hrow := hU.row_norm row₀
  have hzero : (fun j : ColIndex twoTerminalCounterexample true ↦
      inner ℂ (twoTerminalCounterexample.evolutionMatrix true row₀ j)
        (twoTerminalCounterexample.evolutionMatrix true row₀ j)) = fun _ ↦ 0 := by
    funext j
    have hnot : ¬ j.rule.Rewrites row₀.form j.form := by
      intro hrw
      rw [rewrites_singleton_iff] at hrw
      have hrm := twoTerm_mem_rules.mp j.rule_mem
      rcases hrm with hr | hr
      · rw [hr] at hrw
        have ht := j.hasTerminal
        rw [hrw.2] at ht
        simp [twoTermRule₁] at ht
      · rw [hr] at hrw
        simp [twoTermRule₂] at hrw
    rw [twoTerminalCounterexample.evolutionMatrix_of_not_rewrites true row₀ j hnot, inner_zero_left]
  rw [hzero, tsum_zero] at hrow
  exact zero_ne_one hrow

end Papers.arxiv_2505_13937
