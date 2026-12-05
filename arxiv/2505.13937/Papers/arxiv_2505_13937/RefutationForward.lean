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

public import Papers.arxiv_2505_13937.Refutation

import Mathlib.Tactic.NormNum

/-!
# Forward Refutation and Headline Disproofs of Theorem 1 (`arXiv:2505.13937`)

This file complements `Papers.arxiv_2505_13937.Refutation` by proving under standard Lean axioms
that the **forward direction** (`Unitarity → WellFormedness`) of Theorem 1 (`main.tex:236-243`)
also fails on finite, non-degenerate scalar (`dim = 1`) QCFGs, and assembling the headline Case-2
refutation theorems:

* `unitaryNotWellFormedCounterexample` (`I → A`, `I → aa`, `A → a`, amplitudes `1`): satisfies
  `IsNonDegenerate`, `IsUnitary`, and `IsUnitaryLeftmost` (`U_a = I₂`), yet violates both
  Condition (1) (`∑ |c|² = 2 ≠ 1`) and literal sum-form Condition (2b) (`2 ≠ 0`).
* `unitaryNotSepACounterexample` (`I → A`, `I → a`, `A → a`, amplitudes `1`): satisfies
  `IsNonDegenerate` and `IsUnitary` (`U_a = I₂`), yet violates Condition (2a) (both pairwise and
  in sum form).
* `theorem_1_refuted_backward`, `theorem_1_refuted_backward_scalar`, `theorem_1_refuted_forward`,
  and `theorem_1_refuted_iff`: headline Case-2 refutations of Theorem 1 (`main.tex:236-243`).
-/

public section

namespace Papers.arxiv_2505_13937

open scoped InnerProductSpace Matrix

private lemma norm_sq_vec1' (z : ℂ) :
    ‖(WithLp.toLp 2 ![z] : EuclideanSpace ℂ (Fin 1))‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  rfl

private lemma inner_vec1' (z w : ℂ) :
    inner ℂ (WithLp.toLp 2 ![z] : EuclideanSpace ℂ (Fin 1))
      (WithLp.toLp 2 ![w] : EuclideanSpace ℂ (Fin 1)) =
      starRingEnd ℂ z * w := by
  rw [inner_eq_sum_conj_mul, Fin.sum_univ_one]
  rfl

/-! ### 1. Forward Counterexample Failing Condition (1) and Condition (2b) -/

/-- Rule `I → A` of `unitaryNotWellFormedCounterexample`. -/
def unfRule₁ : ContextFreeRule Unit Bool :=
  ⟨false, [Symbol.nonterminal true]⟩

/-- Rule `I → a a` of `unitaryNotWellFormedCounterexample`. -/
def unfRule₂ : ContextFreeRule Unit Bool :=
  ⟨false, [Symbol.terminal (), Symbol.terminal ()]⟩

/-- Rule `A → a` of `unitaryNotWellFormedCounterexample`. -/
def unfRule₃ : ContextFreeRule Unit Bool :=
  ⟨true, [Symbol.terminal ()]⟩

/-- Non-degenerate scalar (`dim = 1`) QCFG (`I → A`, `I → aa`, `A → a`, amplitudes `1`).
Its evolution matrix `U_a` is the `2 × 2` identity matrix (`IsUnitary` and `IsUnitaryLeftmost`),
yet both Condition (1) (`∑ |c|² = 2 ≠ 1`) and literal sum-form Condition (2b) (`2 ≠ 0`) fail. -/
noncomputable def unitaryNotWellFormedCounterexample : QuantumCFG Unit Bool 1 where
  initial := false
  rules := {unfRule₁, unfRule₂, unfRule₃}
  amp := fun _ ↦ WithLp.toLp 2 ![1]

private lemma unf_generates_iff (s : List (Symbol Unit Bool)) :
    unitaryNotWellFormedCounterexample.Generates s ↔
      s = [Symbol.nonterminal false] ∨
      s = [Symbol.nonterminal true] ∨
      s = [Symbol.terminal (), Symbol.terminal ()] ∨
      s = [Symbol.terminal ()] := by
  constructor
  · intro hs
    refine generates_mem_of_closed (S := { s |
      s = [Symbol.nonterminal false] ∨ s = [Symbol.nonterminal true] ∨
      s = [Symbol.terminal (), Symbol.terminal ()] ∨ s = [Symbol.terminal ()] })
      (Or.inl rfl) ?_ hs
    intro u hu v ⟨r, hr, hrw⟩
    simp only [unitaryNotWellFormedCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hu with rfl | rfl | rfl | rfl
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl | rfl
      · exact Or.inr (Or.inl hrw.2)
      · exact Or.inr (Or.inr (Or.inl hrw.2))
      · simp [unfRule₃] at hrw
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl | rfl
      · simp [unfRule₁] at hrw
      · simp [unfRule₂] at hrw
      · exact Or.inr (Or.inr (Or.inr hrw.2))
    · have ht : ([Symbol.terminal (), Symbol.terminal ()] : List (Symbol Unit Bool)) =
          ([(), ()] : List Unit).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
    · have ht : ([Symbol.terminal ()] : List (Symbol Unit Bool)) =
          ([()] : List Unit).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ContextFreeGrammar.Derives.refl _
    · exact ContextFreeGrammar.Produces.single ⟨unfRule₁,
        by simp [unitaryNotWellFormedCounterexample], rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · exact ContextFreeGrammar.Produces.single ⟨unfRule₂,
        by simp [unitaryNotWellFormedCounterexample], rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · refine ContextFreeGrammar.Derives.trans_produces
        (ContextFreeGrammar.Produces.single ⟨unfRule₁,
          by simp [unitaryNotWellFormedCounterexample], rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩)
        ⟨unfRule₃, by simp [unitaryNotWellFormedCounterexample],
          rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩

/-- `unitaryNotWellFormedCounterexample` satisfies `IsNonDegenerate`. -/
theorem unitaryNotWellFormedCounterexample_isNonDegenerate :
    unitaryNotWellFormedCounterexample.IsNonDegenerate where
  dim_pos := by decide
  nonempty_term := ⟨()⟩
  term_used := fun () ↦ ⟨[()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((unf_generates_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
  nt_reachable := fun A ↦ by
    cases A
    · exact ⟨[Symbol.nonterminal false], (unf_generates_iff _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨[Symbol.nonterminal true], (unf_generates_iff _).mpr (Or.inr (Or.inl rfl)), by simp⟩
  nt_productive := fun A ↦ by
    cases A
    · exact ⟨[()], (unf_generates_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
    · exact ⟨[()], ContextFreeGrammar.Produces.single ⟨unfRule₃,
        by simp [unitaryNotWellFormedCounterexample], rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
  no_epsilon := fun r hr ↦ by
    simp only [unitaryNotWellFormedCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp [unfRule₁, unfRule₂, unfRule₃]
  nonempty_lang := ⟨[()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((unf_generates_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩
  finite_sentential := by
    have heq : { s | unitaryNotWellFormedCounterexample.Generates s } =
        {[Symbol.nonterminal false], [Symbol.nonterminal true],
          [Symbol.terminal (), Symbol.terminal ()], [Symbol.terminal ()]} := by
      ext s
      simp only [Set.mem_ofPred_eq, unf_generates_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [heq]
    exact (Set.finite_singleton _).insert _ |>.insert _ |>.insert _

private def unfRow₀ : RowIndex unitaryNotWellFormedCounterexample :=
  ⟨[Symbol.nonterminal false], (unf_generates_iff _).mpr (Or.inl rfl), ⟨false, by simp⟩⟩

private def unfRow₁ : RowIndex unitaryNotWellFormedCounterexample :=
  ⟨[Symbol.nonterminal true], (unf_generates_iff _).mpr (Or.inr (Or.inl rfl)), ⟨true, by simp⟩⟩

private def unfCol₀ : ColIndex unitaryNotWellFormedCounterexample () :=
  ⟨[Symbol.terminal (), Symbol.terminal ()], unfRule₂,
    by simp [unitaryNotWellFormedCounterexample], by simp,
    ⟨unfRow₀, rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩

private def unfCol₁ : ColIndex unitaryNotWellFormedCounterexample () :=
  ⟨[Symbol.terminal ()], unfRule₃,
    by simp [unitaryNotWellFormedCounterexample], by simp,
    ⟨unfRow₁, rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩

private lemma unf_row_cases (i : RowIndex unitaryNotWellFormedCounterexample) :
    i = unfRow₀ ∨ i = unfRow₁ := by
  rcases (unf_generates_iff i.form).mp i.generates with h | h | h | h
  · exact Or.inl (RowIndex.ext h)
  · exact Or.inr (RowIndex.ext h)
  · rcases i.hasNonterminal with ⟨A, hA⟩
    rw [h] at hA; simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at hA
  · rcases i.hasNonterminal with ⟨A, hA⟩
    rw [h] at hA; simp only [List.mem_singleton, reduceCtorEq] at hA

private lemma unf_col_cases (j : ColIndex unitaryNotWellFormedCounterexample ()) :
    j = unfCol₀ ∨ j = unfCol₁ := by
  rcases j.derived with ⟨s, hs⟩
  have hrm := j.rule_mem
  simp only [unitaryNotWellFormedCounterexample, Finset.mem_insert, Finset.mem_singleton] at hrm
  rcases unf_row_cases s with rfl | rfl
  · rw [unfRow₀, rewrites_singleton_iff] at hs
    rcases hrm with hr | hr | hr
    · rw [hr] at hs; have ht := j.hasTerminal; rw [hs.2] at ht; simp [unfRule₁] at ht
    · rw [hr] at hs; exact Or.inl (ColIndex.ext hs.2 hr)
    · rw [hr] at hs; simp [unfRule₃] at hs
  · rw [unfRow₁, rewrites_singleton_iff] at hs
    rcases hrm with hr | hr | hr
    · rw [hr] at hs; simp [unfRule₁] at hs
    · rw [hr] at hs; simp [unfRule₂] at hs
    · rw [hr] at hs; exact Or.inr (ColIndex.ext hs.2 hr)

private lemma unf_row₀_ne_row₁ : unfRow₀ ≠ unfRow₁ := by
  intro h
  have := congrArg RowIndex.form h
  simp [unfRow₀, unfRow₁] at this

/-- `unitaryNotWellFormedCounterexample` IS unitary (`U_a = I₂`). -/
theorem unitaryNotWellFormedCounterexample_isUnitary :
    unitaryNotWellFormedCounterexample.IsUnitary := by
  rw [QuantumCFG.isUnitary_iff]
  intro ()
  have hdiag := isUnitary_two_diag (unitaryNotWellFormedCounterexample.evolutionMatrix ())
    unfRow₀ unfRow₁ unf_row₀_ne_row₁ unf_row_cases
    unfCol₀ unfCol₁ (fun h ↦ absurd (congrArg ColIndex.rule h) (by decide))
    unf_col_cases
    (by
      rw [unitaryNotWellFormedCounterexample.evolutionMatrix_of_rewrites () unfRow₀ unfCol₀
        (rewrites_singleton_iff.mpr ⟨rfl, rfl⟩)]
      dsimp only [unitaryNotWellFormedCounterexample]
      rw [inner_vec1', map_one, mul_one])
    (unitaryNotWellFormedCounterexample.evolutionMatrix_of_not_rewrites () unfRow₀ unfCol₁
      (by rw [unfRow₀, unfCol₁, rewrites_singleton_iff]; simp [unfRule₃]))
    (unitaryNotWellFormedCounterexample.evolutionMatrix_of_not_rewrites () unfRow₁ unfCol₀
      (by rw [unfRow₁, unfCol₀, rewrites_singleton_iff]; simp [unfRule₂]))
    (by
      rw [unitaryNotWellFormedCounterexample.evolutionMatrix_of_rewrites () unfRow₁ unfCol₁
        (rewrites_singleton_iff.mpr ⟨rfl, rfl⟩)]
      dsimp only [unitaryNotWellFormedCounterexample]
      rw [inner_vec1', map_one, mul_one])
  exact ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2⟩

private def unfLCol₀ : LeftmostColIndex unitaryNotWellFormedCounterexample () :=
  ⟨[Symbol.terminal (), Symbol.terminal ()], unfRule₂,
    by simp [unitaryNotWellFormedCounterexample], by simp,
    ⟨unfRow₀, leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩

private def unfLCol₁ : LeftmostColIndex unitaryNotWellFormedCounterexample () :=
  ⟨[Symbol.terminal ()], unfRule₃,
    by simp [unitaryNotWellFormedCounterexample], by simp,
    ⟨unfRow₁, leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩

private lemma unf_lcol_cases (j : LeftmostColIndex unitaryNotWellFormedCounterexample ()) :
    j = unfLCol₀ ∨ j = unfLCol₁ := by
  rcases j.derived with ⟨s, hs⟩
  have hrm := j.rule_mem
  simp only [unitaryNotWellFormedCounterexample, Finset.mem_insert, Finset.mem_singleton] at hrm
  have hrw := hs.toRewrites
  rcases unf_row_cases s with rfl | rfl
  · rw [unfRow₀, rewrites_singleton_iff] at hrw
    rcases hrm with hr | hr | hr
    · rw [hr] at hrw; have ht := j.hasTerminal; rw [hrw.2] at ht; simp [unfRule₁] at ht
    · rw [hr] at hrw; exact Or.inl (LeftmostColIndex.ext hrw.2 hr)
    · rw [hr] at hrw; simp [unfRule₃] at hrw
  · rw [unfRow₁, rewrites_singleton_iff] at hrw
    rcases hrm with hr | hr | hr
    · rw [hr] at hrw; simp [unfRule₁] at hrw
    · rw [hr] at hrw; simp [unfRule₂] at hrw
    · rw [hr] at hrw; exact Or.inr (LeftmostColIndex.ext hrw.2 hr)

/-- `unitaryNotWellFormedCounterexample` IS unitary under leftmost evolution matrices. -/
theorem unitaryNotWellFormedCounterexample_isUnitaryLeftmost :
    unitaryNotWellFormedCounterexample.IsUnitaryLeftmost := by
  rw [QuantumCFG.isUnitaryLeftmost_iff]
  intro ()
  have hdiag := isUnitary_two_diag (unitaryNotWellFormedCounterexample.leftmostEvolutionMatrix ())
    unfRow₀ unfRow₁ unf_row₀_ne_row₁ unf_row_cases
    unfLCol₀ unfLCol₁ (fun h ↦ absurd (congrArg LeftmostColIndex.rule h) (by decide))
    unf_lcol_cases
    (by
      rw [unitaryNotWellFormedCounterexample.leftmostEvolutionMatrix_of_rewrites () unfRow₀ unfLCol₀
        (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)]
      dsimp only [unitaryNotWellFormedCounterexample]
      rw [inner_vec1', map_one, mul_one])
    (unitaryNotWellFormedCounterexample.leftmostEvolutionMatrix_of_not_rewrites () unfRow₀
      unfLCol₁ (fun h ↦ by
        have := (rewrites_singleton_iff.mp h.toRewrites).1; simp [unfLCol₁, unfRule₃] at this))
    (unitaryNotWellFormedCounterexample.leftmostEvolutionMatrix_of_not_rewrites () unfRow₁
      unfLCol₀ (fun h ↦ by
        have := (rewrites_singleton_iff.mp h.toRewrites).1; simp [unfLCol₀, unfRule₂] at this))
    (by
      rw [unitaryNotWellFormedCounterexample.leftmostEvolutionMatrix_of_rewrites () unfRow₁ unfLCol₁
        (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)]
      dsimp only [unitaryNotWellFormedCounterexample]
      rw [inner_vec1', map_one, mul_one])
  exact ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2⟩

/-- `unitaryNotWellFormedCounterexample` violates Condition (1) (`∑ |c(I, β)|² = 2 ≠ 1`). -/
theorem unitaryNotWellFormedCounterexample_not_satisfiesRowNorm :
    ¬ unitaryNotWellFormedCounterexample.SatisfiesRowNorm := by
  rw [QuantumCFG.satisfiesRowNorm_iff]
  intro h
  have hI := h false
  have hfilt : unitaryNotWellFormedCounterexample.rules.filter (fun r ↦ r.input = false) =
      {unfRule₁, unfRule₂} := by decide
  have hne : unfRule₁ ≠ unfRule₂ := by decide
  rw [hfilt, Finset.sum_pair hne] at hI
  simp only [unitaryNotWellFormedCounterexample, norm_sq_vec1', norm_one, one_pow] at hI
  norm_num at hI

/-- `unitaryNotWellFormedCounterexample` violates literal sum-form Condition (2b) (`2 ≠ 0`). -/
theorem unitaryNotWellFormedCounterexample_not_satisfiesSumSeparabilityB :
    ¬ unitaryNotWellFormedCounterexample.SatisfiesSumSeparabilityB := by
  intro h
  have hI := unitaryNotWellFormedCounterexample.satisfiesSumSeparabilityB_iff.mp h false
  let P := { p : ContextFreeRule Unit Bool × ContextFreeRule Unit Bool //
      p.1 ∈ unitaryNotWellFormedCounterexample.rules ∧
      p.2 ∈ unitaryNotWellFormedCounterexample.rules ∧
      p.1.input = false ∧ p.2.input = false ∧
      p.1.output.length ≠ p.2.output.length }
  let p₁ : P := ⟨(unfRule₁, unfRule₂), by decide⟩
  let p₂ : P := ⟨(unfRule₂, unfRule₁), by decide⟩
  have hcases : ∀ p : P, p = p₁ ∨ p = p₂ := by
    intro ⟨⟨r₁, r₂⟩, hr₁, hr₂, hi₁, hi₂, hlen⟩
    dsimp only at hr₁ hr₂ hi₁ hi₂ hlen
    have hr₁' : r₁ = unfRule₁ ∨ r₁ = unfRule₂ ∨ r₁ = unfRule₃ := by
      simpa only [unitaryNotWellFormedCounterexample, Finset.mem_insert, Finset.mem_singleton]
        using hr₁
    have hr₂' : r₂ = unfRule₁ ∨ r₂ = unfRule₂ ∨ r₂ = unfRule₃ := by
      simpa only [unitaryNotWellFormedCounterexample, Finset.mem_insert, Finset.mem_singleton]
        using hr₂
    rcases hr₁' with rfl | rfl | rfl <;> rcases hr₂' with rfl | rfl | rfl
    · exact (hlen rfl).elim
    · exact Or.inl rfl
    · simp [unfRule₃] at hi₂
    · exact Or.inr rfl
    · exact (hlen rfl).elim
    · simp [unfRule₃] at hi₂
    · simp [unfRule₃] at hi₁
    · simp [unfRule₃] at hi₁
    · simp [unfRule₃] at hi₁
  have hfintype : Fintype P := Fintype.ofList [p₁, p₂] fun p ↦ by
    rcases hcases p with rfl | rfl <;> simp
  have huniv : (Finset.univ : Finset P) = {p₁, p₂} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcases p
  have hpne : p₁ ≠ p₂ := fun heq ↦ absurd (congrArg (fun x ↦ x.1.1) heq) (by decide)
  rw [tsum_fintype, huniv, Finset.sum_pair hpne] at hI
  simp only [unitaryNotWellFormedCounterexample, inner_vec1', map_one, mul_one] at hI
  norm_num at hI

/-! ### 2. Forward Counterexample Failing Condition (2a) -/

/-- Rule `I → a` of `unitaryNotSepACounterexample`. -/
def unsRule₂ : ContextFreeRule Unit Bool :=
  ⟨false, [Symbol.terminal ()]⟩

/-- Non-degenerate scalar (`dim = 1`) QCFG (`I → A`, `I → a`, `A → a`, amplitudes `1`):
`U_a = I₂` is unitary, yet Condition (2a) fails (both pairwise and in sum form) at `[a]`. -/
noncomputable def unitaryNotSepACounterexample : QuantumCFG Unit Bool 1 where
  initial := false
  rules := {unfRule₁, unsRule₂, unfRule₃}
  amp := fun _ ↦ WithLp.toLp 2 ![1]

private lemma uns_generates_iff (s : List (Symbol Unit Bool)) :
    unitaryNotSepACounterexample.Generates s ↔
      s = [Symbol.nonterminal false] ∨
      s = [Symbol.nonterminal true] ∨
      s = [Symbol.terminal ()] := by
  constructor
  · intro hs
    refine generates_mem_of_closed (S := { s |
      s = [Symbol.nonterminal false] ∨ s = [Symbol.nonterminal true] ∨
      s = [Symbol.terminal ()] }) (Or.inl rfl) ?_ hs
    intro u hu v ⟨r, hr, hrw⟩
    simp only [unitaryNotSepACounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hu with rfl | rfl | rfl
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl | rfl
      · exact Or.inr (Or.inl hrw.2)
      · exact Or.inr (Or.inr hrw.2)
      · simp [unfRule₃] at hrw
    · rw [rewrites_singleton_iff] at hrw
      rcases hr with rfl | rfl | rfl
      · simp [unfRule₁] at hrw
      · simp [unsRule₂] at hrw
      · exact Or.inr (Or.inr hrw.2)
    · have ht : ([Symbol.terminal ()] : List (Symbol Unit Bool)) =
          ([()] : List Unit).map Symbol.terminal := rfl
      rw [ht] at hrw; exact (not_rewrites_map_terminal hrw).elim
  · rintro (rfl | rfl | rfl)
    · exact ContextFreeGrammar.Derives.refl _
    · exact ContextFreeGrammar.Produces.single ⟨unfRule₁,
        by simp [unitaryNotSepACounterexample], rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩
    · exact ContextFreeGrammar.Produces.single ⟨unsRule₂,
        by simp [unitaryNotSepACounterexample], rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩

/-- `unitaryNotSepACounterexample` satisfies `IsNonDegenerate`. -/
theorem unitaryNotSepACounterexample_isNonDegenerate :
    unitaryNotSepACounterexample.IsNonDegenerate where
  dim_pos := by decide
  nonempty_term := ⟨()⟩
  term_used := fun () ↦ ⟨[()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((uns_generates_iff _).mpr (Or.inr (Or.inr rfl))), by simp⟩
  nt_reachable := fun A ↦ by
    cases A
    · exact ⟨[Symbol.nonterminal false], (uns_generates_iff _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨[Symbol.nonterminal true], (uns_generates_iff _).mpr (Or.inr (Or.inl rfl)), by simp⟩
  nt_productive := fun A ↦ by
    cases A
    · exact ⟨[()], (uns_generates_iff _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨[()], ContextFreeGrammar.Produces.single ⟨unfRule₃,
        by simp [unitaryNotSepACounterexample], rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩
  no_epsilon := fun r hr ↦ by
    simp only [unitaryNotSepACounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp [unfRule₁, unsRule₂, unfRule₃]
  nonempty_lang := ⟨[()], (ContextFreeGrammar.mem_language_iff _ _).mpr
    ((uns_generates_iff _).mpr (Or.inr (Or.inr rfl)))⟩
  finite_sentential := by
    have heq : { s | unitaryNotSepACounterexample.Generates s } =
        {[Symbol.nonterminal false], [Symbol.nonterminal true], [Symbol.terminal ()]} := by
      ext s
      simp only [Set.mem_ofPred_eq, uns_generates_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [heq]
    exact (Set.finite_singleton _).insert _ |>.insert _

private def unsRow₀ : RowIndex unitaryNotSepACounterexample :=
  ⟨[Symbol.nonterminal false], (uns_generates_iff _).mpr (Or.inl rfl), ⟨false, by simp⟩⟩

private def unsRow₁ : RowIndex unitaryNotSepACounterexample :=
  ⟨[Symbol.nonterminal true], (uns_generates_iff _).mpr (Or.inr (Or.inl rfl)), ⟨true, by simp⟩⟩

private def unsCol₀ : ColIndex unitaryNotSepACounterexample () :=
  ⟨[Symbol.terminal ()], unsRule₂, by simp [unitaryNotSepACounterexample], by simp,
    ⟨unsRow₀, rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩

private def unsCol₁ : ColIndex unitaryNotSepACounterexample () :=
  ⟨[Symbol.terminal ()], unfRule₃, by simp [unitaryNotSepACounterexample], by simp,
    ⟨unsRow₁, rewrites_singleton_iff.mpr ⟨rfl, rfl⟩⟩⟩

private lemma uns_row_cases (i : RowIndex unitaryNotSepACounterexample) :
    i = unsRow₀ ∨ i = unsRow₁ := by
  rcases (uns_generates_iff i.form).mp i.generates with h | h | h
  · exact Or.inl (RowIndex.ext h)
  · exact Or.inr (RowIndex.ext h)
  · rcases i.hasNonterminal with ⟨A, hA⟩
    rw [h] at hA; simp only [List.mem_singleton, reduceCtorEq] at hA

private lemma uns_col_cases (j : ColIndex unitaryNotSepACounterexample ()) :
    j = unsCol₀ ∨ j = unsCol₁ := by
  rcases j.derived with ⟨s, hs⟩
  have hrm := j.rule_mem
  simp only [unitaryNotSepACounterexample, Finset.mem_insert, Finset.mem_singleton] at hrm
  rcases uns_row_cases s with rfl | rfl
  · rw [unsRow₀, rewrites_singleton_iff] at hs
    rcases hrm with hr | hr | hr
    · rw [hr] at hs; have ht := j.hasTerminal; rw [hs.2] at ht; simp [unfRule₁] at ht
    · rw [hr] at hs; exact Or.inl (ColIndex.ext hs.2 hr)
    · rw [hr] at hs; simp [unfRule₃] at hs
  · rw [unsRow₁, rewrites_singleton_iff] at hs
    rcases hrm with hr | hr | hr
    · rw [hr] at hs; simp [unfRule₁] at hs
    · rw [hr] at hs; simp [unsRule₂] at hs
    · rw [hr] at hs; exact Or.inr (ColIndex.ext hs.2 hr)

/-- `unitaryNotSepACounterexample` IS unitary (`U_a = I₂`). -/
theorem unitaryNotSepACounterexample_isUnitary : unitaryNotSepACounterexample.IsUnitary := by
  rw [QuantumCFG.isUnitary_iff]
  intro ()
  have hrne : unsRow₀ ≠ unsRow₁ := by
    intro h; have := congrArg RowIndex.form h; simp [unsRow₀, unsRow₁] at this
  have hdiag := isUnitary_two_diag (unitaryNotSepACounterexample.evolutionMatrix ())
    unsRow₀ unsRow₁ hrne uns_row_cases
    unsCol₀ unsCol₁ (fun h ↦ absurd (congrArg ColIndex.rule h) (by decide))
    uns_col_cases
    (by
      rw [unitaryNotSepACounterexample.evolutionMatrix_of_rewrites () unsRow₀ unsCol₀
        (rewrites_singleton_iff.mpr ⟨rfl, rfl⟩)]
      dsimp only [unitaryNotSepACounterexample]
      rw [inner_vec1', map_one, mul_one])
    (unitaryNotSepACounterexample.evolutionMatrix_of_not_rewrites () unsRow₀ unsCol₁
      (by rw [unsRow₀, unsCol₁, rewrites_singleton_iff]; simp [unfRule₃]))
    (unitaryNotSepACounterexample.evolutionMatrix_of_not_rewrites () unsRow₁ unsCol₀
      (by rw [unsRow₁, unsCol₀, rewrites_singleton_iff]; simp [unsRule₂]))
    (by
      rw [unitaryNotSepACounterexample.evolutionMatrix_of_rewrites () unsRow₁ unsCol₁
        (rewrites_singleton_iff.mpr ⟨rfl, rfl⟩)]
      dsimp only [unitaryNotSepACounterexample]
      rw [inner_vec1', map_one, mul_one])
  exact ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2⟩

/-- `unitaryNotSepACounterexample` violates leftmost (and unrestricted) Condition (2a) at `[a]`. -/
theorem unitaryNotSepACounterexample_not_satisfiesLeftmostSeparabilityA :
    ¬ unitaryNotSepACounterexample.SatisfiesLeftmostSeparabilityA := by
  intro h
  have horth := unitaryNotSepACounterexample.satisfiesLeftmostSeparabilityA_iff.mp h
    [Symbol.terminal ()] [Symbol.nonterminal false] [Symbol.nonterminal true]
    unsRule₂ unfRule₃
    ((uns_generates_iff _).mpr (Or.inl rfl))
    ((uns_generates_iff _).mpr (Or.inr (Or.inl rfl)))
    (by simp [unitaryNotSepACounterexample])
    (by simp [unitaryNotSepACounterexample])
    (by decide)
    (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)
    (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)
  simp only [areOrthogonal_iff, unitaryNotSepACounterexample, inner_vec1', map_one,
    mul_one] at horth
  exact one_ne_zero horth

/-- `unitaryNotSepACounterexample` violates even the weakest sum-form Condition (2a) at `[a]`. -/
theorem unitaryNotSepACounterexample_not_satisfiesSumSeparabilityA :
    ¬ unitaryNotSepACounterexample.SatisfiesSumSeparabilityA := by
  intro h
  have hw := unitaryNotSepACounterexample.satisfiesSumSeparabilityA_iff.mp h [Symbol.terminal ()]
  let P := { p : ContextFreeRule Unit Bool × ContextFreeRule Unit Bool //
      p.1 ∈ unitaryNotSepACounterexample.rules ∧ p.2 ∈ unitaryNotSepACounterexample.rules ∧
      p.1 ≠ p.2 ∧
      (∃ s₁, unitaryNotSepACounterexample.Generates s₁ ∧
        LeftmostRewrites p.1 s₁ [Symbol.terminal ()]) ∧
      (∃ s₂, unitaryNotSepACounterexample.Generates s₂ ∧
        LeftmostRewrites p.2 s₂ [Symbol.terminal ()]) }
  have hvalid : ∀ (r : ContextFreeRule Unit Bool),
      r ∈ unitaryNotSepACounterexample.rules →
      (∃ s, unitaryNotSepACounterexample.Generates s ∧
        LeftmostRewrites r s [Symbol.terminal ()]) →
      r = unsRule₂ ∨ r = unfRule₃ := by
    intro r hr ⟨s, hs, hrw⟩
    simp only [unitaryNotSepACounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases (uns_generates_iff s).mp hs with rfl | rfl | rfl
    · have h' := rewrites_singleton_iff.mp hrw.toRewrites
      rcases hr with rfl | rfl | rfl
      · simp [unfRule₁] at h'
      · exact Or.inl rfl
      · simp [unfRule₃] at h'
    · have h' := rewrites_singleton_iff.mp hrw.toRewrites
      rcases hr with rfl | rfl | rfl
      · simp [unfRule₁] at h'
      · simp [unsRule₂] at h'
      · exact Or.inr rfl
    · exact (LeftmostRewrites.not_map_terminal (w := [()]) hrw).elim
  let p₁ : P := ⟨(unsRule₂, unfRule₃), by simp [unitaryNotSepACounterexample],
    by simp [unitaryNotSepACounterexample], by decide,
    ⟨[Symbol.nonterminal false], (uns_generates_iff _).mpr (Or.inl rfl),
      leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩,
    ⟨[Symbol.nonterminal true], (uns_generates_iff _).mpr (Or.inr (Or.inl rfl)),
      leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩
  let p₂ : P := ⟨(unfRule₃, unsRule₂), by simp [unitaryNotSepACounterexample],
    by simp [unitaryNotSepACounterexample], by decide,
    ⟨[Symbol.nonterminal true], (uns_generates_iff _).mpr (Or.inr (Or.inl rfl)),
      leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩,
    ⟨[Symbol.nonterminal false], (uns_generates_iff _).mpr (Or.inl rfl),
      leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩
  have hcases : ∀ p : P, p = p₁ ∨ p = p₂ := by
    intro ⟨⟨r₁, r₂⟩, hr₁, hr₂, hne, hs₁, hs₂⟩
    rcases hvalid r₁ hr₁ hs₁ with rfl | rfl <;> rcases hvalid r₂ hr₂ hs₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hne rfl).elim
  have hfintype : Fintype P := Fintype.ofList [p₁, p₂] fun p ↦ by
    rcases hcases p with rfl | rfl <;> simp
  have huniv : (Finset.univ : Finset P) = {p₁, p₂} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcases p
  have hpne : p₁ ≠ p₂ := fun heq ↦ absurd (congrArg (fun x ↦ x.1.1) heq) (by decide)
  rw [tsum_fintype, huniv, Finset.sum_pair hpne] at hw
  simp only [unitaryNotSepACounterexample, inner_vec1', map_one, mul_one] at hw
  norm_num at hw

/-! ### 3. Headline Case-2 Refutations of Theorem 1 (`main.tex:236-243`) -/

/-- **Refutation of Theorem 1 (`main.tex:236-243`, backward direction, strongest well-formedness)**:
Even for non-degenerate QCFGs on a single terminal satisfying the strongest well-formedness
conditions, neither unrestricted nor leftmost evolution matrices need be unitary. -/
theorem theorem_1_refuted_backward :
    ∃ (N : Type) (n : ℕ) (G : QuantumCFG Unit N n),
      G.IsNonDegenerate ∧ G.SatisfiesStrongWellFormedness ∧
      ¬ G.IsUnitary ∧ ¬ G.IsUnitaryLeftmost :=
  ⟨Unit, 2, branchingCounterexample,
    branchingCounterexample_isNonDegenerate,
    branchingCounterexample_satisfiesStrongWellFormedness,
    branchingCounterexample_not_isUnitary,
    branchingCounterexample_not_isUnitaryLeftmost⟩

/-- **Refutation of Theorem 1 (`main.tex:236-243`, backward direction, scalar `dim = 1`)**:
Even restricted to `dim = 1` scalar amplitudes on a single terminal, a non-degenerate QCFG
satisfying `SatisfiesWellFormedness` need not be unitary (neither unrestricted nor leftmost). -/
theorem theorem_1_refuted_backward_scalar :
    ∃ (N : Type) (G : QuantumCFG Unit N 1),
      G.IsNonDegenerate ∧ G.SatisfiesWellFormedness ∧
      ¬ G.IsUnitary ∧ ¬ G.IsUnitaryLeftmost :=
  ⟨Fin 3, scalarBranchingCounterexample,
    scalarBranchingCounterexample_isNonDegenerate,
    scalarBranchingCounterexample_satisfiesWellFormedness,
    scalarBranchingCounterexample_not_isUnitary,
    scalarBranchingCounterexample_not_isUnitaryLeftmost⟩

/-- **Refutation of Theorem 1 (`main.tex:236-243`, forward direction, scalar `dim = 1`)**:
Even restricted to `dim = 1` on a single terminal, a non-degenerate unitary QCFG (under both
unrestricted and leftmost evolution matrices) need not satisfy Condition (1) or even literal
sum-form Condition (2b) (and hence fails `SatisfiesWeakWellFormedness`). -/
theorem theorem_1_refuted_forward :
    ∃ (N : Type) (G : QuantumCFG Unit N 1),
      G.IsNonDegenerate ∧ G.IsUnitary ∧ G.IsUnitaryLeftmost ∧
      ¬ G.SatisfiesRowNorm ∧ ¬ G.SatisfiesSumSeparabilityB ∧
      ¬ G.SatisfiesWeakWellFormedness :=
  ⟨Bool, unitaryNotWellFormedCounterexample,
    unitaryNotWellFormedCounterexample_isNonDegenerate,
    unitaryNotWellFormedCounterexample_isUnitary,
    unitaryNotWellFormedCounterexample_isUnitaryLeftmost,
    unitaryNotWellFormedCounterexample_not_satisfiesRowNorm,
    unitaryNotWellFormedCounterexample_not_satisfiesSumSeparabilityB,
    fun h ↦ unitaryNotWellFormedCounterexample_not_satisfiesRowNorm h.rowNorm⟩

/-- **Refutation of Theorem 1 (`main.tex:236-243`, biconditional statement)**:
The literal equivalence `G.IsUnitary ↔ G.SatisfiesWellFormedness` is false over non-degenerate
QCFGs. -/
theorem theorem_1_refuted_iff :
    ¬ ∀ (N : Type) (n : ℕ) (G : QuantumCFG Unit N n),
      G.IsNonDegenerate → (G.IsUnitary ↔ G.SatisfiesWellFormedness) := by
  intro h
  have hiff := h Unit 2 branchingCounterexample branchingCounterexample_isNonDegenerate
  exact branchingCounterexample_not_isUnitary
    (hiff.mpr branchingCounterexample_satisfiesStrongWellFormedness.toWellFormedness)

end Papers.arxiv_2505_13937
