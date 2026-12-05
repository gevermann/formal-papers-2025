module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Troppens, Mathieu Besançon, St.
   Elmo Wilken, Sebastian Pokutta, "Mixed-Integer Optimization for Loopless Flux Distributions
   in Metabolic Networks", arXiv:2502.00807, https://arxiv.org/abs/2502.00807. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.DisjunctiveHull
public import Papers.arxiv_2502_00807.LooplessFBA

/-!
# Disjunctive Convex Hull Reformulation of Loopless Flux Balance Analysis

This module formalizes under standard Lean axioms the disjunctive convex hull reformulation of
loopless flux balance analysis (`ll-FBA`) and its linear-programming relaxation comparison against
the big-$M$ formulation from Troppens, Besançon, Wilken, and Pokutta, *Mixed-Integer Optimization
for Loopless Flux Distributions in Metabolic Networks* (`arXiv:2502.00807`):

1. **Literal Printed Disaggregated System Without Perspective Variable Bounds**: formalization of
   the displayed disaggregated system (`IsPrintedHullFeasible`, `printedHullFluxSet`), proof that
   its flux-space projection collapses identically to `fbaFeasibleSet S l u`
   (`printedHullFluxSet_eq_fbaFeasibleSet`), concrete verification on the five-reaction benchmark
   network `loopExampleS` that `loopExampleFBAOpt` belongs to `printedHullFluxSet` despite
   containing an active internal loop and lying outside `looplessFluxSet`
   (`loopExampleFBAOpt_mem_printedHullFluxSet`,
   `loopExampleFBAOpt_mem_printedHull_and_notMem_loopless`), and proof in continuous `(v, Δμ)`
   space that the convex hull of the unbounded forward and backward disjuncts equals `Set.univ`
   (`convexHull_unboundedForward_union_unboundedBackward`).
2. **Repaired Single-Reaction Balas Perspective Hull Reformulation**: bounded single-reaction
   forward and backward disjunct polyhedra (`forwardDisjunctSet`, `backwardDisjunctSet`),
   disaggregated Balas perspective constraints (`IsBalasHullReaction`) and their `((v_i, Δ_i), y_i)`
   slice (`balasHullReactionSlice`), Fourier–Motzkin quantifier elimination via
   `Optimization.exists_between_pair_iff` (`mem_balasHullReactionSlice_iff_closedForm`), Balas's
   exact disjunctive convex hull theorem (`balasHullReactionSlice_eq_convexHull`,
   `isTightFormulation_balasHullReactionSlice`), and comparison with the single-reaction big-$M$ LP
   relaxation (`bigMReactionLPSet`, `balasHullReactionSlice_subset_bigMReactionLPSet`,
   `isTighterFormulation_balasHullReactionSlice_iff`,
   `exists_strict_tighter_balasHullReactionSlice`).
3. **Full Network-Level Balas Hull MIP and LP Reformulations**: network-level Balas perspective MIP
   and LP models (`IsBalasHullMIPFeasible`, `balasHullMIPFluxSet`, `IsBalasHullMIPOptimal`,
   `IsBalasHullLPFeasible`, `balasHullLPFluxSet`, `balasHullNetworkLPSet`) alongside the
   network-level big-$M$ LP relaxation (`bigMNetworkLPSet`, `bigMLPFluxSet`), exact MIP equivalence
   with $\varepsilon$-separated `ll-FBA` under energy bound `MΔ`
   (`exists_isBalasHullMIPFeasible_iff_isLooplessFeasible`), existence of a uniform threshold
   `MΔ₀ ≥ ε` above which `balasHullMIPFluxSet` equals `looplessFluxSet` globally via finite sign
   orthants (`exists_MΔ_balasHullMIPFluxSet_eq_looplessFluxSet`), network-level LP relaxation
   dominance (`balasHullNetworkLPSet_subset_bigMNetworkLPSet`,
   `balasHullLPFluxSet_subset_bigMLPFluxSet`), and exact verification on `loopExampleS`
   (`balasHullMIPFluxSet_loopExample_eq`, `loopExampleFBAOpt_notMem_balasHullMIPFluxSet`,
   `isBalasHullMIPOptimal_loopExampleLooplessOpt`,
   `isTighterFormulation_balasHullNetworkLPSet_loopExample`).

## Main declarations

- `Papers.arxiv_2502_00807.IsPrintedHullFeasible`,
  `Papers.arxiv_2502_00807.printedHullFluxSet`,
  `Papers.arxiv_2502_00807.printedHullFluxSet_eq_fbaFeasibleSet`,
  `Papers.arxiv_2502_00807.loopExampleFBAOpt_mem_printedHullFluxSet`,
  `Papers.arxiv_2502_00807.convexHull_unboundedForward_union_unboundedBackward`: literal
  unbounded disaggregated system and collapse witnesses.
- `Papers.arxiv_2502_00807.forwardDisjunctSet`,
  `Papers.arxiv_2502_00807.backwardDisjunctSet`,
  `Papers.arxiv_2502_00807.IsBalasHullReaction`,
  `Papers.arxiv_2502_00807.balasHullReactionSlice`,
  `Papers.arxiv_2502_00807.mem_balasHullReactionSlice_iff_closedForm`,
  `Papers.arxiv_2502_00807.balasHullReactionSlice_eq_convexHull`,
  `Papers.arxiv_2502_00807.isTightFormulation_balasHullReactionSlice`: single-reaction Balas
  perspective hull and exact convex hull characterization.
- `Papers.arxiv_2502_00807.bigMReactionLPSet`,
  `Papers.arxiv_2502_00807.balasHullReactionSlice_subset_bigMReactionLPSet`,
  `Papers.arxiv_2502_00807.isTighterFormulation_balasHullReactionSlice`,
  `Papers.arxiv_2502_00807.isTighterFormulation_balasHullReactionSlice_iff`,
  `Papers.arxiv_2502_00807.exists_strict_tighter_balasHullReactionSlice`: LP relaxation inclusion
  and strict tightening over big-$M$.
- `Papers.arxiv_2502_00807.IsBalasHullMIPFeasible`,
  `Papers.arxiv_2502_00807.balasHullMIPFluxSet`,
  `Papers.arxiv_2502_00807.IsBalasHullMIPOptimal`,
  `Papers.arxiv_2502_00807.exists_isBalasHullMIPFeasible_iff_isLooplessFeasible`,
  `Papers.arxiv_2502_00807.exists_MΔ_balasHullMIPFluxSet_eq_looplessFluxSet`: network-level Balas
  hull MIP and global exactness.
- `Papers.arxiv_2502_00807.balasHullLPFluxSet`,
  `Papers.arxiv_2502_00807.balasHullNetworkLPSet`,
  `Papers.arxiv_2502_00807.bigMNetworkLPSet`,
  `Papers.arxiv_2502_00807.balasHullNetworkLPSet_subset_bigMNetworkLPSet`,
  `Papers.arxiv_2502_00807.balasHullMIPFluxSet_loopExample_eq`,
  `Papers.arxiv_2502_00807.isBalasHullMIPOptimal_loopExampleLooplessOpt`: network-level LP
  comparison and five-reaction benchmark verification.

## Source correspondence

Source file `loopless_fluxes_with_mixed_integer_optimization.tex`
(`arXiv:2502.00807`, Section 3.3, lines 438–460, and lines 440, 487–489):

- Displayed two-branch disjunction and binary sum constraint (lines 441–451): `unboundedForward`,
  `unboundedBackward`, `forwardDisjunctSet`, `backwardDisjunctSet`.
- Displayed disaggregated hull system (lines 452–460): `IsPrintedHullFeasible`,
  `printedHullFluxSet`, `printedHullFluxSet_eq_fbaFeasibleSet`,
  `loopExampleFBAOpt_mem_printedHullFluxSet`,
  `convexHull_unboundedForward_union_unboundedBackward`.
- Balas disjunctive convex hull reformulation and LP relaxation tightness over big-$M$
  (`\label{ll-FBA (big-M)}`, lines 334–343, 440–460, 487–489): `IsBalasHullReaction`,
  `balasHullReactionSlice`, `mem_balasHullReactionSlice_iff_closedForm`,
  `balasHullReactionSlice_eq_convexHull`, `isTightFormulation_balasHullReactionSlice`,
  `bigMReactionLPSet`, `balasHullReactionSlice_subset_bigMReactionLPSet`,
  `isTighterFormulation_balasHullReactionSlice_iff`, `exists_strict_tighter_balasHullReactionSlice`,
  `IsBalasHullMIPFeasible`, `balasHullMIPFluxSet`, `IsBalasHullMIPOptimal`,
  `exists_isBalasHullMIPFeasible_iff_isLooplessFeasible`,
  `exists_MΔ_balasHullMIPFluxSet_eq_looplessFluxSet`,
  `balasHullNetworkLPSet_subset_bigMNetworkLPSet`, `balasHullMIPFluxSet_loopExample_eq`,
  `isBalasHullMIPOptimal_loopExampleLooplessOpt`.

## Formalization Notes

In Section 3.3 (`arXiv:2502.00807`, lines 449–460), the displayed disaggregated system omits the
Balas perspective variable bounds (`v_{i_1} ≤ \max(u_i, 0) y_i`,
`\min(l_i, 0) y_{i + |\mathcal{I}|} ≤ v_{i_2}`, `-M_\Delta y_i ≤ \Delta^\mu_{i_1}`, and
`\Delta^\mu_{i_2} ≤ M_\Delta y_{i + |\mathcal{I}|}`) and specializes `\varepsilon` to `1` in
`\Delta^\mu_{i_1} ≤ -y_i` and `-\Delta^\mu_{i_2} ≤ -y_{i + |\mathcal{I}|}`. Without perspective
variable bounds, the flux-space projection of the displayed disaggregated system coincides with the
unconstrained FBA polytope (`printedHullFluxSet_eq_fbaFeasibleSet`), admitting the cyclic optimum
`loopExampleFBAOpt` on `loopExampleS` (`loopExampleFBAOpt_mem_printedHullFluxSet`), and the convex
hull of the unbounded disjuncts equals `ℝ × ℝ`
(`convexHull_unboundedForward_union_unboundedBackward`). Restoring the Balas perspective variable
bounds (`IsBalasHullReaction`, `IsBalasHullMIPFeasible`) yields the exact disjunctive convex hull
(`balasHullReactionSlice_eq_convexHull`) and exact MIP equivalence with `ll-FBA`
(`exists_isBalasHullMIPFeasible_iff_isLooplessFeasible`).
-/

@[expose] public section

namespace Papers.arxiv_2502_00807

open scoped Matrix

/-! ### 1. Printed Disaggregated System Without Perspective Variable Bounds -/

/-- Joint feasibility in the literal displayed disaggregated system without perspective variable
bounds: `v` is FBA-feasible, `Δμ = (internalMatrix S ι)ᵀ *ᵥ μ`, `y₁` and `y₂` are binary vectors
summing coordinatewise to `1`, and `(v₁, v₂, Δμ₁, Δμ₂)` satisfy `v (ι i) = v₁ i + v₂ i`,
`Δμ i = Δμ₁ i + Δμ₂ i`, `-v₁ i ≤ 0`, `v₂ i ≤ 0`, `Δμ₁ i ≤ -y₁ i`, and `-Δμ₂ i ≤ -y₂ i`. -/
def IsPrintedHullFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) (y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
    Optimization.IsBinaryVec y₁ ∧ Optimization.IsBinaryVec y₂ ∧
    (∀ i : k, y₁ i + y₂ i = 1) ∧ (∀ i : k, v (ι i) = v₁ i + v₂ i) ∧
    (∀ i : k, Δμ i = Δμ₁ i + Δμ₂ i) ∧
    (∀ i : k, -v₁ i ≤ 0 ∧ v₂ i ≤ 0 ∧ Δμ₁ i ≤ -y₁ i ∧ -Δμ₂ i ≤ -y₂ i)

lemma isPrintedHullFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) (y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ) :
    IsPrintedHullFeasible S ι l u v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ =
      (IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec y₁ ∧ Optimization.IsBinaryVec y₂ ∧
        (∀ i : k, y₁ i + y₂ i = 1) ∧ (∀ i : k, v (ι i) = v₁ i + v₂ i) ∧
        (∀ i : k, Δμ i = Δμ₁ i + Δμ₂ i) ∧
        (∀ i : k, -v₁ i ≤ 0 ∧ v₂ i ≤ 0 ∧ Δμ₁ i ≤ -y₁ i ∧ -Δμ₂ i ≤ -y₂ i)) := rfl

@[simp, grind =]
lemma isPrintedHullFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u v : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ} {y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ} :
    IsPrintedHullFeasible S ι l u v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ ↔
      IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec y₁ ∧ Optimization.IsBinaryVec y₂ ∧
        (∀ i : k, y₁ i + y₂ i = 1) ∧ (∀ i : k, v (ι i) = v₁ i + v₂ i) ∧
        (∀ i : k, Δμ i = Δμ₁ i + Δμ₂ i) ∧
        (∀ i : k, -v₁ i ≤ 0 ∧ v₂ i ≤ 0 ∧ Δμ₁ i ≤ -y₁ i ∧ -Δμ₂ i ≤ -y₂ i) := Iff.rfl

/-- Flux-space projection of the literal displayed disaggregated system without perspective
variable bounds. -/
def printedHullFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) : Set (n → ℝ) :=
  {v | ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
    IsPrintedHullFeasible S ι l u v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂}

lemma printedHullFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) :
    printedHullFluxSet S ι l u =
      {v | ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
        IsPrintedHullFeasible S ι l u v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂} := rfl

@[simp, grind =]
lemma mem_printedHullFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u v : n → ℝ} :
    v ∈ printedHullFluxSet S ι l u ↔
      ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
        IsPrintedHullFeasible S ι l u v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ := Iff.rfl

private lemma max_zero_add_min_zero (x : ℝ) : max x 0 + min x 0 = x := by
  rcases le_total x 0 with hx | hx
  · simp [max_eq_right hx, min_eq_left hx]
  · simp [max_eq_left hx, min_eq_right hx]

/-- Without perspective variable bounds linking `(v₁, v₂, Δμ₁, Δμ₂)` to `(y₁, y₂)` from both sides,
the flux-space projection `printedHullFluxSet S ι l u` collapses to `fbaFeasibleSet S l u`. -/
theorem printedHullFluxSet_eq_fbaFeasibleSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) :
    printedHullFluxSet S ι l u = fbaFeasibleSet S l u := by
  ext v
  rw [mem_printedHullFluxSet_iff, mem_fbaFeasibleSet_iff]
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦ (isPrintedHullFeasible_iff.mp h).1, fun hv ↦ ?_⟩
  refine ⟨0, 0, 1, 0, fun i ↦ max (v (ι i)) 0, fun i ↦ min (v (ι i)) 0,
    fun _ ↦ -1, fun _ ↦ 1, isPrintedHullFeasible_iff.mpr ?_⟩
  exact ⟨hv, (Matrix.mulVec_zero _).symm, Optimization.isBinaryVec_one,
    Optimization.isBinaryVec_zero, fun _ ↦ add_zero 1,
    fun i ↦ (max_zero_add_min_zero (v (ι i))).symm, fun _ ↦ by norm_num,
    fun _ ↦ ⟨neg_nonpos.mpr (le_max_right _ _), min_le_right _ _, by norm_num, by norm_num⟩⟩

/-- On the five-reaction benchmark network `loopExampleS`, the cyclic FBA optimum
`loopExampleFBAOpt` belongs to `printedHullFluxSet`. -/
theorem loopExampleFBAOpt_mem_printedHullFluxSet :
    loopExampleFBAOpt ∈
      printedHullFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper := by
  rw [printedHullFluxSet_eq_fbaFeasibleSet]
  exact (isFBAOptimal_iff.mp isFBAOptimal_loopExampleFBAOpt).1

/-- Concrete separation on `loopExampleS`: `loopExampleFBAOpt` lies in `printedHullFluxSet` while
containing an active internal loop and lying outside `looplessFluxSet` at `ε = 1`. -/
theorem loopExampleFBAOpt_mem_printedHull_and_notMem_loopless :
    loopExampleFBAOpt ∈
        printedHullFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper ∧
      loopExampleFBAOpt ∉
        looplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 :=
  ⟨loopExampleFBAOpt_mem_printedHullFluxSet, loopExampleFBAOpt_notMem_looplessFluxSet⟩

/-- Unbounded single-reaction forward-flux disjunct `{p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ -ε}`. -/
def unboundedForward (ε : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ≤ -ε}

lemma unboundedForward_def (ε : ℝ) : unboundedForward ε = {p | 0 ≤ p.1 ∧ p.2 ≤ -ε} := rfl

@[simp, grind =]
lemma mem_unboundedForward_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ unboundedForward ε ↔ 0 ≤ p.1 ∧ p.2 ≤ -ε := Iff.rfl

/-- Unbounded single-reaction backward-flux disjunct `{p : ℝ × ℝ | p.1 ≤ 0 ∧ ε ≤ p.2}`. -/
def unboundedBackward (ε : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ 0 ∧ ε ≤ p.2}

lemma unboundedBackward_def (ε : ℝ) : unboundedBackward ε = {p | p.1 ≤ 0 ∧ ε ≤ p.2} := rfl

@[simp, grind =]
lemma mem_unboundedBackward_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ unboundedBackward ε ↔ p.1 ≤ 0 ∧ ε ≤ p.2 := Iff.rfl

/-- Without variable bounds on flux and energy differences, the convex hull of the single-reaction
disjunct union `unboundedForward ε ∪ unboundedBackward ε` in `ℝ × ℝ` equals `Set.univ`. -/
theorem convexHull_unboundedForward_union_unboundedBackward (ε : ℝ) :
    convexHull ℝ (unboundedForward ε ∪ unboundedBackward ε) = Set.univ := by
  ext ⟨v, d⟩
  simp only [Set.mem_univ, iff_true]
  let M : ℝ := |d| + |ε| + 1
  let p₁ : ℝ × ℝ := (2 * max v 0, -2 * M)
  let p₂ : ℝ × ℝ := (2 * min v 0, 2 * d + 2 * M)
  have hp₁ : p₁ ∈ unboundedForward ε := mem_unboundedForward_iff.mpr
    ⟨mul_nonneg (by norm_num) (le_max_right v 0),
      by dsimp [p₁, M]; linarith [abs_nonneg d, abs_nonneg ε, le_abs_self ε]⟩
  have hp₂ : p₂ ∈ unboundedBackward ε := mem_unboundedBackward_iff.mpr
    ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_right v 0),
      by dsimp [p₂, M]; linarith [neg_abs_le d, le_abs_self ε, abs_nonneg ε]⟩
  have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = (v, d) := by
    ext
    · simp only [p₁, p₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith [max_zero_add_min_zero v]
    · simp only [p₁, p₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  rw [← hmid]
  exact convex_convexHull ℝ _
    (subset_convexHull ℝ _ (Set.mem_union_left _ hp₁))
    (subset_convexHull ℝ _ (Set.mem_union_right _ hp₂))
    (by norm_num) (by norm_num) (by norm_num)

/-! ### 2. Repaired Single-Reaction Balas Perspective Hull Reformulation -/

/-- Bounded forward-flux disjunct `{p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ max ui 0 ∧ -MΔ ≤ p.2 ∧ p.2 ≤ -ε}`
for a single internal reaction with upper flux bound `ui`, threshold `ε`, and energy bound `MΔ`. -/
def forwardDisjunctSet (ui ε MΔ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ max ui 0 ∧ -MΔ ≤ p.2 ∧ p.2 ≤ -ε}

lemma forwardDisjunctSet_def (ui ε MΔ : ℝ) :
    forwardDisjunctSet ui ε MΔ = {p | 0 ≤ p.1 ∧ p.1 ≤ max ui 0 ∧ -MΔ ≤ p.2 ∧ p.2 ≤ -ε} := rfl

@[simp, grind =]
lemma mem_forwardDisjunctSet_iff {ui ε MΔ : ℝ} {p : ℝ × ℝ} :
    p ∈ forwardDisjunctSet ui ε MΔ ↔
      0 ≤ p.1 ∧ p.1 ≤ max ui 0 ∧ -MΔ ≤ p.2 ∧ p.2 ≤ -ε := Iff.rfl

/-- `forwardDisjunctSet ui ε MΔ` is convex over `ℝ`. -/
theorem convex_forwardDisjunctSet (ui ε MΔ : ℝ) :
    Convex ℝ (forwardDisjunctSet ui ε MΔ) := by
  have heq : forwardDisjunctSet ui ε MΔ = Set.Icc 0 (max ui 0) ×ˢ Set.Icc (-MΔ) (-ε) := by
    ext p; rw [mem_forwardDisjunctSet_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]; tauto
  rw [heq]
  exact (convex_Icc 0 (max ui 0)).prod (convex_Icc (-MΔ) (-ε))

/-- `forwardDisjunctSet ui ε MΔ` is nonempty if and only if `ε ≤ MΔ`. -/
theorem nonempty_forwardDisjunctSet_iff {ui ε MΔ : ℝ} :
    (forwardDisjunctSet ui ε MΔ).Nonempty ↔ ε ≤ MΔ :=
  ⟨fun ⟨_, hp⟩ ↦ by rw [mem_forwardDisjunctSet_iff] at hp; linarith [hp.2.2.1, hp.2.2.2],
    fun hε ↦ ⟨(0, -ε), mem_forwardDisjunctSet_iff.mpr
      ⟨le_rfl, le_max_right ui 0, neg_le_neg hε, le_rfl⟩⟩⟩

/-- Bounded backward-flux disjunct `{p : ℝ × ℝ | min li 0 ≤ p.1 ∧ p.1 ≤ 0 ∧ ε ≤ p.2 ∧ p.2 ≤ MΔ}`
for a single internal reaction with lower flux bound `li`, threshold `ε`, and energy bound `MΔ`. -/
def backwardDisjunctSet (li ε MΔ : ℝ) : Set (ℝ × ℝ) :=
  {p | min li 0 ≤ p.1 ∧ p.1 ≤ 0 ∧ ε ≤ p.2 ∧ p.2 ≤ MΔ}

lemma backwardDisjunctSet_def (li ε MΔ : ℝ) :
    backwardDisjunctSet li ε MΔ = {p | min li 0 ≤ p.1 ∧ p.1 ≤ 0 ∧ ε ≤ p.2 ∧ p.2 ≤ MΔ} := rfl

@[simp, grind =]
lemma mem_backwardDisjunctSet_iff {li ε MΔ : ℝ} {p : ℝ × ℝ} :
    p ∈ backwardDisjunctSet li ε MΔ ↔
      min li 0 ≤ p.1 ∧ p.1 ≤ 0 ∧ ε ≤ p.2 ∧ p.2 ≤ MΔ := Iff.rfl

/-- `backwardDisjunctSet li ε MΔ` is convex over `ℝ`. -/
theorem convex_backwardDisjunctSet (li ε MΔ : ℝ) :
    Convex ℝ (backwardDisjunctSet li ε MΔ) := by
  have heq : backwardDisjunctSet li ε MΔ = Set.Icc (min li 0) 0 ×ˢ Set.Icc ε MΔ := by
    ext p; rw [mem_backwardDisjunctSet_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]; tauto
  rw [heq]
  exact (convex_Icc (min li 0) 0).prod (convex_Icc ε MΔ)

/-- `backwardDisjunctSet li ε MΔ` is nonempty if and only if `ε ≤ MΔ`. -/
theorem nonempty_backwardDisjunctSet_iff {li ε MΔ : ℝ} :
    (backwardDisjunctSet li ε MΔ).Nonempty ↔ ε ≤ MΔ :=
  ⟨fun ⟨_, hp⟩ ↦ by rw [mem_backwardDisjunctSet_iff] at hp; exact hp.2.2.1.trans hp.2.2.2,
    fun hε ↦ ⟨(0, ε), mem_backwardDisjunctSet_iff.mpr ⟨min_le_right li 0, le_rfl, le_rfl, hε⟩⟩⟩

/-- Single-reaction disaggregated Balas perspective constraints on
`(vi, Δi, y₁i, y₂i, v₁i, v₂i, Δ₁i, Δ₂i)` with flux bounds `li, ui`, threshold `ε`, and energy
bound `MΔ`. -/
def IsBalasHullReaction (li ui ε MΔ vi Δi y₁i y₂i v₁i v₂i Δ₁i Δ₂i : ℝ) : Prop :=
  0 ≤ y₁i ∧ 0 ≤ y₂i ∧ y₁i + y₂i = 1 ∧
    vi = v₁i + v₂i ∧ Δi = Δ₁i + Δ₂i ∧
    0 ≤ v₁i ∧ v₁i ≤ max ui 0 * y₁i ∧
    min li 0 * y₂i ≤ v₂i ∧ v₂i ≤ 0 ∧
    -MΔ * y₁i ≤ Δ₁i ∧ Δ₁i ≤ -ε * y₁i ∧
    ε * y₂i ≤ Δ₂i ∧ Δ₂i ≤ MΔ * y₂i

lemma isBalasHullReaction_def (li ui ε MΔ vi Δi y₁i y₂i v₁i v₂i Δ₁i Δ₂i : ℝ) :
    IsBalasHullReaction li ui ε MΔ vi Δi y₁i y₂i v₁i v₂i Δ₁i Δ₂i =
      (0 ≤ y₁i ∧ 0 ≤ y₂i ∧ y₁i + y₂i = 1 ∧
        vi = v₁i + v₂i ∧ Δi = Δ₁i + Δ₂i ∧
        0 ≤ v₁i ∧ v₁i ≤ max ui 0 * y₁i ∧
        min li 0 * y₂i ≤ v₂i ∧ v₂i ≤ 0 ∧
        -MΔ * y₁i ≤ Δ₁i ∧ Δ₁i ≤ -ε * y₁i ∧
        ε * y₂i ≤ Δ₂i ∧ Δ₂i ≤ MΔ * y₂i) := rfl

@[simp, grind =]
lemma isBalasHullReaction_iff {li ui ε MΔ vi Δi y₁i y₂i v₁i v₂i Δ₁i Δ₂i : ℝ} :
    IsBalasHullReaction li ui ε MΔ vi Δi y₁i y₂i v₁i v₂i Δ₁i Δ₂i ↔
      0 ≤ y₁i ∧ 0 ≤ y₂i ∧ y₁i + y₂i = 1 ∧
        vi = v₁i + v₂i ∧ Δi = Δ₁i + Δ₂i ∧
        0 ≤ v₁i ∧ v₁i ≤ max ui 0 * y₁i ∧
        min li 0 * y₂i ≤ v₂i ∧ v₂i ≤ 0 ∧
        -MΔ * y₁i ≤ Δ₁i ∧ Δ₁i ≤ -ε * y₁i ∧
        ε * y₂i ≤ Δ₂i ∧ Δ₂i ≤ MΔ * y₂i := Iff.rfl

/-- Projection of the single-reaction Balas perspective system onto `((vi, Δi), y₁i)` in
`(ℝ × ℝ) × ℝ`. -/
def balasHullReactionSlice (li ui ε MΔ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | ∃ y₂i v₁i v₂i Δ₁i Δ₂i : ℝ,
    IsBalasHullReaction li ui ε MΔ q.1.1 q.1.2 q.2 y₂i v₁i v₂i Δ₁i Δ₂i}

lemma balasHullReactionSlice_def (li ui ε MΔ : ℝ) :
    balasHullReactionSlice li ui ε MΔ =
      {q | ∃ y₂i v₁i v₂i Δ₁i Δ₂i : ℝ,
        IsBalasHullReaction li ui ε MΔ q.1.1 q.1.2 q.2 y₂i v₁i v₂i Δ₁i Δ₂i} := rfl

@[simp, grind =]
lemma mem_balasHullReactionSlice_iff {li ui ε MΔ : ℝ} {q : (ℝ × ℝ) × ℝ} :
    q ∈ balasHullReactionSlice li ui ε MΔ ↔
      ∃ y₂i v₁i v₂i Δ₁i Δ₂i : ℝ,
        IsBalasHullReaction li ui ε MΔ q.1.1 q.1.2 q.2 y₂i v₁i v₂i Δ₁i Δ₂i := Iff.rfl

/-- Exact Fourier–Motzkin projection of `balasHullReactionSlice` onto `((vi, Δi), y₁i)`: eliminating
`(y₂i, v₁i, v₂i, Δ₁i, Δ₂i)` via `Optimization.exists_between_pair_iff` yields tight reaction-bound
inequalities on `vi` and big-$M_\Delta$ indicator inequalities on `Δi`. -/
theorem mem_balasHullReactionSlice_iff_closedForm {li ui ε MΔ : ℝ} {q : (ℝ × ℝ) × ℝ} :
    q ∈ balasHullReactionSlice li ui ε MΔ ↔
      ε ≤ MΔ ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 ∧
        min li 0 * (1 - q.2) ≤ q.1.1 ∧ q.1.1 ≤ max ui 0 * q.2 ∧
        -MΔ * q.2 + ε * (1 - q.2) ≤ q.1.2 ∧ q.1.2 ≤ -ε * q.2 + MΔ * (1 - q.2) := by
  rw [mem_balasHullReactionSlice_iff]
  have hstep : (∃ y₂i v₁i v₂i Δ₁i Δ₂i : ℝ,
      IsBalasHullReaction li ui ε MΔ q.1.1 q.1.2 q.2 y₂i v₁i v₂i Δ₁i Δ₂i) ↔
      0 ≤ q.2 ∧ q.2 ≤ 1 ∧
        (∃ v₁i : ℝ, 0 ≤ v₁i ∧ q.1.1 ≤ v₁i ∧
          v₁i ≤ max ui 0 * q.2 ∧ v₁i ≤ q.1.1 - min li 0 * (1 - q.2)) ∧
        (∃ Δ₁i : ℝ, -MΔ * q.2 ≤ Δ₁i ∧ q.1.2 - MΔ * (1 - q.2) ≤ Δ₁i ∧
          Δ₁i ≤ -ε * q.2 ∧ Δ₁i ≤ q.1.2 - ε * (1 - q.2)) := by
    constructor
    · rintro ⟨y₂i, v₁i, v₂i, Δ₁i, Δ₂i, h⟩
      rcases isBalasHullReaction_iff.mp h with
        ⟨hy₁, hy₂, hsum, hv, hΔ, hv₁0, hv₁u, hv₂l, hv₂0, hΔ₁l, hΔ₁u, hΔ₂l, hΔ₂u⟩
      have hy₂_eq : y₂i = 1 - q.2 := by linarith
      subst hy₂_eq
      exact ⟨hy₁, by linarith, ⟨v₁i, hv₁0, by linarith, hv₁u, by linarith⟩,
        ⟨Δ₁i, hΔ₁l, by linarith, hΔ₁u, by linarith⟩⟩
    · rintro ⟨hy₁0, hy₁1, ⟨v₁i, hv₁0, hv₁q, hv₁u, hv₁l⟩, ⟨Δ₁i, hΔ₁l, hΔ₁ql, hΔ₁u, hΔ₁qu⟩⟩
      refine ⟨1 - q.2, v₁i, q.1.1 - v₁i, Δ₁i, q.1.2 - Δ₁i, isBalasHullReaction_iff.mpr ?_⟩
      exact ⟨hy₁0, sub_nonneg.mpr hy₁1, by ring, by ring, by ring,
        hv₁0, hv₁u, by linarith, by linarith, hΔ₁l, hΔ₁u, by linarith, by linarith⟩
  rw [hstep, Optimization.exists_between_pair_iff, Optimization.exists_between_pair_iff]
  constructor
  · rintro ⟨hy0, hy1, ⟨_, hvl, hvu, _⟩, ⟨hΔ1, hΔl, hΔu, hΔ4⟩⟩
    have hεM : ε ≤ MΔ := by
      linarith [show ε - MΔ = (ε - MΔ) * q.2 + (ε - MΔ) * (1 - q.2) by ring]
    exact ⟨hεM, hy0, hy1, by linarith, hvu, by linarith, by linarith⟩
  · rintro ⟨hεM, hy0, hy1, hvl, hvu, hΔl, hΔu⟩
    have hy2 : 0 ≤ 1 - q.2 := sub_nonneg.mpr hy1
    have hmin_nonpos : min li 0 * (1 - q.2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_right li 0) hy2
    exact ⟨hy0, hy1, ⟨mul_nonneg (le_max_right ui 0) hy0, by linarith, hvu, by linarith⟩,
      ⟨by nlinarith, by linarith, by linarith, by nlinarith⟩⟩

/-- `balasHullReactionSlice li ui ε MΔ` is nonempty if and only if `ε ≤ MΔ`. -/
theorem nonempty_balasHullReactionSlice_iff {li ui ε MΔ : ℝ} :
    (balasHullReactionSlice li ui ε MΔ).Nonempty ↔ ε ≤ MΔ :=
  ⟨fun ⟨_, hq⟩ ↦ (mem_balasHullReactionSlice_iff_closedForm.mp hq).1,
    fun hε ↦ ⟨((0, ε), 0), mem_balasHullReactionSlice_iff_closedForm.mpr
      ⟨hε, le_rfl, zero_le_one, by simp, by simp, by linarith, by linarith⟩⟩⟩

/-- **Balas exact convex hull theorem for a single loopless reaction.** The `((vi, Δi), y₁i)` slice
`balasHullReactionSlice li ui ε MΔ` coincides with the convex hull of the binary disjunction between
`backwardDisjunctSet li ε MΔ` (at `y₁i = 0`) and `forwardDisjunctSet ui ε MΔ` (at `y₁i = 1`). -/
theorem balasHullReactionSlice_eq_convexHull (li ui ε MΔ : ℝ) :
    balasHullReactionSlice li ui ε MΔ =
      convexHull ℝ
        (Optimization.binaryDisjunction
          (backwardDisjunctSet li ε MΔ) (forwardDisjunctSet ui ε MΔ)) := by
  rcases lt_or_ge MΔ ε with hlt | hε
  · have hemp_slice : balasHullReactionSlice li ui ε MΔ = ∅ := by
      ext q
      rw [mem_balasHullReactionSlice_iff_closedForm, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ not_le_of_gt hlt h.1
    have hemp_disj : Optimization.binaryDisjunction
        (backwardDisjunctSet li ε MΔ) (forwardDisjunctSet ui ε MΔ) = ∅ := by
      ext q
      rw [Optimization.mem_binaryDisjunction_iff, mem_backwardDisjunctSet_iff,
        mem_forwardDisjunctSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro (⟨⟨_, _, h1, h2⟩, _⟩ | ⟨⟨_, _, h1, h2⟩, _⟩) <;> linarith
    rw [hemp_slice, hemp_disj, convexHull_empty]
  · rw [Optimization.convexHull_binaryDisjunction_eq_balasJoin
      (convex_backwardDisjunctSet li ε MΔ) (convex_forwardDisjunctSet ui ε MΔ)
      (nonempty_backwardDisjunctSet_iff.mpr hε) (nonempty_forwardDisjunctSet_iff.mpr hε)]
    ext q
    rw [mem_balasHullReactionSlice_iff, Optimization.mem_balasJoin_iff]
    constructor
    · rintro ⟨y₂i, v₁i, v₂i, Δ₁i, Δ₂i, h⟩
      rcases isBalasHullReaction_iff.mp h with
        ⟨hy₁, hy₂, hsum, hv, hΔ, hv₁0, hv₁u, hv₂l, hv₂0, hΔ₁l, hΔ₁u, hΔ₂l, hΔ₂u⟩
      have hy₁_le : q.2 ≤ 1 := by linarith
      refine ⟨hy₁, hy₁_le, ?_⟩
      rcases hy₁.eq_or_lt with hy₁0 | hy₁_pos
      · have hy₂1 : y₂i = 1 := by linarith
        have hv₁_eq : v₁i = 0 := by
          have : max ui 0 * q.2 = 0 := by rw [← hy₁0, mul_zero]
          linarith
        have hΔ₁_eq : Δ₁i = 0 := by
          have h1 : -MΔ * q.2 = 0 := by rw [← hy₁0, mul_zero]
          have h2 : -ε * q.2 = 0 := by rw [← hy₁0, mul_zero]
          linarith
        rw [hy₂1, mul_one] at hv₂l hΔ₂l hΔ₂u
        refine ⟨q.1, mem_backwardDisjunctSet_iff.mpr ⟨by linarith, by linarith,
          by linarith, by linarith⟩, (0, -ε),
          mem_forwardDisjunctSet_iff.mpr ⟨le_rfl, le_max_right ui 0, neg_le_neg hε, le_rfl⟩, ?_⟩
        simp [← hy₁0]
      · rcases hy₁_le.eq_or_lt with hy₁1 | hy₁_lt
        · have hy₂0 : y₂i = 0 := by linarith
          have hv₂_eq : v₂i = 0 := by
            have : min li 0 * y₂i = 0 := by rw [hy₂0, mul_zero]
            linarith
          have hΔ₂_eq : Δ₂i = 0 := by
            have h1 : ε * y₂i = 0 := by rw [hy₂0, mul_zero]
            have h2 : MΔ * y₂i = 0 := by rw [hy₂0, mul_zero]
            linarith
          rw [hy₁1, mul_one] at hv₁u hΔ₁l hΔ₁u
          refine ⟨(0, ε), mem_backwardDisjunctSet_iff.mpr
            ⟨min_le_right li 0, le_rfl, le_rfl, hε⟩, q.1,
            mem_forwardDisjunctSet_iff.mpr ⟨by linarith, by linarith,
              by linarith, by linarith⟩, ?_⟩
          simp [hy₁1]
        · have hy₂_eq : y₂i = 1 - q.2 := by linarith
          have hy₂_pos : 0 < y₂i := by linarith
          refine ⟨(v₂i / y₂i, Δ₂i / y₂i),
            mem_backwardDisjunctSet_iff.mpr ⟨(le_div_iff₀ hy₂_pos).mpr hv₂l,
              div_nonpos_of_nonpos_of_nonneg hv₂0 hy₂_pos.le,
              (le_div_iff₀ hy₂_pos).mpr hΔ₂l, (div_le_iff₀ hy₂_pos).mpr hΔ₂u⟩,
            (v₁i / q.2, Δ₁i / q.2),
            mem_forwardDisjunctSet_iff.mpr ⟨div_nonneg hv₁0 hy₁_pos.le,
              (div_le_iff₀ hy₁_pos).mpr hv₁u,
              (le_div_iff₀ hy₁_pos).mpr hΔ₁l, (div_le_iff₀ hy₁_pos).mpr hΔ₁u⟩, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← hy₂_eq,
              mul_div_cancel₀ _ hy₂_pos.ne', mul_div_cancel₀ _ hy₁_pos.ne']
            linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hy₂_eq,
              mul_div_cancel₀ _ hy₂_pos.ne', mul_div_cancel₀ _ hy₁_pos.ne']
            linarith
    · rintro ⟨hy₁0, hy₁1, x₀, hx₀, x₁, hx₁, hq1⟩
      rw [mem_backwardDisjunctSet_iff] at hx₀
      rw [mem_forwardDisjunctSet_iff] at hx₁
      have hy₂0 : 0 ≤ 1 - q.2 := sub_nonneg.mpr hy₁1
      have hq1_fst : q.1.1 = (1 - q.2) * x₀.1 + q.2 * x₁.1 := by simpa using congrArg Prod.fst hq1
      have hq1_snd : q.1.2 = (1 - q.2) * x₀.2 + q.2 * x₁.2 := by simpa using congrArg Prod.snd hq1
      refine ⟨1 - q.2, q.2 * x₁.1, (1 - q.2) * x₀.1, q.2 * x₁.2, (1 - q.2) * x₀.2,
        isBalasHullReaction_iff.mpr ⟨hy₁0, hy₂0, by ring, by linarith, by linarith,
          mul_nonneg hy₁0 hx₁.1, ?_, ?_, mul_nonpos_of_nonneg_of_nonpos hy₂0 hx₀.2.1,
          ?_, ?_, ?_, ?_⟩⟩
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hx₁.2.1 hy₁0
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hx₀.1 hy₂0
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hx₁.2.2.1 hy₁0
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hx₁.2.2.2 hy₁0
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hx₀.2.2.1 hy₂0
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hx₀.2.2.2 hy₂0

/-- `balasHullReactionSlice li ui ε MΔ` is convex over `ℝ`. -/
theorem convex_balasHullReactionSlice (li ui ε MΔ : ℝ) :
    Convex ℝ (balasHullReactionSlice li ui ε MΔ) := by
  rw [balasHullReactionSlice_eq_convexHull]
  exact convex_convexHull ℝ _

/-- `balasHullReactionSlice li ui ε MΔ` is an ideal (tight) linear formulation of the bounded
single-reaction binary disjunction. -/
theorem isTightFormulation_balasHullReactionSlice (li ui ε MΔ : ℝ) :
    Optimization.IsTightFormulation
      (Optimization.binaryDisjunction
        (backwardDisjunctSet li ε MΔ) (forwardDisjunctSet ui ε MΔ))
      (balasHullReactionSlice li ui ε MΔ) :=
  Optimization.isTightFormulation_iff.mpr (balasHullReactionSlice_eq_convexHull li ui ε MΔ).symm

/-- Restricting `balasHullReactionSlice li ui ε MΔ` to binary `y₁i ∈ {0, 1}` recovers
`Optimization.binaryDisjunction (backwardDisjunctSet li ε MΔ) (forwardDisjunctSet ui ε MΔ)`. -/
theorem binary_slice_balasHullReactionSlice_eq (li ui ε MΔ : ℝ) :
    {q ∈ balasHullReactionSlice li ui ε MΔ | q.2 = 0 ∨ q.2 = 1} =
      Optimization.binaryDisjunction
        (backwardDisjunctSet li ε MΔ) (forwardDisjunctSet ui ε MΔ) := by
  rcases lt_or_ge MΔ ε with hlt | hε
  · ext q
    simp only [Set.mem_ofPred_eq, mem_balasHullReactionSlice_iff_closedForm,
      Optimization.mem_binaryDisjunction_iff, mem_backwardDisjunctSet_iff,
      mem_forwardDisjunctSet_iff]
    exact ⟨fun ⟨⟨hεM, _⟩, _⟩ ↦ by linarith,
      fun h ↦ by rcases h with ⟨⟨_, _, h1, h2⟩, _⟩ | ⟨⟨_, _, h1, h2⟩, _⟩ <;> linarith⟩
  · exact (isTightFormulation_balasHullReactionSlice li ui ε MΔ).binary_slice_eq
      (convex_backwardDisjunctSet li ε MΔ) (convex_forwardDisjunctSet ui ε MΔ)
      (nonempty_backwardDisjunctSet_iff.mpr hε) (nonempty_forwardDisjunctSet_iff.mpr hε)

/-- Single-reaction big-$M$ LP relaxation in `(ℝ × ℝ) × ℝ` with reaction bounds `li, ui`,
separation threshold `ε`, and uniform constant `bigM`. -/
def bigMReactionLPSet (li ui ε bigM : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ li ≤ q.1.1 ∧ q.1.1 ≤ ui ∧
    -bigM * (1 - q.2) ≤ q.1.1 ∧ q.1.1 ≤ bigM * q.2 ∧
    -bigM * q.2 + ε * (1 - q.2) ≤ q.1.2 ∧ q.1.2 ≤ -ε * q.2 + bigM * (1 - q.2)}

lemma bigMReactionLPSet_def (li ui ε bigM : ℝ) :
    bigMReactionLPSet li ui ε bigM =
      {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ li ≤ q.1.1 ∧ q.1.1 ≤ ui ∧
        -bigM * (1 - q.2) ≤ q.1.1 ∧ q.1.1 ≤ bigM * q.2 ∧
        -bigM * q.2 + ε * (1 - q.2) ≤ q.1.2 ∧ q.1.2 ≤ -ε * q.2 + bigM * (1 - q.2)} := rfl

@[simp, grind =]
lemma mem_bigMReactionLPSet_iff {li ui ε bigM : ℝ} {q : (ℝ × ℝ) × ℝ} :
    q ∈ bigMReactionLPSet li ui ε bigM ↔
      0 ≤ q.2 ∧ q.2 ≤ 1 ∧ li ≤ q.1.1 ∧ q.1.1 ≤ ui ∧
        -bigM * (1 - q.2) ≤ q.1.1 ∧ q.1.1 ≤ bigM * q.2 ∧
        -bigM * q.2 + ε * (1 - q.2) ≤ q.1.2 ∧ q.1.2 ≤ -ε * q.2 + bigM * (1 - q.2) := Iff.rfl

/-- `bigMReactionLPSet li ui ε bigM` is convex over `ℝ`. -/
theorem convex_bigMReactionLPSet (li ui ε bigM : ℝ) :
    Convex ℝ (bigMReactionLPSet li ui ε bigM) := by
  rintro p hp q hq a b ha hb hab
  rw [mem_bigMReactionLPSet_iff] at hp hq ⊢
  rcases hp with ⟨hp0, hp1, hpl, hpu, hpMl, hpMu, hpΔl, hpΔu⟩
  rcases hq with ⟨hq0, hq1, hql, hqu, hqMl, hqMu, hqΔl, hqΔu⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1m : 1 - (a * p.2 + b * q.2) = a * (1 - p.2) + b * (1 - q.2) := by linarith
  refine ⟨add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0), by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      li = a * li + b * li := by rw [← add_mul, hab, one_mul]
      _ ≤ a * p.1.1 + b * q.1.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hpl ha) (mul_le_mul_of_nonneg_left hql hb)
  · calc
      a * p.1.1 + b * q.1.1 ≤ a * ui + b * ui :=
          add_le_add (mul_le_mul_of_nonneg_left hpu ha) (mul_le_mul_of_nonneg_left hqu hb)
      _ = ui := by rw [← add_mul, hab, one_mul]
  · rw [h1m]
    calc
      -bigM * (a * (1 - p.2) + b * (1 - q.2)) =
          a * (-bigM * (1 - p.2)) + b * (-bigM * (1 - q.2)) := by ring
      _ ≤ a * p.1.1 + b * q.1.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hpMl ha) (mul_le_mul_of_nonneg_left hqMl hb)
  · calc
      a * p.1.1 + b * q.1.1 ≤ a * (bigM * p.2) + b * (bigM * q.2) :=
          add_le_add (mul_le_mul_of_nonneg_left hpMu ha) (mul_le_mul_of_nonneg_left hqMu hb)
      _ = bigM * (a * p.2 + b * q.2) := by ring
  · rw [h1m]
    calc
      -bigM * (a * p.2 + b * q.2) + ε * (a * (1 - p.2) + b * (1 - q.2)) =
          a * (-bigM * p.2 + ε * (1 - p.2)) + b * (-bigM * q.2 + ε * (1 - q.2)) := by ring
      _ ≤ a * p.1.2 + b * q.1.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hpΔl ha) (mul_le_mul_of_nonneg_left hqΔl hb)
  · rw [h1m]
    calc
      a * p.1.2 + b * q.1.2 ≤
          a * (-ε * p.2 + bigM * (1 - p.2)) + b * (-ε * q.2 + bigM * (1 - q.2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpΔu ha) (mul_le_mul_of_nonneg_left hqΔu hb)
      _ = -ε * (a * p.2 + b * q.2) + bigM * (a * (1 - p.2) + b * (1 - q.2)) := by ring

/-- Whenever `li ≤ 0 ≤ ui`, `max |li| |ui| ≤ bigM`, and `MΔ ≤ bigM`, the Balas convex hull slice
`balasHullReactionSlice li ui ε MΔ` is contained in `bigMReactionLPSet li ui ε bigM`. -/
theorem balasHullReactionSlice_subset_bigMReactionLPSet {li ui ε MΔ bigM : ℝ}
    (hli : li ≤ 0) (hui : 0 ≤ ui) (hflux : max |li| |ui| ≤ bigM) (hMΔ : MΔ ≤ bigM) :
    balasHullReactionSlice li ui ε MΔ ⊆ bigMReactionLPSet li ui ε bigM := by
  intro q hq
  rcases mem_balasHullReactionSlice_iff_closedForm.mp hq with ⟨_, hy0, hy1, hvl, hvu, hΔl, hΔu⟩
  rw [min_eq_left hli] at hvl
  rw [max_eq_left hui] at hvu
  have hli_M : -bigM ≤ li := by
    have habs : |li| ≤ bigM := (le_max_left |li| |ui|).trans hflux
    rw [abs_of_nonpos hli] at habs; linarith
  have hui_M : ui ≤ bigM := by
    have habs : |ui| ≤ bigM := (le_max_right |li| |ui|).trans hflux
    rwa [abs_of_nonneg hui] at habs
  exact mem_bigMReactionLPSet_iff.mpr ⟨hy0, hy1, by nlinarith, by nlinarith,
    (mul_le_mul_of_nonneg_right hli_M (sub_nonneg.mpr hy1)).trans hvl,
    hvu.trans (mul_le_mul_of_nonneg_right hui_M hy0), by nlinarith, by nlinarith⟩

/-- Exact necessary and sufficient condition for `balasHullReactionSlice li ui ε MΔ` to be a
strictly tighter LP formulation than `bigMReactionLPSet li ui ε bigM` under valid big-$M$ bounds. -/
theorem isTighterFormulation_balasHullReactionSlice_iff {li ui ε MΔ bigM : ℝ}
    (hli : li ≤ 0) (hui : 0 ≤ ui) (hflux : max |li| |ui| ≤ bigM)
    (hε : ε ≤ MΔ) (hMΔ : MΔ ≤ bigM) :
    Optimization.IsTighterFormulation
        (balasHullReactionSlice li ui ε MΔ) (bigMReactionLPSet li ui ε bigM) ↔
      (li < 0 ∧ -bigM < li) ∨ (0 < ui ∧ ui < bigM) ∨ MΔ < bigM := by
  rw [Optimization.isTighterFormulation_iff]
  have hsub := balasHullReactionSlice_subset_bigMReactionLPSet (ε := ε) hli hui hflux hMΔ
  have hli_M : -bigM ≤ li := by
    have habs : |li| ≤ bigM := (le_max_left |li| |ui|).trans hflux
    rw [abs_of_nonpos hli] at habs; linarith
  have hui_M : ui ≤ bigM := by
    have habs : |ui| ≤ bigM := (le_max_right |li| |ui|).trans hflux
    rwa [abs_of_nonneg hui] at habs
  have hbigM_nonneg : 0 ≤ bigM := (abs_nonneg li).trans ((le_max_left _ _).trans hflux)
  constructor
  · rintro ⟨_, hnot⟩
    by_contra htight_eq
    apply hnot
    intro q hq
    rcases mem_bigMReactionLPSet_iff.mp hq with ⟨hy0, hy1, hql, hqu, hqMl, hqMu, hqΔl, hqΔu⟩
    have hli_cases : li = 0 ∨ li = -bigM := hli.lt_or_eq.elim
      (fun hli_neg ↦
        Or.inr (le_antisymm (by push Not at htight_eq; exact htight_eq.1 hli_neg) hli_M))
      Or.inl
    have hui_cases : ui = 0 ∨ ui = bigM := hui.lt_or_eq.elim
      (fun hui_pos ↦
        Or.inr (le_antisymm hui_M (by push Not at htight_eq; exact htight_eq.2.1 hui_pos)))
      (fun h ↦ Or.inl h.symm)
    have hMΔ_eq : MΔ = bigM := le_antisymm hMΔ (by push Not at htight_eq; exact htight_eq.2.2)
    rw [mem_balasHullReactionSlice_iff_closedForm, min_eq_left hli, max_eq_left hui, hMΔ_eq]
    refine ⟨hMΔ_eq ▸ hε, hy0, hy1, ?_, ?_, hqΔl, hqΔu⟩
    · rcases hli_cases with rfl | rfl <;> [simpa using hql; exact hqMl]
    · rcases hui_cases with rfl | rfl <;> [simpa using hqu; exact hqMu]
  · intro hcond
    refine ⟨hsub, fun hrev ↦ ?_⟩
    rcases hcond with ⟨hli_neg, hli_strict⟩ | ⟨hui_pos, hui_strict⟩ | hMΔ_strict
    · have hbigM_pos : 0 < bigM := by linarith
      let q : (ℝ × ℝ) × ℝ := ((max li (-bigM / 2), 0), 1 / 2)
      have hq_in : q ∈ bigMReactionLPSet li ui ε bigM := by
        rw [mem_bigMReactionLPSet_iff]; dsimp [q]
        exact ⟨by norm_num, by norm_num, le_max_left _ _, max_le (hli.trans hui) (by linarith),
          by linarith [le_max_right li (-bigM / 2)], max_le (by linarith) (by linarith),
          by linarith, by linarith⟩
      have hq_hull := (mem_balasHullReactionSlice_iff_closedForm.mp (hrev hq_in)).2.2.2.1
      rw [min_eq_left hli] at hq_hull; dsimp [q] at hq_hull
      linarith [max_lt (show li < li * (1 - 1 / 2) by linarith)
        (show -bigM / 2 < li * (1 - 1 / 2) by linarith)]
    · have hbigM_pos : 0 < bigM := hui_pos.trans_le hui_M
      let q : (ℝ × ℝ) × ℝ := ((min ui (bigM / 2), 0), 1 / 2)
      have hq_in : q ∈ bigMReactionLPSet li ui ε bigM := by
        rw [mem_bigMReactionLPSet_iff]; dsimp [q]
        exact ⟨by norm_num, by norm_num, hli.trans (le_min hui (by linarith)), min_le_left _ _,
          (by linarith : -bigM * (1 - (1 / 2 : ℝ)) ≤ 0).trans (le_min hui (by linarith)),
          by linarith [min_le_right ui (bigM / 2)], by linarith, by linarith⟩
      have hq_hull := (mem_balasHullReactionSlice_iff_closedForm.mp (hrev hq_in)).2.2.2.2.1
      rw [max_eq_left hui] at hq_hull; dsimp [q] at hq_hull
      linarith [lt_min (show ui * (1 / 2) < ui by linarith)
        (show ui * (1 / 2) < bigM / 2 by linarith)]
    · let q : (ℝ × ℝ) × ℝ := ((0, bigM), 0)
      have hq_in : q ∈ bigMReactionLPSet li ui ε bigM := by
        rw [mem_bigMReactionLPSet_iff]; dsimp [q]
        exact ⟨le_rfl, zero_le_one, hli, hui, by linarith, by linarith, by linarith, by linarith⟩
      have hq_hull := (mem_balasHullReactionSlice_iff_closedForm.mp (hrev hq_in)).2.2.2.2.2.2
      dsimp [q] at hq_hull; linarith

/-- Sufficient condition for `balasHullReactionSlice li ui ε MΔ` to be strictly tighter than
`bigMReactionLPSet li ui ε bigM`. -/
theorem isTighterFormulation_balasHullReactionSlice {li ui ε MΔ bigM : ℝ}
    (hli : li ≤ 0) (hui : 0 ≤ ui) (hflux : max |li| |ui| ≤ bigM)
    (hε : ε ≤ MΔ) (hMΔ : MΔ ≤ bigM)
    (hstrict : (li < 0 ∧ -bigM < li) ∨ (0 < ui ∧ ui < bigM) ∨ MΔ < bigM) :
    Optimization.IsTighterFormulation
      (balasHullReactionSlice li ui ε MΔ) (bigMReactionLPSet li ui ε bigM) :=
  (isTighterFormulation_balasHullReactionSlice_iff hli hui hflux hε hMΔ).mpr hstrict

/-- Concrete strict-tightening witness for `li = -10`, `ui = 30`, `ε = 1`, `MΔ = 30`, `bigM = 30`:
the fractional point `((-10, 0), 1 / 2)` belongs to `bigMReactionLPSet (-10) 30 1 30` while any
point in `balasHullReactionSlice (-10) 30 1 30` at `y₁i = 1 / 2` satisfies `-5 ≤ vi`. -/
theorem exists_strict_tighter_balasHullReactionSlice :
    ((-10, 0), (1 / 2 : ℝ)) ∈ bigMReactionLPSet (-10) 30 1 30 ∧
      ((-10, 0), (1 / 2 : ℝ)) ∉ balasHullReactionSlice (-10) 30 1 30 ∧
      Optimization.IsTighterFormulation
        (balasHullReactionSlice (-10) 30 1 30) (bigMReactionLPSet (-10) 30 1 30) :=
  ⟨by rw [mem_bigMReactionLPSet_iff]; norm_num,
    by rw [mem_balasHullReactionSlice_iff_closedForm]; norm_num,
    isTighterFormulation_balasHullReactionSlice
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩)⟩

/-! ### 3. Full Network-Level Balas Hull MIP and LP Reformulations -/

/-- Joint feasibility of `(v, Δμ, μ, y₁, y₂, v₁, v₂, Δμ₁, Δμ₂)` in the network-level Balas
perspective hull mixed-integer program for `ll-FBA`. -/
def IsBalasHullMIPFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε MΔ : ℝ) (v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ)
    (y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
    Optimization.IsBinaryVec y₁ ∧ Optimization.IsBinaryVec y₂ ∧
    ∀ i : k, IsBalasHullReaction (l (ι i)) (u (ι i)) ε MΔ
      (v (ι i)) (Δμ i) (y₁ i) (y₂ i) (v₁ i) (v₂ i) (Δμ₁ i) (Δμ₂ i)

lemma isBalasHullMIPFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε MΔ : ℝ) (v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ)
    (y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ) :
    IsBalasHullMIPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ =
      (IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec y₁ ∧ Optimization.IsBinaryVec y₂ ∧
        ∀ i : k, IsBalasHullReaction (l (ι i)) (u (ι i)) ε MΔ
          (v (ι i)) (Δμ i) (y₁ i) (y₂ i) (v₁ i) (v₂ i) (Δμ₁ i) (Δμ₂ i)) := rfl

@[simp, grind =]
lemma isBalasHullMIPFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε MΔ : ℝ} {v : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ}
    {y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ} :
    IsBalasHullMIPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ ↔
      IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec y₁ ∧ Optimization.IsBinaryVec y₂ ∧
        ∀ i : k, IsBalasHullReaction (l (ι i)) (u (ι i)) ε MΔ
          (v (ι i)) (Δμ i) (y₁ i) (y₂ i) (v₁ i) (v₂ i) (Δμ₁ i) (Δμ₂ i) := Iff.rfl

/-- Flux-space projection of the network-level Balas perspective hull mixed-integer program. -/
def balasHullMIPFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε MΔ : ℝ) : Set (n → ℝ) :=
  {v | ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
    IsBalasHullMIPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂}

lemma balasHullMIPFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε MΔ : ℝ) :
    balasHullMIPFluxSet S ι l u ε MΔ =
      {v | ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
        IsBalasHullMIPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂} := rfl

@[simp, grind =]
lemma mem_balasHullMIPFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε MΔ : ℝ} {v : n → ℝ} :
    v ∈ balasHullMIPFluxSet S ι l u ε MΔ ↔
      ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
        IsBalasHullMIPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ := Iff.rfl

/-- Optimality of `v : n → ℝ` maximizing `c ⬝ᵥ w` over `balasHullMIPFluxSet S ι l u ε MΔ`. -/
def IsBalasHullMIPOptimal {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u c : n → ℝ) (ε MΔ : ℝ) (v : n → ℝ) : Prop :=
  v ∈ balasHullMIPFluxSet S ι l u ε MΔ ∧
    IsMaxOn (fun w ↦ c ⬝ᵥ w) (balasHullMIPFluxSet S ι l u ε MΔ) v

lemma isBalasHullMIPOptimal_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u c : n → ℝ) (ε MΔ : ℝ) (v : n → ℝ) :
    IsBalasHullMIPOptimal S ι l u c ε MΔ v =
      (v ∈ balasHullMIPFluxSet S ι l u ε MΔ ∧
        IsMaxOn (fun w ↦ c ⬝ᵥ w) (balasHullMIPFluxSet S ι l u ε MΔ) v) := rfl

@[simp, grind =]
lemma isBalasHullMIPOptimal_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u c : n → ℝ} {ε MΔ : ℝ} {v : n → ℝ} :
    IsBalasHullMIPOptimal S ι l u c ε MΔ v ↔
      v ∈ balasHullMIPFluxSet S ι l u ε MΔ ∧
        ∀ w ∈ balasHullMIPFluxSet S ι l u ε MΔ, c ⬝ᵥ w ≤ c ⬝ᵥ v :=
  and_congr_right' isMaxOn_iff

/-- **Exact MIP equivalence of the Balas hull reformulation.** For `0 ≤ ε`, a triple `(v, Δμ, μ)`
admits binary indicators `(y₁, y₂)` and disaggregated variables `(v₁, v₂, Δμ₁, Δμ₂)` satisfying
`IsBalasHullMIPFeasible S ι l u ε MΔ` if and only if `(v, Δμ, μ)` satisfies `IsLooplessFeasible`
and `|Δμ i| ≤ MΔ` for every internal reaction `i : k`. -/
theorem exists_isBalasHullMIPFeasible_iff_isLooplessFeasible {m n k : Type*}
    [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (MΔ : ℝ) (v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) :
    (∃ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ,
      IsBalasHullMIPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂) ↔
      IsLooplessFeasible S ι l u ε v Δμ μ ∧ ∀ i : k, |Δμ i| ≤ MΔ := by
  classical
  constructor
  · rintro ⟨y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, h⟩
    rcases isBalasHullMIPFeasible_iff.mp h with ⟨hfba, hμ, hy₁, _, hreact⟩
    have hboth : ∀ i : k,
        ((0 ≤ v (ι i) ∧ Δμ i ≤ -ε) ∨ (v (ι i) ≤ 0 ∧ ε ≤ Δμ i)) ∧ |Δμ i| ≤ MΔ := fun i ↦ by
      rcases isBalasHullReaction_iff.mp (hreact i) with
        ⟨_, _, hsum, hv, hΔ, hv₁0, hv₁u, hv₂l, hv₂0, hΔ₁l, hΔ₁u, hΔ₂l, hΔ₂u⟩
      rcases (Optimization.isBinary_iff (y₁ i)).mp (Optimization.isBinaryVec_iff.mp hy₁ i) with
        hy₁0 | hy₁1
      · have hy₂1 : y₂ i = 1 := by linarith
        have hv₁_eq : v₁ i = 0 := by
          have : max (u (ι i)) 0 * y₁ i = 0 := by rw [hy₁0, mul_zero]
          linarith
        have hΔ₁_eq : Δμ₁ i = 0 := by
          have h1 : -MΔ * y₁ i = 0 := by rw [hy₁0, mul_zero]
          have h2 : -ε * y₁ i = 0 := by rw [hy₁0, mul_zero]
          linarith
        rw [hy₂1, mul_one] at hΔ₂l hΔ₂u
        exact ⟨Or.inr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · have hy₂0 : y₂ i = 0 := by linarith
        have hv₂_eq : v₂ i = 0 := by
          have : min (l (ι i)) 0 * y₂ i = 0 := by rw [hy₂0, mul_zero]
          linarith
        have hΔ₂_eq : Δμ₂ i = 0 := by
          have h1 : ε * y₂ i = 0 := by rw [hy₂0, mul_zero]
          have h2 : MΔ * y₂ i = 0 := by rw [hy₂0, mul_zero]
          linarith
        rw [hy₁1, mul_one] at hΔ₁l hΔ₁u
        exact ⟨Or.inl ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨isLooplessFeasible_iff.mpr ⟨hfba, fun i ↦ (hboth i).1, hμ⟩, fun i ↦ (hboth i).2⟩
  · rintro ⟨hloop, hbound⟩
    rcases isLooplessFeasible_iff.mp hloop with ⟨hfba, hdisj, hμ⟩
    have hfba_bounds := isFBAFeasible_iff.mp hfba
    let fwd : k → Prop := fun i ↦ 0 ≤ v (ι i) ∧ Δμ i ≤ -ε
    refine ⟨fun i ↦ if fwd i then 1 else 0, fun i ↦ if fwd i then 0 else 1,
      fun i ↦ if fwd i then v (ι i) else 0, fun i ↦ if fwd i then 0 else v (ι i),
      fun i ↦ if fwd i then Δμ i else 0, fun i ↦ if fwd i then 0 else Δμ i,
      isBalasHullMIPFeasible_iff.mpr ⟨hfba, hμ,
        Optimization.isBinaryVec_iff.mpr fun i ↦ by
          split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero],
        Optimization.isBinaryVec_iff.mpr fun i ↦ by
          split_ifs <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one],
        fun i ↦ ?_⟩⟩
    rw [isBalasHullReaction_iff]
    have habs := abs_le.mp (hbound i)
    split_ifs with hfi
    · exact ⟨zero_le_one, le_rfl, add_zero 1, (add_zero _).symm, (add_zero _).symm,
        hfi.1, by simpa using (hfba_bounds.2.2 (ι i)).trans (le_max_left _ _),
        by simp, le_rfl, by simpa using habs.1, by simpa using hfi.2, by simp, by simp⟩
    · have hbi : v (ι i) ≤ 0 ∧ ε ≤ Δμ i := (hdisj i).resolve_left hfi
      exact ⟨le_rfl, zero_le_one, zero_add 1, (zero_add _).symm, (zero_add _).symm,
        le_rfl, by simp, by simpa using (min_le_left _ _).trans (hfba_bounds.2.1 (ι i)),
        hbi.1, by simp, by simp, by simpa using hbi.2, by simpa using habs.2⟩

/-- For `0 ≤ ε`, every flux vector in `balasHullMIPFluxSet S ι l u ε MΔ` belongs to
`looplessFluxSet S ι l u ε`. -/
theorem balasHullMIPFluxSet_subset_looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (MΔ : ℝ) :
    balasHullMIPFluxSet S ι l u ε MΔ ⊆ looplessFluxSet S ι l u ε := by
  rintro v hv
  rcases mem_balasHullMIPFluxSet_iff.mp hv with ⟨Δμ, μ, y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, h⟩
  exact mem_looplessFluxSet_iff.mpr ⟨Δμ, μ,
    ((exists_isBalasHullMIPFeasible_iff_isLooplessFeasible S ι l u hε MΔ v Δμ μ).mp
      ⟨y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, h⟩).1⟩

/-- **Global exactness of the Balas hull MIP for sufficiently large `MΔ`.** For any metabolic
network `(S, ι, l, u)` and any `0 ≤ ε`, there exists `MΔ₀ ≥ ε` such that for all `MΔ ≥ MΔ₀`,
`balasHullMIPFluxSet S ι l u ε MΔ` coincides with `looplessFluxSet S ι l u ε`. -/
theorem exists_MΔ_balasHullMIPFluxSet_eq_looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ MΔ₀ ≥ ε, ∀ MΔ ≥ MΔ₀, balasHullMIPFluxSet S ι l u ε MΔ = looplessFluxSet S ι l u ε := by
  classical
  have : Finite k := Finite.of_injective ι ι.injective
  let _ := Fintype.ofFinite k
  let FeasSign : (k → Bool) → Prop := fun σ ↦
    ∃ μ : m → ℝ, ∀ i : k,
      if σ i then ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε
      else ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i
  let signNorm : (k → Bool) → ℝ := fun σ ↦
    if h : FeasSign σ then ∑ i : k, |((internalMatrix S ι)ᵀ *ᵥ h.choose) i| else 0
  have hsignNorm_nonneg : ∀ σ : k → Bool, 0 ≤ signNorm σ := fun σ ↦ by
    dsimp [signNorm]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · exact le_rfl
  let MΔ₀ : ℝ := max ε (∑ σ : k → Bool, signNorm σ)
  refine ⟨MΔ₀, le_max_left _ _, fun MΔ hMΔ ↦
    Set.Subset.antisymm (balasHullMIPFluxSet_subset_looplessFluxSet S ι l u hε MΔ) fun v hv ↦ ?_⟩
  obtain ⟨Δμ, μ, hloop⟩ := mem_looplessFluxSet_iff.mp hv
  obtain ⟨hfba, hdisj, rfl⟩ := isLooplessFeasible_iff.mp hloop
  let σ : k → Bool := fun i ↦ decide (0 ≤ v (ι i) ∧ ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε)
  have hσ : FeasSign σ := ⟨μ, fun i ↦ by
    by_cases hi : 0 ≤ v (ι i) ∧ ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε
    · simp [σ, hi]
    · simp [σ, hi, ((hdisj i).resolve_left hi).2]⟩
  let μ' : m → ℝ := hσ.choose
  let Δμ' : k → ℝ := (internalMatrix S ι)ᵀ *ᵥ μ'
  have hloop' : IsLooplessFeasible S ι l u ε v Δμ' μ' := by
    refine isLooplessFeasible_iff.mpr ⟨hfba, fun i ↦ ?_, rfl⟩
    have hμ'i := hσ.choose_spec i
    by_cases hi : 0 ≤ v (ι i) ∧ ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε
    · rw [show σ i = true from decide_eq_true hi] at hμ'i
      exact Or.inl ⟨hi.1, hμ'i⟩
    · rw [show σ i = false from decide_eq_false hi] at hμ'i
      exact Or.inr ⟨((hdisj i).resolve_left hi).1, hμ'i⟩
  have hbound' : ∀ i : k, |Δμ' i| ≤ MΔ := fun i ↦ by
    have hi_le : |Δμ' i| ≤ ∑ j : k, |Δμ' j| :=
      Finset.single_le_sum (f := fun j ↦ |Δμ' j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hsum_eq : (∑ j : k, |Δμ' j|) = signNorm σ := by dsimp [signNorm, Δμ', μ']; split_ifs; rfl
    have hσ_le : signNorm σ ≤ ∑ τ : k → Bool, signNorm τ :=
      Finset.single_le_sum (fun τ _ ↦ hsignNorm_nonneg τ) (Finset.mem_univ σ)
    linarith [le_max_right ε (∑ τ : k → Bool, signNorm τ)]
  obtain ⟨y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, hMIP⟩ :=
    (exists_isBalasHullMIPFeasible_iff_isLooplessFeasible S ι l u hε MΔ v Δμ' μ').mpr
      ⟨hloop', hbound'⟩
  exact mem_balasHullMIPFluxSet_iff.mpr ⟨Δμ', μ', y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, hMIP⟩

/-- For `0 ≤ ε`, there exists `MΔ₀ ≥ ε` above which optimality in the Balas hull MIP is equivalent
to optimality in `ll-FBA`. -/
theorem exists_MΔ_isBalasHullMIPOptimal_iff_isLooplessOptimal {m n k : Type*}
    [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ MΔ₀ ≥ ε, ∀ MΔ ≥ MΔ₀, ∀ v : n → ℝ,
      IsBalasHullMIPOptimal S ι l u c ε MΔ v ↔ IsLooplessOptimal S ι l u c ε v := by
  obtain ⟨MΔ₀, hε₀, heq⟩ := exists_MΔ_balasHullMIPFluxSet_eq_looplessFluxSet S ι l u hε
  refine ⟨MΔ₀, hε₀, fun MΔ hMΔ v ↦ ?_⟩
  rw [isBalasHullMIPOptimal_iff, isLooplessOptimal_iff, heq MΔ hMΔ]

/-- Continuous LP relaxation feasibility for the network-level Balas perspective hull model. -/
def IsBalasHullLPFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε MΔ : ℝ) (v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ)
    (y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
    ∀ i : k, IsBalasHullReaction (l (ι i)) (u (ι i)) ε MΔ
      (v (ι i)) (Δμ i) (y₁ i) (y₂ i) (v₁ i) (v₂ i) (Δμ₁ i) (Δμ₂ i)

lemma isBalasHullLPFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε MΔ : ℝ) (v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ)
    (y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ) :
    IsBalasHullLPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ =
      (IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        ∀ i : k, IsBalasHullReaction (l (ι i)) (u (ι i)) ε MΔ
          (v (ι i)) (Δμ i) (y₁ i) (y₂ i) (v₁ i) (v₂ i) (Δμ₁ i) (Δμ₂ i)) := rfl

@[simp, grind =]
lemma isBalasHullLPFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε MΔ : ℝ} {v : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ}
    {y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ : k → ℝ} :
    IsBalasHullLPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ ↔
      IsFBAFeasible S l u v ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        ∀ i : k, IsBalasHullReaction (l (ι i)) (u (ι i)) ε MΔ
          (v (ι i)) (Δμ i) (y₁ i) (y₂ i) (v₁ i) (v₂ i) (Δμ₁ i) (Δμ₂ i) := Iff.rfl

/-- Flux-space projection of the continuous LP relaxation of the network-level Balas hull model. -/
def balasHullLPFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε MΔ : ℝ) : Set (n → ℝ) :=
  {v | ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
    IsBalasHullLPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂}

lemma balasHullLPFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε MΔ : ℝ) :
    balasHullLPFluxSet S ι l u ε MΔ =
      {v | ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
        IsBalasHullLPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂} := rfl

@[simp, grind =]
lemma mem_balasHullLPFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε MΔ : ℝ} {v : n → ℝ} :
    v ∈ balasHullLPFluxSet S ι l u ε MΔ ↔
      ∃ Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂,
        IsBalasHullLPFeasible S ι l u ε MΔ v Δμ μ y₁ y₂ v₁ v₂ Δμ₁ Δμ₂ := Iff.rfl

/-- Network-level Balas hull LP relaxation projected onto `(v, Δμ, y₁)` triples. -/
def balasHullNetworkLPSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε MΔ : ℝ) : Set ((n → ℝ) × (k → ℝ) × (k → ℝ)) :=
  {t | IsFBAFeasible S l u t.1 ∧ (∃ μ : m → ℝ, t.2.1 = (internalMatrix S ι)ᵀ *ᵥ μ) ∧
    ∀ i : k, ((t.1 (ι i), t.2.1 i), t.2.2 i) ∈
      balasHullReactionSlice (l (ι i)) (u (ι i)) ε MΔ}

lemma balasHullNetworkLPSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε MΔ : ℝ) :
    balasHullNetworkLPSet S ι l u ε MΔ =
      {t | IsFBAFeasible S l u t.1 ∧ (∃ μ : m → ℝ, t.2.1 = (internalMatrix S ι)ᵀ *ᵥ μ) ∧
        ∀ i : k, ((t.1 (ι i), t.2.1 i), t.2.2 i) ∈
          balasHullReactionSlice (l (ι i)) (u (ι i)) ε MΔ} := rfl

@[simp, grind =]
lemma mem_balasHullNetworkLPSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε MΔ : ℝ} {t : (n → ℝ) × (k → ℝ) × (k → ℝ)} :
    t ∈ balasHullNetworkLPSet S ι l u ε MΔ ↔
      IsFBAFeasible S l u t.1 ∧ (∃ μ : m → ℝ, t.2.1 = (internalMatrix S ι)ᵀ *ᵥ μ) ∧
        ∀ i : k, ((t.1 (ι i), t.2.1 i), t.2.2 i) ∈
          balasHullReactionSlice (l (ι i)) (u (ι i)) ε MΔ := Iff.rfl

/-- Network-level big-$M$ LP relaxation on `(v, Δμ, a)` triples. -/
def bigMNetworkLPSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) : Set ((n → ℝ) × (k → ℝ) × (k → ℝ)) :=
  {t | IsFBAFeasible S l u t.1 ∧ (∃ μ : m → ℝ, t.2.1 = (internalMatrix S ι)ᵀ *ᵥ μ) ∧
    ∀ i : k, ((t.1 (ι i), t.2.1 i), t.2.2 i) ∈
      bigMReactionLPSet (l (ι i)) (u (ι i)) ε bigM}

lemma bigMNetworkLPSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) :
    bigMNetworkLPSet S ι l u ε bigM =
      {t | IsFBAFeasible S l u t.1 ∧ (∃ μ : m → ℝ, t.2.1 = (internalMatrix S ι)ᵀ *ᵥ μ) ∧
        ∀ i : k, ((t.1 (ι i), t.2.1 i), t.2.2 i) ∈
          bigMReactionLPSet (l (ι i)) (u (ι i)) ε bigM} := rfl

@[simp, grind =]
lemma mem_bigMNetworkLPSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε bigM : ℝ} {t : (n → ℝ) × (k → ℝ) × (k → ℝ)} :
    t ∈ bigMNetworkLPSet S ι l u ε bigM ↔
      IsFBAFeasible S l u t.1 ∧ (∃ μ : m → ℝ, t.2.1 = (internalMatrix S ι)ᵀ *ᵥ μ) ∧
        ∀ i : k, ((t.1 (ι i), t.2.1 i), t.2.2 i) ∈
          bigMReactionLPSet (l (ι i)) (u (ι i)) ε bigM := Iff.rfl

/-- Flux-space projection of the network-level big-$M$ LP relaxation. -/
def bigMLPFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) : Set (n → ℝ) :=
  {v | ∃ Δμ a, (v, Δμ, a) ∈ bigMNetworkLPSet S ι l u ε bigM}

lemma bigMLPFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) :
    bigMLPFluxSet S ι l u ε bigM = {v | ∃ Δμ a, (v, Δμ, a) ∈ bigMNetworkLPSet S ι l u ε bigM} := rfl

@[simp, grind =]
lemma mem_bigMLPFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} :
    v ∈ bigMLPFluxSet S ι l u ε bigM ↔
      ∃ Δμ a, (v, Δμ, a) ∈ bigMNetworkLPSet S ι l u ε bigM := Iff.rfl

/-- Every MIP-feasible Balas hull flux vector lies in the continuous LP relaxation
`balasHullLPFluxSet`. -/
theorem balasHullMIPFluxSet_subset_balasHullLPFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε MΔ : ℝ) :
    balasHullMIPFluxSet S ι l u ε MΔ ⊆ balasHullLPFluxSet S ι l u ε MΔ := by
  rintro v hv
  rcases mem_balasHullMIPFluxSet_iff.mp hv with ⟨Δμ, μ, y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, h⟩
  rcases isBalasHullMIPFeasible_iff.mp h with ⟨hfba, hμ, _, _, hreact⟩
  exact mem_balasHullLPFluxSet_iff.mpr
    ⟨Δμ, μ, y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, isBalasHullLPFeasible_iff.mpr ⟨hfba, hμ, hreact⟩⟩

/-- Network-level LP relaxation dominance: under reversible internal reaction bounds and valid
`bigM`, `balasHullNetworkLPSet S ι l u ε MΔ ⊆ bigMNetworkLPSet S ι l u ε bigM`. -/
theorem balasHullNetworkLPSet_subset_bigMNetworkLPSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε MΔ bigM : ℝ}
    (hl : ∀ i : k, l (ι i) ≤ 0) (hu : ∀ i : k, 0 ≤ u (ι i))
    (hflux : ∀ i : k, max |l (ι i)| |u (ι i)| ≤ bigM) (hMΔ : MΔ ≤ bigM) :
    balasHullNetworkLPSet S ι l u ε MΔ ⊆ bigMNetworkLPSet S ι l u ε bigM := fun _ ht ↦ by
  rcases mem_balasHullNetworkLPSet_iff.mp ht with ⟨hfba, hμ, hslice⟩
  exact mem_bigMNetworkLPSet_iff.mpr ⟨hfba, hμ, fun i ↦
    balasHullReactionSlice_subset_bigMReactionLPSet (hl i) (hu i) (hflux i) hMΔ (hslice i)⟩

/-- Network-level flux-projection LP relaxation dominance: `balasHullLPFluxSet` is contained in
`bigMLPFluxSet` whenever internal bounds satisfy `l (ι i) ≤ 0 ≤ u (ι i)`,
`max |l (ι i)| |u (ι i)| ≤ bigM`, and `MΔ ≤ bigM`. -/
theorem balasHullLPFluxSet_subset_bigMLPFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε MΔ bigM : ℝ}
    (hl : ∀ i : k, l (ι i) ≤ 0) (hu : ∀ i : k, 0 ≤ u (ι i))
    (hflux : ∀ i : k, max |l (ι i)| |u (ι i)| ≤ bigM) (hMΔ : MΔ ≤ bigM) :
    balasHullLPFluxSet S ι l u ε MΔ ⊆ bigMLPFluxSet S ι l u ε bigM := by
  rintro v hv
  rcases mem_balasHullLPFluxSet_iff.mp hv with ⟨Δμ, μ, y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, h⟩
  rcases isBalasHullLPFeasible_iff.mp h with ⟨hfba, hμ, hreact⟩
  have ht : (v, Δμ, y₁) ∈ balasHullNetworkLPSet S ι l u ε MΔ :=
    mem_balasHullNetworkLPSet_iff.mpr ⟨hfba, ⟨μ, hμ⟩,
      fun i ↦ mem_balasHullReactionSlice_iff.mpr ⟨y₂ i, v₁ i, v₂ i, Δμ₁ i, Δμ₂ i, hreact i⟩⟩
  exact mem_bigMLPFluxSet_iff.mpr
    ⟨Δμ, y₁, balasHullNetworkLPSet_subset_bigMNetworkLPSet S ι l u hl hu hflux hMΔ ht⟩

/-! ### 4. Concrete Five-Reaction Benchmark Network (`loopExampleS`) Verification -/

/-- On the five-reaction benchmark network `loopExampleS`, `balasHullMIPFluxSet` at `ε = 1` equals
`looplessFluxSet` for every energy bound `MΔ ≥ 2`. -/
theorem balasHullMIPFluxSet_loopExample_eq_of_le {MΔ : ℝ} (hMΔ : 2 ≤ MΔ) :
    balasHullMIPFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 MΔ =
      looplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 := by
  refine Set.Subset.antisymm
    (balasHullMIPFluxSet_subset_looplessFluxSet _ _ _ _ zero_le_one MΔ) fun v hv ↦ ?_
  obtain ⟨Δμ₀, μ₀, hloop₀⟩ := mem_looplessFluxSet_iff.mp hv
  obtain ⟨hfba, hdisj₀, rfl⟩ := isLooplessFeasible_iff.mp hloop₀
  obtain ⟨hSv, hlv, _⟩ := isFBAFeasible_iff.mp hfba
  have hr0 : v 0 + -v 1 + -v 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hSv 0
  have hr1 : v 1 + -v 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hSv 1
  have hv0_nonneg : 0 ≤ v 0 := by simpa using hlv 0
  have hi0 : loopExampleInternal 0 = 1 := by simp
  have hi1 : loopExampleInternal 1 = 2 := by simp
  have hi2 : loopExampleInternal 2 = 3 := by simp
  have hΔ0 : ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 0 = -μ₀ 0 + μ₀ 1 := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  have hΔ1 : ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 1 = -μ₀ 1 + μ₀ 2 := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  have hΔ2 : ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 2 = -μ₀ 0 + μ₀ 2 := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  have hkirch :
      ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 0 +
        ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 1 =
        ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 2 := by linarith
  have hv1_nonneg : 0 ≤ v 1 := by
    by_contra hv1_neg; push Not at hv1_neg
    have hd0 : 1 ≤ ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 0 :=
      (hdisj₀ 0).elim (fun ⟨h0, _⟩ ↦ by rw [hi0] at h0; linarith) And.right
    have hd1 : 1 ≤ ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 1 :=
      (hdisj₀ 1).elim (fun ⟨h0, _⟩ ↦ by rw [hi1] at h0; linarith) And.right
    have hd2 : ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 2 ≤ -1 :=
      (hdisj₀ 2).elim And.right (fun ⟨h1, _⟩ ↦ by rw [hi2] at h1; linarith)
    linarith
  have hv3_nonneg : 0 ≤ v 3 := by
    by_contra hv3_neg; push Not at hv3_neg
    have hd0 : ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 0 ≤ -1 :=
      (hdisj₀ 0).elim And.right (fun ⟨h1, _⟩ ↦ by rw [hi0] at h1; linarith)
    have hd1 : ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 1 ≤ -1 :=
      (hdisj₀ 1).elim And.right (fun ⟨h1, _⟩ ↦ by rw [hi1] at h1; linarith)
    have hd2 : 1 ≤ ((internalMatrix loopExampleS loopExampleInternal)ᵀ *ᵥ μ₀) 2 :=
      (hdisj₀ 2).elim (fun ⟨h0, _⟩ ↦ by rw [hi2] at h0; linarith) And.right
    linarith
  let Δμ : Fin 3 → ℝ := ![-1, -1, -2]
  let μ : Fin 3 → ℝ := ![2, 1, 0]
  have hloop : IsLooplessFeasible loopExampleS loopExampleInternal loopExampleLower
      loopExampleUpper 1 v Δμ μ := by
    refine isLooplessFeasible_iff.mpr ⟨hfba, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases i
      · exact Or.inl ⟨by simpa using hv1_nonneg, by norm_num [Δμ]⟩
      · exact Or.inl ⟨by simpa using (by linarith : 0 ≤ v 2), by norm_num [Δμ]⟩
      · exact Or.inl ⟨by simpa using hv3_nonneg, by norm_num [Δμ]⟩
    · fin_cases i <;>
        norm_num [Δμ, μ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  have hbound : ∀ i : Fin 3, |Δμ i| ≤ MΔ := fun i ↦ by
    fin_cases i <;> (dsimp [Δμ]; rw [abs_le]; constructor <;> linarith)
  obtain ⟨y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, hMIP⟩ :=
    (exists_isBalasHullMIPFeasible_iff_isLooplessFeasible
      loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
      zero_le_one MΔ v Δμ μ).mpr ⟨hloop, hbound⟩
  exact mem_balasHullMIPFluxSet_iff.mpr ⟨Δμ, μ, y₁, y₂, v₁, v₂, Δμ₁, Δμ₂, hMIP⟩

/-- On `loopExampleS` with `ε = 1` and `MΔ = 30`, `balasHullMIPFluxSet` coincides with
`looplessFluxSet`. -/
theorem balasHullMIPFluxSet_loopExample_eq :
    balasHullMIPFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 30 =
      looplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 :=
  balasHullMIPFluxSet_loopExample_eq_of_le (by norm_num)

/-- The cyclic FBA optimum `loopExampleFBAOpt` is excluded from `balasHullMIPFluxSet` on
`loopExampleS` at `ε = 1`, `MΔ = 30`. -/
theorem loopExampleFBAOpt_notMem_balasHullMIPFluxSet :
    loopExampleFBAOpt ∉
      balasHullMIPFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 30 :=
  by rw [balasHullMIPFluxSet_loopExample_eq]; exact loopExampleFBAOpt_notMem_looplessFluxSet

/-- `loopExampleLooplessOpt` is optimal for the Balas hull MIP on `loopExampleS` at `ε = 1`,
`MΔ = 30`. -/
theorem isBalasHullMIPOptimal_loopExampleLooplessOpt :
    IsBalasHullMIPOptimal loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
      loopExampleObj 1 30 loopExampleLooplessOpt := by
  rw [isBalasHullMIPOptimal_iff, balasHullMIPFluxSet_loopExample_eq, ← isLooplessOptimal_iff]
  exact isLooplessOptimal_loopExampleLooplessOpt

/-- Network-level strict LP tightening on `loopExampleS`: at `ε = 1`, `MΔ = 20` (where the Balas
hull MIP is already exact by `balasHullMIPFluxSet_loopExample_eq_of_le`) and `bigM = 30`,
`balasHullNetworkLPSet` is strictly tighter than `bigMNetworkLPSet`. -/
theorem isTighterFormulation_balasHullNetworkLPSet_loopExample :
    Optimization.IsTighterFormulation
      (balasHullNetworkLPSet loopExampleS loopExampleInternal
        loopExampleLower loopExampleUpper 1 20)
      (bigMNetworkLPSet loopExampleS loopExampleInternal
        loopExampleLower loopExampleUpper 1 30) := by
  rw [Optimization.isTighterFormulation_iff]
  refine ⟨balasHullNetworkLPSet_subset_bigMNetworkLPSet _ _ _ _
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num), fun hrev ↦ ?_⟩
  let t : (Fin 5 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) := (0, ![30, -30, 0], ![0, 1, 1 / 2])
  have ht_bigM : t ∈ bigMNetworkLPSet loopExampleS loopExampleInternal
      loopExampleLower loopExampleUpper 1 30 := by
    rw [mem_bigMNetworkLPSet_iff]
    refine ⟨isFBAFeasible_iff.mpr ⟨Matrix.mulVec_zero _, fun j ↦ ?_, fun j ↦ ?_⟩,
      ⟨![0, 30, 0], funext fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases j <;> norm_num [t]
    · fin_cases j <;> norm_num [t]
    · fin_cases i <;>
        norm_num [t, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
    · fin_cases i <;> (rw [mem_bigMReactionLPSet_iff]; norm_num [t])
  have ht_hull := (mem_balasHullNetworkLPSet_iff.mp (hrev ht_bigM)).2.2 0
  rw [mem_balasHullReactionSlice_iff_closedForm] at ht_hull
  norm_num [t] at ht_hull

end Papers.arxiv_2502_00807
