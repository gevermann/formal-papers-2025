module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03464.CoordinateMatching
public import Papers.arxiv_2509_03464.Defs
public import Papers.arxiv_2509_03464.PyramidBoundaries
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to the Literal Pyramid-Boundary Statements in Dimensions $n = 3$ and $n = 1$

This module constructs explicit counterexamples showing that the topological pyramid boundaries
$V_{m,l}^\pm$ (`pyramidBoundaryPos`, `pyramidBoundaryNeg`) do not characterize winning sets of
cops outside dimension $n = 2$:
- In dimension $n = 3$, `sixCopPyramidCounterexample` places six pairwise distinct cops on
  $V_{0,1}^\pm, V_{1,1}^\pm, V_{2,1}^\pm$ while a robber starting at `0` evades capture forever,
  refuting the literal $V_{m,l}^\pm$ statement of Lemma 2 (`not_lemma2_literal_pyramid`).
- In dimension $n = 3$, `infinitePyramidCounterexample` intersects $V_{m,l}^+$ and $V_{m,l}^-$ at
  every positive level $l \ge 1$ for every coordinate $m \in \{0, 1, 2\}$, yet fails to capture a
  robber starting at `0`, refuting the sufficiency direction of Theorem 3
  (`not_theorem3_literal_pyramid_sufficiency`) and Corollary 3.1
  (`not_corollary3_1_literal_pyramid`).
- In dimension $n = 1$, $V_{0,a}^+ = \emptyset$ for all $a \in \mathbb{N}$ while $\mathbb{Z}^1$ is
  a winning cop set, refuting the necessity direction of Theorem 3
  (`not_theorem3_literal_pyramid_necessity`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid

/-! ### Common $\ell_1$-Slack Evasion Lemma in $\mathbb{Z}^3$ -/

private lemma abs_sub_le_abs_add_one {a b : ℤ} (hab : |a - b| = 1) :
    (a.natAbs : ℤ) ≤ (b.natAbs : ℤ) + 1 := by
  have h1 : a - b ≤ 1 := (le_abs_self (a - b)).trans hab.le
  have h2 : -(a - b) ≤ 1 := (neg_le_abs (a - b)).trans hab.le
  omega

private lemma not_robberFirstCaptures_zero_of_slack {ι : Type*} (c₀ : ι → Fin 3 → ℤ)
    (hsl : ∀ j : ι, c₀ j 0 + 1 ≤ ((c₀ j 1).natAbs : ℤ) + ((c₀ j 2).natAbs : ℤ)) :
    ¬ (SimpleGraph.intLatticeGraph 3).RobberFirstCaptures c₀ 0 := by
  let I : ℕ → (ι → Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop := fun t c r ↦
    r = intAxisPoint 3 0 (t : ℤ) ∧
      ∀ j : ι, c j 0 + 1 ≤ (t : ℤ) + ((c j 1).natAbs : ℤ) + ((c j 2).natAbs : ℤ)
  refine SimpleGraph.not_robberFirstCaptures_of_invariant I
    ⟨by simp, fun j ↦ by simpa using hsl j⟩
    (fun t c r ⟨hr, hinv⟩ ⟨j, hj⟩ ↦ ?_)
    (fun t c r ⟨hr, hinv⟩ ↦ ?_)
  · have h := hinv j
    rw [hj, hr] at h
    simp only [intAxisPoint_apply_self, intAxisPoint_apply_of_ne 3 (i := 0) (j := 1) _ (by decide),
      intAxisPoint_apply_of_ne 3 (i := 0) (j := 2) _ (by decide), Int.natAbs_zero,
      Nat.cast_zero] at h
    omega
  · refine ⟨intAxisPoint 3 0 ((t + 1 : ℕ) : ℤ), .inr ?_, fun c' hc' ↦ ⟨rfl, fun j ↦ ?_⟩⟩
    · rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, hr, intL1Dist_def]
      have hdiff : intAxisPoint 3 0 (t : ℤ) - intAxisPoint 3 0 ((t + 1 : ℕ) : ℤ) =
          intAxisPoint 3 0 (-1) := by
        ext k; fin_cases k <;> simp
      rw [hdiff, intL1Norm_intAxisPoint]
      rfl
    · have hj_inv := hinv j
      have hstep := hc' j
      rw [SimpleGraph.isStepOrStay_iff] at hstep
      rcases hstep with heq | hadj
      · rw [← heq]
        omega
      · obtain ⟨k, heq_other, habs⟩ :=
          SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
        fin_cases k
        · have hc1 : c j 1 = c' j 1 := heq_other 1 (by decide)
          have hc2 : c j 2 = c' j 2 := heq_other 2 (by decide)
          have h0 : c' j 0 - c j 0 ≤ 1 := by
            rw [abs_sub_comm] at habs
            exact (le_abs_self _).trans habs.le
          rw [← hc1, ← hc2]
          omega
        · have hc0 : c j 0 = c' j 0 := heq_other 0 (by decide)
          have hc2 : c j 2 = c' j 2 := heq_other 2 (by decide)
          have h1 : ((c j 1).natAbs : ℤ) ≤ ((c' j 1).natAbs : ℤ) + 1 :=
            abs_sub_le_abs_add_one habs
          rw [← hc0, ← hc2]
          omega
        · have hc0 : c j 0 = c' j 0 := heq_other 0 (by decide)
          have hc1 : c j 1 = c' j 1 := heq_other 1 (by decide)
          have h2 : ((c j 2).natAbs : ℤ) ≤ ((c' j 2).natAbs : ℤ) + 1 :=
            abs_sub_le_abs_add_one habs
          rw [← hc0, ← hc1]
          omega

/-! ### Six-Cop Pyramid Counterexample to Lemma 2 in Dimension $n = 3$ -/

/-- Six pairwise distinct cops in $\mathbb{Z}^3$ occupying $V_{0,1}^\pm, V_{1,1}^\pm, V_{2,1}^\pm$,
namely `(3, 2, 2)`, `(-1, 0, 0)`, `(0, ±1, 0)`, and `(0, 0, ±1)`. -/
@[expose] def sixCopPyramidCounterexample (p : Fin 3 × Bool) : Fin 3 → ℤ :=
  match p with
  | (0, true) => ![3, 2, 2]
  | (0, false) => ![-1, 0, 0]
  | (1, true) => ![0, 1, 0]
  | (1, false) => ![0, -1, 0]
  | (2, true) => ![0, 0, 1]
  | (2, false) => ![0, 0, -1]

/-- Definitional unfolding of `sixCopPyramidCounterexample`. -/
lemma sixCopPyramidCounterexample_def (p : Fin 3 × Bool) :
    sixCopPyramidCounterexample p =
      match p with
      | (0, true) => ![3, 2, 2]
      | (0, false) => ![-1, 0, 0]
      | (1, true) => ![0, 1, 0]
      | (1, false) => ![0, -1, 0]
      | (2, true) => ![0, 0, 1]
      | (2, false) => ![0, 0, -1] := rfl

/-- The six cop positions in `sixCopPyramidCounterexample` are pairwise distinct. -/
theorem sixCopPyramidCounterexample_injective :
    Function.Injective sixCopPyramidCounterexample := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  fin_cases i <;> fin_cases j <;> cases b <;> cases b' <;>
    first
    | rfl
    | exact absurd (congr_fun h 0) (by decide)
    | exact absurd (congr_fun h 1) (by decide)
    | exact absurd (congr_fun h 2) (by decide)

/-- Each cop in `sixCopPyramidCounterexample` lies on the corresponding level-`1` pyramid
boundary $V_{i,1}^+$ or $V_{i,1}^-$ in $\mathbb{Z}^3$. -/
theorem sixCopPyramidCounterexample_mem_pyramidBoundary :
    ∀ i : Fin 3,
      sixCopPyramidCounterexample (i, true) ∈ pyramidBoundaryPos 3 i 1 ∧
        sixCopPyramidCounterexample (i, false) ∈ pyramidBoundaryNeg 3 i 1 := by
  intro i
  fin_cases i
  · constructor
    · rw [mem_pyramidBoundaryPos_iff]
      refine ⟨fun j hj ↦ ?_, 1, by decide, by decide⟩
      fin_cases j <;> simp_all [sixCopPyramidCounterexample]
    · rw [mem_pyramidBoundaryNeg_iff]
      refine ⟨fun j hj ↦ ?_, 1, by decide, by decide⟩
      fin_cases j <;> simp_all [sixCopPyramidCounterexample]
  · constructor
    · rw [mem_pyramidBoundaryPos_iff]
      refine ⟨fun j hj ↦ ?_, 0, by decide, by decide⟩
      fin_cases j <;> simp_all [sixCopPyramidCounterexample]
    · rw [mem_pyramidBoundaryNeg_iff]
      refine ⟨fun j hj ↦ ?_, 0, by decide, by decide⟩
      fin_cases j <;> simp_all [sixCopPyramidCounterexample]
  · constructor
    · rw [mem_pyramidBoundaryPos_iff]
      refine ⟨fun j hj ↦ ?_, 0, by decide, by decide⟩
      fin_cases j <;> simp_all [sixCopPyramidCounterexample]
    · rw [mem_pyramidBoundaryNeg_iff]
      refine ⟨fun j hj ↦ ?_, 0, by decide, by decide⟩
      fin_cases j <;> simp_all [sixCopPyramidCounterexample]

/-- The indexed six-cop configuration `sixCopPyramidCounterexample` fails to capture a robber
starting at the origin `0` in $\mathbb{Z}^3$. -/
theorem not_robberFirstCaptures_sixCopPyramidCounterexample :
    ¬ (SimpleGraph.intLatticeGraph 3).RobberFirstCaptures sixCopPyramidCounterexample 0 := by
  refine not_robberFirstCaptures_zero_of_slack sixCopPyramidCounterexample fun p ↦ ?_
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- The six-element set `Set.range sixCopPyramidCounterexample` fails to capture a robber
starting at the origin `0` in $\mathbb{Z}^3$. -/
theorem not_robberFirstCaptures_range_sixCopPyramidCounterexample :
    ¬ (SimpleGraph.intLatticeGraph 3).RobberFirstCaptures
      (Subtype.val : Set.range sixCopPyramidCounterexample → Fin 3 → ℤ) 0 := by
  refine not_robberFirstCaptures_zero_of_slack _ fun x ↦ ?_
  obtain ⟨⟨i, b⟩, hp⟩ := x.2
  rw [← hp]
  fin_cases i <;> cases b <;> decide

/-- **Refutation of the literal $V_{m,l}^\pm$ statement of Lemma 2**: in dimension $n = 3$,
having pairwise distinct cops on $V_{i,k_i^+}^+$ and $V_{i,k_i^-}^-$ for every axis $i$ does not
imply capture of a robber starting at `0`. -/
theorem not_lemma2_literal_pyramid :
    ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (C : Set (Fin n → ℤ)) (kPos kNeg : Fin n → ℕ) (cPos cNeg : Fin n → Fin n → ℤ),
        (∀ i, 1 ≤ kPos i ∧ 1 ≤ kNeg i) →
        (∀ i, cPos i ∈ C ∩ pyramidBoundaryPos n i (kPos i)) →
        (∀ i, cNeg i ∈ C ∩ pyramidBoundaryNeg n i (kNeg i)) →
        (∀ i j, i ≠ j → cPos i ≠ cPos j ∧ cPos i ≠ cNeg j ∧ cNeg i ≠ cPos j ∧ cNeg i ≠ cNeg j) →
        (∀ i, cPos i ≠ cNeg i) →
        (SimpleGraph.intLatticeGraph n).RobberFirstCaptures (Subtype.val : C → Fin n → ℤ) 0) := by
  intro h
  have hcap := h 3 (by decide) (Set.range sixCopPyramidCounterexample)
    (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i ↦ sixCopPyramidCounterexample (i, true))
    (fun i ↦ sixCopPyramidCounterexample (i, false))
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun i ↦ ⟨⟨(i, true), rfl⟩, (sixCopPyramidCounterexample_mem_pyramidBoundary i).1⟩)
    (fun i ↦ ⟨⟨(i, false), rfl⟩, (sixCopPyramidCounterexample_mem_pyramidBoundary i).2⟩)
    (fun i j hij ↦ ⟨
      fun hEq ↦ hij (Prod.mk.inj (sixCopPyramidCounterexample_injective hEq)).1,
      fun hEq ↦ hij (Prod.mk.inj (sixCopPyramidCounterexample_injective hEq)).1,
      fun hEq ↦ hij (Prod.mk.inj (sixCopPyramidCounterexample_injective hEq)).1,
      fun hEq ↦ hij (Prod.mk.inj (sixCopPyramidCounterexample_injective hEq)).1⟩)
    (fun i hEq ↦ by
      have h' := (Prod.mk.inj (sixCopPyramidCounterexample_injective hEq)).2
      cases h')
  exact not_robberFirstCaptures_range_sixCopPyramidCounterexample hcap

/-! ### Infinite Pyramid Counterexample to Theorem 3 and Corollary 3.1 in Dimension $n = 3$ -/

/-- Infinite cop set in $\mathbb{Z}^3$ intersecting $V_{m,l}^+$ and $V_{m,l}^-$ for every
$m \in \{0, 1, 2\}$ and every $l \ge 1$, while maintaining $x_0 + 1 \le |x_1| + |x_2|$. -/
@[expose] def infinitePyramidCounterexample : Set (Fin 3 → ℤ) :=
  {x | ∃ l : ℕ, 1 ≤ l ∧
    (x = ![2 * (l : ℤ) + 1, (l : ℤ) + 1, (l : ℤ) + 1] ∨
     x = ![-(l : ℤ), 0, 0] ∨
     x = ![0, (l : ℤ), 0] ∨
     x = ![0, -(l : ℤ), 0] ∨
     x = ![0, 0, (l : ℤ)] ∨
     x = ![0, 0, -(l : ℤ)])}

/-- Definitional unfolding of `infinitePyramidCounterexample`. -/
lemma infinitePyramidCounterexample_def :
    infinitePyramidCounterexample =
      {x : Fin 3 → ℤ | ∃ l : ℕ, 1 ≤ l ∧
        (x = ![2 * (l : ℤ) + 1, (l : ℤ) + 1, (l : ℤ) + 1] ∨
         x = ![-(l : ℤ), 0, 0] ∨
         x = ![0, (l : ℤ), 0] ∨
         x = ![0, -(l : ℤ), 0] ∨
         x = ![0, 0, (l : ℤ)] ∨
         x = ![0, 0, -(l : ℤ)])} := rfl

/-- Membership characterization for `infinitePyramidCounterexample`. -/
@[simp, grind =]
lemma mem_infinitePyramidCounterexample {x : Fin 3 → ℤ} :
    x ∈ infinitePyramidCounterexample ↔
      ∃ l : ℕ, 1 ≤ l ∧
        (x = ![2 * (l : ℤ) + 1, (l : ℤ) + 1, (l : ℤ) + 1] ∨
         x = ![-(l : ℤ), 0, 0] ∨
         x = ![0, (l : ℤ), 0] ∨
         x = ![0, -(l : ℤ), 0] ∨
         x = ![0, 0, (l : ℤ)] ∨
         x = ![0, 0, -(l : ℤ)]) := Iff.rfl

private lemma mem_infinitePyramidCounterexample_slack {x : Fin 3 → ℤ}
    (hx : x ∈ infinitePyramidCounterexample) :
    x 0 + 1 ≤ ((x 1).natAbs : ℤ) + ((x 2).natAbs : ℤ) := by
  obtain ⟨l, hl, rfl | rfl | rfl | rfl | rfl | rfl⟩ := hx <;>
    simp [abs_of_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) + 1)] <;>
    omega

private lemma infinite_of_forall_ge_one (S : Set ℕ) (h : ∀ l : ℕ, 1 ≤ l → l ∈ S) : S.Infinite :=
  Set.infinite_of_forall_exists_gt fun n ↦ ⟨n + 1, h (n + 1) (by omega), by omega⟩

/-- For every coordinate $m \in \{0, 1, 2\}$, `infinitePyramidCounterexample` intersects
$V_{m,l}^+$ and $V_{m,l}^-$ at infinitely many positive integer levels $l$. -/
theorem infinitePyramidCounterexample_infinite_pyramids :
    ∀ m : Fin 3,
      {a : ℕ | (infinitePyramidCounterexample ∩ pyramidBoundaryPos 3 m a).Nonempty}.Infinite ∧
        {b : ℕ | (infinitePyramidCounterexample ∩ pyramidBoundaryNeg 3 m b).Nonempty}.Infinite := by
  intro m
  fin_cases m
  · refine ⟨infinite_of_forall_ge_one _ fun l hl ↦ ?_, infinite_of_forall_ge_one _ fun l hl ↦ ?_⟩
    · refine ⟨![2 * (l : ℤ) + 1, (l : ℤ) + 1, (l : ℤ) + 1],
        ⟨l, hl, .inl rfl⟩, mem_pyramidBoundaryPos_iff.mpr ⟨fun j hj ↦ ?_, 1, by decide, ?_⟩⟩
      · fin_cases j <;> simp_all [abs_of_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) + 1)] <;> omega
      · simp [abs_of_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) + 1)]; omega
    · refine ⟨![-(l : ℤ), 0, 0], ⟨l, hl, .inr (.inl rfl)⟩,
        mem_pyramidBoundaryNeg_iff.mpr ⟨fun j hj ↦ ?_, 1, by decide, ?_⟩⟩
      · fin_cases j <;> simp_all
      · simp
  · refine ⟨infinite_of_forall_ge_one _ fun l hl ↦ ?_, infinite_of_forall_ge_one _ fun l hl ↦ ?_⟩
    · refine ⟨![0, (l : ℤ), 0], ⟨l, hl, .inr (.inr (.inl rfl))⟩,
        mem_pyramidBoundaryPos_iff.mpr ⟨fun j hj ↦ ?_, 0, by decide, ?_⟩⟩
      · fin_cases j <;> simp_all
      · simp
    · refine ⟨![0, -(l : ℤ), 0], ⟨l, hl, .inr (.inr (.inr (.inl rfl)))⟩,
        mem_pyramidBoundaryNeg_iff.mpr ⟨fun j hj ↦ ?_, 0, by decide, ?_⟩⟩
      · fin_cases j <;> simp_all
      · simp
  · refine ⟨infinite_of_forall_ge_one _ fun l hl ↦ ?_, infinite_of_forall_ge_one _ fun l hl ↦ ?_⟩
    · refine ⟨![0, 0, (l : ℤ)], ⟨l, hl, .inr (.inr (.inr (.inr (.inl rfl))))⟩,
        mem_pyramidBoundaryPos_iff.mpr ⟨fun j hj ↦ ?_, 0, by decide, ?_⟩⟩
      · fin_cases j <;> simp_all
      · simp
    · refine ⟨![0, 0, -(l : ℤ)], ⟨l, hl, .inr (.inr (.inr (.inr (.inr rfl))))⟩,
        mem_pyramidBoundaryNeg_iff.mpr ⟨fun j hj ↦ ?_, 0, by decide, ?_⟩⟩
      · fin_cases j <;> simp_all
      · simp

/-- Any cop configuration `c₀ : ι → Fin 3 → ℤ` whose range lies in
`infinitePyramidCounterexample` fails to be a winning cop configuration on $\mathbb{Z}^3$. -/
theorem not_isWinningConfig_range_subset_infinitePyramidCounterexample :
    ∀ (ι : Type*) (c₀ : ι → Fin 3 → ℤ),
      Set.range c₀ ⊆ infinitePyramidCounterexample →
      ¬ (SimpleGraph.intLatticeGraph 3).IsWinningCopConfig c₀ := by
  intro ι c₀ hsub hwin
  exact not_robberFirstCaptures_zero_of_slack c₀
    (fun j ↦ mem_infinitePyramidCounterexample_slack (hsub ⟨j, rfl⟩)) (hwin 0)

/-- The infinite set `infinitePyramidCounterexample` is not a winning cop set on $\mathbb{Z}^3$. -/
theorem not_isWinningCopSet_infinitePyramidCounterexample :
    ¬ (SimpleGraph.intLatticeGraph 3).IsWinningCopSet infinitePyramidCounterexample :=
  not_isWinningConfig_range_subset_infinitePyramidCounterexample
    infinitePyramidCounterexample Subtype.val fun _ ⟨x, hx⟩ ↦ hx ▸ x.2

/-- **Refutation of the literal $V_{m,l}^\pm$ sufficiency direction of Theorem 3**: intersecting
$V_{m,a}^+$ and $V_{m,b}^-$ for infinitely many $a, b$ along every coordinate $m$ does not imply
that `C` is a winning cop set in $\mathbb{Z}^n$. -/
theorem not_theorem3_literal_pyramid_sufficiency :
    ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (C : Set (Fin n → ℤ)),
        (∀ m : Fin n,
          {a : ℕ | (C ∩ pyramidBoundaryPos n m a).Nonempty}.Infinite ∧
            {b : ℕ | (C ∩ pyramidBoundaryNeg n m b).Nonempty}.Infinite) →
        (SimpleGraph.intLatticeGraph n).IsWinningCopSet C) := by
  intro h
  exact not_isWinningCopSet_infinitePyramidCounterexample
    (h 3 (by decide) infinitePyramidCounterexample infinitePyramidCounterexample_infinite_pyramids)

/-- The infinite set `infinitePyramidCounterexample` is not a winning multi-robber cop set even
against a single robber at `0` in $\mathbb{Z}^3$. -/
theorem not_isWinningMultiRobberSet_infinitePyramidCounterexample :
    ¬ IsWinningMultiRobberSet (SimpleGraph.intLatticeGraph 3) infinitePyramidCounterexample
      (fun _ : Unit ↦ 0) := by
  rintro ⟨sub, hsub, _, hcap⟩
  exact not_robberFirstCaptures_zero_of_slack (Subtype.val : sub () → Fin 3 → ℤ)
    (fun x ↦ mem_infinitePyramidCounterexample_slack (hsub () x.2)) (hcap ())

/-- **Refutation of the literal $V_{m,l}^\pm$ statement of Corollary 3.1**: intersecting
$V_{m,a}^+$ and $V_{m,b}^-$ for infinitely many $a, b$ along every coordinate $m$ does not imply
`IsWinningMultiRobberSet` for countable robber families in $\mathbb{Z}^n$. -/
theorem not_corollary3_1_literal_pyramid :
    ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (C : Set (Fin n → ℤ)),
        (∀ m : Fin n,
          {a : ℕ | (C ∩ pyramidBoundaryPos n m a).Nonempty}.Infinite ∧
            {b : ℕ | (C ∩ pyramidBoundaryNeg n m b).Nonempty}.Infinite) →
        ∀ (κ : Type) [Countable κ] (r₀ : κ → Fin n → ℤ),
          IsWinningMultiRobberSet (SimpleGraph.intLatticeGraph n) C r₀) := by
  intro h
  exact not_isWinningMultiRobberSet_infinitePyramidCounterexample
    (h 3 (by decide) infinitePyramidCounterexample
      infinitePyramidCounterexample_infinite_pyramids Unit (fun _ : Unit ↦ 0))

/-! ### Dimension $n = 1$ Degeneracy Counterexample to Theorem 3 Necessity -/

/-- In dimension $n = 1$, `Set.univ` is a winning cop set on $\mathbb{Z}^1$, whereas
`Set.univ ∩ pyramidBoundaryPos 1 0 a = ∅` for every `a : ℕ`. -/
theorem not_pyramid_iff_dimOne :
    (SimpleGraph.intLatticeGraph 1).IsWinningCopSet Set.univ ∧
      ∀ a : ℕ, (Set.univ ∩ pyramidBoundaryPos 1 0 a) = ∅ := by
  refine ⟨fun r₀ ↦ .caught ⟨⟨r₀, Set.mem_univ r₀⟩, rfl⟩, fun a ↦ ?_⟩
  rw [Set.univ_inter, pyramidBoundaryPos_dimOne_eq_empty]

/-- **Refutation of the literal $V_{m,l}^\pm$ necessity direction of Theorem 3**: in dimension
$n = 1$, a winning cop set need not intersect $V_{0,a}^+$ for infinitely many $a$. -/
theorem not_theorem3_literal_pyramid_necessity :
    ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (C : Set (Fin n → ℤ)),
        (SimpleGraph.intLatticeGraph n).IsWinningCopSet C →
        ∀ m : Fin n,
          {a : ℕ | (C ∩ pyramidBoundaryPos n m a).Nonempty}.Infinite ∧
            {b : ℕ | (C ∩ pyramidBoundaryNeg n m b).Nonempty}.Infinite) := by
  intro h
  have hinf := (h 1 le_rfl Set.univ not_pyramid_iff_dimOne.1 0).1
  obtain ⟨a, ha⟩ := hinf.nonempty
  simp [pyramidBoundaryPos_dimOne_eq_empty] at ha

end Papers.arxiv_2509_03464
