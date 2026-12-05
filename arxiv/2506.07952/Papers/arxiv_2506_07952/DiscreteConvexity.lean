module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Tactic.FinCases

/-!
# Discrete Convexity: $L^\natural$- and $M^\natural$-Convexity (`arXiv:2506.07952`)

Formalization of integer midpoint operators, $L^\natural$-convexity (`def:Lconvex`), repaired and
literal $M^\natural$-convexity (`def:Mconvex`), inclusions in submodularity and supermodularity
(`TauCeti.IsSubmodular`), and proper-subclass separation witnesses from George Orfanides, Tim
Hoheisel, and Marwa El Halabi, *Discrete and Continuous Difference of Submodular Minimization*
(`arXiv:2506.07952v1`).

## Main declarations

- **Integer midpoint operators**: `Papers.arxiv_2506_07952.intMidFloor`,
  `Papers.arxiv_2506_07952.intMidCeil`,
  `Papers.arxiv_2506_07952.intMidFloor_def`, `Papers.arxiv_2506_07952.intMidCeil_def`,
  `Papers.arxiv_2506_07952.intMidFloor_comm`, `Papers.arxiv_2506_07952.intMidCeil_comm`,
  `Papers.arxiv_2506_07952.intMidFloor_add_intMidCeil`,
  `Papers.arxiv_2506_07952.intMidFloor_le_intMidCeil`,
  `Papers.arxiv_2506_07952.coe_intMidFloor`, `Papers.arxiv_2506_07952.coe_intMidCeil`,
  `Papers.arxiv_2506_07952.intMidFloor_mem_Ico`,
  `Papers.arxiv_2506_07952.intMidCeil_mem_Ico`.
- **Discrete convexity predicates**: `Papers.arxiv_2506_07952.IsLNaturalConvex`,
  `Papers.arxiv_2506_07952.isLNaturalConvex_def`,
  `Papers.arxiv_2506_07952.IsMNaturalConvex`,
  `Papers.arxiv_2506_07952.isMNaturalConvex_def`,
  `Papers.arxiv_2506_07952.IsMNaturalConvexBroken`,
  `Papers.arxiv_2506_07952.isMNaturalConvexBroken_def`,
  `Papers.arxiv_2506_07952.isMNaturalConvexBroken_iff`,
  `Papers.arxiv_2506_07952.isMNaturalConvex_iff_min_iInf`,
  `Papers.arxiv_2506_07952.erratum_mNaturalConvex_counterexample`.
- **Submodularity / supermodularity inclusions & separations**:
  `Papers.arxiv_2506_07952.isSubmodular_of_isLNaturalConvex`,
  `Papers.arxiv_2506_07952.isSupermodular_of_isMNaturalConvex`,
  `Papers.arxiv_2506_07952.exists_submodular_not_isLNaturalConvex`,
  `Papers.arxiv_2506_07952.exists_supermodular_not_isMNaturalConvex`.

## Source correspondence

- `appendix-classesRelations.tex` (lines 40–72): all declarations.

## Formalization Notes

- `appendix-classesRelations.tex:56`: prints the inner minimum index
  condition as $y_i > x_i$ (unsatisfiable when $x_i > y_i$) instead of $y_j > x_j$. See
  `IsMNaturalConvex`, `IsMNaturalConvexBroken`, and `erratum_mNaturalConvex_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section DiscreteConvexity

/-- Coordinatewise floor integer midpoint `⌊(x + y) / 2⌋` on `Fin n → ℤ`. -/
def intMidFloor {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) : ℤ := (x i + y i) / 2

/-- Coordinatewise ceiling integer midpoint `⌈(x + y) / 2⌉` on `Fin n → ℤ`. -/
def intMidCeil {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) : ℤ := (x i + y i + 1) / 2

/-- Definitional unfolding of `Papers.arxiv_2506_07952.intMidFloor`. -/
theorem intMidFloor_def {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    intMidFloor x y i = (x i + y i) / 2 := rfl

/-- Definitional unfolding of `Papers.arxiv_2506_07952.intMidCeil`. -/
theorem intMidCeil_def {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    intMidCeil x y i = (x i + y i + 1) / 2 := rfl

@[simp] theorem intMidFloor_apply {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    intMidFloor x y i = (x i + y i) / 2 := rfl

@[simp] theorem intMidCeil_apply {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    intMidCeil x y i = (x i + y i + 1) / 2 := rfl

/-- Commutativity of `intMidFloor`. -/
theorem intMidFloor_comm {n : ℕ} (x y : Fin n → ℤ) : intMidFloor x y = intMidFloor y x := by
  ext i; simp [add_comm]

/-- Commutativity of `intMidCeil`. -/
theorem intMidCeil_comm {n : ℕ} (x y : Fin n → ℤ) : intMidCeil x y = intMidCeil y x := by
  ext i; simp [add_comm]

@[simp] theorem intMidFloor_self {n : ℕ} (x : Fin n → ℤ) : intMidFloor x x = x := by
  ext i; simp [← two_mul]

@[simp] theorem intMidCeil_self {n : ℕ} (x : Fin n → ℤ) : intMidCeil x x = x := by
  ext i; simp only [intMidCeil_apply, ← two_mul]; omega

/-- Sum identity `intMidFloor x y i + intMidCeil x y i = x i + y i`. -/
theorem intMidFloor_add_intMidCeil {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    intMidFloor x y i + intMidCeil x y i = x i + y i := by
  simp only [intMidFloor_apply, intMidCeil_apply]; omega

/-- Coordinatewise ordering `intMidFloor x y i ≤ intMidCeil x y i`. -/
theorem intMidFloor_le_intMidCeil {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    intMidFloor x y i ≤ intMidCeil x y i := by
  simp only [intMidFloor_apply, intMidCeil_apply]; omega

/-- Cast of `intMidFloor` to `ℝ` agrees with `⌊(x_i + y_i) / 2⌋`. -/
theorem coe_intMidFloor {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    (intMidFloor x y i : ℝ) = (⌊((x i + y i : ℤ) : ℝ) / 2⌋ : ℤ) := by
  rw [intMidFloor_apply]; congr 1; symm; rw [Int.floor_eq_iff]
  have h1 : ((2 * ((x i + y i) / 2) : ℤ) : ℝ) ≤ ((x i + y i : ℤ) : ℝ) := by
    exact_mod_cast (by omega : 2 * ((x i + y i) / 2) ≤ x i + y i)
  have h2 : ((x i + y i : ℤ) : ℝ) < ((2 * ((x i + y i) / 2) + 2 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : x i + y i < 2 * ((x i + y i) / 2) + 2)
  push_cast at h1 h2 ⊢; constructor <;> linarith

/-- Cast of `intMidCeil` to `ℝ` agrees with `⌈(x_i + y_i) / 2⌉`. -/
theorem coe_intMidCeil {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    (intMidCeil x y i : ℝ) = (⌈((x i + y i : ℤ) : ℝ) / 2⌉ : ℤ) := by
  rw [intMidCeil_apply]; congr 1; symm; rw [Int.ceil_eq_iff]
  have h1 : ((2 * ((x i + y i + 1) / 2) - 2 : ℤ) : ℝ) < ((x i + y i : ℤ) : ℝ) := by
    exact_mod_cast (by omega : 2 * ((x i + y i + 1) / 2) - 2 < x i + y i)
  have h2 : ((x i + y i : ℤ) : ℝ) ≤ ((2 * ((x i + y i + 1) / 2) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : x i + y i ≤ 2 * ((x i + y i + 1) / 2))
  push_cast at h1 h2 ⊢; constructor <;> linarith

/-- An integer box `∏ i, [a i, b i)` is closed under `intMidFloor`. -/
theorem intMidFloor_mem_Ico {n : ℕ} {a b : Fin n → ℤ} {x y : Fin n → ℤ}
    (hx : ∀ i, a i ≤ x i ∧ x i < b i) (hy : ∀ i, a i ≤ y i ∧ y i < b i) (i : Fin n) :
    a i ≤ intMidFloor x y i ∧ intMidFloor x y i < b i := by
  have := hx i; have := hy i; simp only [intMidFloor_apply]; omega

/-- An integer box `∏ i, [a i, b i)` is closed under `intMidCeil`. -/
theorem intMidCeil_mem_Ico {n : ℕ} {a b : Fin n → ℤ} {x y : Fin n → ℤ}
    (hx : ∀ i, a i ≤ x i ∧ x i < b i) (hy : ∀ i, a i ≤ y i ∧ y i < b i) (i : Fin n) :
    a i ≤ intMidCeil x y i ∧ intMidCeil x y i < b i := by
  have := hx i; have := hy i; simp only [intMidCeil_apply]; omega

/-- A function `F : (Fin n → ℤ) → EReal` is `L^\natural`-convex (`def:Lconvex`) if it satisfies
discrete midpoint convexity `F(⌊(x+y)/2⌋) + F(⌈(x+y)/2⌉) ≤ F(x) + F(y)` for all `x, y`. -/
def IsLNaturalConvex {n : ℕ} (F : (Fin n → ℤ) → EReal) : Prop :=
  ∀ x y : Fin n → ℤ, F (intMidFloor x y) + F (intMidCeil x y) ≤ F x + F y

/-- Definitional unfolding of `Papers.arxiv_2506_07952.IsLNaturalConvex`. -/
theorem isLNaturalConvex_def {n : ℕ} (F : (Fin n → ℤ) → EReal) :
    IsLNaturalConvex F =
      (∀ x y : Fin n → ℤ, F (intMidFloor x y) + F (intMidCeil x y) ≤ F x + F y) := rfl

@[simp, grind =]
theorem isLNaturalConvex_iff {n : ℕ} (F : (Fin n → ℤ) → EReal) :
    IsLNaturalConvex F ↔
      ∀ x y : Fin n → ℤ, F (intMidFloor x y) + F (intMidCeil x y) ≤ F x + F y := Iff.rfl

/-- A function `F : (Fin n → ℤ) → EReal` is `M^\natural`-convex (repaired `def:Mconvex` with
`x j < y j`) if whenever `y i < x i`, either `F(x - e_i) + F(y + e_i) ≤ F(x) + F(y)` or there
exists `j` with `x j < y j` and `F(x - e_i + e_j) + F(y + e_i - e_j) ≤ F(x) + F(y)`. -/
def IsMNaturalConvex {n : ℕ} (F : (Fin n → ℤ) → EReal) : Prop :=
  ∀ x y : Fin n → ℤ, ∀ i : Fin n, y i < x i →
    F (x - Pi.single i 1) + F (y + Pi.single i 1) ≤ F x + F y ∨
    ∃ j : Fin n, x j < y j ∧
      F (x - Pi.single i 1 + Pi.single j 1) + F (y + Pi.single i 1 - Pi.single j 1) ≤ F x + F y

/-- Definitional unfolding of `Papers.arxiv_2506_07952.IsMNaturalConvex`. -/
theorem isMNaturalConvex_def {n : ℕ} (F : (Fin n → ℤ) → EReal) :
    IsMNaturalConvex F =
      (∀ x y : Fin n → ℤ, ∀ i : Fin n, y i < x i →
        F (x - Pi.single i 1) + F (y + Pi.single i 1) ≤ F x + F y ∨
        ∃ j : Fin n, x j < y j ∧
          F (x - Pi.single i 1 + Pi.single j 1) + F (y + Pi.single i 1 - Pi.single j 1) ≤
            F x + F y) := rfl

@[simp, grind =]
theorem isMNaturalConvex_iff {n : ℕ} (F : (Fin n → ℤ) → EReal) :
    IsMNaturalConvex F ↔
      ∀ x y : Fin n → ℤ, ∀ i : Fin n, y i < x i →
        F (x - Pi.single i 1) + F (y + Pi.single i 1) ≤ F x + F y ∨
        ∃ j : Fin n, x j < y j ∧
          F (x - Pi.single i 1 + Pi.single j 1) + F (y + Pi.single i 1 - Pi.single j 1) ≤
            F x + F y := Iff.rfl

/-- Literal `M^\natural`-convexity statement from `appendix-classesRelations.tex:56`, where the
second index condition is misprinted as `y_i > x_i` (`x i < y i`) rather than `y_j > x_j`. -/
def IsMNaturalConvexBroken {n : ℕ} (F : (Fin n → ℤ) → EReal) : Prop :=
  ∀ x y : Fin n → ℤ, ∀ i : Fin n, y i < x i →
    F (x - Pi.single i 1) + F (y + Pi.single i 1) ≤ F x + F y ∨
    ∃ j : Fin n, x i < y i ∧
      F (x - Pi.single i 1 + Pi.single j 1) + F (y + Pi.single i 1 - Pi.single j 1) ≤ F x + F y

/-- Definitional unfolding of `Papers.arxiv_2506_07952.IsMNaturalConvexBroken`. -/
theorem isMNaturalConvexBroken_def {n : ℕ} (F : (Fin n → ℤ) → EReal) :
    IsMNaturalConvexBroken F =
      (∀ x y : Fin n → ℤ, ∀ i : Fin n, y i < x i →
        F (x - Pi.single i 1) + F (y + Pi.single i 1) ≤ F x + F y ∨
        ∃ j : Fin n, x i < y i ∧
          F (x - Pi.single i 1 + Pi.single j 1) + F (y + Pi.single i 1 - Pi.single j 1) ≤
            F x + F y) := rfl

/-- `IsMNaturalConvexBroken` collapses to `F(x - e_i) + F(y + e_i) ≤ F(x) + F(y)` because
`y i < x i` and `x i < y i` are contradictory. -/
theorem isMNaturalConvexBroken_iff {n : ℕ} (F : (Fin n → ℤ) → EReal) :
    IsMNaturalConvexBroken F ↔ ∀ x y : Fin n → ℤ, ∀ i : Fin n, y i < x i →
      F (x - Pi.single i 1) + F (y + Pi.single i 1) ≤ F x + F y := by
  refine ⟨fun h x y i hxy ↦ ?_, fun h x y i hxy ↦ Or.inl (h x y i hxy)⟩
  rcases h x y i hxy with h1 | ⟨_, h2, _⟩
  · exact h1
  · exact absurd h2 (not_lt_of_gt hxy)

/-- Equivalence between `IsMNaturalConvex` and the `min`/`iInf` form over `{j | x j < y j}`. -/
theorem isMNaturalConvex_iff_min_iInf {n : ℕ} (F : (Fin n → ℤ) → EReal) :
    IsMNaturalConvex F ↔
      ∀ x y : Fin n → ℤ, ∀ i : Fin n, y i < x i →
        min (F (x - Pi.single i 1) + F (y + Pi.single i 1))
          (⨅ j : {j : Fin n // x j < y j},
            F (x - Pi.single i 1 + Pi.single j.1 1) +
              F (y + Pi.single i 1 - Pi.single j.1 1)) ≤ F x + F y := by
  refine forall₄_congr fun x y i _ ↦ ?_
  constructor
  · rintro (h1 | ⟨j, hj, h2⟩)
    · exact min_le_of_left_le h1
    · exact min_le_of_right_le (le_trans (iInf_le _ ⟨j, hj⟩) h2)
  · intro hmin
    rcases eq_or_ne (F x + F y) ⊤ with htop | htop
    · exact Or.inl (htop ▸ le_top)
    rcases min_le_iff.1 hmin with h1 | h2
    · exact Or.inl h1
    · right
      have : Nonempty {j : Fin n // x j < y j} := by
        by_contra hempty; rw [not_nonempty_iff] at hempty; rw [iInf_of_empty] at h2
        exact htop (top_le_iff.1 h2)
      let g : {j : Fin n // x j < y j} → EReal := fun j ↦
        F (x - Pi.single i 1 + Pi.single j.1 1) + F (y + Pi.single i 1 - Pi.single j.1 1)
      obtain ⟨j, -, hj_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
      have hinf_eq : Finset.univ.inf' Finset.univ_nonempty g = ⨅ j, g j :=
        le_antisymm (le_iInf fun j ↦ Finset.inf'_le g (Finset.mem_univ j))
          (Finset.le_inf' Finset.univ_nonempty g fun j _ ↦ iInf_le g j)
      exact ⟨j.1, j.2, le_trans (le_of_eq (hj_eq.symm.trans hinf_eq)) h2⟩

/-- Counterexample witnessing `appendix-classesRelations.tex:56` (`def:Mconvex`): the
characteristic indicator of `{(1, 0), (0, 1)}` on `ℤ²` is `M^\natural`-convex
(`IsMNaturalConvex`), yet fails `IsMNaturalConvexBroken`. -/
theorem erratum_mNaturalConvex_counterexample :
    let S : Set (Fin 2 → ℤ) := {Pi.single 0 1, Pi.single 1 1}
    IsMNaturalConvex (VariationalAnalysis.charIndicator S) ∧
    ¬ IsMNaturalConvexBroken (VariationalAnalysis.charIndicator S) := by
  intro S
  refine ⟨?_, ?_⟩
  · intro x y i hxy
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · rw [VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hy, add_zero]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd hxy (lt_irrefl _)
        · have hi0 : i = 0 := by fin_cases i <;> simp_all
          subst hi0; right; refine ⟨1, by simp, ?_⟩
          have hs1 : (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) - Pi.single 0 1 + Pi.single 1 1 =
              Pi.single 1 1 := by ext k; fin_cases k <;> simp
          have hs2 : (Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) + Pi.single 0 1 - Pi.single 1 1 =
              Pi.single 0 1 := by ext k; fin_cases k <;> simp
          rw [hs1, hs2, VariationalAnalysis.charIndicator_of_mem (by simp [S]),
            VariationalAnalysis.charIndicator_of_mem (by simp [S])]
          norm_num
        · have hi1 : i = 1 := by fin_cases i <;> simp_all
          subst hi1; right; refine ⟨0, by simp, ?_⟩
          have hs1 : (Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) - Pi.single 1 1 + Pi.single 0 1 =
              Pi.single 0 1 := by ext k; fin_cases k <;> simp
          have hs2 : (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) + Pi.single 1 1 - Pi.single 0 1 =
              Pi.single 1 1 := by ext k; fin_cases k <;> simp
          rw [hs1, hs2, VariationalAnalysis.charIndicator_of_mem (by simp [S]),
            VariationalAnalysis.charIndicator_of_mem (by simp [S])]
          norm_num
        · exact absurd hxy (lt_irrefl _)
      · left; rw [VariationalAnalysis.charIndicator_of_notMem hy,
          EReal.add_top_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot S x)]; exact le_top
    · left; rw [VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot S y)]; exact le_top
  · rw [isMNaturalConvexBroken_iff]; push Not
    refine ⟨Pi.single 0 1, Pi.single 1 1, 0, by simp, ?_⟩
    have hnot : (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) - Pi.single 0 1 ∉ S := by
      rw [sub_self]; rintro (h1 | h1)
      · have := congrFun h1 0; simp at this
      · have := congrFun h1 1; simp at this
    rw [VariationalAnalysis.charIndicator_of_mem (by simp [S]),
      VariationalAnalysis.charIndicator_of_mem (by simp [S]),
      VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot S _)]
    simp

private lemma unit_square_add_step {n : ℕ} {f : (Fin n → ℤ) → ℝ}
    (hsq : ∀ z : Fin n → ℤ, ∀ i j : Fin n, i ≠ j →
      f (z + Pi.single i 1 + Pi.single j 1) + f z ≤ f (z + Pi.single i 1) + f (z + Pi.single j 1)) :
    ∀ (k : ℕ) (z : Fin n → ℤ) (i : Fin n) (b : Fin n → ℕ),
      b i = 0 → (∑ j, b j) = k →
      f (z + Pi.single i 1 + fun j ↦ (b j : ℤ)) + f z ≤
        f (z + Pi.single i 1) + f (z + fun j ↦ (b j : ℤ)) := by
  intro k; induction k with
  | zero =>
    intro z i b _ hsum
    have hb0 : (fun j ↦ (b j : ℤ)) = 0 := by
      ext j; have := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      simp [Nat.eq_zero_of_le_zero this]
    rw [hb0, add_zero, add_zero]
  | succ k ih =>
    intro z i b hbi hsum
    obtain ⟨j, hj_pos⟩ : ∃ j : Fin n, 0 < b j := by
      by_contra hnone; push Not at hnone
      have hz : ∑ j : Fin n, b j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
      omega
    have hij : i ≠ j := fun heq ↦ by subst heq; omega
    let b' : Fin n → ℕ := Function.update b j (b j - 1)
    have hb'i : b' i = 0 := by dsimp only [b']; rw [Function.update_of_ne hij, hbi]
    have hb'_sum : ∑ l, b' l = k := by
      have hrest : ∑ l ∈ Finset.univ.erase j, b' l = ∑ l ∈ Finset.univ.erase j, b l :=
        Finset.sum_congr rfl fun l hl ↦ by
          simp [b', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      have h1 : ∑ l, b' l + 1 = ∑ l, b l := by
        rw [← Finset.add_sum_erase Finset.univ b' (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ j),
          hrest, show b' j = b j - 1 by simp [b']]
        omega
      omega
    have hb_eq : (fun l ↦ (b l : ℤ)) = (fun l ↦ (b' l : ℤ)) + Pi.single j 1 := by
      ext l; rcases eq_or_ne l j with rfl | hlj
      · simp only [Pi.add_apply, Pi.single_eq_same, b', Function.update_self]; omega
      · simp [b', Function.update_of_ne hlj, Pi.single_eq_of_ne hlj]
    have hih := ih z i b' hb'i hb'_sum
    have hunit := hsq (z + fun l ↦ (b' l : ℤ)) i j hij
    rw [show z + (fun l ↦ (b' l : ℤ)) + Pi.single i 1 + Pi.single j 1 =
        z + Pi.single i 1 + fun l ↦ (b l : ℤ) by rw [hb_eq]; abel,
      show z + (fun l ↦ (b' l : ℤ)) + Pi.single i 1 = z + Pi.single i 1 + fun l ↦ (b' l : ℤ)
        by abel,
      show z + (fun l ↦ (b' l : ℤ)) + Pi.single j 1 = z + fun l ↦ (b l : ℤ) by rw [hb_eq]; abel]
      at hunit
    linarith

private lemma isSubmodular_of_unit_square {n : ℕ} {f : (Fin n → ℤ) → ℝ}
    (hsq : ∀ z : Fin n → ℤ, ∀ i j : Fin n, i ≠ j →
      f (z + Pi.single i 1 + Pi.single j 1) + f z ≤ f (z + Pi.single i 1) + f (z + Pi.single j 1)) :
    TauCeti.IsSubmodular f := by
  have hrect : ∀ (k : ℕ) (z : Fin n → ℤ) (a b : Fin n → ℕ),
      (∀ i, a i = 0 ∨ b i = 0) → (∑ i, a i) = k →
      f (z + (fun i ↦ (a i : ℤ)) + fun i ↦ (b i : ℤ)) + f z ≤
        f (z + fun i ↦ (a i : ℤ)) + f (z + fun i ↦ (b i : ℤ)) := by
    intro k; induction k with
    | zero =>
      intro z a b _ hsum
      have ha0 : (fun i ↦ (a i : ℤ)) = 0 := by
        ext j; have := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        simp [Nat.eq_zero_of_le_zero this]
      rw [ha0, add_zero, add_comm]
    | succ k ih =>
      intro z a b hdisj hsum
      obtain ⟨i, hi_pos⟩ : ∃ i : Fin n, 0 < a i := by
        by_contra hnone; push Not at hnone
        have hz : ∑ j : Fin n, a j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
        omega
      have hbi : b i = 0 := (hdisj i).resolve_left (Nat.pos_iff_ne_zero.1 hi_pos)
      let a' : Fin n → ℕ := Function.update a i (a i - 1)
      have ha'_disj : ∀ l, a' l = 0 ∨ b l = 0 := fun l ↦ by
        rcases eq_or_ne l i with rfl | hli
        · exact Or.inr hbi
        · simpa [a', Function.update_of_ne hli] using hdisj l
      have ha'_sum : ∑ l, a' l = k := by
        have hrest : ∑ l ∈ Finset.univ.erase i, a' l = ∑ l ∈ Finset.univ.erase i, a l :=
          Finset.sum_congr rfl fun l hl ↦ by
            simp [a', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        have h1 : ∑ l, a' l + 1 = ∑ l, a l := by
          rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i),
            hrest, show a' i = a i - 1 by simp [a']]
          omega
        omega
      have ha_eq : (fun l ↦ (a l : ℤ)) = (fun l ↦ (a' l : ℤ)) + Pi.single i 1 := by
        ext l; rcases eq_or_ne l i with rfl | hli
        · simp only [Pi.add_apply, Pi.single_eq_same, a', Function.update_self]; omega
        · simp [a', Function.update_of_ne hli, Pi.single_eq_of_ne hli]
      have hih := ih z a' b ha'_disj ha'_sum
      have hstep := unit_square_add_step hsq (∑ j, b j) (z + fun l ↦ (a' l : ℤ)) i b hbi rfl
      rw [show z + (fun l ↦ (a' l : ℤ)) + Pi.single i 1 + (fun l ↦ (b l : ℤ)) =
          z + (fun l ↦ (a l : ℤ)) + (fun l ↦ (b l : ℤ)) by rw [ha_eq]; abel,
        show z + (fun l ↦ (a' l : ℤ)) + Pi.single i 1 = z + (fun l ↦ (a l : ℤ))
          by rw [ha_eq]; abel] at hstep
      linarith
  rw [TauCeti.isSubmodular_def]; intro x y
  let m : Fin n → ℤ := x ⊓ y
  let a : Fin n → ℕ := fun i ↦ (x i - m i).toNat
  let b : Fin n → ℕ := fun i ↦ (y i - m i).toNat
  have hma : m + (fun i ↦ (a i : ℤ)) = x := by
    ext i; simp only [Pi.add_apply, a, m, Pi.inf_apply]; omega
  have hmb : m + (fun i ↦ (b i : ℤ)) = y := by
    ext i; simp only [Pi.add_apply, b, m, Pi.inf_apply]; omega
  have hmab : m + (fun i ↦ (a i : ℤ)) + (fun i ↦ (b i : ℤ)) = x ⊔ y := by
    ext i; simp only [Pi.add_apply, a, b, m, Pi.inf_apply, Pi.sup_apply]; omega
  have hdisj : ∀ i, a i = 0 ∨ b i = 0 := fun i ↦ by simp only [a, b, m, Pi.inf_apply]; omega
  have hres := hrect (∑ i, a i) m a b hdisj rfl
  rw [hmab] at hres; rwa [hma, hmb] at hres

/-- Every real-valued function on `ℤⁿ` whose `EReal` coercion is `L^\natural`-convex is
submodular (`TauCeti.IsSubmodular`). -/
theorem isSubmodular_of_isLNaturalConvex {n : ℕ} {F : (Fin n → ℤ) → ℝ}
    (hL : IsLNaturalConvex (fun x ↦ (F x : EReal))) : TauCeti.IsSubmodular F := by
  refine isSubmodular_of_unit_square fun z i j hij ↦ ?_
  have hmid := hL (z + Pi.single i 1) (z + Pi.single j 1)
  have hfl : intMidFloor (z + Pi.single i 1) (z + Pi.single j 1) = z := by
    ext k; simp only [intMidFloor_apply, Pi.add_apply]
    rcases eq_or_ne k i with rfl | hki
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]; omega
    · rcases eq_or_ne k j with rfl | hkj
      · simp only [Pi.single_eq_of_ne hki, Pi.single_eq_same, add_zero]; omega
      · simp only [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero]; omega
  have hcl : intMidCeil (z + Pi.single i 1) (z + Pi.single j 1) =
      z + Pi.single i 1 + Pi.single j 1 := by
    ext k; simp only [intMidCeil_apply, Pi.add_apply]
    rcases eq_or_ne k i with rfl | hki
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]; omega
    · rcases eq_or_ne k j with rfl | hkj
      · simp only [Pi.single_eq_of_ne hki, Pi.single_eq_same, add_zero]; omega
      · simp only [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero]; omega
  rw [hfl, hcl, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmid; linarith

/-- Every real-valued function on `ℤⁿ` whose `EReal` coercion is `M^\natural`-convex is
supermodular (`TauCeti.IsSubmodular (-F)`). -/
theorem isSupermodular_of_isMNaturalConvex {n : ℕ} {F : (Fin n → ℤ) → ℝ}
    (hM : IsMNaturalConvex (fun x ↦ (F x : EReal))) : TauCeti.IsSubmodular (-F) := by
  refine isSubmodular_of_unit_square fun z i j hij ↦ ?_
  let z1 : Fin n → ℤ := z + Pi.single i 1 + Pi.single j 1
  have hxy : z i < z1 i := by
    simp only [z1, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]
    omega
  rcases hM z1 z i hxy with h1 | ⟨k, hk, _⟩
  · have heq : z1 - Pi.single i 1 = z + Pi.single j 1 := by dsimp only [z1]; abel
    rw [heq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    simp only [Pi.neg_apply]; linarith
  · exfalso
    have hle : z k ≤ z1 k := by
      simp only [z1, Pi.add_apply]
      have h1 : (0 : ℤ) ≤ (Pi.single i (1 : ℤ) : Fin n → ℤ) k := by
        rcases eq_or_ne k i with rfl | hki <;> simp [Pi.single_eq_of_ne, *]
      have h2 : (0 : ℤ) ≤ (Pi.single j (1 : ℤ) : Fin n → ℤ) k := by
        rcases eq_or_ne k j with rfl | hkj <;> simp [Pi.single_eq_of_ne, *]
      linarith
    exact not_lt_of_ge hle hk

private lemma isSubmodular_fin1 (f : (Fin 1 → ℤ) → ℝ) : TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]; intro a b
  rcases le_total (a 0) (b 0) with h | h
  · rw [show a ⊔ b = b by ext i; fin_cases i; simp [h],
      show a ⊓ b = a by ext i; fin_cases i; simp [h], add_comm]
  · rw [show a ⊔ b = a by ext i; fin_cases i; simp [h],
      show a ⊓ b = b by ext i; fin_cases i; simp [h]]

/-- Proper-subclass witness: on `Fin 1 → ℤ`, `x ↦ -(x 0)^2` is submodular (`TauCeti.IsSubmodular`)
but not `L^\natural`-convex. -/
theorem exists_submodular_not_isLNaturalConvex :
    ∃ F : (Fin 1 → ℤ) → ℝ,
      TauCeti.IsSubmodular F ∧ ¬ IsLNaturalConvex (fun x ↦ (F x : EReal)) := by
  refine ⟨fun x ↦ -((x 0 : ℝ) ^ 2), isSubmodular_fin1 _, fun hL ↦ ?_⟩
  have h02 := hL (fun _ ↦ 0) (fun _ ↦ 2)
  have hfl : intMidFloor (fun _ : Fin 1 ↦ (0 : ℤ)) (fun _ ↦ 2) = fun _ ↦ 1 := by ext i; simp
  have hcl : intMidCeil (fun _ : Fin 1 ↦ (0 : ℤ)) (fun _ ↦ 2) = fun _ ↦ 1 := by ext i; simp
  rw [hfl, hcl, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h02; norm_num at h02

/-- Proper-subclass witness: on `Fin 1 → ℤ`, `x ↦ -(x 0)^2` is supermodular
(`TauCeti.IsSubmodular (-F)`) but not `M^\natural`-convex. -/
theorem exists_supermodular_not_isMNaturalConvex :
    ∃ F : (Fin 1 → ℤ) → ℝ,
      TauCeti.IsSubmodular (-F) ∧ ¬ IsMNaturalConvex (fun x ↦ (F x : EReal)) := by
  refine ⟨fun x ↦ -((x 0 : ℝ) ^ 2), isSubmodular_fin1 _, fun hM ↦ ?_⟩
  rcases hM (fun _ ↦ 2) (fun _ ↦ 0) 0 (by simp) with h1 | ⟨j, hj, _⟩
  · have hs1 : (fun _ : Fin 1 ↦ (2 : ℤ)) - Pi.single 0 1 = fun _ ↦ 1 := by
      ext i; fin_cases i; simp
    have hs2 : (fun _ : Fin 1 ↦ (0 : ℤ)) + Pi.single 0 1 = fun _ ↦ 1 := by
      ext i; fin_cases i; simp
    rw [hs1, hs2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1; norm_num at h1
  · fin_cases j; simp at hj

end DiscreteConvexity

end Papers.arxiv_2506_07952
