module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arthur Paul Pedersen and Samuel Allen Alexander, "Formal Power Series Representations in
Probability and Expected Utility Theory", arXiv:2508.00294 (v1), https://arxiv.org/abs/2508.00294.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_00294/README.md. -/

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Preliminaries (`arxiv-2508.00294`, Section 2)

Section 2 (`sec:prelims`) of Pedersen and Alexander (`arXiv:2508.00294`): gambles, constants,
indicators, bounded gambles, dominance relations with the
coin-flip example, subset binary relation notions, linear compatibility and ordered linear spaces
over $\mathbb{R}$, relation extension/respect, and dominance order verification.

## Main declarations

- `constGamble`, `indicatorGamble`, `IsBoundedGamble`, `isBoundedGamble_iff_abs_le`,
  `isBoundedGamble_indicatorGamble`, `isBoundedGamble_constGamble`,
  `isBoundedGamble_linearComb_indicatorGamble`, `isBoundedGamble_of_finite_range`,
  `isBoundedGamble_of_finite`, `infinite_of_not_isBoundedGamble`.
- `gambleLe`, `gambleWeakGt`, `gambleUnifGt`, `gambleSimplyGt`, `coinFlipGamble`,
  `gambleWeakGt_coinFlipGamble_neg_one`, `not_gambleSimplyGt_coinFlipGamble_neg_one`,
  `not_gambleUnifGt_coinFlipGamble_neg_one`, `gambleUnifGt_coinFlipGamble_neg_of_one_lt`.
- `IsCompleteOn`, `IsStrictPreorderOn`, `IsPreorderOn`, `IsWeakOrderOn`, `IsPartialOrderOn`,
  `IsTotalOrderOn`, `relOp`, `relAp`, `IsLinearCompatibleOn`, `IsPreorderedLinearSpaceOn`,
  `IsTotallyPreorderedLinearSpaceOn`, `IsPartiallyOrderedLinearSpaceOn`,
  `IsTotallyOrderedLinearSpaceOn`, `IsStrictPreorderedLinearSpaceOn`, `RelExtends`, `RelRespects`,
  `relRespects_iff_relExtends`, `isStrictPreorderOn_univ_gambleWeakGt`,
  `isStrictPreorderOn_univ_gambleUnifGt`, `isStrictPreorderOn_univ_gambleSimplyGt`,
  `isLinearCompatibleOn_top_gambleWeakGt`, `isLinearCompatibleOn_top_gambleUnifGt`,
  `isLinearCompatibleOn_top_gambleSimplyGt`, `relRespects_univ_gambleWeakGt_gambleUnifGt`,
  `relRespects_univ_gambleWeakGt_gambleSimplyGt`.

## Source correspondence & errata

`main.tex`.
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_00294

section Gambles
variable {Ω : Type*}

/-- The constant gamble $\mathbf{c} : \Omega \to \mathbb{R}$ taking value $c$ everywhere. -/
def constGamble (c : ℝ) : Ω → ℝ := fun _ ↦ c
lemma constGamble_def (c : ℝ) : (constGamble c : Ω → ℝ) = fun _ ↦ c := rfl
@[simp, grind =] lemma constGamble_apply (c : ℝ) (ω : Ω) : constGamble c ω = c := rfl
lemma constGamble_zero : (constGamble 0 : Ω → ℝ) = 0 := rfl
lemma constGamble_one : (constGamble 1 : Ω → ℝ) = 1 := rfl
/-- On a nonempty state space, `constGamble` is injective. -/
theorem constGamble_injective [Nonempty Ω] : Function.Injective (constGamble : ℝ → Ω → ℝ) :=
  fun _ _ h ↦ let ⟨ω⟩ := ‹Nonempty Ω›; congrFun h ω

/-- The indicator gamble $\mathbf{1}_E : \Omega \to \mathbb{R}$ of an event $E \subseteq \Omega$. -/
noncomputable def indicatorGamble (E : Set Ω) : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
lemma indicatorGamble_def (E : Set Ω) :
    indicatorGamble E = E.indicator (fun _ ↦ (1 : ℝ)) := rfl
@[simp, grind =] lemma indicatorGamble_of_mem {E : Set Ω} {ω : Ω} (h : ω ∈ E) :
    indicatorGamble E ω = 1 := Set.indicator_of_mem h _
@[simp, grind =] lemma indicatorGamble_of_notMem {E : Set Ω} {ω : Ω} (h : ω ∉ E) :
    indicatorGamble E ω = 0 := Set.indicator_of_notMem h _
lemma indicatorGamble_apply (E : Set Ω) (ω : Ω) [Decidable (ω ∈ E)] :
    indicatorGamble E ω = if ω ∈ E then 1 else 0 := Set.indicator_apply E _ ω
lemma indicatorGamble_eq_one_or_zero (E : Set Ω) (ω : Ω) :
    indicatorGamble E ω = 1 ∨ indicatorGamble E ω = 0 := by by_cases h : ω ∈ E <;> simp [h]
lemma indicatorGamble_nonneg (E : Set Ω) (ω : Ω) : 0 ≤ indicatorGamble E ω := by
  rcases indicatorGamble_eq_one_or_zero E ω with h | h <;> linarith
lemma indicatorGamble_le_one (E : Set Ω) (ω : Ω) : indicatorGamble E ω ≤ 1 := by
  rcases indicatorGamble_eq_one_or_zero E ω with h | h <;> linarith
lemma abs_indicatorGamble_le_one (E : Set Ω) (ω : Ω) : |indicatorGamble E ω| ≤ 1 :=
  abs_le.mpr ⟨by linarith [indicatorGamble_nonneg E ω], indicatorGamble_le_one E ω⟩
/-- Distinct events have distinct indicator gambles. -/
theorem indicatorGamble_injective : Function.Injective (indicatorGamble : Set Ω → Ω → ℝ) := by
  intro E F h; ext ω; have hω := congrFun h ω
  by_cases hE : ω ∈ E <;> by_cases hF : ω ∈ F <;> simp [hE, hF] at hω ⊢
@[simp, grind =] lemma indicatorGamble_univ :
    indicatorGamble (Set.univ : Set Ω) = constGamble 1 := by ext; simp
@[simp, grind =] lemma indicatorGamble_empty :
    indicatorGamble (∅ : Set Ω) = constGamble 0 := by ext; simp
lemma indicatorGamble_compl (E : Set Ω) :
    indicatorGamble Eᶜ = constGamble 1 - indicatorGamble E := by
  ext ω; by_cases h : ω ∈ E <;> simp [h]

/-- A gamble $g : \Omega \to \mathbb{R}$ is bounded if its image lies in $[-n, n]$ for some
$n \in \mathbb{N}$. -/
def IsBoundedGamble (g : Ω → ℝ) : Prop := ∃ n : ℕ, ∀ ω : Ω, g ω ∈ Set.Icc (-(n : ℝ)) n
lemma isBoundedGamble_def (g : Ω → ℝ) :
    IsBoundedGamble g = (∃ n : ℕ, ∀ ω : Ω, g ω ∈ Set.Icc (-(n : ℝ)) n) := rfl
lemma isBoundedGamble_iff_range_subset {g : Ω → ℝ} :
    IsBoundedGamble g ↔ ∃ n : ℕ, Set.range g ⊆ Set.Icc (-(n : ℝ)) n := by
  simp [IsBoundedGamble, Set.range_subset_iff]
lemma isBoundedGamble_iff_nat_abs_le {g : Ω → ℝ} :
    IsBoundedGamble g ↔ ∃ n : ℕ, ∀ ω : Ω, |g ω| ≤ n := by
  simp [IsBoundedGamble, Set.mem_Icc, abs_le]
/-- A gamble is bounded iff its absolute value is uniformly bounded by a real constant. -/
theorem isBoundedGamble_iff_abs_le {g : Ω → ℝ} :
    IsBoundedGamble g ↔ ∃ C : ℝ, ∀ ω : Ω, |g ω| ≤ C := by
  rw [isBoundedGamble_iff_nat_abs_le]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge C; exact ⟨n, fun ω ↦ (hC ω).trans hn⟩
@[simp] lemma isBoundedGamble_constGamble (c : ℝ) : IsBoundedGamble (constGamble (Ω := Ω) c) :=
  isBoundedGamble_iff_abs_le.mpr ⟨|c|, fun _ ↦ le_rfl⟩
@[simp] lemma isBoundedGamble_indicatorGamble (E : Set Ω) : IsBoundedGamble (indicatorGamble E) :=
  isBoundedGamble_iff_abs_le.mpr ⟨1, abs_indicatorGamble_le_one E⟩
@[simp] lemma isBoundedGamble_zero : IsBoundedGamble (0 : Ω → ℝ) := isBoundedGamble_constGamble 0
@[simp] lemma isBoundedGamble_one : IsBoundedGamble (1 : Ω → ℝ) := isBoundedGamble_constGamble 1
/-- Bounded gambles are closed under negation. -/
theorem IsBoundedGamble.neg {g : Ω → ℝ} (hg : IsBoundedGamble g) : IsBoundedGamble (-g) :=
  let ⟨C, hC⟩ := isBoundedGamble_iff_abs_le.mp hg
  isBoundedGamble_iff_abs_le.mpr ⟨C, fun ω ↦ by simpa using hC ω⟩
/-- Bounded gambles are closed under pointwise addition. -/
theorem IsBoundedGamble.add {f g : Ω → ℝ} (hf : IsBoundedGamble f) (hg : IsBoundedGamble g) :
    IsBoundedGamble (f + g) :=
  let ⟨C₁, hC₁⟩ := isBoundedGamble_iff_abs_le.mp hf
  let ⟨C₂, hC₂⟩ := isBoundedGamble_iff_abs_le.mp hg
  isBoundedGamble_iff_abs_le.mpr
    ⟨C₁ + C₂, fun ω ↦ (abs_add_le (f ω) (g ω)).trans (add_le_add (hC₁ ω) (hC₂ ω))⟩
/-- Bounded gambles are closed under pointwise subtraction. -/
theorem IsBoundedGamble.sub {f g : Ω → ℝ} (hf : IsBoundedGamble f) (hg : IsBoundedGamble g) :
    IsBoundedGamble (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg
/-- Bounded gambles are closed under scalar multiplication. -/
theorem IsBoundedGamble.smul {g : Ω → ℝ} (c : ℝ) (hg : IsBoundedGamble g) :
    IsBoundedGamble (c • g) :=
  let ⟨C, hC⟩ := isBoundedGamble_iff_abs_le.mp hg
  isBoundedGamble_iff_abs_le.mpr ⟨|c| * C, fun ω ↦ by
    simpa [smul_eq_mul, abs_mul] using mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg c)⟩
/-- Bounded gambles are closed under pointwise multiplication. -/
theorem IsBoundedGamble.mul {f g : Ω → ℝ} (hf : IsBoundedGamble f) (hg : IsBoundedGamble g) :
    IsBoundedGamble (f * g) :=
  let ⟨C₁, hC₁⟩ := isBoundedGamble_iff_abs_le.mp hf
  let ⟨C₂, hC₂⟩ := isBoundedGamble_iff_abs_le.mp hg
  isBoundedGamble_iff_abs_le.mpr ⟨max C₁ 0 * max C₂ 0, fun ω ↦ by
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul ((hC₁ ω).trans (le_max_left _ _)) ((hC₂ ω).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)⟩
/-- Finite sums of bounded gambles are bounded. -/
theorem isBoundedGamble_sum {ι : Type*} {s : Finset ι} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, IsBoundedGamble (f i)) : IsBoundedGamble (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Any linear combination of indicator gambles is bounded. -/
theorem isBoundedGamble_linearComb_indicatorGamble {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (E : ι → Set Ω) : IsBoundedGamble (∑ i ∈ s, c i • indicatorGamble (E i)) :=
  isBoundedGamble_sum fun i _ ↦ (isBoundedGamble_indicatorGamble (E i)).smul (c i)
/-- Any gamble assuming only finitely many values is bounded. -/
theorem isBoundedGamble_of_finite_range {g : Ω → ℝ} (hg : (Set.range g).Finite) :
    IsBoundedGamble g :=
  let ⟨C, hC⟩ := (hg.image abs).bddAbove
  isBoundedGamble_iff_abs_le.mpr ⟨C, fun ω ↦ hC ⟨g ω, ⟨ω, rfl⟩, rfl⟩⟩
/-- Every gamble on a finite state space is bounded. -/
theorem isBoundedGamble_of_finite [Finite Ω] (g : Ω → ℝ) : IsBoundedGamble g :=
  isBoundedGamble_of_finite_range (Set.finite_range g)
/-- A gamble is unbounded only if the underlying state space is infinite. -/
theorem infinite_of_not_isBoundedGamble {g : Ω → ℝ} (hg : ¬ IsBoundedGamble g) : Infinite Ω :=
  not_finite_iff_infinite.mp fun _ ↦ hg (isBoundedGamble_of_finite g)

end Gambles

section Dominance
variable {Ω : Type*}

/-- Statewise dominance $g \le f$: $g(\omega) \le f(\omega)$ for all $\omega \in \Omega$. -/
def gambleLe (g f : Ω → ℝ) : Prop := ∀ ω : Ω, g ω ≤ f ω
/-- Weak dominance $f > g$: $g \le f$ statewise and $g(\omega) < f(\omega)$ for some $\omega$. -/
def gambleWeakGt (f g : Ω → ℝ) : Prop := (∀ ω : Ω, g ω ≤ f ω) ∧ (∃ ω : Ω, g ω < f ω)
/-- Uniform dominance $f \gg g$: $g + \mathbf{c} \le f$ for some $c > 0$. -/
def gambleUnifGt (f g : Ω → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ ω : Ω, g ω + c ≤ f ω
/-- Simple dominance $f \gtrdot g$: $g(\omega) < f(\omega)$ for all $\omega \in \Omega$. -/
def gambleSimplyGt (f g : Ω → ℝ) : Prop := ∀ ω : Ω, g ω < f ω

lemma gambleLe_def (g f : Ω → ℝ) : gambleLe g f = ∀ ω : Ω, g ω ≤ f ω := rfl
lemma gambleWeakGt_def (f g : Ω → ℝ) :
    gambleWeakGt f g = ((∀ ω : Ω, g ω ≤ f ω) ∧ (∃ ω : Ω, g ω < f ω)) := rfl
lemma gambleUnifGt_def (f g : Ω → ℝ) :
    gambleUnifGt f g = (∃ c : ℝ, 0 < c ∧ ∀ ω : Ω, g ω + c ≤ f ω) := rfl
lemma gambleSimplyGt_def (f g : Ω → ℝ) : gambleSimplyGt f g = ∀ ω : Ω, g ω < f ω := rfl
lemma gambleLe_iff_le {g f : Ω → ℝ} : gambleLe g f ↔ g ≤ f := Iff.rfl
lemma gambleWeakGt_iff_lt {f g : Ω → ℝ} : gambleWeakGt f g ↔ g < f := by
  simp only [gambleWeakGt, Pi.lt_def, Pi.le_def]
/-- Weak dominance of $f$ over $g$ is equivalent to $g \le f$ and $g \ne f$. -/
theorem gambleWeakGt_iff_gambleLe_and_ne {f g : Ω → ℝ} :
    gambleWeakGt f g ↔ gambleLe g f ∧ g ≠ f := by
  rw [gambleWeakGt_iff_lt, gambleLe_iff_le, lt_iff_le_and_ne]

/-- Uniform dominance implies simple dominance. -/
theorem gambleUnifGt.gambleSimplyGt {f g : Ω → ℝ} (h : gambleUnifGt f g) : gambleSimplyGt f g :=
  let ⟨_, hc, hle⟩ := h; fun ω ↦ by linarith [hle ω]
/-- On a nonempty state space, simple dominance implies weak dominance. -/
theorem gambleSimplyGt.gambleWeakGt [Nonempty Ω] {f g : Ω → ℝ} (h : gambleSimplyGt f g) :
    gambleWeakGt f g := ⟨fun ω ↦ (h ω).le, let ⟨ω⟩ := ‹Nonempty Ω›; ⟨ω, h ω⟩⟩
/-- On a nonempty state space, uniform dominance implies weak dominance. -/
theorem gambleUnifGt.gambleWeakGt [Nonempty Ω] {f g : Ω → ℝ} (h : gambleUnifGt f g) :
    gambleWeakGt f g := h.gambleSimplyGt.gambleWeakGt
lemma gambleWeakGt.gambleLe {f g : Ω → ℝ} (h : gambleWeakGt f g) : gambleLe g f := h.1
lemma gambleSimplyGt.gambleLe {f g : Ω → ℝ} (h : gambleSimplyGt f g) : gambleLe g f :=
  fun ω ↦ (h ω).le
lemma gambleUnifGt.gambleLe {f g : Ω → ℝ} (h : gambleUnifGt f g) : gambleLe g f :=
  h.gambleSimplyGt.gambleLe

@[simp, grind =] lemma gambleLe_constGamble_iff [Nonempty Ω] {a b : ℝ} :
    gambleLe (constGamble (Ω := Ω) a) (constGamble b) ↔ a ≤ b :=
  let ⟨ω⟩ := ‹Nonempty Ω›; ⟨fun h ↦ h ω, fun h _ ↦ h⟩
@[simp, grind =] lemma gambleWeakGt_constGamble_iff [Nonempty Ω] {a b : ℝ} :
    gambleWeakGt (constGamble (Ω := Ω) a) (constGamble b) ↔ b < a :=
  let ⟨ω⟩ := ‹Nonempty Ω›; ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨fun _ ↦ h.le, ⟨ω, h⟩⟩⟩
@[simp, grind =] lemma gambleUnifGt_constGamble_iff [Nonempty Ω] {a b : ℝ} :
    gambleUnifGt (constGamble (Ω := Ω) a) (constGamble b) ↔ b < a := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  refine ⟨fun ⟨c, hc, hle⟩ ↦ ?_, fun h ↦ ⟨a - b, sub_pos.mpr h, fun _ ↦ ?_⟩⟩
  · have hω := hle ω; simp only [constGamble_apply] at hω; linarith
  · simp only [constGamble_apply, add_sub_cancel, le_refl]
@[simp, grind =] lemma gambleSimplyGt_constGamble_iff [Nonempty Ω] {a b : ℝ} :
    gambleSimplyGt (constGamble (Ω := Ω) a) (constGamble b) ↔ b < a :=
  let ⟨ω⟩ := ‹Nonempty Ω›; ⟨fun h ↦ h ω, fun h _ ↦ h⟩

@[simp, grind =] lemma gambleLe_indicatorGamble_iff {E F : Set Ω} :
    gambleLe (indicatorGamble E) (indicatorGamble F) ↔ E ⊆ F := by
  refine ⟨fun h ω hω ↦ ?_, fun hEF ω ↦ ?_⟩
  · by_contra hF; have h1 := h ω; simp [hω, hF] at h1; linarith
  · by_cases hE : ω ∈ E
    · simp [hE, hEF hE]
    · simp [hE, indicatorGamble_nonneg]
@[simp, grind =] lemma gambleWeakGt_indicatorGamble_iff {E F : Set Ω} :
    gambleWeakGt (indicatorGamble F) (indicatorGamble E) ↔ E ⊂ F := by
  refine ⟨fun ⟨hle, ω, hlt⟩ ↦ ⟨gambleLe_indicatorGamble_iff.mp hle, fun hFE ↦ ?_⟩, fun hEF ↦ ?_⟩
  · by_cases hF : ω ∈ F
    · simp [hF, hFE hF] at hlt
    · have h0 := indicatorGamble_nonneg E ω; simp [hF] at hlt; linarith
  · obtain ⟨ω, hωF, hωE⟩ := Set.exists_of_ssubset hEF
    exact ⟨gambleLe_indicatorGamble_iff.mpr hEF.subset, ⟨ω, by simp [hωF, hωE]⟩⟩
@[simp, grind =] lemma gambleSimplyGt_indicatorGamble_iff {E F : Set Ω} :
    gambleSimplyGt (indicatorGamble F) (indicatorGamble E) ↔ E = ∅ ∧ F = Set.univ := by
  refine ⟨fun h ↦ ⟨Set.eq_empty_iff_forall_notMem.mpr fun ω hE ↦ ?_,
      Set.eq_univ_iff_forall.mpr fun ω ↦ ?_⟩,
    fun ⟨hE, hF⟩ ω ↦ by rw [hE, hF, indicatorGamble_empty, indicatorGamble_univ]; simp⟩
  · have h1 := h ω; have hle := indicatorGamble_le_one F ω; simp [hE] at h1; linarith
  · by_contra hF; have h1 := h ω; have h0 := indicatorGamble_nonneg E ω; simp [hF] at h1; linarith
@[simp, grind =] lemma gambleUnifGt_indicatorGamble_iff {E F : Set Ω} :
    gambleUnifGt (indicatorGamble F) (indicatorGamble E) ↔ E = ∅ ∧ F = Set.univ :=
  ⟨fun h ↦ gambleSimplyGt_indicatorGamble_iff.mp h.gambleSimplyGt, fun ⟨hE, hF⟩ ↦
    ⟨1, zero_lt_one, fun _ ↦ by rw [hE, hF, indicatorGamble_empty, indicatorGamble_univ]; simp⟩⟩

@[simp] lemma gambleLe_constGamble_zero_indicatorGamble (E : Set Ω) :
    gambleLe (constGamble 0) (indicatorGamble E) := fun ω ↦ indicatorGamble_nonneg E ω
@[simp] lemma gambleLe_indicatorGamble_constGamble_one (E : Set Ω) :
    gambleLe (indicatorGamble E) (constGamble 1) := fun ω ↦ indicatorGamble_le_one E ω
@[simp, grind =] lemma gambleWeakGt_indicatorGamble_constGamble_zero {E : Set Ω} :
    gambleWeakGt (indicatorGamble E) (constGamble 0) ↔ E.Nonempty := by
  rw [← indicatorGamble_empty, gambleWeakGt_indicatorGamble_iff, Set.empty_ssubset]
@[simp, grind =] lemma gambleWeakGt_constGamble_one_indicatorGamble {E : Set Ω} :
    gambleWeakGt (constGamble 1) (indicatorGamble E) ↔ E ≠ Set.univ := by
  rw [← indicatorGamble_univ, gambleWeakGt_indicatorGamble_iff, Set.ssubset_univ_iff]
@[simp, grind =] lemma gambleSimplyGt_indicatorGamble_constGamble_zero {E : Set Ω} :
    gambleSimplyGt (indicatorGamble E) (constGamble 0) ↔ E = Set.univ := by
  rw [← indicatorGamble_empty, gambleSimplyGt_indicatorGamble_iff]; simp
@[simp, grind =] lemma gambleUnifGt_indicatorGamble_constGamble_zero {E : Set Ω} :
    gambleUnifGt (indicatorGamble E) (constGamble 0) ↔ E = Set.univ := by
  rw [← indicatorGamble_empty, gambleUnifGt_indicatorGamble_iff]; simp
@[simp, grind =] lemma gambleSimplyGt_constGamble_one_indicatorGamble {E : Set Ω} :
    gambleSimplyGt (constGamble 1) (indicatorGamble E) ↔ E = ∅ := by
  rw [← indicatorGamble_univ, gambleSimplyGt_indicatorGamble_iff]; simp
@[simp, grind =] lemma gambleUnifGt_constGamble_one_indicatorGamble {E : Set Ω} :
    gambleUnifGt (constGamble 1) (indicatorGamble E) ↔ E = ∅ := by
  rw [← indicatorGamble_univ, gambleUnifGt_indicatorGamble_iff]; simp

/-- Coin-flip gamble on `Bool` (`true` pays `1`, `false` pays `-1`). -/
def coinFlipGamble : Bool → ℝ := fun b ↦ if b then 1 else -1
@[simp, grind =] lemma coinFlipGamble_true : coinFlipGamble true = 1 := rfl
@[simp, grind =] lemma coinFlipGamble_false : coinFlipGamble false = -1 := rfl
/-- The coin-flip gamble dominates `-1`. -/
theorem gambleLe_neg_one_coinFlipGamble : gambleLe (constGamble (-1)) coinFlipGamble := by
  intro b; cases b <;> norm_num
/-- The coin-flip gamble weakly dominates `-1`. -/
theorem gambleWeakGt_coinFlipGamble_neg_one : gambleWeakGt coinFlipGamble (constGamble (-1)) :=
  ⟨gambleLe_neg_one_coinFlipGamble, ⟨true, by norm_num⟩⟩
/-- The coin-flip gamble does not simply dominate `-1`. -/
theorem not_gambleSimplyGt_coinFlipGamble_neg_one :
    ¬ gambleSimplyGt coinFlipGamble (constGamble (-1)) :=
  fun h ↦ by have hf := h false; norm_num at hf
/-- The coin-flip gamble does not uniformly dominate `-1`. -/
theorem not_gambleUnifGt_coinFlipGamble_neg_one :
    ¬ gambleUnifGt coinFlipGamble (constGamble (-1)) :=
  fun h ↦ not_gambleSimplyGt_coinFlipGamble_neg_one h.gambleSimplyGt
/-- For any $c > 1$, the coin-flip gamble uniformly dominates $-c$. -/
theorem gambleUnifGt_coinFlipGamble_neg_of_one_lt {c : ℝ} (hc : 1 < c) :
    gambleUnifGt coinFlipGamble (constGamble (-c)) := ⟨c - 1, sub_pos.mpr hc, fun b ↦ by
  cases b <;> (simp only [constGamble_apply, coinFlipGamble_false, coinFlipGamble_true]; linarith)⟩
/-- For any $c > 1$, the coin-flip gamble simply dominates $-c$. -/
theorem gambleSimplyGt_coinFlipGamble_neg_of_one_lt {c : ℝ} (hc : 1 < c) :
    gambleSimplyGt coinFlipGamble (constGamble (-c)) :=
  (gambleUnifGt_coinFlipGamble_neg_of_one_lt hc).gambleSimplyGt
/-- For any $c > 1$, the coin-flip gamble weakly dominates $-c$. -/
theorem gambleWeakGt_coinFlipGamble_neg_of_one_lt {c : ℝ} (hc : 1 < c) :
    gambleWeakGt coinFlipGamble (constGamble (-c)) :=
  (gambleUnifGt_coinFlipGamble_neg_of_one_lt hc).gambleWeakGt
/-- For any $c > 1$, the coin-flip gamble dominates $-c$. -/
theorem gambleLe_neg_coinFlipGamble_of_one_lt {c : ℝ} (hc : 1 < c) :
    gambleLe (constGamble (-c)) coinFlipGamble :=
  (gambleUnifGt_coinFlipGamble_neg_of_one_lt hc).gambleLe

end Dominance

section BinaryRelations
variable {α : Type*} {X X₁ X₂ X₃ : Set α} {R R₁ R₂ R₃ : α → α → Prop}

/-- A binary relation $R$ is complete on $X$ if all elements of $X$ are $R$-comparable. -/
def IsCompleteOn (X : Set α) (R : α → α → Prop) : Prop := ∀ a ∈ X, ∀ b ∈ X, R a b ∨ R b a
/-- A binary relation $R$ is a strict preorder on $X$ if it is irreflexive and transitive on $X$. -/
def IsStrictPreorderOn (X : Set α) (R : α → α → Prop) : Prop :=
  (∀ a ∈ X, ¬ R a a) ∧ (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, R a b → R b c → R a c)
/-- A binary relation $R$ is a preorder on $X$ if it is reflexive and transitive on $X$. -/
def IsPreorderOn (X : Set α) (R : α → α → Prop) : Prop :=
  (∀ a ∈ X, R a a) ∧ (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, R a b → R b c → R a c)
/-- A binary relation $R$ is a weak order on $X$ if it is a complete preorder on $X$. -/
def IsWeakOrderOn (X : Set α) (R : α → α → Prop) : Prop := IsCompleteOn X R ∧ IsPreorderOn X R
/-- A binary relation $R$ is a partial order on $X$ if it is an antisymmetric preorder on $X$. -/
def IsPartialOrderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsPreorderOn X R ∧ (∀ a ∈ X, ∀ b ∈ X, R a b → R b a → a = b)
/-- A binary relation $R$ is a total order on $X$ if it is a complete partial order on $X$. -/
def IsTotalOrderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsCompleteOn X R ∧ IsPartialOrderOn X R

@[simp, grind =] lemma isCompleteOn_iff :
    IsCompleteOn X R ↔ ∀ a ∈ X, ∀ b ∈ X, R a b ∨ R b a := Iff.rfl
@[simp, grind =] lemma isStrictPreorderOn_iff : IsStrictPreorderOn X R ↔
    (∀ a ∈ X, ¬ R a a) ∧ (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, R a b → R b c → R a c) := Iff.rfl
@[simp, grind =] lemma isPreorderOn_iff : IsPreorderOn X R ↔
    (∀ a ∈ X, R a a) ∧ (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, R a b → R b c → R a c) := Iff.rfl
@[simp, grind =] lemma isWeakOrderOn_iff :
    IsWeakOrderOn X R ↔ IsCompleteOn X R ∧ IsPreorderOn X R := Iff.rfl
@[simp, grind =] lemma isPartialOrderOn_iff :
    IsPartialOrderOn X R ↔ IsPreorderOn X R ∧ (∀ a ∈ X, ∀ b ∈ X, R a b → R b a → a = b) := Iff.rfl
@[simp, grind =] lemma isTotalOrderOn_iff :
    IsTotalOrderOn X R ↔ IsCompleteOn X R ∧ IsPartialOrderOn X R := Iff.rfl

lemma IsCompleteOn.refl (hR : IsCompleteOn X R) {a : α} (ha : a ∈ X) : R a a :=
  (hR a ha a ha).elim id id
lemma IsStrictPreorderOn.irrefl (hR : IsStrictPreorderOn X R) {a : α} (ha : a ∈ X) : ¬ R a a :=
  hR.1 a ha
lemma IsStrictPreorderOn.trans (hR : IsStrictPreorderOn X R) {a b c : α} (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hab : R a b) (hbc : R b c) : R a c := hR.2 a ha b hb c hc hab hbc
lemma IsStrictPreorderOn.asymm (hR : IsStrictPreorderOn X R) {a b : α} (ha : a ∈ X) (hb : b ∈ X)
    (hab : R a b) : ¬ R b a := fun hba ↦ hR.irrefl ha (hR.trans ha hb ha hab hba)
lemma IsPreorderOn.refl (hR : IsPreorderOn X R) {a : α} (ha : a ∈ X) : R a a := hR.1 a ha
lemma IsPreorderOn.trans (hR : IsPreorderOn X R) {a b c : α} (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hab : R a b) (hbc : R b c) : R a c := hR.2 a ha b hb c hc hab hbc
lemma IsPartialOrderOn.antisymm (hR : IsPartialOrderOn X R) {a b : α} (ha : a ∈ X) (hb : b ∈ X)
    (hab : R a b) (hba : R b a) : a = b := hR.2 a ha b hb hab hba
lemma IsTotalOrderOn.isWeakOrderOn (hR : IsTotalOrderOn X R) : IsWeakOrderOn X R := ⟨hR.1, hR.2.1⟩
lemma isStrictPreorderOn_univ_iff : IsStrictPreorderOn Set.univ R ↔ IsStrictOrder α R := by
  simp only [IsStrictPreorderOn, Set.mem_univ, forall_const]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ @IsStrictOrder.mk α R ⟨h₁⟩ ⟨h₂⟩,
    fun h ↦ ⟨h.toIrrefl.irrefl, h.toIsTrans.trans⟩⟩
lemma isPreorderOn_univ_iff : IsPreorderOn Set.univ R ↔ IsPreorder α R := by
  simp only [IsPreorderOn, Set.mem_univ, forall_const]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ @IsPreorder.mk α R ⟨h₁⟩ ⟨h₂⟩, fun h ↦ ⟨h.toRefl.refl, h.toIsTrans.trans⟩⟩
lemma isPartialOrderOn_univ_iff : IsPartialOrderOn Set.univ R ↔ IsPartialOrder α R := by
  simp only [IsPartialOrderOn, isPreorderOn_univ_iff, Set.mem_univ, forall_const]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ @IsPartialOrder.mk α R h₁ ⟨h₂⟩,
    fun h ↦ ⟨h.toIsPreorder, h.toAntisymm.antisymm⟩⟩
lemma isTotalOrderOn_univ_iff : IsTotalOrderOn Set.univ R ↔ IsLinearOrder α R := by
  simp only [IsTotalOrderOn, IsCompleteOn, isPartialOrderOn_univ_iff, Set.mem_univ, forall_const]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ @IsLinearOrder.mk α R h₂ ⟨h₁⟩,
    fun h ↦ ⟨h.toTotal.total, h.toIsPartialOrder⟩⟩

/-- The converse relation $\mathrm{op}(R)$ defined by $a \, \mathrm{op}(R) \, b$ iff
$b \, R \, a$. -/
def relOp (R : α → α → Prop) (a b : α) : Prop := R b a
lemma relOp_def (R : α → α → Prop) (a b : α) : relOp R a b = R b a := rfl
@[simp, grind =] lemma relOp_iff {a b : α} : relOp R a b ↔ R b a := Iff.rfl
@[simp] lemma relOp_relOp (R : α → α → Prop) : relOp (relOp R) = R := rfl

/-- The asymmetric part $\mathrm{ap}(R) = R \setminus \mathrm{op}(R)$. -/
def relAp (R : α → α → Prop) (a b : α) : Prop := R a b ∧ ¬ R b a
lemma relAp_def (R : α → α → Prop) (a b : α) : relAp R a b = (R a b ∧ ¬ R b a) := rfl
@[simp, grind =] lemma relAp_iff {a b : α} : relAp R a b ↔ R a b ∧ ¬ R b a := Iff.rfl
lemma relAp_irrefl (R : α → α → Prop) (a : α) : ¬ relAp R a a := fun h ↦ h.2 h.1
lemma IsStrictPreorderOn.relAp_iff (hR : IsStrictPreorderOn X R) {a b : α} (ha : a ∈ X)
    (hb : b ∈ X) : relAp R a b ↔ R a b := ⟨And.left, fun hab ↦ ⟨hab, hR.asymm ha hb hab⟩⟩
/-- The asymmetric part of a preorder on $X$ is a strict preorder on $X$. -/
theorem IsPreorderOn.isStrictPreorderOn_relAp (hR : IsPreorderOn X R) :
    IsStrictPreorderOn X (relAp R) :=
  ⟨fun a _ ↦ relAp_irrefl R a, fun _ ha _ hb _ hc ⟨hab, hnba⟩ ⟨hbc, _⟩ ↦
    ⟨hR.trans ha hb hc hab hbc, fun hca ↦ hnba (hR.trans hb hc ha hbc hca)⟩⟩

/-- $(X_2, R_2)$ extends $(X_1, R_1)$ when $X_1 \subseteq X_2$, $R_1 \subseteq R_2$, and
$\mathrm{ap}(R_1) \subseteq \mathrm{ap}(R_2)$ on $X_1$. -/
def RelExtends (X₁ : Set α) (R₁ : α → α → Prop) (X₂ : Set α) (R₂ : α → α → Prop) : Prop :=
  X₁ ⊆ X₂ ∧ (∀ a ∈ X₁, ∀ b ∈ X₁, R₁ a b → R₂ a b) ∧
    (∀ a ∈ X₁, ∀ b ∈ X₁, relAp R₁ a b → relAp R₂ a b)
@[simp, grind =] lemma relExtends_iff : RelExtends X₁ R₁ X₂ R₂ ↔
    X₁ ⊆ X₂ ∧ (∀ a ∈ X₁, ∀ b ∈ X₁, R₁ a b → R₂ a b) ∧
      (∀ a ∈ X₁, ∀ b ∈ X₁, relAp R₁ a b → relAp R₂ a b) := Iff.rfl
lemma relExtends_refl (X : Set α) (R : α → α → Prop) : RelExtends X R X R :=
  ⟨Set.Subset.rfl, fun _ _ _ _ ↦ id, fun _ _ _ _ ↦ id⟩
theorem RelExtends.trans (h₁₂ : RelExtends X₁ R₁ X₂ R₂) (h₂₃ : RelExtends X₂ R₂ X₃ R₃) :
    RelExtends X₁ R₁ X₃ R₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun a ha b hb h ↦ h₂₃.2.1 a (h₁₂.1 ha) b (h₁₂.1 hb) (h₁₂.2.1 a ha b hb h),
    fun a ha b hb h ↦ h₂₃.2.2 a (h₁₂.1 ha) b (h₁₂.1 hb) (h₁₂.2.2 a ha b hb h)⟩

/-- $R_2$ respects $R_1$ over $X$ when both are irreflexive on $X$ and $(X, R_2)$ extends
$(X, R_1)$. -/
def RelRespects (X : Set α) (R₂ R₁ : α → α → Prop) : Prop :=
  (∀ a ∈ X, ¬ R₁ a a) ∧ (∀ a ∈ X, ¬ R₂ a a) ∧ RelExtends X R₁ X R₂
@[simp, grind =] lemma relRespects_iff : RelRespects X R₂ R₁ ↔
    (∀ a ∈ X, ¬ R₁ a a) ∧ (∀ a ∈ X, ¬ R₂ a a) ∧ RelExtends X R₁ X R₂ := Iff.rfl
/-- On irreflexive relations over $X$, $R_2$ respects $R_1$ iff $(X, R_2)$ extends $(X, R_1)$. -/
theorem relRespects_iff_relExtends (h₁ : ∀ a ∈ X, ¬ R₁ a a) (h₂ : ∀ a ∈ X, ¬ R₂ a a) :
    RelRespects X R₂ R₁ ↔ RelExtends X R₁ X R₂ := ⟨fun h ↦ h.2.2, fun h ↦ ⟨h₁, h₂, h⟩⟩
lemma RelRespects.relExtends (h : RelRespects X R₂ R₁) : RelExtends X R₁ X R₂ := h.2.2
theorem RelRespects.trans (h₃₂ : RelRespects X R₃ R₂) (h₂₁ : RelRespects X R₂ R₁) :
    RelRespects X R₃ R₁ := ⟨h₂₁.1, h₃₂.2.1, h₂₁.relExtends.trans h₃₂.relExtends⟩
/-- A strict preorder $R_2$ respects a strict preorder $R_1$ on $X$ whenever $R_1 \subseteq R_2$
on $X$. -/
theorem RelRespects.of_isStrictPreorderOn (h₁ : IsStrictPreorderOn X R₁)
    (h₂ : IsStrictPreorderOn X R₂) (hsub : ∀ a ∈ X, ∀ b ∈ X, R₁ a b → R₂ a b) :
    RelRespects X R₂ R₁ :=
  ⟨h₁.1, h₂.1, Set.Subset.rfl, hsub,
    fun a ha b hb hap ↦ (h₂.relAp_iff ha hb).mpr (hsub a ha b hb hap.1)⟩

end BinaryRelations

section LinearSpaces
variable {V : Type*} [AddCommMonoid V] [Module ℝ V] {L L₁ L₂ : Submodule ℝ V} {R : V → V → Prop}

/-- $R$ is linear-compatible on $L$ when $x \, R \, y \iff (\alpha x + z) \, R \, (\alpha y + z)$
for all $x, y, z \in L$ and $\alpha > 0$. -/
def IsLinearCompatibleOn (L : Submodule ℝ V) (R : V → V → Prop) : Prop :=
  ∀ ⦃x y z : V⦄, x ∈ L → y ∈ L → z ∈ L → ∀ ⦃α : ℝ⦄, 0 < α →
    (R x y ↔ R (α • x + z) (α • y + z))
@[simp, grind =] lemma isLinearCompatibleOn_iff : IsLinearCompatibleOn L R ↔
    ∀ ⦃x y z : V⦄, x ∈ L → y ∈ L → z ∈ L → ∀ ⦃α : ℝ⦄, 0 < α →
      (R x y ↔ R (α • x + z) (α • y + z)) := Iff.rfl
lemma IsLinearCompatibleOn.mono (hR : IsLinearCompatibleOn L₂ R) (hL : L₁ ≤ L₂) :
    IsLinearCompatibleOn L₁ R := fun _ _ _ hx hy hz _ hα ↦ hR (hL hx) (hL hy) (hL hz) hα
lemma IsLinearCompatibleOn.relOp (hR : IsLinearCompatibleOn L R) :
    IsLinearCompatibleOn L (relOp R) := fun _ _ _ hx hy hz _ hα ↦ hR hy hx hz hα
lemma IsLinearCompatibleOn.relAp (hR : IsLinearCompatibleOn L R) :
    IsLinearCompatibleOn L (relAp R) := by
  intro x y z hx hy hz α hα; simp only [relAp_iff]; rw [hR hx hy hz hα, hR hy hx hz hα]

/-- A preordered linear space on $L \subseteq V$ is a linear-compatible preorder on $L$. -/
def IsPreorderedLinearSpaceOn (L : Submodule ℝ V) (R : V → V → Prop) : Prop :=
  IsPreorderOn (L : Set V) R ∧ IsLinearCompatibleOn L R
/-- A totally preordered linear space on $L$ is a linear-compatible weak order on $L$. -/
def IsTotallyPreorderedLinearSpaceOn (L : Submodule ℝ V) (R : V → V → Prop) : Prop :=
  IsWeakOrderOn (L : Set V) R ∧ IsLinearCompatibleOn L R
/-- A partially ordered linear space on $L$ is a linear-compatible partial order on $L$. -/
def IsPartiallyOrderedLinearSpaceOn (L : Submodule ℝ V) (R : V → V → Prop) : Prop :=
  IsPartialOrderOn (L : Set V) R ∧ IsLinearCompatibleOn L R
/-- A totally ordered linear space on $L$ is a linear-compatible total order on $L$. -/
def IsTotallyOrderedLinearSpaceOn (L : Submodule ℝ V) (R : V → V → Prop) : Prop :=
  IsTotalOrderOn (L : Set V) R ∧ IsLinearCompatibleOn L R
/-- A strict preordered linear space on $L$ is a linear-compatible strict preorder on $L$. -/
def IsStrictPreorderedLinearSpaceOn (L : Submodule ℝ V) (R : V → V → Prop) : Prop :=
  IsStrictPreorderOn (L : Set V) R ∧ IsLinearCompatibleOn L R

@[simp, grind =] lemma isPreorderedLinearSpaceOn_iff : IsPreorderedLinearSpaceOn L R ↔
    IsPreorderOn (L : Set V) R ∧ IsLinearCompatibleOn L R := Iff.rfl
@[simp, grind =] lemma isTotallyPreorderedLinearSpaceOn_iff :
    IsTotallyPreorderedLinearSpaceOn L R ↔
      IsWeakOrderOn (L : Set V) R ∧ IsLinearCompatibleOn L R := Iff.rfl
@[simp, grind =] lemma isPartiallyOrderedLinearSpaceOn_iff :
    IsPartiallyOrderedLinearSpaceOn L R ↔
      IsPartialOrderOn (L : Set V) R ∧ IsLinearCompatibleOn L R := Iff.rfl
@[simp, grind =] lemma isTotallyOrderedLinearSpaceOn_iff :
    IsTotallyOrderedLinearSpaceOn L R ↔
      IsTotalOrderOn (L : Set V) R ∧ IsLinearCompatibleOn L R := Iff.rfl
@[simp, grind =] lemma isStrictPreorderedLinearSpaceOn_iff :
    IsStrictPreorderedLinearSpaceOn L R ↔
      IsStrictPreorderOn (L : Set V) R ∧ IsLinearCompatibleOn L R := Iff.rfl
lemma IsTotallyPreorderedLinearSpaceOn.isStrictPreorderedLinearSpaceOn_relAp
    (h : IsTotallyPreorderedLinearSpaceOn L R) : IsStrictPreorderedLinearSpaceOn L (relAp R) :=
  ⟨h.1.2.isStrictPreorderOn_relAp, h.2.relAp⟩

end LinearSpaces

section DominanceOrderProperties
variable {Ω : Type*}

/-- Statewise dominance `gambleLe` is a partial order on all gambles. -/
theorem isPartialOrderOn_univ_gambleLe : IsPartialOrderOn Set.univ (gambleLe (Ω := Ω)) := by
  refine ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ h₁ h₂ ω ↦ (h₁ ω).trans (h₂ ω)⟩, ?_⟩
  intro f _ g _ hfg hgf; ext ω; exact le_antisymm (hfg ω) (hgf ω)
/-- Statewise dominance `gambleLe` is a preorder on all gambles. -/
theorem isPreorderOn_univ_gambleLe : IsPreorderOn Set.univ (gambleLe (Ω := Ω)) :=
  isPartialOrderOn_univ_gambleLe.1
/-- Weak dominance `gambleWeakGt` is a strict preorder on all gambles. -/
theorem isStrictPreorderOn_univ_gambleWeakGt :
    IsStrictPreorderOn Set.univ (gambleWeakGt (Ω := Ω)) := by
  refine ⟨fun f _ ⟨_, ω, hlt⟩ ↦ lt_irrefl _ hlt, ?_⟩
  intro f _ g _ h _ ⟨hle₁, ω, hlt₁⟩ ⟨hle₂, _⟩
  exact ⟨fun ω' ↦ (hle₂ ω').trans (hle₁ ω'), ⟨ω, (hle₂ ω).trans_lt hlt₁⟩⟩
/-- On a nonempty state space, uniform dominance `gambleUnifGt` is a strict preorder. -/
theorem isStrictPreorderOn_univ_gambleUnifGt [Nonempty Ω] :
    IsStrictPreorderOn Set.univ (gambleUnifGt (Ω := Ω)) := by
  refine ⟨fun f _ ⟨c, hc, hle⟩ ↦ ?_, fun _ _ _ _ _ _ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦ ?_⟩
  · obtain ⟨ω⟩ := ‹Nonempty Ω›; linarith [hle ω]
  · exact ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ω ↦ by linarith [h₁ ω, h₂ ω]⟩
/-- On a nonempty state space, simple dominance `gambleSimplyGt` is a strict preorder. -/
theorem isStrictPreorderOn_univ_gambleSimplyGt [Nonempty Ω] :
    IsStrictPreorderOn Set.univ (gambleSimplyGt (Ω := Ω)) :=
  ⟨fun _ _ h ↦ let ⟨ω⟩ := ‹Nonempty Ω›; lt_irrefl _ (h ω),
    fun _ _ _ _ _ _ hfg hgh ω ↦ (hgh ω).trans (hfg ω)⟩

/-- Statewise dominance `gambleLe` is linear-compatible on the full space of gambles. -/
theorem isLinearCompatibleOn_top_gambleLe :
    IsLinearCompatibleOn (⊤ : Submodule ℝ (Ω → ℝ)) (gambleLe (Ω := Ω)) := by
  intro x y z _ _ _ α hα; refine ⟨fun h ω ↦ ?_, fun h ω ↦ ?_⟩
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_le_add_left (mul_le_mul_of_nonneg_left (h ω) hα.le) (z ω)
  · have hω := h ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω
    exact (mul_le_mul_iff_right₀ hα).mp (by linarith)
/-- Weak dominance `gambleWeakGt` is linear-compatible on the full space of gambles. -/
theorem isLinearCompatibleOn_top_gambleWeakGt :
    IsLinearCompatibleOn (⊤ : Submodule ℝ (Ω → ℝ)) (gambleWeakGt (Ω := Ω)) := by
  intro x y z _ _ _ α hα; simp only [gambleWeakGt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun ⟨hle, ω, hlt⟩ ↦ ⟨fun ω' ↦ add_le_add_left (mul_le_mul_of_nonneg_left (hle ω') hα.le)
      (z ω'), ⟨ω, add_lt_add_left (mul_lt_mul_of_pos_left hlt hα) (z ω)⟩⟩,
    fun ⟨hle, ω, hlt⟩ ↦ ⟨fun ω' ↦ (mul_le_mul_iff_right₀ hα).mp (by linarith [hle ω']),
      ⟨ω, (mul_lt_mul_iff_right₀ hα).mp (by linarith)⟩⟩⟩
/-- Uniform dominance `gambleUnifGt` is linear-compatible on the full space of gambles. -/
theorem isLinearCompatibleOn_top_gambleUnifGt :
    IsLinearCompatibleOn (⊤ : Submodule ℝ (Ω → ℝ)) (gambleUnifGt (Ω := Ω)) := by
  intro x y z _ _ _ α hα; simp only [gambleUnifGt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun ⟨c, hc, hle⟩ ↦ ⟨α * c, mul_pos hα hc, fun ω ↦ by
      linarith [mul_le_mul_of_nonneg_left (hle ω) hα.le]⟩,
    fun ⟨c, hc, hle⟩ ↦ ⟨c / α, div_pos hc hα, fun ω ↦ (mul_le_mul_iff_right₀ hα).mp ?_⟩⟩
  rw [mul_add, mul_div_cancel₀ _ hα.ne']; linarith [hle ω]
/-- Simple dominance `gambleSimplyGt` is linear-compatible on the full space of gambles. -/
theorem isLinearCompatibleOn_top_gambleSimplyGt :
    IsLinearCompatibleOn (⊤ : Submodule ℝ (Ω → ℝ)) (gambleSimplyGt (Ω := Ω)) := by
  intro x y z _ _ _ α hα; simp only [gambleSimplyGt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h ω ↦ add_lt_add_left (mul_lt_mul_of_pos_left (h ω) hα) (z ω),
    fun h ω ↦ (mul_lt_mul_iff_right₀ hα).mp (by linarith [h ω])⟩

/-- Weak dominance makes all gambles a strict preordered linear space. -/
theorem isStrictPreorderedLinearSpaceOn_top_gambleWeakGt :
    IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) (gambleWeakGt (Ω := Ω)) :=
  ⟨by simpa [Submodule.top_coe] using isStrictPreorderOn_univ_gambleWeakGt,
    isLinearCompatibleOn_top_gambleWeakGt⟩
/-- On a nonempty state space, uniform dominance makes all gambles a strict preordered linear
space. -/
theorem isStrictPreorderedLinearSpaceOn_top_gambleUnifGt [Nonempty Ω] :
    IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) (gambleUnifGt (Ω := Ω)) :=
  ⟨by simpa [Submodule.top_coe] using isStrictPreorderOn_univ_gambleUnifGt,
    isLinearCompatibleOn_top_gambleUnifGt⟩
/-- On a nonempty state space, simple dominance makes all gambles a strict preordered linear
space. -/
theorem isStrictPreorderedLinearSpaceOn_top_gambleSimplyGt [Nonempty Ω] :
    IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) (gambleSimplyGt (Ω := Ω)) :=
  ⟨by simpa [Submodule.top_coe] using isStrictPreorderOn_univ_gambleSimplyGt,
    isLinearCompatibleOn_top_gambleSimplyGt⟩

/-- On a nonempty state space, weak dominance respects uniform dominance on all gambles. -/
theorem relRespects_univ_gambleWeakGt_gambleUnifGt [Nonempty Ω] :
    RelRespects Set.univ (gambleWeakGt (Ω := Ω)) gambleUnifGt :=
  RelRespects.of_isStrictPreorderOn isStrictPreorderOn_univ_gambleUnifGt
    isStrictPreorderOn_univ_gambleWeakGt fun _ _ _ _ h ↦ h.gambleWeakGt
/-- On a nonempty state space, weak dominance respects simple dominance on all gambles. -/
theorem relRespects_univ_gambleWeakGt_gambleSimplyGt [Nonempty Ω] :
    RelRespects Set.univ (gambleWeakGt (Ω := Ω)) gambleSimplyGt :=
  RelRespects.of_isStrictPreorderOn isStrictPreorderOn_univ_gambleSimplyGt
    isStrictPreorderOn_univ_gambleWeakGt fun _ _ _ _ h ↦ h.gambleWeakGt
/-- On a nonempty state space, simple dominance respects uniform dominance on all gambles. -/
theorem relRespects_univ_gambleSimplyGt_gambleUnifGt [Nonempty Ω] :
    RelRespects Set.univ (gambleSimplyGt (Ω := Ω)) gambleUnifGt :=
  RelRespects.of_isStrictPreorderOn isStrictPreorderOn_univ_gambleUnifGt
    isStrictPreorderOn_univ_gambleSimplyGt fun _ _ _ _ h ↦ h.gambleSimplyGt

end DominanceOrderProperties

end Papers.arxiv_2508_00294
