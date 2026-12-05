module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "On Unconditionality and
   Higher-Order Schreier Unconditionality", arXiv:2510.02783, https://arxiv.org/abs/2510.02783.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02783.ConditionA
public import Papers.arxiv_2510_02783.FamilyBases
public import Papers.arxiv_2510_02783.BeanlandChuCounterexample
public import PaperLib.Analysis.GreedyBasis.SequenceCompletion

import Mathlib.Data.Finset.Max

/-!
# Main Results: Uniformly Constant $S_{\alpha+n}$-Bases, Question 1.4, and $S_{\omega_1}$

Completes the formalization of Mark Shiliaev, *On Unconditionality and Higher-Order Schreier
Unconditionality* (`arXiv:2510.02783`):

1. **Beanland–Chu uniform-constant equivalence (Lemma 1.3(1), `main.tex:238`)**:
   `isUnconditional_iff_forall_schreierAdd` and `isGreedy_iff_forall_schreierAdd`, proving that a
   semi-normalized Markushevich basis is unconditional (resp. greedy) if and only if there exists a
   uniform constant `C > 0` for which it is `C`-`S_{α + n}`-unconditional (resp.
   `C`-`S_{α + n}`-greedy) for every `n : ℕ` (`α : Ordinal.{0}`).
2. **Question 1.4 (`\label{question}`, `main.tex:243-248`)**: `QuestionUnconditionalProp`,
   `QuestionGreedyProp`, and the approximating-system-parameterized `QuestionUnconditionalFor` and
   `QuestionGreedyFor` (with definitional unfoldings `questionUnconditionalFor_def` and
   `questionGreedyFor_def`).
3. **Main Theorem 5.2 (`main.tex:386-422`)**:
   - `isUnconditional_of_forall_schreier_of_not_isUniformlyBounded` and
     `isGreedy_of_forall_schreier_of_not_isUniformlyBounded`: whenever `H_{ω₁}(sys)` is not
     uniformly bounded, every basis that is `S_α(sys)`-unconditional (resp. `S_α(sys)`-greedy) for
     all `α < ω₁` is unconditional (resp. greedy).
   - `isUnconditional_of_forall_schreier_of_conditionA`,
     `isGreedy_of_forall_schreier_of_conditionA`, `isUnconditional_of_forall_schreier_of_ch`,
     `isGreedy_of_forall_schreier_of_ch`, and the stronger uniform-system theorems
     `exists_approxSystem_question_of_conditionA` and `exists_approxSystem_question_of_ch`:
     positive resolution of Question 1.4 under Condition A (`ConditionA`) and hence under the
     Continuum Hypothesis (`Cardinal.ContinuumHypothesis`).
4. **Negation of Condition A and $S_{\omega_1}$ (Lemmas 6.5–6.6, `main.tex:264-271`, `468-486`)**:
   `isFamilyUnconditional_schreierOmega1_imp`, `isFamilyGreedy_schreierOmega1_imp` (Lemma 6.5 /
   Lemma 1.6 `\label{anti_premain}`), and `exists_schreierOmega1_without_intervals` (combining
   Lemma 6.3, Definition 6.4, Lemma 6.5, and Lemma 6.6).
5. **Erratum counterexample and intended-domain non-vacuity checks**:
   `erratum_unbF_zero_counterexample` (disproving Lemma 3.1 `\label{unb_F}` at `0`-indexed `n = 0`,
   corresponding to `1`-indexed `n = 1`), together with non-vacuity witnesses on Schreier space
   (`GreedyBasis.SchreierSpace ℝ`) and `c₀` (`ZeroAtInftyContinuousMap.markushevichBasis`).

## Main declarations

- `isUnconditional_iff_forall_schreierAdd`, `isGreedy_iff_forall_schreierAdd`
- `QuestionUnconditionalProp`, `QuestionGreedyProp`,
  `QuestionUnconditionalFor`, `questionUnconditionalFor_def`,
  `QuestionGreedyFor`, `questionGreedyFor_def`
- `isUnconditional_of_forall_schreier_of_not_isUniformlyBounded`,
  `isGreedy_of_forall_schreier_of_not_isUniformlyBounded`,
  `isUnconditional_of_forall_schreier_of_conditionA`, `isGreedy_of_forall_schreier_of_conditionA`,
  `isUnconditional_of_forall_schreier_of_ch`, `isGreedy_of_forall_schreier_of_ch`,
  `exists_approxSystem_question_of_conditionA`, `exists_approxSystem_question_of_ch`
- `isFamilyUnconditional_schreierOmega1_imp`, `isFamilyGreedy_schreierOmega1_imp`,
  `exists_schreierOmega1_without_intervals`
- `erratum_unbF_zero_counterexample`, `schreierSpace_isFamilyUnconditional_all`,
  `c0_isFamilyGreedy_all`

## Source correspondence

- `main.tex:235-241`: `isUnconditional_iff_forall_schreierAdd`, `isGreedy_iff_forall_schreierAdd`
  (Lemma 1.3(1); Lemma 1.3(2) is proved in `BeanlandChuCounterexample.lean` for unconditionality
  and `BeanlandChuGreedyCounterexample.lean` for greediness)
- `main.tex:243-248`: `QuestionUnconditionalProp`, `QuestionGreedyProp`,
  `QuestionUnconditionalFor`, `questionUnconditionalFor_def`,
  `QuestionGreedyFor`, `questionGreedyFor_def`
- `main.tex:386-422`: `isUnconditional_of_forall_schreier_of_not_isUniformlyBounded`,
  `isGreedy_of_forall_schreier_of_not_isUniformlyBounded`,
  `isUnconditional_of_forall_schreier_of_conditionA`, `isGreedy_of_forall_schreier_of_conditionA`,
  `isUnconditional_of_forall_schreier_of_ch`, `isGreedy_of_forall_schreier_of_ch`,
  `exists_approxSystem_question_of_conditionA`, `exists_approxSystem_question_of_ch`
- `main.tex:264-271`, `main.tex:452-486` (`\label{anti_premain}`, Lemmas 6.2–6.3, Definition 6.4,
  Lemmas 6.5–6.6): `isFamilyUnconditional_schreierOmega1_imp`, `isFamilyGreedy_schreierOmega1_imp`,
  `exists_schreierOmega1_without_intervals`

## Formalization Notes

- `erratum_unbF_zero_counterexample` exhibits the sharp counterexample to Lemma 3.1
  (`\label{unb_F}`, `main.tex:339-345`) at `0`-indexed `n = 0` (`1`-indexed `n = 1`).
-/

public section

open Filter Finset Function Set
open scoped Cardinal Ordinal Topology

namespace Papers.arxiv_2510_02783

/-! ### Section 1: Lemma 1.3(1) and Question 1.4 -/

private lemma schreierFamily_zero_subset (sys : ApproxSystem) (α : Ordinal.{0}) :
    SchreierFamily sys 0 ⊆ SchreierFamily sys α := by
  intro E hE
  rw [schreierFamily_zero, mem_schreierZero_iff] at hE
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hE
  exact isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamily sys α)
    (singleton_mem_schreierFamily sys x α) hx

private lemma mem_schreierFamily_nat_card_of_two_le (sys : ApproxSystem) (n : ℕ) :
    ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      E ∈ SchreierFamily sys (n : Ordinal.{0}) := by
  induction n with
  | zero =>
    intro E hcard _
    rw [Finset.card_eq_zero.mp hcard, Nat.cast_zero]
    exact empty_mem_schreierFamily sys 0
  | succ m ih =>
    intro E hcard hmin2
    rcases m with _ | k
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      exact singleton_mem_schreierFamily sys x _
    · have hne : E.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ : ℕ := E.min' hne
      have hx₀_mem : x₀ ∈ E := Finset.min'_mem E hne
      have hx₀_ge2 : 2 ≤ x₀ := hmin2 x₀ hx₀_mem
      let E' : Finset ℕ := E.erase x₀
      have hE'_card : E'.card = k + 1 := by
        rw [Finset.card_erase_of_mem hx₀_mem, hcard]
        omega
      have hE'_min2 : ∀ x ∈ E', 2 ≤ x := fun x hx ↦ hmin2 x (Finset.mem_of_mem_erase hx)
      have hE'_mem : E' ∈ SchreierFamily sys ((k + 1 : ℕ) : Ordinal.{0}) :=
        ih E' hE'_card hE'_min2
      rw [Nat.cast_succ, schreierFamily_add_one, mem_schreierStep_iff]
      let B : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {x₀} else E'
      refine ⟨2, B, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · simp only [B]
          exact singleton_mem_schreierFamily sys x₀ _
        · simp only [B]
          exact hE'_mem
      · intro i x hx
        fin_cases i
        · have hx' : x ∈ ({x₀} : Finset ℕ) := by simpa [B] using hx
          rw [Finset.mem_singleton] at hx'
          omega
        · have hx' : x ∈ E' := by simpa [B] using hx
          exact (hE'_min2 x hx').trans (Nat.le_succ x)
      · intro i j hij
        rw [GreedyBasis.finsetLt_iff]
        intro a ha b hb
        fin_cases i <;> fin_cases j <;> simp at hij
        have ha' : a ∈ ({x₀} : Finset ℕ) := by simpa [B] using ha
        have hb' : b ∈ E' := by simpa [B] using hb
        rw [Finset.mem_singleton] at ha'
        have hne_b : b ≠ x₀ := (Finset.mem_erase.mp hb').1
        have hle : x₀ ≤ b := Finset.min'_le E b (Finset.mem_of_mem_erase hb')
        dsimp only [x₀] at hne_b hle
        omega
      · ext x
        simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
          ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Finset.mem_singleton, E',
          Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hxE⟩)
          · exact hx₀_mem
          · exact hxE
        · intro hxE
          by_cases hxeq : x = x₀
          · exact Or.inl hxeq
          · exact Or.inr ⟨hxeq, hxE⟩

section BasisTheorems

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Lemma 1.3(1) (`main.tex:238`, citing Beanland and Chu, *Canad. J. Math.* **76** (2024),
Theorem 1.11(1)), unconditionality part: a basis is unconditional if and only if there exists
`C > 0` such that it is `C`-`S_{α + n}`-unconditional for every `n : ℕ`. -/
theorem isUnconditional_iff_forall_schreierAdd (sys : ApproxSystem) (α : Ordinal.{0})
    (b : GreedyBasis.MarkushevichBasis 𝕜 X) :
    b.IsUnconditional ↔
      ∃ C : ℝ, ∀ n : ℕ,
        IsFamilyUnconditionalWith b (SchreierFamily sys (α + (n : Ordinal.{0}))) C := by
  constructor
  · intro hu
    rw [← isFamilyUnconditional_univ_iff, isFamilyUnconditional_iff] at hu
    obtain ⟨C, hC⟩ := hu
    exact ⟨C, fun n ↦ hC.mono_family (Set.subset_univ _)⟩
  · rintro ⟨C, hC⟩
    refine isUnconditional_of_isFamilyUnconditional_tail b 2 ?_
    rw [isFamilyUnconditional_iff]
    refine ⟨C, ?_⟩
    rw [isFamilyUnconditionalWith_iff]
    refine ⟨(isFamilyUnconditionalWith_iff.mp (hC 0)).1, fun x E hmin2 ↦ ?_⟩
    have hE0 : E ∈ SchreierFamily sys (0 + (E.card : Ordinal.{0})) := by
      rw [zero_add]
      exact mem_schreierFamily_nat_card_of_two_le sys E.card E rfl hmin2
    have hE : E ∈ SchreierFamily sys (α + (E.card : Ordinal.{0})) :=
      schreierFamily_add_nat_mono sys le_rfl (schreierFamily_zero_subset sys α) hE0
    exact (isFamilyUnconditionalWith_iff.mp (hC E.card)).2 x E hE

/-- Lemma 1.3(1) (`main.tex:238`, citing Beanland and Chu, *Canad. J. Math.* **76** (2024),
Theorem 1.11(1)), greediness part: a basis is greedy if and only if there exists `C > 0` such
that it is `C`-`S_{α + n}`-greedy for every `n : ℕ`. -/
theorem isGreedy_iff_forall_schreierAdd (sys : ApproxSystem) (α : Ordinal.{0})
    (b : GreedyBasis.MarkushevichBasis 𝕜 X) :
    b.IsGreedy ↔
      ∃ C : ℝ, ∀ n : ℕ, IsFamilyGreedyWith b (SchreierFamily sys (α + (n : Ordinal.{0}))) C := by
  constructor
  · intro hg
    rw [b.isGreedy_iff] at hg
    obtain ⟨C, hC⟩ := hg
    rw [b.isGreedyWith_iff] at hC
    refine ⟨C, fun n ↦ ?_⟩
    rw [isFamilyGreedyWith_iff]
    refine ⟨hC.1, fun x m Λ hcard hΛ A hAm _ a ↦ ?_⟩
    obtain ⟨A', hAA', hA'_card⟩ := Infinite.exists_superset_card_eq A m (Nat.le_of_lt hAm)
    let a' : ℕ → 𝕜 := fun i ↦ if i ∈ A then a i else 0
    have hsum_eq : ∑ i ∈ A', a' i • b i = ∑ i ∈ A, a i • b i := by
      rw [← Finset.sum_subset hAA']
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [a', hi]
      · intro i _ hiA
        simp [a', hiA]
    have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
    have h1 : ‖x - b.proj Λ x‖ ≤ b.gammaError m x := by
      rw [b.gammaError_def]
      exact le_csSup (b.bddAbove_gammaError_set hX m x) ⟨Λ, hcard, hΛ, rfl⟩
    have h2 : b.sigmaError m x ≤ ‖x - ∑ i ∈ A, a i • b i‖ := by
      rw [← hsum_eq, b.sigmaError_def]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨A', a', hA'_card, rfl⟩
    exact h1.trans ((hC.2 m x).trans (mul_le_mul_of_nonneg_left h2 hC.1.le))
  · rintro ⟨C, hC⟩
    refine isGreedy_of_isFamilyGreedy_tail b 2 ?_
    rw [isFamilyGreedy_iff]
    refine ⟨C, ?_⟩
    rw [isFamilyGreedyWith_iff]
    refine ⟨(isFamilyGreedyWith_iff.mp (hC 0)).1, fun x m Λ hcard hΛ A hAm hmin2 a ↦ ?_⟩
    have hA0 : A ∈ SchreierFamily sys (0 + (A.card : Ordinal.{0})) := by
      rw [zero_add]
      exact mem_schreierFamily_nat_card_of_two_le sys A.card A rfl hmin2
    have hA : A ∈ SchreierFamily sys (α + (A.card : Ordinal.{0})) :=
      schreierFamily_add_nat_mono sys le_rfl (schreierFamily_zero_subset sys α) hA0
    exact (isFamilyGreedyWith_iff.mp (hC A.card)).2 x m Λ hcard hΛ A hAm hA a

end BasisTheorems

/-- Question 1.4 (`\label{question}`, `main.tex:243-247`), unconditionality part: if a
semi-normalized Markushevich basis is `S_α`-unconditional for every countable ordinal `α < ω₁`,
must it be unconditional? -/
def QuestionUnconditionalProp : Prop :=
  ∀ (sys : ApproxSystem) (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : GreedyBasis.MarkushevichBasis 𝕜 X),
    (∀ α : Ordinal.{0}, α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α)) →
    b.IsUnconditional

/-- Question 1.4 (`\label{question}`, `main.tex:243-247`), greediness part: if a semi-normalized
Markushevich basis is `S_α`-greedy for every countable ordinal `α < ω₁`, must it be greedy? -/
def QuestionGreedyProp : Prop :=
  ∀ (sys : ApproxSystem) (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : GreedyBasis.MarkushevichBasis 𝕜 X),
    (∀ α : Ordinal.{0}, α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α)) →
    b.IsGreedy

/-- Question 1.4 (`\label{question}`, `main.tex:243-248`), unconditionality part for a fixed
approximating system `sys`: every semi-normalized Markushevich basis that is
`S_α(sys)`-unconditional for all `α < ω₁` is unconditional. -/
def QuestionUnconditionalFor.{u, v} (sys : ApproxSystem) : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : GreedyBasis.MarkushevichBasis 𝕜 X),
    (∀ α : Ordinal.{0}, α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α)) →
    b.IsUnconditional

/-- Definitional unfolding of `QuestionUnconditionalFor`. -/
theorem questionUnconditionalFor_def.{u, v} (sys : ApproxSystem) :
    QuestionUnconditionalFor.{u, v} sys ↔
      ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        (b : GreedyBasis.MarkushevichBasis 𝕜 X),
        (∀ α : Ordinal.{0}, α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α)) →
        b.IsUnconditional := Iff.rfl

/-- Question 1.4 (`\label{question}`, `main.tex:243-248`), greediness part for a fixed
approximating system `sys`: every semi-normalized Markushevich basis that is `S_α(sys)`-greedy for
all `α < ω₁` is greedy. -/
def QuestionGreedyFor.{u, v} (sys : ApproxSystem) : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : GreedyBasis.MarkushevichBasis 𝕜 X),
    (∀ α : Ordinal.{0}, α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α)) →
    b.IsGreedy

/-- Definitional unfolding of `QuestionGreedyFor`. -/
theorem questionGreedyFor_def.{u, v} (sys : ApproxSystem) :
    QuestionGreedyFor.{u, v} sys ↔
      ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        (b : GreedyBasis.MarkushevichBasis 𝕜 X),
        (∀ α : Ordinal.{0}, α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α)) →
        b.IsGreedy := Iff.rfl

/-! ### Section 5: Positive answer to Question 1.4 under Condition A (Theorem 5.2) -/

private lemma exists_uncountable_same_nat_fiber (P : Ordinal.{0} → ℕ → Prop)
    (hP : ∀ α : Ordinal.{0}, α < ω₁ → ∃ n : ℕ, P α n) :
    ∃ n : ℕ,
      {α : Ordinal.{0} | α < ω₁ ∧ P α n} ⊆ Set.Iio ω₁ ∧
      #({α : Ordinal.{0} | α < ω₁ ∧ P α n}) = Cardinal.aleph 1 := by
  let fiber : ULift.{1} ℕ → Set (Set.Iio ω₁) := fun n ↦ {α : Set.Iio ω₁ | P α.1 n.down}
  have hunion : (⋃ n : ULift.{1} ℕ, fiber n) = Set.univ := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := hP α.1 α.2
    exact ⟨⟨n⟩, hn⟩
  have hex_n : ∃ n : ULift.{1} ℕ, Cardinal.aleph 1 ≤ #(fiber n) := by
    by_contra hno
    push Not at hno
    have hle_aleph0 : ∀ n : ULift.{1} ℕ, #(fiber n) ≤ Cardinal.aleph0 := fun n ↦
      Cardinal.lt_aleph_one_iff.mp (hno n)
    have huniv_card : #(Set.univ : Set (Set.Iio ω₁)) = Cardinal.aleph 1 := by
      simp [Ordinal.cardinalMk_Iio]
    have hsum : #(⋃ n : ULift.{1} ℕ, fiber n) ≤ Cardinal.aleph0 := by
      calc #(⋃ n : ULift.{1} ℕ, fiber n) ≤ Cardinal.sum fun n : ULift.{1} ℕ ↦ #(fiber n) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : ULift.{1} ℕ ↦ (Cardinal.aleph0 : Cardinal.{1}) :=
            Cardinal.sum_le_sum _ _ hle_aleph0
        _ = Cardinal.aleph0 * Cardinal.aleph0 := by simp
        _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
    rw [hunion, huniv_card] at hsum
    exact not_lt_of_ge hsum Cardinal.aleph0_lt_aleph_one
  obtain ⟨n, hn_card⟩ := hex_n
  let A : Set Ordinal.{0} := Subtype.val '' fiber n
  have hA_eq : A = {α : Ordinal.{0} | α < ω₁ ∧ P α n.down} := by
    ext α
    simp [A, fiber, and_comm]
  have hA₁ : {α : Ordinal.{0} | α < ω₁ ∧ P α n.down} ⊆ Set.Iio ω₁ := fun _ h ↦ h.1
  refine ⟨n.down, hA₁, le_antisymm ?_ ?_⟩
  · calc #({α : Ordinal.{0} | α < ω₁ ∧ P α n.down}) ≤ #(Set.Iio ω₁) :=
          Cardinal.mk_le_mk_of_subset hA₁
      _ = Cardinal.aleph 1 := by simp [Ordinal.cardinalMk_Iio]
  · rw [← hA_eq, Cardinal.mk_image_eq Subtype.val_injective]
    exact hn_card

section MainTheorem

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Main Theorem 5.2 (`main.tex:412-422`), unconditionality part for a system `sys` whose
tree-rank family `H_{ω₁}(sys)` is not uniformly bounded: if a semi-normalized Markushevich basis
is `S_α(sys)`-unconditional for all `α < ω₁`, then it is unconditional. -/
theorem isUnconditional_of_forall_schreier_of_not_isUniformlyBounded
    (sys : ApproxSystem) (hunb : ¬ IsUniformlyBounded (treeRankFamily sys (Set.Iio ω₁)))
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hb : ∀ α : Ordinal.{0}, α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α)) :
    b.IsUnconditional := by
  have hex_nat : ∀ α : Ordinal.{0}, α < ω₁ →
      ∃ n : ℕ, IsFamilyUnconditionalWith b (SchreierFamily sys α) ((n : ℝ) + 1) := by
    intro α hα
    obtain ⟨C, hC⟩ := isFamilyUnconditional_iff.mp (hb α hα)
    rw [isFamilyUnconditionalWith_iff] at hC
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, ?_⟩
    rw [isFamilyUnconditionalWith_iff]
    refine ⟨by positivity, fun x A hA ↦ ?_⟩
    exact (hC.2 x A hA).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  obtain ⟨n, hA₁, hA_card⟩ := exists_uncountable_same_nat_fiber
    (fun α k ↦ IsFamilyUnconditionalWith b (SchreierFamily sys α) ((k : ℝ) + 1)) hex_nat
  let A : Set Ordinal.{0} :=
    {α : Ordinal.{0} | α < ω₁ ∧ IsFamilyUnconditionalWith b (SchreierFamily sys α) ((n : ℝ) + 1)}
  have h_iUnion : IsFamilyUnconditional b (⋃ α : A, SchreierFamily sys α.1) := by
    rw [isFamilyUnconditional_iff]
    exact ⟨(n : ℝ) + 1, isFamilyUnconditionalWith_iUnion (by positivity) fun α ↦ α.2.2⟩
  obtain ⟨m, _, hm⟩ := exists_tail_subset_iUnion_schreierFamily sys hunb hA₁ hA_card
  refine isUnconditional_of_isFamilyUnconditional_tail b m (h_iUnion.mono_family ?_)
  intro E hmin
  obtain ⟨α, hαA, hEα⟩ := hm E hmin
  exact Set.mem_iUnion.mpr ⟨⟨α, hαA⟩, hEα⟩

/-- Main Theorem 5.2 (`main.tex:412-422`), greediness part for a system `sys` whose tree-rank
family `H_{ω₁}(sys)` is not uniformly bounded: if a semi-normalized Markushevich basis is
`S_α(sys)`-greedy for all `α < ω₁`, then it is greedy. -/
theorem isGreedy_of_forall_schreier_of_not_isUniformlyBounded
    (sys : ApproxSystem) (hunb : ¬ IsUniformlyBounded (treeRankFamily sys (Set.Iio ω₁)))
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hb : ∀ α : Ordinal.{0}, α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α)) :
    b.IsGreedy := by
  have hex_nat : ∀ α : Ordinal.{0}, α < ω₁ →
      ∃ n : ℕ, IsFamilyGreedyWith b (SchreierFamily sys α) ((n : ℝ) + 1) := by
    intro α hα
    obtain ⟨C, hC⟩ := isFamilyGreedy_iff.mp (hb α hα)
    rw [isFamilyGreedyWith_iff] at hC
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, ?_⟩
    rw [isFamilyGreedyWith_iff]
    refine ⟨by positivity, fun x k Λ hcard hΛ E hEk hE a ↦ ?_⟩
    exact (hC.2 x k Λ hcard hΛ E hEk hE a).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨n, hA₁, hA_card⟩ := exists_uncountable_same_nat_fiber
    (fun α k ↦ IsFamilyGreedyWith b (SchreierFamily sys α) ((k : ℝ) + 1)) hex_nat
  let A : Set Ordinal.{0} :=
    {α : Ordinal.{0} | α < ω₁ ∧ IsFamilyGreedyWith b (SchreierFamily sys α) ((n : ℝ) + 1)}
  have h_iUnion : IsFamilyGreedy b (⋃ α : A, SchreierFamily sys α.1) := by
    rw [isFamilyGreedy_iff]
    exact ⟨(n : ℝ) + 1, isFamilyGreedyWith_iUnion (by positivity) fun α ↦ α.2.2⟩
  obtain ⟨m, _, hm⟩ := exists_tail_subset_iUnion_schreierFamily sys hunb hA₁ hA_card
  refine isGreedy_of_isFamilyGreedy_tail b m (h_iUnion.mono_family ?_)
  intro E hmin
  obtain ⟨α, hαA, hEα⟩ := hm E hmin
  exact Set.mem_iUnion.mpr ⟨⟨α, hαA⟩, hEα⟩

/-- Main Theorem 5.2 (`main.tex:412-422`) under Condition A (`ConditionA`), unconditionality
part: assuming `ConditionA`, any basis that is `S_α`-unconditional for all `α < ω₁` is
unconditional. -/
theorem isUnconditional_of_forall_schreier_of_conditionA (hA : ConditionA)
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hb : ∀ (sys : ApproxSystem) (α : Ordinal.{0}),
      α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α)) :
    b.IsUnconditional := by
  obtain ⟨sys, hunb⟩ := exists_approxSystem_not_isUniformlyBounded hA
  exact isUnconditional_of_forall_schreier_of_not_isUniformlyBounded sys hunb b (hb sys)

/-- Main Theorem 5.2 (`main.tex:412-422`) under Condition A (`ConditionA`), greediness part:
assuming `ConditionA`, any basis that is `S_α`-greedy for all `α < ω₁` is greedy. -/
theorem isGreedy_of_forall_schreier_of_conditionA (hA : ConditionA)
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hb : ∀ (sys : ApproxSystem) (α : Ordinal.{0}),
      α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α)) :
    b.IsGreedy := by
  obtain ⟨sys, hunb⟩ := exists_approxSystem_not_isUniformlyBounded hA
  exact isGreedy_of_forall_schreier_of_not_isUniformlyBounded sys hunb b (hb sys)

/-- Corollary of Main Theorem 5.2 (`main.tex:261`, `main.tex:412-422`) under the Continuum
Hypothesis (`Cardinal.ContinuumHypothesis`), unconditionality part. -/
theorem isUnconditional_of_forall_schreier_of_ch (hch : Cardinal.ContinuumHypothesis)
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hb : ∀ (sys : ApproxSystem) (α : Ordinal.{0}),
      α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α)) :
    b.IsUnconditional :=
  isUnconditional_of_forall_schreier_of_conditionA (conditionA_of_continuumHypothesis hch) b hb

/-- Corollary of Main Theorem 5.2 (`main.tex:261`, `main.tex:412-422`) under the Continuum
Hypothesis (`Cardinal.ContinuumHypothesis`), greediness part. -/
theorem isGreedy_of_forall_schreier_of_ch (hch : Cardinal.ContinuumHypothesis)
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hb : ∀ (sys : ApproxSystem) (α : Ordinal.{0}),
      α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α)) :
    b.IsGreedy :=
  isGreedy_of_forall_schreier_of_conditionA (conditionA_of_continuumHypothesis hch) b hb

/-- Uniform-system Main Theorem 5.2 (`main.tex:386-422`) under Condition A (`ConditionA`):
assuming `ConditionA`, there exists a single approximating system `sys` for which Question 1.4
holds positively (both unconditionality and greediness parts) uniformly across all normed spaces
and semi-normalized Markushevich bases. -/
theorem exists_approxSystem_question_of_conditionA.{u, v} (hA : ConditionA) :
    ∃ sys : ApproxSystem, QuestionUnconditionalFor.{u, v} sys ∧ QuestionGreedyFor.{u, v} sys := by
  obtain ⟨sys, hunb⟩ := exists_approxSystem_not_isUniformlyBounded hA
  exact ⟨sys,
    fun _ _ _ _ _ b hb ↦
      isUnconditional_of_forall_schreier_of_not_isUniformlyBounded sys hunb b hb,
    fun _ _ _ _ _ b hb ↦
      isGreedy_of_forall_schreier_of_not_isUniformlyBounded sys hunb b hb⟩

/-- Uniform-system corollary of Main Theorem 5.2 (`main.tex:261`, `main.tex:386-422`) under the
Continuum Hypothesis (`Cardinal.ContinuumHypothesis`): there exists a single approximating system
`sys` for which Question 1.4 holds positively for all normed spaces and bases. -/
theorem exists_approxSystem_question_of_ch.{u, v} (hch : Cardinal.ContinuumHypothesis) :
    ∃ sys : ApproxSystem, QuestionUnconditionalFor.{u, v} sys ∧ QuestionGreedyFor.{u, v} sys :=
  exists_approxSystem_question_of_conditionA.{u, v} (conditionA_of_continuumHypothesis hch)

/-! ### Section 6: Lemmas 6.5 (`anti_premain`) and 6.6 on $S_{\omega_1}$ -/

private lemma exists_gt_in_uncountable_Iio_omega1 {A : Set Ordinal.{0}}
    (hA_card : #A = Cardinal.aleph 1) {α : Ordinal.{0}} (hα : α < ω₁) :
    ∃ β ∈ A, α < β := by
  by_contra hno
  push Not at hno
  have hsub : A ⊆ Set.Iic α := fun β hβ ↦ hno β hβ
  have hle : #A ≤ #(Set.Iic α) := Cardinal.mk_le_mk_of_subset hsub
  have hlt : #(Set.Iic α) < Cardinal.aleph 1 := by
    have hIio : Set.Iic α = Set.Iio (Order.succ α) := by
      ext x
      simp only [Set.mem_Iic, Set.mem_Iio]
      exact Order.lt_succ_iff.symm
    rw [hIio, Ordinal.cardinalMk_Iio,
      show (Cardinal.aleph 1 : Cardinal.{1}) = Cardinal.lift.{1, 0} (Cardinal.aleph 1) by simp,
      Cardinal.lift_lt, Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
    have hα_card : α.card < Cardinal.aleph 1 := by
      rwa [← Cardinal.lt_ord, Cardinal.ord_aleph 1]
    exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hα_card
      (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one)
  rw [hA_card] at hle
  exact not_lt_of_ge hle hlt

/-- Lemma 6.5 (`\label{anti_premain}`, `main.tex:468-475`; also Lemma 1.6, `main.tex:264-266`),
unconditionality part: if `A ⊆ Iio ω₁` has cardinality `ℵ₁` and a basis `b` is
`S_{ω₁}`-unconditional, then `b` is `S_α`-unconditional for every `α < ω₁`. -/
theorem isFamilyUnconditional_schreierOmega1_imp (sys : ApproxSystem) {A : Set Ordinal.{0}}
    (hA₁ : A ⊆ Set.Iio ω₁) (hA_card : #A = Cardinal.aleph 1)
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hu : IsFamilyUnconditional b (schreierOmega1 sys A)) :
    ∀ α : Ordinal.{0}, α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α) := by
  intro α hα
  obtain ⟨β, hβA, hαβ⟩ := exists_gt_in_uncountable_Iio_omega1 hA_card hα
  have hu_β : IsFamilyUnconditional b (SchreierFamily sys β) :=
    hu.mono_family (fun E hE ↦ mem_schreierOmega1_iff.mpr ⟨β, hβA, hE⟩)
  exact isFamilyUnconditional_of_isAlmostSubset (isHereditaryFamily_schreierFamily sys α)
    (isAlmostSubset_schreierFamily sys β (hA₁ hβA) α hαβ) hu_β

/-- Lemma 6.5 (`\label{anti_premain}`, `main.tex:468-475`; also Lemma 1.6, `main.tex:264-266`),
greediness part: if `A ⊆ Iio ω₁` has cardinality `ℵ₁` and a basis `b` is `S_{ω₁}`-greedy,
then `b` is `S_α`-greedy for every `α < ω₁`. -/
theorem isFamilyGreedy_schreierOmega1_imp (sys : ApproxSystem) {A : Set Ordinal.{0}}
    (hA₁ : A ⊆ Set.Iio ω₁) (hA_card : #A = Cardinal.aleph 1)
    (b : GreedyBasis.MarkushevichBasis 𝕜 X)
    (hg : IsFamilyGreedy b (schreierOmega1 sys A)) :
    ∀ α : Ordinal.{0}, α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α) := by
  intro α hα
  obtain ⟨β, hβA, hαβ⟩ := exists_gt_in_uncountable_Iio_omega1 hA_card hα
  have hg_β : IsFamilyGreedy b (SchreierFamily sys β) :=
    hg.mono_family (fun E hE ↦ mem_schreierOmega1_iff.mpr ⟨β, hβA, hE⟩)
  exact isFamilyGreedy_of_isAlmostSubset (isHereditaryFamily_schreierFamily sys α)
    (isAlmostSubset_schreierFamily sys β (hA₁ hβA) α hαβ) hg_β

end MainTheorem

/-- Combined Section 6 summary (`main.tex:452-486`): when Condition A fails (`¬ ConditionA`),
there exist `A ⊆ Iio ω₁` with `#A = ℵ₁` and a monotone function `g : ℕ → ℕ` (Lemma 6.3) such
that `S_{ω₁} = schreierOmega1 sys A` (Definition 6.4) is hereditary, satisfies Lemma 6.5
(`anti_premain` / Lemma 1.6), and omits the finite interval `{n, ..., g(n) + 1}` for every
`n : ℕ` (Lemma 6.6 / Lemma 1.7). -/
theorem exists_schreierOmega1_without_intervals (sys : ApproxSystem) (hnotA : ¬ ConditionA) :
    ∃ (A : Set Ordinal.{0}) (g : ℕ → ℕ),
      A ⊆ Set.Iio ω₁ ∧ #A = Cardinal.aleph 1 ∧ Monotone g ∧
      IsHereditaryFamily (schreierOmega1 sys A) ∧
      (∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        (b : GreedyBasis.MarkushevichBasis 𝕜 X),
        IsFamilyUnconditional b (schreierOmega1 sys A) →
          ∀ α : Ordinal.{0}, α < ω₁ → IsFamilyUnconditional b (SchreierFamily sys α)) ∧
      (∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        (b : GreedyBasis.MarkushevichBasis 𝕜 X),
        IsFamilyGreedy b (schreierOmega1 sys A) →
          ∀ α : Ordinal.{0}, α < ω₁ → IsFamilyGreedy b (SchreierFamily sys α)) ∧
      (∀ n : ℕ, n ≤ g n + 1 ∧ Finset.Icc n (g n + 1) ∉ schreierOmega1 sys A) := by
  obtain ⟨A, g, hA₁, hA_card, hg_mono, hbnd⟩ := exists_uncountable_intervalBound_le sys hnotA
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h] at hA_card
    simp only [Cardinal.mk_eq_zero] at hA_card
    exact absurd hA_card.symm (ne_of_gt (Cardinal.aleph_pos 1))
  refine ⟨A, g, hA₁, hA_card, hg_mono, isHereditaryFamily_schreierOmega1 sys A,
    fun _ _ _ _ _ b hu ↦ isFamilyUnconditional_schreierOmega1_imp sys hA₁ hA_card b hu,
    fun _ _ _ _ _ b hg ↦ isFamilyGreedy_schreierOmega1_imp sys hA₁ hA_card b hg,
    fun n ↦ exists_Icc_notMem_schreierOmega1 sys hA₁ hAne hbnd n⟩

/-! ### Source erratum counterexample and intended-domain non-vacuity checks -/

/-- Counterexample witnessing the erratum in Lemma 3.1 (`\label{unb_F}`, `main.tex:339-345`):
at `0`-indexed `n = 0` (`1`-indexed `n = 1`), `sup_{α < ω₁} F(0, α) = ∞`, yet
`{0, 1} ∉ ⋃ α < ω₁, S_α`. -/
theorem erratum_unbF_zero_counterexample (sys : ApproxSystem) :
    (∀ M : ℕ, ∃ α ∈ Set.Iio ω₁, M ≤ treeRank sys 0 α) ∧
      ({0, 1} : Finset ℕ) ∉ ⋃ α ∈ Set.Iio ω₁, SchreierFamily sys α := by
  refine ⟨fun M ↦ ⟨(M : Ordinal.{0}), ?_, by simpa using le_treeRank_add_nat sys 0 M 0⟩,
    fun hmem ↦ ?_⟩
  · rw [Set.mem_Iio, ← Cardinal.ord_aleph 1, Cardinal.lt_ord, Ordinal.card_nat]
    exact Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one
  · obtain ⟨α, _, hmem_α⟩ := Set.mem_iUnion₂.mp hmem
    exact not_mem_schreierFamily_zero_one sys α hmem_α

/-- Intended-domain non-vacuity check 1: on classical Schreier space `GreedyBasis.SchreierSpace ℝ`,
the canonical basis is `1`-unconditional (hence `S_α`-unconditional for all `α < ω₁`), while
failing to be `1/2`-quasi-greedy. -/
theorem schreierSpace_isFamilyUnconditional_all (sys : ApproxSystem) (α : Ordinal.{0}) :
    IsFamilyUnconditional
      (GreedyBasis.NullSolidSeq.markushevichBasis ℝ GreedyBasis.schreierWeightFamily)
      (SchreierFamily sys α) := by
  have hu :
      (GreedyBasis.NullSolidSeq.markushevichBasis ℝ
        GreedyBasis.schreierWeightFamily).IsUnconditional := by
    rw [GreedyBasis.MarkushevichBasis.isUnconditional_iff]
    exact ⟨1, GreedyBasis.schreier_isUnconditionalWith_one ℝ⟩
  rw [← isFamilyUnconditional_univ_iff] at hu
  exact hu.mono_family (Set.subset_univ _)

/-- Intended-domain non-vacuity check 2: on `c₀(ℕ, ℝ)` (`ZeroAtInftyContinuousMap ℕ ℝ`), the
canonical unit vector basis is `1`-greedy (hence `S_α`-greedy for all `α < ω₁`). -/
theorem c0_isFamilyGreedy_all (sys : ApproxSystem) (α : Ordinal.{0}) :
    IsFamilyGreedy
      (ZeroAtInftyContinuousMap.markushevichBasis :
        GreedyBasis.MarkushevichBasis ℝ (ZeroAtInftyContinuousMap ℕ ℝ))
      (SchreierFamily sys α) := by
  have hg :
      (ZeroAtInftyContinuousMap.markushevichBasis :
        GreedyBasis.MarkushevichBasis ℝ (ZeroAtInftyContinuousMap ℕ ℝ)).IsGreedy := by
    rw [GreedyBasis.MarkushevichBasis.isGreedy_iff]
    exact ⟨1, ZeroAtInftyContinuousMap.markushevichBasis_isGreedyWith_one⟩
  obtain ⟨C, hC⟩ := (isGreedy_iff_forall_schreierAdd sys α _).mp hg
  rw [isFamilyGreedy_iff]
  exact ⟨C, by simpa using hC 0⟩

end Papers.arxiv_2510_02783
