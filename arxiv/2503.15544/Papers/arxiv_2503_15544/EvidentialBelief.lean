module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, "A Logic of Uncertain
   Interpretation", arXiv:2503.15544, https://arxiv.org/abs/2503.15544. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2503_15544.VariableValuation

/-!
# Conditional Probability and Evidentially Supported Belief

This module formalizes Section 3.1 and Section 3.2 of Adam Bjorndahl,
*"A Logic of Uncertain Interpretation"* (`arXiv:2503.15544`).

Given a probability measure `π : MeasureTheory.Measure X` on a discrete measurable state space `X`,
conditional probability is represented via Mathlib's `ProbabilityTheory.cond` (`π[|B]`) and its
real-valued evaluation `Measure.real`. For evidence `ψ : X → Set X` and an event `A : Set X`, the
evidentially supported belief `Bel^π_ψ(A)` is defined as
`π(⟦ψ ⇒ a⟧ | ⟦ψ⟧)` where `a` is the constant valuation with value `A`.

## Main definitions

- `Papers.arxiv_2503_15544.condProb`: real-valued conditional probability `π(A | B)`.
- `Papers.arxiv_2503_15544.Believes`: full belief `π(⟦p⟧) = 1`.
- `Papers.arxiv_2503_15544.BelievesGiven`: conditional belief `π(⟦p⟧ | ⟦q⟧) = 1`.
- `Papers.arxiv_2503_15544.evidentialBelief`: evidentially supported belief `Bel^π_ψ(A)`.

## Main results

- `Papers.arxiv_2503_15544.condProb_materialImp_eq`: conditionalizing on the material conditional
  yields ordinary conditional probability (`main.tex:328`).
- `Papers.arxiv_2503_15544.evidentialBelief_const_of_subset` and
  `Papers.arxiv_2503_15544.evidentialBelief_const_of_not_subset`: for constant evidence `E`,
  `Bel^π_E(A)` equals `1` if `E ⊆ A` and `0` otherwise (`main.tex:342-345`).
- `Papers.arxiv_2503_15544.evidentialBelief_le_condProb`,
  `Papers.arxiv_2503_15544.evidentialBelief_univ`,
  `Papers.arxiv_2503_15544.evidentialBelief_empty`,
  `Papers.arxiv_2503_15544.evidentialBelief_truthSet_of_isCoherent`,
  `Papers.arxiv_2503_15544.evidentialBelief_truthSet_eq_one_iff`,
  `Papers.arxiv_2503_15544.evidentialBelief_mono`,
  `Papers.arxiv_2503_15544.evidentialBelief_union_ge_add`, and
  `Papers.arxiv_2503_15544.proposition_evidentialBelief`: Proposition 3.1
  (`main.tex:350-362`). Parts (a), (c), (d), and the `X` and `∅` equalities of
  (b) hold for every `ψ`, whereas `Bel^π_ψ(⟦ψ⟧) = 1` in part (b) holds sharply when `ψ(x) ⊆ ⟦ψ⟧`
  for all `x ∈ ⟦ψ⟧` with `π {x} ≠ 0` (in particular whenever `IsCoherent ψ`), and fails without
  coherence (see `CoinFlipExample.lean`).
-/

public section

namespace Papers.arxiv_2503_15544

open Cslib.Logic.PL MeasureTheory ProbabilityTheory

section ConditionalProbability

variable {X : Type*} [MeasurableSpace X]

/-- Real-valued conditional probability `π(A | B)` computed via Mathlib's `ProbabilityTheory.cond`
(`main.tex:257`). -/
noncomputable def condProb (π : Measure X) (A B : Set X) : ℝ :=
  (π[|B]).real A

/-- Conditional probability equals the real-valued conditional measure `π[|B]`. -/
theorem condProb_eq_measureReal (π : Measure X) (A B : Set X) :
    condProb π A B = (π[|B]).real A := by
  rfl

/-- Conditional probability is nonnegative. -/
theorem condProb_nonneg (π : Measure X) (A B : Set X) : 0 ≤ condProb π A B :=
  measureReal_nonneg

/-- Conditional probability is at most `1` for any finite measure. -/
theorem condProb_le_one (π : Measure X) [IsFiniteMeasure π] (A B : Set X) :
    condProb π A B ≤ 1 := by
  unfold condProb
  by_cases hB : π B = 0
  · rw [cond_eq_zero_of_meas_eq_zero hB, measureReal_zero_apply]
    exact zero_le_one
  · have : IsProbabilityMeasure π[|B] := cond_isProbabilityMeasure hB
    exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

/-- Conditional probability of the empty set is `0`. -/
@[simp]
theorem condProb_empty (π : Measure X) (B : Set X) : condProb π ∅ B = 0 :=
  measureReal_empty

/-- Conditional probability of the whole state space is `1` whenever `π B ≠ 0`. -/
theorem condProb_univ (π : Measure X) [IsFiniteMeasure π] {B : Set X} (hB : π B ≠ 0) :
    condProb π Set.univ B = 1 := by
  have : IsProbabilityMeasure π[|B] := cond_isProbabilityMeasure hB
  exact probReal_univ

/-- Conditional probability of `B` given `B` is `1` whenever `π B ≠ 0`. -/
theorem condProb_self (π : Measure X) [IsFiniteMeasure π] {B : Set X} (hB : π B ≠ 0) :
    condProb π B B = 1 := by
  unfold condProb Measure.real
  rw [cond_apply_self hB (measure_ne_top π B), ENNReal.toReal_one]

/-- Monotonicity of conditional probability in the first argument. -/
@[gcongr]
theorem condProb_mono (π : Measure X) {A₁ A₂ B : Set X} (h : A₁ ⊆ A₂) :
    condProb π A₁ B ≤ condProb π A₂ B := by
  unfold condProb
  exact measureReal_mono h

/-- Explicit quotient formula `π(A | B) = π.real (B ∩ A) / π.real B` on a discrete measurable
space. -/
theorem condProb_eq_div [DiscreteMeasurableSpace X] (π : Measure X)
    (A B : Set X) : condProb π A B = π.real (B ∩ A) / π.real B := by
  unfold condProb Measure.real
  rw [cond_apply (MeasurableSet.of_discrete) π A, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

/-- Conditioning on the entire state space leaves a probability measure unchanged. -/
@[simp]
theorem condProb_univ_right (π : Measure X) [IsProbabilityMeasure π] (A : Set X) :
    condProb π A Set.univ = π.real A := by
  unfold condProb
  rw [cond_univ]

/-- Conditioning restricts the target event to the conditioning event. -/
theorem condProb_inter_right [DiscreteMeasurableSpace X] (π : Measure X) (A B : Set X) :
    condProb π (B ∩ A) B = condProb π A B := by
  unfold condProb Measure.real
  rw [cond_inter_self MeasurableSet.of_discrete A π]

/-- Adding the complement of the conditioning event does not change the conditional probability. -/
theorem condProb_compl_union_right [DiscreteMeasurableSpace X] (π : Measure X) (A B : Set X) :
    condProb π (Bᶜ ∪ A) B = condProb π A B := by
  rw [← condProb_inter_right π (Bᶜ ∪ A) B, ← condProb_inter_right π A B]
  have h : B ∩ (Bᶜ ∪ A) = B ∩ A := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [h]

/-- Conditionalizing on the material conditional `ψ → φ` given `ψ` equals the conditional
probability of `φ` given `ψ` (`main.tex:328`). -/
theorem condProb_materialImp_eq {Atom : Type*} [DiscreteMeasurableSpace X] (π : Measure X)
    (V : Atom → X → Set X) (ψ φ : Proposition Atom) :
    condProb π (truthSet (eval V (.imp ψ φ))) (truthSet (eval V ψ)) =
      condProb π (truthSet (eval V φ)) (truthSet (eval V ψ)) := by
  rw [truthSet_eval_imp]
  exact condProb_compl_union_right π (truthSet (eval V φ)) (truthSet (eval V ψ))

/-- An agent *believes* `p` under prior `π` if `π(⟦p⟧) = 1` (`main.tex:255`). -/
def Believes (π : Measure X) (p : X → Set X) : Prop :=
  π.real (truthSet p) = 1

/-- An agent *believes `p` given `q`* under prior `π` if `π(⟦p⟧ | ⟦q⟧) = 1` (`main.tex:262`). -/
def BelievesGiven (π : Measure X) (p q : X → Set X) : Prop :=
  condProb π (truthSet p) (truthSet q) = 1

end ConditionalProbability

section EvidentialBelief

variable {X : Type*} [MeasurableSpace X]

/-- Evidentially supported belief `Bel^π_ψ(A) = π(⟦ψ ⇒ a⟧ | ⟦ψ⟧)` where `a(x) ≡ A`
(`main.tex:330`). -/
noncomputable def evidentialBelief (π : Measure X) (ψ : X → Set X) (A : Set X) : ℝ :=
  condProb π (meaningEntails ψ (Function.const X A)) (truthSet ψ)

/-- Express `evidentialBelief` in terms of `condProb` and `meaningEntails` (`main.tex:330`). -/
theorem evidentialBelief_eq_condProb (π : Measure X) (ψ : X → Set X) (A : Set X) :
    evidentialBelief π ψ A = condProb π (meaningEntails ψ (Function.const X A)) (truthSet ψ) := by
  rfl

/-- Quotient formula `Bel^π_ψ(A) = π.real (⟦ψ⟧ ∩ ⟦ψ ⇒ a⟧) / π.real ⟦ψ⟧` on a discrete measurable
space (`main.tex:365`). -/
theorem evidentialBelief_eq_div [DiscreteMeasurableSpace X] (π : Measure X)
    (ψ : X → Set X) (A : Set X) :
    evidentialBelief π ψ A =
      π.real (truthSet ψ ∩ meaningEntails ψ (Function.const X A)) / π.real (truthSet ψ) :=
  condProb_eq_div π (meaningEntails ψ (Function.const X A)) (truthSet ψ)

/-- Formula-level characterization of `evidentialBelief`: if `a` evaluates constantly to `A`, then
`π(⟦ψ ⇒ a⟧ | ⟦ψ⟧) = Bel^π_ψ(A)` (`main.tex:330`). -/
theorem condProb_meaningEntails_eq_evidentialBelief {Atom : Type*} (π : Measure X)
    (V : Atom → X → Set X) (ψ a : Proposition Atom) {A : Set X}
    (ha : eval V a = Function.const X A) :
    condProb π (meaningEntails (eval V ψ) (eval V a)) (truthSet (eval V ψ)) =
      evidentialBelief π (eval V ψ) A := by
  rw [ha, evidentialBelief]

/-- `Bel^π_ψ(A)` is nonnegative. -/
theorem evidentialBelief_nonneg (π : Measure X) (ψ : X → Set X) (A : Set X) :
    0 ≤ evidentialBelief π ψ A :=
  condProb_nonneg π _ _

/-- `Bel^π_ψ(A)` is at most `1`. -/
theorem evidentialBelief_le_one (π : Measure X) [IsFiniteMeasure π] (ψ : X → Set X) (A : Set X) :
    evidentialBelief π ψ A ≤ 1 :=
  condProb_le_one π _ _

/-- For constant evidence `ψ(x) ≡ E` with `π(E) ≠ 0`, `Bel^π_E(A) = 1` whenever `E ⊆ A`
(`main.tex:342-345`). -/
theorem evidentialBelief_const_of_subset (π : Measure X) [IsFiniteMeasure π] {E A : Set X}
    (hE : π E ≠ 0) (hEA : E ⊆ A) :
    evidentialBelief π (Function.const X E) A = 1 := by
  unfold evidentialBelief
  rw [truthSet_const, meaningEntails_const_const_of_subset hEA]
  exact condProb_univ π hE

/-- For constant evidence `ψ(x) ≡ E`, `Bel^π_E(A) = 0` whenever `¬ E ⊆ A` (`main.tex:342-345`). -/
theorem evidentialBelief_const_of_not_subset (π : Measure X) {E A : Set X} (hEA : ¬ E ⊆ A) :
    evidentialBelief π (Function.const X E) A = 0 := by
  unfold evidentialBelief
  rw [truthSet_const, meaningEntails_const_const_of_not_subset hEA]
  exact condProb_empty π E

/-- **Proposition 3.1(a)** (`main.tex:354`): evidentially supported belief is
bounded above by conditional probability, `Bel^π_ψ(A) ≤ π(A | ⟦ψ⟧)`. -/
theorem evidentialBelief_le_condProb [DiscreteMeasurableSpace X] (π : Measure X)
    (ψ : X → Set X) (A : Set X) :
    evidentialBelief π ψ A ≤ condProb π A (truthSet ψ) := by
  unfold evidentialBelief
  rw [← condProb_inter_right π (meaningEntails ψ (Function.const X A)) (truthSet ψ)]
  refine condProb_mono π ?_
  intro x ⟨hxψ, hsub⟩
  rw [mem_truthSet_iff] at hxψ
  rw [mem_meaningEntails_iff] at hsub
  exact hsub hxψ

/-- **Proposition 3.1(b), first equality** (`main.tex:356`):
`Bel^π_ψ(X) = 1` whenever `π(⟦ψ⟧) ≠ 0`. -/
theorem evidentialBelief_univ (π : Measure X) [IsFiniteMeasure π] (ψ : X → Set X)
    (hψ : π (truthSet ψ) ≠ 0) : evidentialBelief π ψ Set.univ = 1 := by
  unfold evidentialBelief
  rw [meaningEntails_const_univ]
  exact condProb_univ π hψ

/-- **Proposition 3.1(b), third equality** (`main.tex:356`):
`Bel^π_ψ(∅) = 0`. -/
@[simp]
theorem evidentialBelief_empty [DiscreteMeasurableSpace X] (π : Measure X) (ψ : X → Set X) :
    evidentialBelief π ψ ∅ = 0 := by
  unfold evidentialBelief
  rw [← condProb_inter_right π (meaningEntails ψ (Function.const X ∅)) (truthSet ψ)]
  rw [(disjoint_truthSet_meaningEntails_empty ψ).inter_eq]
  exact condProb_empty π _

/-- **Proposition 3.1(b), second equality (repaired with coherence)** (`main.tex:356`): if `ψ`
is coherent and `π(⟦ψ⟧) ≠ 0`, then `Bel^π_ψ(⟦ψ⟧) = 1`.
Without coherence this equality fails in general (even when all atomic valuations are coherent
and `ψ = ¬p̄`); see `CoinFlipExample.lean`. -/
theorem evidentialBelief_truthSet_of_isCoherent (π : Measure X) [IsFiniteMeasure π]
    {ψ : X → Set X} (hψ : π (truthSet ψ) ≠ 0) (hcoh : IsCoherent ψ) :
    evidentialBelief π ψ (truthSet ψ) = 1 := by
  unfold evidentialBelief
  have huniv : meaningEntails ψ (Function.const X (truthSet ψ)) = Set.univ := by
    ext x
    simp only [mem_meaningEntails_iff, Function.const_apply, Set.mem_univ, iff_true]
    exact hcoh.subset_truthSet x
  rw [huniv]
  exact condProb_univ π hψ

/-- Sharp necessary and sufficient condition for `Bel^π_ψ(⟦ψ⟧) = 1` on a finite state space:
every world `x ∈ ⟦ψ⟧` of positive prior probability must satisfy `ψ(x) ⊆ ⟦ψ⟧`. -/
theorem evidentialBelief_truthSet_eq_one_iff [Finite X] [DiscreteMeasurableSpace X]
    (π : Measure X) [IsFiniteMeasure π] {ψ : X → Set X} (hψ : π (truthSet ψ) ≠ 0) :
    evidentialBelief π ψ (truthSet ψ) = 1 ↔
      ∀ x ∈ truthSet ψ, π {x} ≠ 0 → ψ x ⊆ truthSet ψ := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let μ := π[|truthSet ψ]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hψ
  let S := meaningEntails ψ (Function.const X (truthSet ψ))
  change μ.real S = 1 ↔ ∀ x ∈ truthSet ψ, π {x} ≠ 0 → ψ x ⊆ truthSet ψ
  have hcompl : μ.real S = 1 ↔ μ.real Sᶜ = 0 := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    constructor <;> intro h <;> linarith
  rw [hcompl, measureReal_eq_zero_iff (measure_ne_top μ Sᶜ)]
  have hsum : μ Sᶜ = ∑ x : X, if x ∈ Sᶜ then μ {x} else 0 := by
    let F : Finset X := Finset.univ.filter (· ∈ Sᶜ)
    have hfin : (Sᶜ : Set X) = ↑F := by
      ext x
      simp [F]
    calc
      μ Sᶜ = μ (↑F : Set X) := congrArg μ hfin
      _ = ∑ x ∈ F, μ {x} := by
        have hU : (↑F : Set X) = ⋃ x ∈ F, ({x} : Set X) := by
          ext x
          simp
        rw [hU, measure_biUnion_finset (by intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ MeasurableSet.of_discrete)]
      _ = ∑ x : X, if x ∈ Sᶜ then μ {x} else 0 := by
        simp [F, Finset.sum_filter]
  rw [hsum, Finset.sum_eq_zero_iff]
  constructor
  · intro h x hxψ hxπ
    by_contra hnot
    have hmem : x ∈ Sᶜ := by
      simpa [S, mem_meaningEntails_iff] using hnot
    have hzero : μ {x} = 0 := by
      have := h x (Finset.mem_univ x)
      simpa [hmem] using this
    have hμx : μ {x} = (π (truthSet ψ))⁻¹ * π {x} := by
      change π[{x} | truthSet ψ] = _
      rw [cond_apply MeasurableSet.of_discrete π {x}]
      have hinter : truthSet ψ ∩ {x} = {x} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxψ)
      rw [hinter]
    rw [hμx, mul_eq_zero] at hzero
    rcases hzero with hinv | hpx
    · exact ENNReal.inv_ne_zero.mpr (measure_ne_top π _) hinv
    · exact hxπ hpx
  · intro h x _
    by_cases hmem : x ∈ Sᶜ
    · simp only [hmem, ↓reduceIte]
      change π[{x} | truthSet ψ] = 0
      rw [cond_apply MeasurableSet.of_discrete π {x}]
      by_cases hxψ : x ∈ truthSet ψ
      · have hxπ : π {x} = 0 := by
          by_contra hne
          exact hmem ((mem_meaningEntails_iff _ _ x).mpr (h x hxψ hne))
        have hinter : truthSet ψ ∩ {x} = {x} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxψ)
        rw [hinter, hxπ, mul_zero]
      · have hinter : truthSet ψ ∩ {x} = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            not_and]
          rintro hy rfl
          exact hxψ hy
        rw [hinter, measure_empty, mul_zero]
    · simp [hmem]

/-- **Proposition 3.1(c)** (`main.tex:358`): `Bel^π_ψ` is monotone. -/
@[gcongr]
theorem evidentialBelief_mono (π : Measure X) (ψ : X → Set X)
    {A B : Set X} (hAB : A ⊆ B) :
    evidentialBelief π ψ A ≤ evidentialBelief π ψ B := by
  unfold evidentialBelief
  exact condProb_mono π (meaningEntails_mono_right ψ fun _ ↦ hAB)

/-- **Proposition 3.1(d)** (`main.tex:360`): `Bel^π_ψ` is superadditive on
disjoint events. -/
theorem evidentialBelief_union_ge_add [DiscreteMeasurableSpace X] (π : Measure X)
    (ψ : X → Set X) {A B : Set X} (hAB : Disjoint A B) :
    evidentialBelief π ψ A + evidentialBelief π ψ B ≤ evidentialBelief π ψ (A ∪ B) := by
  unfold evidentialBelief
  set SA := truthSet ψ ∩ meaningEntails ψ (Function.const X A)
  set SB := truthSet ψ ∩ meaningEntails ψ (Function.const X B)
  have hA : condProb π (meaningEntails ψ (Function.const X A)) (truthSet ψ) =
      condProb π SA (truthSet ψ) := (condProb_inter_right π _ _).symm
  have hB : condProb π (meaningEntails ψ (Function.const X B)) (truthSet ψ) =
      condProb π SB (truthSet ψ) := (condProb_inter_right π _ _).symm
  rw [hA, hB]
  have hdisj : Disjoint SA SB := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hxψ : x ∈ ψ x := (mem_truthSet_iff ψ x).mp hxA.1
    have hsubA : ψ x ⊆ A := (mem_meaningEntails_iff _ _ x).mp hxA.2
    have hsubB : ψ x ⊆ B := (mem_meaningEntails_iff _ _ x).mp hxB.2
    exact Set.disjoint_left.mp hAB (hsubA hxψ) (hsubB hxψ)
  have hsub : SA ∪ SB ⊆ meaningEntails ψ (Function.const X (A ∪ B)) := by
    intro x hx
    rw [mem_meaningEntails_iff]
    rcases hx with ⟨_, hsubA⟩ | ⟨_, hsubB⟩
    · exact ((mem_meaningEntails_iff _ _ x).mp hsubA).trans Set.subset_union_left
    · exact ((mem_meaningEntails_iff _ _ x).mp hsubB).trans Set.subset_union_right
  have hadd : condProb π (SA ∪ SB) (truthSet ψ) =
      condProb π SA (truthSet ψ) + condProb π SB (truthSet ψ) := by
    unfold condProb
    exact measureReal_union hdisj MeasurableSet.of_discrete
  rw [← hadd]
  exact condProb_mono π hsub

/-- **Proposition 3.1** (`main.tex:350-362`), bundled with the standing
condition `π(⟦ψ⟧) ≠ 0` and the coherence hypothesis `IsCoherent ψ` needed for
`Bel^π_ψ(⟦ψ⟧) = 1`. -/
theorem proposition_evidentialBelief [DiscreteMeasurableSpace X] (π : Measure X)
    [IsFiniteMeasure π] {ψ : X → Set X} (hψ : π (truthSet ψ) ≠ 0) (hcoh : IsCoherent ψ)
    (A B : Set X) :
    evidentialBelief π ψ A ≤ condProb π A (truthSet ψ) ∧
      (evidentialBelief π ψ Set.univ = 1 ∧ evidentialBelief π ψ (truthSet ψ) = 1 ∧
        evidentialBelief π ψ ∅ = 0) ∧
      (A ⊆ B → evidentialBelief π ψ A ≤ evidentialBelief π ψ B) ∧
      (Disjoint A B →
        evidentialBelief π ψ A + evidentialBelief π ψ B ≤ evidentialBelief π ψ (A ∪ B)) :=
  ⟨evidentialBelief_le_condProb π ψ A,
    ⟨evidentialBelief_univ π ψ hψ, evidentialBelief_truthSet_of_isCoherent π hψ hcoh,
      evidentialBelief_empty π ψ⟩,
    fun hAB ↦ evidentialBelief_mono π ψ hAB,
    fun hAB ↦ evidentialBelief_union_ge_add π ψ hAB⟩

end EvidentialBelief

end Papers.arxiv_2503_15544
