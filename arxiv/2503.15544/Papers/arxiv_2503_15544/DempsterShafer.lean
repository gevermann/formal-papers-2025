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

public import Papers.arxiv_2503_15544.EvidentialBelief
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Dempster–Shafer Belief Functions and Evidence Combination

This module formalizes Section 3.3 of Adam Bjorndahl, *"A Logic of Uncertain Interpretation"*
(`arXiv:2503.15544`).

On a finite state space `X`, a *mass function* `m : Set X → ℝ` assigns nonnegative weights summing
to `1` across all subsets of `X` with `m ∅ = 0`, inducing the Dempster–Shafer belief function
`Bel_m(A) = ∑_{B ⊆ A} m(B)`. Given a probability measure `π` on `X` and a variable valuation
`ψ : X → Set X` with `π(⟦ψ⟧) ≠ 0`, the pushforward conditional distribution
`m^π_ψ(A) = π(ψ⁻¹({A}) | ⟦ψ⟧)` is a mass function whose induced belief function coincides exactly
with the evidentially supported belief `Bel^π_ψ`.

Finally, we formalize both Dempster's rule of combination `m₁ ⊕ m₂` (`main.tex:425-426`) and the
pointwise conjunction rule `m^π_{ψ₁ ∧ ψ₂}` (`main.tex:429`), and verify that the two rules differ
in general.

## Main definitions

- `Papers.arxiv_2503_15544.MassFunction`: a Dempster–Shafer mass function on a finite type `X`.
- `Papers.arxiv_2503_15544.MassFunction.belief`: the belief function `Bel_m(A) = ∑_{B ⊆ A} m(B)`.
- `Papers.arxiv_2503_15544.inducedMassFun` and `Papers.arxiv_2503_15544.inducedMass`: the
  variable-valuation mass function `m^π_ψ(A) = π(ψ⁻¹({A}) | ⟦ψ⟧)` (`main.tex:389`).
- `Papers.arxiv_2503_15544.dempsterNormalizer`, `Papers.arxiv_2503_15544.dempsterNumerator`,
  `Papers.arxiv_2503_15544.dempsterCombineFun`, `Papers.arxiv_2503_15544.dempsterCombine`:
  Dempster's rule of combination `m₁ ⊕ m₂` (`main.tex:425-426`).
- `Papers.arxiv_2503_15544.pointwiseCombine`: pointwise evidence combination `m^π_{ψ₁ ∧ ψ₂}`
  (`main.tex:429`).

## Main results

- `Papers.arxiv_2503_15544.inducedMass` (Proposition 3.2, `main.tex:391-393`): `m^π_ψ` is a mass
  function whenever `π(⟦ψ⟧) ≠ 0`.
- `Papers.arxiv_2503_15544.proposition_belief_inducedMass_eq` (Proposition 3.3,
  `main.tex:405-407`): `Bel_{m^π_ψ} = Bel^π_ψ`.
- `Papers.arxiv_2503_15544.exists_pointwiseCombine_ne_dempsterCombine`: pointwise combination
  `m^π_{ψ₁ ∧ ψ₂}` differs in general from Dempster's rule `m^π_{ψ₁} ⊕ m^π_{ψ₂}`.
-/

public section

namespace Papers.arxiv_2503_15544

open Cslib.Logic.PL MeasureTheory ProbabilityTheory

section MassAndBelief

/-- A Dempster–Shafer *mass function* on a finite state space `X`: a function `m : Set X → ℝ` with
`m A ≥ 0`, `m ∅ = 0`, and `∑' A : Set X, m A = 1` (`main.tex:385`). -/
@[ext]
structure MassFunction (X : Type*) [Finite X] where
  /-- The underlying mass assignment on subsets of `X`. -/
  toFun : Set X → ℝ
  /-- Every subset has nonnegative mass. -/
  nonneg' : ∀ A : Set X, 0 ≤ toFun A
  /-- The empty set has zero mass. -/
  empty' : toFun ∅ = 0
  /-- The masses over all subsets of `X` sum to `1`. -/
  tsum_eq_one' : ∑' A : Set X, toFun A = 1

variable {X : Type*} [Finite X]

instance : FunLike (MassFunction X) (Set X) ℝ where
  coe m := m.toFun
  coe_injective m₁ m₂ h := by
    cases m₁
    cases m₂
    congr

namespace MassFunction

/-- Every subset has nonnegative mass. -/
theorem nonneg (m : MassFunction X) (A : Set X) : 0 ≤ m A :=
  m.nonneg' A

/-- The empty set has zero mass (`main.tex:385`). -/
@[simp]
theorem empty (m : MassFunction X) : m ∅ = 0 :=
  m.empty'

/-- The masses of all subsets sum to `1` (`main.tex:385`). -/
theorem tsum_eq_one (m : MassFunction X) : ∑' A : Set X, m A = 1 :=
  m.tsum_eq_one'

/-- On any `Fintype (Set X)` instance, the finite sum of masses equals `1`. -/
theorem sum_eq_one [Fintype (Set X)] (m : MassFunction X) : ∑ A : Set X, m A = 1 := by
  rw [← m.tsum_eq_one, tsum_fintype]

/-- Every subset has mass at most `1`. -/
theorem le_one (m : MassFunction X) (A : Set X) : m A ≤ 1 := by
  classical
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  rw [← m.sum_eq_one]
  exact Finset.single_le_sum (fun B _ ↦ m.nonneg B) (Finset.mem_univ A)

/-- Every subset mass lies in `[0, 1]` (`main.tex:385`). -/
theorem mem_Icc (m : MassFunction X) (A : Set X) : m A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨m.nonneg A, m.le_one A⟩

/-- The Dempster–Shafer *belief function* `Bel_m(A) = ∑_{B ⊆ A} m(B)` induced by a mass function
`m` (`main.tex:386`). -/
noncomputable def belief (m : MassFunction X) (A : Set X) : ℝ :=
  ∑' B : {B : Set X // B ⊆ A}, m B.1

/-- Express `m.belief A` as an indicator `tsum` over `Set X`. -/
theorem belief_eq_tsum_indicator (m : MassFunction X) (A : Set X) :
    m.belief A = ∑' B : Set X, (Set.Iic A).indicator m B := by
  unfold belief
  exact tsum_subtype (Set.Iic A) m

/-- Express `m.belief A` as a finite filtered sum over `Set X`. -/
theorem belief_eq_sum [Fintype (Set X)] (m : MassFunction X) (A : Set X)
    [DecidablePred (· ⊆ A)] :
    m.belief A = ∑ B ∈ Finset.univ.filter (· ⊆ A), m B := by
  rw [belief_eq_tsum_indicator, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hBA : B ⊆ A <;> simp [Set.indicator, Set.mem_Iic, hBA]

/-- Belief values are nonnegative. -/
theorem belief_nonneg (m : MassFunction X) (A : Set X) : 0 ≤ m.belief A :=
  tsum_nonneg fun B ↦ m.nonneg B.1

/-- Belief values are at most `1`. -/
theorem belief_le_one (m : MassFunction X) (A : Set X) : m.belief A ≤ 1 := by
  classical
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  rw [m.belief_eq_sum A, ← m.sum_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun B ↦ m.nonneg B

/-- Every belief value lies in `[0, 1]` (`main.tex:386`). -/
theorem belief_mem_Icc (m : MassFunction X) (A : Set X) : m.belief A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨m.belief_nonneg A, m.belief_le_one A⟩

/-- `Bel_m(∅) = 0`. -/
@[simp]
theorem belief_empty (m : MassFunction X) : m.belief ∅ = 0 := by
  classical
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  rw [m.belief_eq_sum ∅]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hBe : B = ∅ := Set.subset_empty_iff.mp (Finset.mem_filter.mp hB).2
  rw [hBe, m.empty]

/-- `Bel_m(X) = 1`. -/
@[simp]
theorem belief_univ (m : MassFunction X) : m.belief Set.univ = 1 := by
  classical
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  rw [m.belief_eq_sum Set.univ, ← m.sum_eq_one]
  congr 1
  ext B
  simp

/-- Belief functions are monotone. -/
@[gcongr]
theorem belief_mono (m : MassFunction X) {A B : Set X} (hAB : A ⊆ B) :
    m.belief A ≤ m.belief B := by
  classical
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  rw [m.belief_eq_sum A, m.belief_eq_sum B]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun C _ _ ↦ m.nonneg C
  intro C hC
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ C, (Finset.mem_filter.mp hC).2.trans hAB⟩

/-- Belief functions are superadditive on disjoint events. -/
theorem belief_union_ge_add (m : MassFunction X) {A B : Set X} (hAB : Disjoint A B) :
    m.belief A + m.belief B ≤ m.belief (A ∪ B) := by
  classical
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  rw [m.belief_eq_sum A, m.belief_eq_sum B, m.belief_eq_sum (A ∪ B)]
  let FA := (Finset.univ.filter (· ⊆ A)).erase ∅
  let FB := (Finset.univ.filter (· ⊆ B)).erase ∅
  have hmemA : (∅ : Set X) ∈ Finset.univ.filter (· ⊆ A) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.empty_subset A⟩
  have hmemB : (∅ : Set X) ∈ Finset.univ.filter (· ⊆ B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.empty_subset B⟩
  have hFA : ∑ C ∈ Finset.univ.filter (· ⊆ A), m C = ∑ C ∈ FA, m C := by
    rw [← Finset.add_sum_erase (Finset.univ.filter (· ⊆ A)) (fun C ↦ m C) hmemA, m.empty, zero_add]
  have hFB : ∑ C ∈ Finset.univ.filter (· ⊆ B), m C = ∑ C ∈ FB, m C := by
    rw [← Finset.add_sum_erase (Finset.univ.filter (· ⊆ B)) (fun C ↦ m C) hmemB, m.empty, zero_add]
  rw [hFA, hFB]
  have hdisj : Disjoint FA FB := by
    rw [Finset.disjoint_left]
    intro C hCA hCB
    have hCne : C ≠ ∅ := (Finset.mem_erase.mp hCA).1
    have hsubA : C ⊆ A := (Finset.mem_filter.mp (Finset.mem_erase.mp hCA).2).2
    have hsubB : C ⊆ B := (Finset.mem_filter.mp (Finset.mem_erase.mp hCB).2).2
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hCne
    exact Set.disjoint_left.mp hAB (hsubA hx) (hsubB hx)
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun C _ _ ↦ m.nonneg C
  intro C hC
  rcases Finset.mem_union.mp hC with hCA | hCB
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ C, (Finset.mem_filter.mp (Finset.mem_erase.mp hCA).2).2.trans
        Set.subset_union_left⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ C, (Finset.mem_filter.mp (Finset.mem_erase.mp hCB).2).2.trans
        Set.subset_union_right⟩

end MassFunction

end MassAndBelief

section InducedMass

variable {X : Type*} [MeasurableSpace X]

/-- The raw induced mass function `m^π_ψ(A) = π(ψ⁻¹({A}) | ⟦ψ⟧)` (`main.tex:389`). -/
noncomputable def inducedMassFun (π : Measure X) (ψ : X → Set X) (A : Set X) : ℝ :=
  condProb π (ψ ⁻¹' {A}) (truthSet ψ)

/-- `m^π_ψ(A)` is nonnegative. -/
theorem inducedMassFun_nonneg (π : Measure X) (ψ : X → Set X) (A : Set X) :
    0 ≤ inducedMassFun π ψ A :=
  condProb_nonneg π _ _

/-- `m^π_ψ(∅) = 0`, because `ψ(x) = ∅` implies `x ∉ ⟦ψ⟧` (`main.tex:396`). -/
@[simp]
theorem inducedMassFun_empty [DiscreteMeasurableSpace X] (π : Measure X) (ψ : X → Set X) :
    inducedMassFun π ψ ∅ = 0 := by
  unfold inducedMassFun
  rw [← condProb_inter_right π (ψ ⁻¹' {∅}) (truthSet ψ)]
  have hinter : truthSet ψ ∩ ψ ⁻¹' {∅} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_truthSet_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hψx
    rw [hψx] at hx
    exact hx
  rw [hinter]
  exact condProb_empty π _

section FiniteInducedMass

variable [Finite X]

/-- The fibers `{ψ⁻¹({A}) | A ⊆ X}` partition `X`, so `∑' A, m^π_ψ(A) = 1` whenever
`π(⟦ψ⟧) ≠ 0` (`main.tex:396-402`). -/
theorem inducedMassFun_tsum_eq_one [DiscreteMeasurableSpace X] (π : Measure X)
    [IsFiniteMeasure π] {ψ : X → Set X} (hψ : π (truthSet ψ) ≠ 0) :
    ∑' A : Set X, inducedMassFun π ψ A = 1 := by
  classical
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  let μ := π[|truthSet ψ]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hψ
  rw [tsum_fintype]
  have hdisj : Pairwise (Function.onFun Disjoint fun A : Set X ↦ ψ ⁻¹' {A}) := by
    intro A B hAB
    rw [Function.onFun, Set.disjoint_left]
    intro x hxA hxB
    exact hAB ((Set.mem_singleton_iff.mp hxA).symm.trans (Set.mem_singleton_iff.mp hxB))
  have hunion : (⋃ A : Set X, ψ ⁻¹' {A}) = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨ψ x, rfl⟩⟩
  have hadd := measureReal_iUnion_fintype (μ := μ) hdisj (fun _ ↦ MeasurableSet.of_discrete)
  have hfun : (fun A : Set X ↦ inducedMassFun π ψ A) = fun A : Set X ↦ μ.real (ψ ⁻¹' {A}) := by
    ext A
    exact condProb_eq_measureReal π (ψ ⁻¹' {A}) (truthSet ψ)
  rw [hfun, ← hadd, hunion, probReal_univ]

/-- **Proposition 3.2** (`main.tex:391-393`): for any finite probability space `(X, π)` and
variable valuation `ψ : X → Set X` with `π(⟦ψ⟧) ≠ 0`, `m^π_ψ` is a mass function. -/
noncomputable def inducedMass [DiscreteMeasurableSpace X] (π : Measure X) [IsFiniteMeasure π]
    (ψ : X → Set X) (hψ : π (truthSet ψ) ≠ 0) : MassFunction X where
  toFun := inducedMassFun π ψ
  nonneg' := inducedMassFun_nonneg π ψ
  empty' := inducedMassFun_empty π ψ
  tsum_eq_one' := inducedMassFun_tsum_eq_one π hψ

/-- Evaluation of `inducedMass π ψ hψ` at a subset `A`. -/
@[simp]
theorem inducedMass_apply [DiscreteMeasurableSpace X] (π : Measure X) [IsFiniteMeasure π]
    (ψ : X → Set X) (hψ : π (truthSet ψ) ≠ 0) (A : Set X) :
    inducedMass π ψ hψ A = condProb π (ψ ⁻¹' {A}) (truthSet ψ) := by
  rfl

/-- Pointwise form of **Proposition 3.3** (`main.tex:405-419`):
`Bel_{m^π_ψ}(A) = Bel^π_ψ(A)` for every `A ⊆ X`. -/
theorem belief_inducedMass_apply [DiscreteMeasurableSpace X] (π : Measure X) [IsFiniteMeasure π]
    (ψ : X → Set X) (hψ : π (truthSet ψ) ≠ 0) (A : Set X) :
    (inducedMass π ψ hψ).belief A = evidentialBelief π ψ A := by
  classical
  have : Fintype {B : Set X // B ⊆ A} := Fintype.ofFinite _
  let μ := π[|truthSet ψ]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hψ
  unfold MassFunction.belief
  rw [tsum_fintype]
  have hdisj :
      Pairwise (Function.onFun Disjoint fun B : {B : Set X // B ⊆ A} ↦ ψ ⁻¹' {B.1}) := by
    intro B₁ B₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (Subtype.ext ((Set.mem_singleton_iff.mp hx₁).symm.trans
      (Set.mem_singleton_iff.mp hx₂)))
  have hunion :
      (⋃ B : {B : Set X // B ⊆ A}, ψ ⁻¹' {B.1}) = meaningEntails ψ (Function.const X A) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, mem_meaningEntails_iff,
      Function.const_apply]
    exact ⟨fun ⟨B, hB⟩ ↦ hB ▸ B.2, fun hx ↦ ⟨⟨ψ x, hx⟩, rfl⟩⟩
  have hadd := measureReal_iUnion_fintype (μ := μ) hdisj (fun _ ↦ MeasurableSet.of_discrete)
  have hfun : (fun B : {B : Set X // B ⊆ A} ↦ inducedMass π ψ hψ B.1) =
      fun B : {B : Set X // B ⊆ A} ↦ μ.real (ψ ⁻¹' {B.1}) := by
    ext B
    rw [inducedMass_apply, condProb_eq_measureReal]
  rw [hfun, ← hadd, hunion, evidentialBelief_eq_condProb, condProb_eq_measureReal]

/-- **Proposition 3.3** (`main.tex:405-407`): the Dempster–Shafer belief function associated to
`m^π_ψ` coincides identically with the evidentially supported belief `Bel^π_ψ`. -/
theorem proposition_belief_inducedMass_eq [DiscreteMeasurableSpace X] (π : Measure X)
    [IsFiniteMeasure π] (ψ : X → Set X) (hψ : π (truthSet ψ) ≠ 0) :
    (inducedMass π ψ hψ).belief = evidentialBelief π ψ := by
  ext A
  exact belief_inducedMass_apply π ψ hψ A

end FiniteInducedMass

end InducedMass

section Combination

variable {X : Type*} [Finite X]

/-- The normalization denominator `∑_{B₁ ∩ B₂ ≠ ∅} m₁(B₁) · m₂(B₂)` in Dempster's rule of
combination (`main.tex:426`). -/
noncomputable def dempsterNormalizer (m₁ m₂ : MassFunction X) : ℝ :=
  ∑' p : {p : Set X × Set X // (p.1 ∩ p.2).Nonempty}, m₁ p.1.1 * m₂ p.1.2

/-- The unnormalized intersection mass `∑_{A₁ ∩ A₂ = A} m₁(A₁) · m₂(A₂)` in Dempster's rule of
combination (`main.tex:426`). -/
noncomputable def dempsterNumerator (m₁ m₂ : MassFunction X) (A : Set X) : ℝ :=
  ∑' p : {p : Set X × Set X // p.1 ∩ p.2 = A}, m₁ p.1.1 * m₂ p.1.2

/-- The raw value of Dempster's rule `(m₁ ⊕ m₂)(A)` (`main.tex:425-426`). -/
noncomputable def dempsterCombineFun (m₁ m₂ : MassFunction X) (A : Set X) : ℝ :=
  Set.indicator {B : Set X | B.Nonempty}
    (fun B ↦ dempsterNumerator m₁ m₂ B / dempsterNormalizer m₁ m₂) A

/-- `dempsterCombineFun` vanishes on the empty set (`main.tex:425`). -/
@[simp]
theorem dempsterCombineFun_empty (m₁ m₂ : MassFunction X) :
    dempsterCombineFun m₁ m₂ ∅ = 0 := by
  simp [dempsterCombineFun]

/-- Value of `dempsterCombineFun` on a nonempty event (`main.tex:426`). -/
theorem dempsterCombineFun_of_nonempty (m₁ m₂ : MassFunction X) {A : Set X} (hA : A.Nonempty) :
    dempsterCombineFun m₁ m₂ A = dempsterNumerator m₁ m₂ A / dempsterNormalizer m₁ m₂ := by
  simp [dempsterCombineFun, hA]

/-- The unnormalized intersection mass is nonnegative. -/
theorem dempsterNumerator_nonneg (m₁ m₂ : MassFunction X) (A : Set X) :
    0 ≤ dempsterNumerator m₁ m₂ A :=
  tsum_nonneg fun p ↦ mul_nonneg (m₁.nonneg p.1.1) (m₂.nonneg p.1.2)

/-- Summing `dempsterNumerator` over all nonempty subsets recovers `dempsterNormalizer`. -/
theorem tsum_dempsterNumerator_nonempty (m₁ m₂ : MassFunction X) :
    ∑' A : {A : Set X // A.Nonempty}, dempsterNumerator m₁ m₂ A.1 =
      dempsterNormalizer m₁ m₂ := by
  classical
  have : Fintype {A : Set X // A.Nonempty} := Fintype.ofFinite _
  have : ∀ A : {A : Set X // A.Nonempty}, Fintype {p : Set X × Set X // p.1 ∩ p.2 = A.1} :=
    fun _ ↦ Fintype.ofFinite _
  have : Fintype {p : Set X × Set X // (p.1 ∩ p.2).Nonempty} := Fintype.ofFinite _
  unfold dempsterNumerator dempsterNormalizer
  simp_rw [tsum_fintype]
  rw [← Fintype.sum_sigma (f := fun s :
    Σ A : {A : Set X // A.Nonempty}, {p : Set X × Set X // p.1 ∩ p.2 = A.1} ↦
      m₁ s.2.1.1 * m₂ s.2.1.2)]
  refine Fintype.sum_equiv
    { toFun := fun s ↦ ⟨s.2.1, s.2.2.symm ▸ s.1.2⟩
      invFun := fun p ↦ ⟨⟨p.1.1 ∩ p.1.2, p.2⟩, ⟨p.1, rfl⟩⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟨A, hA⟩, ⟨p, hp⟩⟩
        dsimp only at hp ⊢
        subst hp
        rfl
      right_inv := fun ⟨p, hp⟩ ↦ rfl }
    _ _ fun _ ↦ rfl

/-- **Dempster's rule of combination** `m₁ ⊕ m₂` (`main.tex:425-426`), producing a valid mass
function whenever `m₁` and `m₂` are not completely contradictory
(`0 < dempsterNormalizer m₁ m₂`). -/
noncomputable def dempsterCombine (m₁ m₂ : MassFunction X)
    (hpos : 0 < dempsterNormalizer m₁ m₂) : MassFunction X where
  toFun := dempsterCombineFun m₁ m₂
  nonneg' A := by
    by_cases hA : A.Nonempty
    · rw [dempsterCombineFun_of_nonempty m₁ m₂ hA]
      exact div_nonneg (dempsterNumerator_nonneg m₁ m₂ A) hpos.le
    · have hAe : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
      rw [hAe, dempsterCombineFun_empty]
  empty' := dempsterCombineFun_empty m₁ m₂
  tsum_eq_one' := by
    unfold dempsterCombineFun
    rw [← tsum_subtype {B : Set X | B.Nonempty}
      (fun B ↦ dempsterNumerator m₁ m₂ B / dempsterNormalizer m₁ m₂)]
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_right]
    change (∑' A : {A : Set X // A.Nonempty}, dempsterNumerator m₁ m₂ A.1) *
      (dempsterNormalizer m₁ m₂)⁻¹ = 1
    rw [tsum_dempsterNumerator_nonempty, mul_inv_cancel₀ hpos.ne']

/-- Evaluation of `dempsterCombine` on a nonempty event. -/
theorem dempsterCombine_of_nonempty (m₁ m₂ : MassFunction X)
    (hpos : 0 < dempsterNormalizer m₁ m₂) {A : Set X} (hA : A.Nonempty) :
    dempsterCombine m₁ m₂ hpos A = dempsterNumerator m₁ m₂ A / dempsterNormalizer m₁ m₂ :=
  dempsterCombineFun_of_nonempty m₁ m₂ hA

/-- Pointwise evidence combination `m^π_{ψ₁ ∧ ψ₂}` in the variable-valuation framework
(`main.tex:429`). -/
noncomputable def pointwiseCombine {Atom : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (π : Measure X) [IsFiniteMeasure π] (V : Atom → X → Set X) (ψ₁ ψ₂ : Proposition Atom)
    (hψ : π (truthSet (eval V (.and ψ₁ ψ₂))) ≠ 0) : MassFunction X :=
  inducedMass π (eval V (.and ψ₁ ψ₂)) hψ

/-- Pointwise combination `m^π_{ψ₁ ∧ ψ₂}` is genuinely distinct from Dempster's rule
`m^π_{ψ₁} ⊕ m^π_{ψ₂}` (`main.tex:423-429`): on a two-world uniform space with coherent atomic
valuations, `m^π_{ψ₁ ∧ ψ₂}(X) = 0` whereas `(m^π_{ψ₁} ⊕ m^π_{ψ₂})(X) = 1 / 3`. -/
theorem exists_pointwiseCombine_ne_dempsterCombine :
    ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π)
      (V : Bool → Bool → Set Bool)
      (h₁ : π (truthSet (eval V (.atom false))) ≠ 0)
      (h₂ : π (truthSet (eval V (.atom true))) ≠ 0)
      (h₁₂ : π (truthSet (eval V (.and (.atom false) (.atom true)))) ≠ 0)
      (hpos : 0 < dempsterNormalizer (inducedMass π (eval V (.atom false)) h₁)
        (inducedMass π (eval V (.atom true)) h₂)),
      (∀ q, IsCoherent (V q)) ∧
      pointwiseCombine π V (.atom false) (.atom true) h₁₂ ≠
        dempsterCombine (inducedMass π (eval V (.atom false)) h₁)
          (inducedMass π (eval V (.atom true)) h₂) hpos := by
  let π : Measure Bool := Measure.sum fun b : Bool ↦ ((2 : ENNReal)⁻¹) • Measure.dirac b
  have hπ_singleton_enn : ∀ b : Bool, π {b} = (2 : ENNReal)⁻¹ := by
    intro b
    change (Measure.sum fun b' : Bool ↦ ((2 : ENNReal)⁻¹) • Measure.dirac b') {b} = _
    rw [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
    cases b <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hπprob : IsProbabilityMeasure π := by
    constructor
    change (Measure.sum fun b' : Bool ↦ ((2 : ENNReal)⁻¹) • Measure.dirac b') Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two
  let V : Bool → Bool → Set Bool
    | false, false => {false}
    | false, true => Set.univ
    | true, false => Set.univ
    | true, true => {true}
  have hcoh : ∀ q, IsCoherent (V q) := by
    intro q
    rw [isCoherent_iff_subset_truthSet]
    intro x y hy
    rw [mem_truthSet_iff]
    cases q <;> cases x <;> cases y <;> simp_all [V]
  have ht₁ : truthSet (eval V (.atom false)) = Set.univ := by
    ext b
    cases b <;> simp [mem_truthSet_iff, eval_atom, V]
  have ht₂ : truthSet (eval V (.atom true)) = Set.univ := by
    ext b
    cases b <;> simp [mem_truthSet_iff, eval_atom, V]
  have ht₁₂ : truthSet (eval V (.and (.atom false) (.atom true))) = Set.univ := by
    rw [truthSet_eval_and, ht₁, ht₂, Set.univ_inter]
  have h₁ : π (truthSet (eval V (.atom false))) ≠ 0 := by
    rw [ht₁, measure_univ]
    exact one_ne_zero
  have h₂ : π (truthSet (eval V (.atom true))) ≠ 0 := by
    rw [ht₂, measure_univ]
    exact one_ne_zero
  have h₁₂ : π (truthSet (eval V (.and (.atom false) (.atom true)))) ≠ 0 := by
    rw [ht₁₂, measure_univ]
    exact one_ne_zero
  let m₁ := inducedMass π (eval V (.atom false)) h₁
  let m₂ := inducedMass π (eval V (.atom true)) h₂
  have hπ_singleton : ∀ b : Bool, π.real {b} = 1 / 2 := by
    intro b
    unfold Measure.real
    rw [hπ_singleton_enn b]
    simp [ENNReal.toReal_inv]
  have hcond_univ : ∀ s : Set Bool, condProb π s Set.univ = π.real s :=
    condProb_univ_right π
  have hm₁_univ : m₁ Set.univ = 1 / 2 := by
    rw [inducedMass_apply, ht₁, hcond_univ]
    have hpre : eval V (.atom false) ⁻¹' {Set.univ} = {true} := by
      ext b
      cases b
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_atom, V, Bool.false_eq_true,
          iff_false]
        intro heq
        have : true ∈ ({false} : Set Bool) := heq ▸ Set.mem_univ true
        simp at this
      · simp [eval_atom, V]
    rw [hpre, hπ_singleton true]
  have hm₂_univ : m₂ Set.univ = 1 / 2 := by
    rw [inducedMass_apply, ht₂, hcond_univ]
    have hpre : eval V (.atom true) ⁻¹' {Set.univ} = {false} := by
      ext b
      cases b
      · simp [eval_atom, V]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_atom, V, Bool.true_eq_false,
          iff_false]
        intro heq
        have : false ∈ ({true} : Set Bool) := heq ▸ Set.mem_univ false
        simp at this
    rw [hpre, hπ_singleton false]
  have hnum_pos : 0 < dempsterNumerator m₁ m₂ Set.univ := by
    classical
    have : Fintype {p : Set Bool × Set Bool // p.1 ∩ p.2 = Set.univ} := Fintype.ofFinite _
    unfold dempsterNumerator
    rw [tsum_fintype]
    let p₀ : {p : Set Bool × Set Bool // p.1 ∩ p.2 = Set.univ} :=
      ⟨(Set.univ, Set.univ), Set.univ_inter Set.univ⟩
    have hle : m₁ p₀.1.1 * m₂ p₀.1.2 ≤
        ∑ p : {p : Set Bool × Set Bool // p.1 ∩ p.2 = Set.univ}, m₁ p.1.1 * m₂ p.1.2 :=
      Finset.single_le_sum (fun p _ ↦ mul_nonneg (m₁.nonneg p.1.1) (m₂.nonneg p.1.2))
        (Finset.mem_univ p₀)
    have hp₀ : (0 : ℝ) < m₁ p₀.1.1 * m₂ p₀.1.2 := by
      change (0 : ℝ) < m₁ Set.univ * m₂ Set.univ
      rw [hm₁_univ, hm₂_univ]
      norm_num
    exact lt_of_lt_of_le hp₀ hle
  have hpos : 0 < dempsterNormalizer m₁ m₂ := by
    classical
    have : Fintype {A : Set Bool // A.Nonempty} := Fintype.ofFinite _
    rw [← tsum_dempsterNumerator_nonempty m₁ m₂, tsum_fintype]
    let A₀ : {A : Set Bool // A.Nonempty} := ⟨Set.univ, Set.univ_nonempty⟩
    exact lt_of_lt_of_le hnum_pos
      (Finset.single_le_sum (fun A _ ↦ dempsterNumerator_nonneg m₁ m₂ A.1) (Finset.mem_univ A₀))
  refine ⟨π, hπprob, V, h₁, h₂, h₁₂, hpos, hcoh, fun heq ↦ ?_⟩
  have heval := DFunLike.congr_fun heq Set.univ
  have hpw_zero : pointwiseCombine π V (.atom false) (.atom true) h₁₂ Set.univ = 0 := by
    unfold pointwiseCombine
    rw [inducedMass_apply, ht₁₂, hcond_univ]
    have hpre : eval V (.and (.atom false) (.atom true)) ⁻¹' {Set.univ} = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_and, eval_atom,
        Set.mem_empty_iff_false, iff_false]
      cases b
      · intro h
        simp only [V] at h
        have hmem : true ∈ ({false} : Set Bool) ∩ Set.univ := by
          rw [h]
          exact Set.mem_univ true
        simp at hmem
      · intro h
        simp only [V] at h
        have hmem : false ∈ Set.univ ∩ ({true} : Set Bool) := by
          rw [h]
          exact Set.mem_univ false
        simp at hmem
    rw [hpre, measureReal_empty]
  have hdc_pos : 0 < dempsterCombine m₁ m₂ hpos Set.univ := by
    rw [dempsterCombine_of_nonempty m₁ m₂ hpos Set.univ_nonempty]
    exact div_pos hnum_pos hpos
  rw [hpw_zero] at heval
  exact hdc_pos.ne heval

end Combination

end Papers.arxiv_2503_15544
