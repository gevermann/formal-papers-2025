module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Lluis Godo, Giuliano
   Rosella, "Conditionals Based on Selection Functions, Modal Operators and Probabilities",
   arXiv:2511.22377 (v1), https://arxiv.org/abs/2511.22377, DOI:
   https://doi.org/10.4204/EPTCS.437.14. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Capacity.BeliefFunction
public import PaperLib.Order.BooleanAlgebra.Atomic
public import PaperLib.Probability.Possibility.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Probabilities, Positive Probabilities, and Belief Functions on Finite Boolean Algebras

This module develops the probabilistic and Dempster–Shafer foundations on Boolean algebras used in
`arXiv:2511.22377v1` (Tommaso Flaminio, Lluis Godo, Giuliano Rosella, *Conditionals Based on
Selection Functions, Modal Operators and Probabilities*, EPTCS 437, 2025, pp. 128–139), proved in
standard Lean axioms:

1. **Finite-carrier and atomic `Finset` infrastructure**: `univFinset` and `iicFinset` over
   `[Finite A]` (avoiding extraneous `[Fintype A]` or `[DecidableEq A]` assumptions in theorem
   signatures), together with cardinality characterizations of `BooleanAlgebra.atomsBelow` (`0` iff
   `⊥`, `1` iff `IsAtom`).
2. **Boolean algebra probabilities (`MeasureTheory.IsBooleanProbMeasure`)**: canonical finitely
   additive normalized valuations `P : A → ℝ`, binary inclusion-exclusion equivalence, compatibility
   with `ProbabilityTheory.IsFinitelyAdditiveProb` on `Set Ω`, atomic sum decomposition
   `P a = ∑ α ∈ atomsBelow a, P α.1` (and unit atomic sum `isBooleanProbMeasure_sum_atoms_eq_one`),
   extensionality on atoms, and reconstruction from atomic weights (`probOfAtomWeights`).
3. **Positive Boolean probabilities (`IsPositiveBooleanProb`)**: Boolean probability measures
   (`MeasureTheory.IsBooleanProbMeasure`) assigning `0` exclusively to `⊥`, equivalence with
   strict positivity on atoms over finite Boolean algebras, strict monotonicity, and the canonical
   `uniformBooleanProb` witness on any nontrivial finite Boolean algebra.
4. **Dempster–Shafer mass distributions and belief functions (`IsMassDistribution`,
   `beliefOfMass`, `MeasureTheory.IsBeliefFunction`)**: mass distributions `m : A → ℝ` summing to
   `1`, induced belief functions `Bel(a) = ∑_{b ≤ a} m(b)`, exact join-additivity defect over
   `strictJoinLowerFinset`, binary superadditivity `Bel(a ⊔ b) ≥ Bel(a) + Bel(b) - Bel(a ⊓ b)`,
   full total monotonicity of all finite orders `n` (`beliefOfMass_inclusionExclusion_le`),
   exact equivalence `MeasureTheory.IsBeliefFunction (beliefOfMass m) ↔ m ⊥ = 0`, and
   characterization of additive belief functions
   `MeasureTheory.IsBooleanProbMeasure (beliefOfMass m) ↔ m ⊥ = 0 ∧ ∀ c, m c ≠ 0 → IsAtom c`,
   plus concrete witnesses for strict superadditivity and the unindexed-summand typographical slip
   in Eq. (3).

## Main declarations

- `Papers.arxiv_2511_22377.univFinset`, `Papers.arxiv_2511_22377.iicFinset`,
  `Papers.arxiv_2511_22377.strictJoinLowerFinset`: `Fintype`-free finite-carrier and order-ideal
  `Finset` constructors.
- `Papers.arxiv_2511_22377.isBooleanProbMeasure_iff_inclusion_exclusion`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_set_iff`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_eq_sum_atomsBelow`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_sum_atoms_eq_one`,
  `Papers.arxiv_2511_22377.probOfAtomWeights`: Boolean algebra probability API and atomic weight
  reconstruction for `MeasureTheory.IsBooleanProbMeasure`.
- `Papers.arxiv_2511_22377.IsPositiveBooleanProb`,
  `Papers.arxiv_2511_22377.isPositiveBooleanProb_iff_atom_pos`,
  `Papers.arxiv_2511_22377.uniformBooleanProb`,
  `Papers.arxiv_2511_22377.isPositiveBooleanProb_uniformBooleanProb`: positive probabilities and
  the uniform positive probability on a nontrivial finite Boolean algebra.
- `Papers.arxiv_2511_22377.IsMassDistribution`,
  `Papers.arxiv_2511_22377.beliefOfMass`,
  `Papers.arxiv_2511_22377.beliefOfMass_sup_sub_add_inf`,
  `Papers.arxiv_2511_22377.beliefOfMass_superadditive`,
  `Papers.arxiv_2511_22377.beliefOfMass_inclusionExclusion_le`,
  `Papers.arxiv_2511_22377.isBeliefFunction_beliefOfMass_iff`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_beliefOfMass_iff`: Dempster–Shafer mass
  distributions, total monotonicity of belief functions, canonical `MeasureTheory.IsBeliefFunction`
  bridge, and characterization of additive belief functions.

## Source correspondence

- `tark25.tex` (`arXiv:2511.22377v1`):
  - Section 1 & Section 2 (`tark25.tex` lines 149–162): finite Boolean algebra `A`, atom set
    `BooleanAlgebra.atomsBelow`, atom-count characterizations `card_atomsBelow_pos_iff` and
    `card_atomsBelow_eq_one_iff`.
  - Section 3 (`tark25.tex` lines 266–270, 285): `MeasureTheory.IsBooleanProbMeasure`,
    `IsPositiveBooleanProb`, `isBooleanProbMeasure_map_sup`,
    `isBooleanProbMeasure_iff_inclusion_exclusion`, `isBooleanProbMeasure_eq_sum_atomsBelow`,
    `isBooleanProbMeasure_sum_atoms_eq_one`, `probOfAtomWeights`, `uniformBooleanProb`.
  - Section 3, Eq. (3) and Eq. (4) (`tark25.tex:285–298`):
    `IsMassDistribution`, `beliefOfMass`, `beliefOfMass_superadditive`,
    `beliefOfMass_inclusionExclusion_le`, `isBeliefFunction_beliefOfMass_iff`,
    `beliefOfMass_sup_sub_add_inf`, `isBooleanProbMeasure_beliefOfMass_iff`.

## Formalization Notes

1. **Eq. (3) summand index (`tark25.tex:290`)**: The displayed formula prints
   `Bel(a) = ∑_{b ⊆ a} m(a)` (unindexed `m(a)` rather than `m(b)`), whereas Eq. (4)
   (`tark25.tex:296`) writes `Bel_a(b) = ∑_{c ⊆ b} m_a(c)`. `beliefOfMass` uses `m b`, while
   `unindexedLowerSum_singletonTrueMass_univ_ne_one` and `unindexedLowerSum_vacuousMass_univ_ne_one`
   witness the failure of the unindexed constant summand.
2. **Mass normalization `m(⊥) = 0` (`tark25.tex:288`)**: A normalized mass distribution satisfies
   `MeasureTheory.IsBeliefFunction (beliefOfMass m)` iff `m ⊥ = 0`
   (`isBeliefFunction_beliefOfMass_iff`).
-/

public section

namespace Papers.arxiv_2511_22377

/-! ### Finite-carrier, principal-ideal, and atomic `Finset` infrastructure -/

section FiniteFinsets

/-- The finite set of all elements of a finite type `A`, constructed without requiring a
`Fintype A` binder in theorem signatures. -/
noncomputable def univFinset (A : Type*) [Finite A] : Finset A :=
  (Set.univ : Set A).toFinite.toFinset

lemma univFinset_def (A : Type*) [Finite A] :
    univFinset A = (Set.univ : Set A).toFinite.toFinset := by rfl

@[simp] theorem mem_univFinset {A : Type*} [Finite A] (a : A) : a ∈ univFinset A := by
  simp [univFinset_def]

@[simp, grind =] theorem coe_univFinset (A : Type*) [Finite A] :
    (univFinset A : Set A) = Set.univ := by ext a; simp

@[simp] theorem card_univFinset (A : Type*) [Finite A] : (univFinset A).card = Nat.card A := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have heq : univFinset A = Finset.univ := by ext a; simp
  rw [heq, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The finite principal order ideal `{b : A | b ≤ a}` in a finite partially ordered set `A`. -/
noncomputable def iicFinset {A : Type*} [PartialOrder A] [Finite A] (a : A) : Finset A :=
  (Set.Iic a).toFinite.toFinset

lemma iicFinset_def {A : Type*} [PartialOrder A] [Finite A] (a : A) :
    iicFinset a = (Set.Iic a).toFinite.toFinset := by rfl

@[simp, grind =] theorem mem_iicFinset {A : Type*} [PartialOrder A] [Finite A] {a b : A} :
    b ∈ iicFinset a ↔ b ≤ a := by simp [iicFinset_def]

@[simp, grind =] theorem coe_iicFinset {A : Type*} [PartialOrder A] [Finite A] (a : A) :
    (iicFinset a : Set A) = Set.Iic a := by ext b; simp

@[simp] theorem iicFinset_subset_univFinset {A : Type*} [PartialOrder A] [Finite A] (a : A) :
    iicFinset a ⊆ univFinset A := fun b _ ↦ mem_univFinset b

@[simp, grind =] theorem iicFinset_subset_iicFinset_iff {A : Type*} [PartialOrder A] [Finite A]
    {a b : A} : iicFinset a ⊆ iicFinset b ↔ a ≤ b := by
  rw [Finset.subset_iff]
  refine ⟨fun h ↦ mem_iicFinset.mp (h (mem_iicFinset.mpr le_rfl)),
    fun hab c hc ↦ mem_iicFinset.mpr ((mem_iicFinset.mp hc).trans hab)⟩

/-- Monotonicity of `iicFinset` with respect to the underlying partial order. -/
theorem iicFinset_mono {A : Type*} [PartialOrder A] [Finite A] {a b : A} (hab : a ≤ b) :
    iicFinset a ⊆ iicFinset b := iicFinset_subset_iicFinset_iff.mpr hab

@[simp, grind =] theorem iicFinset_bot {A : Type*} [PartialOrder A] [OrderBot A] [Finite A] :
    iicFinset (⊥ : A) = {⊥} := by ext b; simp

@[simp, grind =] theorem iicFinset_top {A : Type*} [PartialOrder A] [OrderTop A] [Finite A] :
    iicFinset (⊤ : A) = univFinset A := by ext b; simp

@[simp, grind =] theorem iicFinset_inf {A : Type*} [SemilatticeInf A] [Finite A] [DecidableEq A]
    (a b : A) : iicFinset (a ⊓ b) = iicFinset a ∩ iicFinset b := by ext c; simp

/-- Every element lying below `a` or below `b` lies below `a ⊔ b`. -/
theorem iicFinset_union_subset_sup {A : Type*} [SemilatticeSup A] [Finite A] [DecidableEq A]
    (a b : A) : iicFinset a ∪ iicFinset b ⊆ iicFinset (a ⊔ b) := by
  intro c hc
  simp only [Finset.mem_union, mem_iicFinset] at hc ⊢
  exact hc.elim (fun h ↦ h.trans le_sup_left) (fun h ↦ h.trans le_sup_right)

/-- The finite set of elements lying below `a ⊔ b` that lie neither below `a` nor below `b`. -/
noncomputable def strictJoinLowerFinset {A : Type*} [SemilatticeSup A] [Finite A]
    (a b : A) : Finset A :=
  {c : A | c ≤ a ⊔ b ∧ ¬ c ≤ a ∧ ¬ c ≤ b}.toFinite.toFinset

lemma strictJoinLowerFinset_def {A : Type*} [SemilatticeSup A] [Finite A] (a b : A) :
    strictJoinLowerFinset a b =
      {c : A | c ≤ a ⊔ b ∧ ¬ c ≤ a ∧ ¬ c ≤ b}.toFinite.toFinset := by rfl

@[simp, grind =] theorem mem_strictJoinLowerFinset {A : Type*} [SemilatticeSup A] [Finite A]
    {a b c : A} : c ∈ strictJoinLowerFinset a b ↔ c ≤ a ⊔ b ∧ ¬ c ≤ a ∧ ¬ c ≤ b := by
  simp [strictJoinLowerFinset_def]

end FiniteFinsets

section FintypeBridges

/-- When `A` carries a `Fintype` structure, `univFinset A` coincides with `Finset.univ`. -/
theorem univFinset_eq_univ (A : Type*) [Fintype A] : univFinset A = Finset.univ := by ext a; simp

/-- Summing over `univFinset A` agrees with the standard `Fintype` sum `∑ a : A, f a`. -/
theorem sum_univFinset_eq {A M : Type*} [Fintype A] [AddCommMonoid M] (f : A → M) :
    ∑ a ∈ univFinset A, f a = ∑ a : A, f a := by rw [univFinset_eq_univ]

end FintypeBridges

section AtomCardHelpers

variable {A : Type*} [BooleanAlgebra A] [Finite A]

private theorem atomsBelow_coe_atom' (α : {α : A // IsAtom α}) :
    BooleanAlgebra.atomsBelow α.1 = {α} := by
  simpa using BooleanAlgebra.atomsBelow_sup_coe ({α} : Finset {α : A // IsAtom α})

private theorem card_atomsBelow_eq_zero_iff' {a : A} :
    (BooleanAlgebra.atomsBelow a).card = 0 ↔ a = ⊥ := by
  rw [Finset.card_eq_zero, ← BooleanAlgebra.atomsBelow_bot (B := A), BooleanAlgebra.atomsBelow_inj]

/-- In a finite Boolean algebra, an element has strictly positive atom count iff it is nonzero. -/
@[grind =] theorem card_atomsBelow_pos_iff {a : A} :
    0 < (BooleanAlgebra.atomsBelow a).card ↔ a ≠ ⊥ := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, card_atomsBelow_eq_zero_iff']

/-- In a finite Boolean algebra, an element has at least one atom below it iff it is nonzero. -/
@[simp, grind =] theorem nonempty_atomsBelow_iff {a : A} :
    (BooleanAlgebra.atomsBelow a).Nonempty ↔ a ≠ ⊥ := by
  rw [← Finset.card_pos, card_atomsBelow_pos_iff]

@[simp, grind =] theorem card_atomsBelow_eq_one_iff {a : A} :
    (BooleanAlgebra.atomsBelow a).card = 1 ↔ IsAtom a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨α, hα⟩ := Finset.card_eq_one.mp h
    have heq : a = α.1 := by rw [← BooleanAlgebra.sup_atomsBelow a, hα, Finset.sup_singleton]
    exact heq ▸ α.2
  · rw [atomsBelow_coe_atom' ⟨a, ha⟩, Finset.card_singleton]

/-- Every nontrivial finite Boolean algebra has strictly positive total atom count. -/
theorem card_atomsBelow_top_pos (B : Type*) [BooleanAlgebra B] [Finite B] [Nontrivial B] :
    0 < (BooleanAlgebra.atomsBelow (⊤ : B)).card :=
  card_atomsBelow_pos_iff.mpr top_ne_bot

end AtomCardHelpers

/-! ### Boolean algebra probabilities and atomic weight reconstruction -/

section BooleanProb

variable {A : Type*} [BooleanAlgebra A]

/-- Any Boolean algebra admitting a probability measure is nontrivial (`⊥ ≠ ⊤`). -/
theorem isBooleanProbMeasure_nontrivial {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) : Nontrivial A := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have h01 : (0 : ℝ) = 1 := by rw [← hP.map_bot, h, hP.map_top]
  exact zero_ne_one h01

/-- Inclusion-exclusion formula `P (a ⊔ b) = P a + P b - P (a ⊓ b)`. -/
theorem isBooleanProbMeasure_map_sup {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    P (a ⊔ b) = P a + P b - P (a ⊓ b) := by
  linarith [hP.isFinitelyAdditive.sup_add_inf a b]

/-- Equivalence between `MeasureTheory.IsBooleanProbMeasure` and the general binary
inclusion-exclusion identity `P (a ⊔ b) = P a + P b - P (a ⊓ b)`. -/
theorem isBooleanProbMeasure_iff_inclusion_exclusion {P : A → ℝ} :
    MeasureTheory.IsBooleanProbMeasure P ↔
      P ⊥ = 0 ∧ P ⊤ = 1 ∧ (∀ a : A, 0 ≤ P a) ∧
        ∀ a b : A, P (a ⊔ b) = P a + P b - P (a ⊓ b) := by
  refine ⟨fun hP ↦ ⟨hP.map_bot, hP.map_top, hP.nonneg, isBooleanProbMeasure_map_sup hP⟩,
    fun ⟨hbot, htop, hnn, hsup⟩ ↦ ?_⟩
  rw [MeasureTheory.isBooleanProbMeasure_iff, MeasureTheory.isFinitelyAdditive_iff]
  refine ⟨hnn, htop, hbot, fun a b hab ↦ ?_⟩
  rw [hsup a b, hab.eq_bot, hbot, sub_zero]

/-- Pullback of a Boolean probability measure along an order isomorphism of Boolean algebras. -/
theorem isBooleanProbMeasure_comp_orderIso {B : Type*} [BooleanAlgebra B] {P : B → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (e : A ≃o B) :
    MeasureTheory.IsBooleanProbMeasure (fun a ↦ P (e a)) := by
  rw [MeasureTheory.isBooleanProbMeasure_iff, MeasureTheory.isFinitelyAdditive_iff]
  refine ⟨fun a ↦ hP.nonneg (e a), ?_, ?_, fun a b hab ↦ ?_⟩
  · rw [OrderIso.map_top, hP.map_top]
  · rw [OrderIso.map_bot, hP.map_bot]
  · have hdisj : Disjoint (e a) (e b) := by
      rw [disjoint_iff, ← OrderIso.map_inf, hab.eq_bot, OrderIso.map_bot]
    rw [OrderIso.map_sup, hP.isFinitelyAdditive.map_sup_disjoint hdisj]

end BooleanProb

section SetBridge

/-- On a power-set Boolean algebra `Set Ω`, `MeasureTheory.IsBooleanProbMeasure` is equivalent to
`ProbabilityTheory.IsFinitelyAdditiveProb`. -/
theorem isBooleanProbMeasure_set_iff {Ω : Type*} (P : Set Ω → ℝ) :
    MeasureTheory.IsBooleanProbMeasure P ↔ ProbabilityTheory.IsFinitelyAdditiveProb P := by
  simp only [MeasureTheory.isBooleanProbMeasure_iff, MeasureTheory.isFinitelyAdditive_iff,
    ProbabilityTheory.isFinitelyAdditiveProb_iff]
  exact ⟨fun ⟨hnn, htop, hbot, hdisj⟩ ↦ ⟨hbot, htop, hnn, fun _ _ hAB ↦ hdisj hAB⟩,
    fun ⟨hbot, htop, hnn, hdisj⟩ ↦ ⟨hnn, htop, hbot, fun a b hab ↦ hdisj a b hab⟩⟩

end SetBridge

section FiniteAtomProb

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- On a finite Boolean algebra, every probability `P a` decomposes as the sum of atomic
probabilities `∑ α ∈ BooleanAlgebra.atomsBelow a, P α.1`. -/
theorem isBooleanProbMeasure_eq_sum_atomsBelow {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    P a = ∑ α ∈ BooleanAlgebra.atomsBelow a, P α.1 := by
  conv_lhs => rw [← BooleanAlgebra.sup_atomsBelow a]
  exact hP.isFinitelyAdditive.sup_eq_sum_of_pairwiseDisjoint
    fun α _ β _ hne ↦ BooleanAlgebra.pairwise_disjoint_atom hne

/-- On a finite Boolean algebra, the atomic probabilities of a Boolean probability measure sum to
`1`. -/
theorem isBooleanProbMeasure_sum_atoms_eq_one {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) :
    ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A), P α.1 = 1 := by
  rw [← isBooleanProbMeasure_eq_sum_atomsBelow hP ⊤, hP.map_top]

/-- Two Boolean probability measures on a finite Boolean algebra that agree on all atoms are
equal. -/
theorem isBooleanProbMeasure_ext_atoms {P Q : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (hQ : MeasureTheory.IsBooleanProbMeasure Q)
    (h : ∀ α : {α : A // IsAtom α}, P α.1 = Q α.1) : P = Q := by
  ext a
  rw [isBooleanProbMeasure_eq_sum_atomsBelow hP a, isBooleanProbMeasure_eq_sum_atomsBelow hQ a]
  exact Finset.sum_congr rfl fun α _ ↦ h α

/-- Reconstructs a real-valued valuation on a finite Boolean algebra `A` by summing an atomic
weight function `w : {α : A // IsAtom α} → ℝ` over `BooleanAlgebra.atomsBelow a`. -/
noncomputable def probOfAtomWeights (w : {α : A // IsAtom α} → ℝ) (a : A) : ℝ :=
  ∑ α ∈ BooleanAlgebra.atomsBelow a, w α

lemma probOfAtomWeights_def (w : {α : A // IsAtom α} → ℝ) (a : A) :
    probOfAtomWeights w a = ∑ α ∈ BooleanAlgebra.atomsBelow a, w α := by rfl

@[simp, grind =] theorem probOfAtomWeights_bot (w : {α : A // IsAtom α} → ℝ) :
    probOfAtomWeights w (⊥ : A) = 0 := by simp [probOfAtomWeights_def]

/-- Evaluating `probOfAtomWeights w` at `⊤` yields the total atomic weight sum. -/
theorem probOfAtomWeights_top (w : {α : A // IsAtom α} → ℝ) :
    probOfAtomWeights w (⊤ : A) = ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A), w α := by rfl

@[simp, grind =] theorem probOfAtomWeights_atom (w : {α : A // IsAtom α} → ℝ)
    (α : {α : A // IsAtom α}) : probOfAtomWeights w α.1 = w α := by
  rw [probOfAtomWeights_def, atomsBelow_coe_atom', Finset.sum_singleton]

/-- Disjoint binary join additivity of `probOfAtomWeights w` for any weight function `w`. -/
theorem probOfAtomWeights_sup_disjoint (w : {α : A // IsAtom α} → ℝ) {a b : A}
    (hab : Disjoint a b) :
    probOfAtomWeights w (a ⊔ b) = probOfAtomWeights w a + probOfAtomWeights w b := by
  classical
  have hdisj : Disjoint (BooleanAlgebra.atomsBelow a) (BooleanAlgebra.atomsBelow b) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← BooleanAlgebra.atomsBelow_inf, hab.eq_bot,
      BooleanAlgebra.atomsBelow_bot]
  rw [probOfAtomWeights_def, BooleanAlgebra.atomsBelow_sup, Finset.sum_union hdisj,
    ← probOfAtomWeights_def, ← probOfAtomWeights_def]

/-- Any nonnegative atomic weight distribution summing to `1` induces a Boolean probability
measure via `probOfAtomWeights`. -/
theorem isBooleanProbMeasure_probOfAtomWeights {w : {α : A // IsAtom α} → ℝ}
    (hw_nonneg : ∀ α, 0 ≤ w α) (hw_sum : ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A), w α = 1) :
    MeasureTheory.IsBooleanProbMeasure (probOfAtomWeights w) := by
  rw [MeasureTheory.isBooleanProbMeasure_iff, MeasureTheory.isFinitelyAdditive_iff]
  exact ⟨fun _ ↦ Finset.sum_nonneg fun α _ ↦ hw_nonneg α, hw_sum,
    probOfAtomWeights_bot w, fun _ _ hab ↦ probOfAtomWeights_sup_disjoint w hab⟩

/-- Every Boolean probability measure on a finite Boolean algebra is recovered from its restriction
to atoms via `probOfAtomWeights`. -/
theorem isBooleanProbMeasure_probOfAtomWeights_eq {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) :
    probOfAtomWeights (fun α : {α : A // IsAtom α} ↦ P α.1) = P := by
  ext a; exact (isBooleanProbMeasure_eq_sum_atomsBelow hP a).symm

end FiniteAtomProb

/-! ### Positive Boolean probabilities and the uniform positive probability -/

section PositiveBooleanProb

variable {A : Type*} [BooleanAlgebra A]

/-- A positive probability function `P : A → ℝ` on a Boolean algebra `A`: a Boolean probability
measure that assigns strictly positive probability to every nonzero event (`a ≠ ⊥ → 0 < P a`),
i.e., assigns `0` exclusively to the impossible event `⊥`. -/
def IsPositiveBooleanProb (P : A → ℝ) : Prop :=
  MeasureTheory.IsBooleanProbMeasure P ∧ ∀ a : A, a ≠ ⊥ → 0 < P a

lemma isPositiveBooleanProb_def (P : A → ℝ) :
    IsPositiveBooleanProb P =
      (MeasureTheory.IsBooleanProbMeasure P ∧ ∀ a : A, a ≠ ⊥ → 0 < P a) := by rfl

@[grind =] theorem isPositiveBooleanProb_iff {P : A → ℝ} :
    IsPositiveBooleanProb P ↔
      MeasureTheory.IsBooleanProbMeasure P ∧ ∀ a : A, a ≠ ⊥ → 0 < P a := by rfl

/-- Constructor for `IsPositiveBooleanProb`. -/
theorem IsPositiveBooleanProb.mk {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P)
    (hpos : ∀ a : A, a ≠ ⊥ → 0 < P a) : IsPositiveBooleanProb P := ⟨hP, hpos⟩

/-- Underlying `MeasureTheory.IsBooleanProbMeasure` of a positive Boolean probability. -/
theorem IsPositiveBooleanProb.isBooleanProbMeasure {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    MeasureTheory.IsBooleanProbMeasure P := hP.1

/-- Every nonzero event has strictly positive probability under `IsPositiveBooleanProb`. -/
theorem IsPositiveBooleanProb.pos_of_ne_bot {P : A → ℝ} (hP : IsPositiveBooleanProb P) {a : A}
    (ha : a ≠ ⊥) : 0 < P a := hP.2 a ha

/-- Under a positive Boolean probability, `0 < P a` holds iff `a ≠ ⊥`. -/
theorem IsPositiveBooleanProb.pos_iff_ne_bot {P : A → ℝ} (hP : IsPositiveBooleanProb P) (a : A) :
    0 < P a ↔ a ≠ ⊥ :=
  ⟨fun h ha ↦ by rw [ha, hP.isBooleanProbMeasure.map_bot] at h; exact lt_irrefl 0 h,
    hP.pos_of_ne_bot⟩

/-- Under a positive Boolean probability, `P a = 0` holds iff `a = ⊥`. -/
theorem IsPositiveBooleanProb.eq_bot_iff_eq_zero {P : A → ℝ} (hP : IsPositiveBooleanProb P)
    (a : A) : P a = 0 ↔ a = ⊥ := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha ▸ hP.isBooleanProbMeasure.map_bot⟩
  by_contra ha; exact (hP.pos_of_ne_bot ha).ne' h

/-- Characterization of positive Boolean probabilities as Boolean probability measures assigning `0`
only to `⊥`. -/
theorem isPositiveBooleanProb_iff_eq_zero_iff_eq_bot {P : A → ℝ} :
    IsPositiveBooleanProb P ↔
      MeasureTheory.IsBooleanProbMeasure P ∧ ∀ a : A, P a = 0 ↔ a = ⊥ := by
  refine ⟨fun hP ↦ ⟨hP.isBooleanProbMeasure, hP.eq_bot_iff_eq_zero⟩,
    fun ⟨hP, hz⟩ ↦ ⟨hP, fun a ha ↦ ?_⟩⟩
  exact lt_of_le_of_ne (hP.nonneg a) (Ne.symm (mt (hz a).mp ha))

/-- Strict monotonicity of a positive Boolean probability: `a < b → P a < P b`. -/
theorem IsPositiveBooleanProb.strictMono {P : A → ℝ} (hP : IsPositiveBooleanProb P) {a b : A}
    (hab : a < b) : P a < P b := by
  have hsdiff_ne : b \ a ≠ ⊥ := by rw [Ne, sdiff_eq_bot_iff]; exact hab.not_ge
  have hadd : P a + P (b \ a) = P b :=
    (hP.isBooleanProbMeasure.isFinitelyAdditive.map_sup_disjoint
      disjoint_sdiff_self_right).symm.trans (congrArg P (sup_sdiff_cancel_right hab.le))
  linarith [hP.pos_of_ne_bot hsdiff_ne]

/-- Under a positive Boolean probability, `P a = 1` holds iff `a = ⊤`. -/
theorem IsPositiveBooleanProb.eq_top_iff_eq_one {P : A → ℝ} (hP : IsPositiveBooleanProb P)
    (a : A) : P a = 1 ↔ a = ⊤ := by
  have hcompl := hP.isBooleanProbMeasure.add_compl_eq_one a
  have hzero : P a = 1 ↔ P aᶜ = 0 := by constructor <;> intro h <;> linarith
  rw [hzero, hP.eq_bot_iff_eq_zero, compl_eq_bot]

/-- Every atom has strictly positive probability under `IsPositiveBooleanProb`. -/
theorem IsPositiveBooleanProb.atom_pos {P : A → ℝ} (hP : IsPositiveBooleanProb P)
    (α : {α : A // IsAtom α}) : 0 < P α.1 := hP.pos_of_ne_bot α.2.ne_bot

end PositiveBooleanProb

section FinitePositiveBooleanProb

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- On a finite Boolean algebra, a Boolean probability measure is positive iff it assigns strictly
positive probability to every atom. -/
theorem isPositiveBooleanProb_iff_atom_pos {P : A → ℝ} :
    IsPositiveBooleanProb P ↔
      MeasureTheory.IsBooleanProbMeasure P ∧ ∀ α : {α : A // IsAtom α}, 0 < P α.1 := by
  refine ⟨fun hP ↦ ⟨hP.isBooleanProbMeasure, hP.atom_pos⟩, fun ⟨hP, hatom⟩ ↦ ⟨hP, fun a ha ↦ ?_⟩⟩
  obtain ⟨α, hα⟩ := nonempty_atomsBelow_iff.mpr ha
  rw [isBooleanProbMeasure_eq_sum_atomsBelow hP a]
  exact lt_of_lt_of_le (hatom α) (Finset.single_le_sum (fun β _ ↦ hP.nonneg β.1) hα)

/-- Strictly positive atomic weights summing to `1` induce a positive Boolean probability via
`probOfAtomWeights`. -/
theorem isPositiveBooleanProb_probOfAtomWeights {w : {α : A // IsAtom α} → ℝ}
    (hw_pos : ∀ α, 0 < w α) (hw_sum : ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A), w α = 1) :
    IsPositiveBooleanProb (probOfAtomWeights w) :=
  isPositiveBooleanProb_iff_atom_pos.mpr
    ⟨isBooleanProbMeasure_probOfAtomWeights (fun α ↦ (hw_pos α).le) hw_sum,
      fun α ↦ by rw [probOfAtomWeights_atom]; exact hw_pos α⟩

/-- The uniform probability valuation on a finite Boolean algebra `B`, defined as the fraction
`|At(a)| / |At(⊤)|` of atoms lying below `a`. On any nontrivial finite Boolean algebra,
`|At(⊤)| > 0` and this defines a positive Boolean probability. -/
noncomputable def uniformBooleanProb (B : Type*) [BooleanAlgebra B] [Finite B] (a : B) : ℝ :=
  ((BooleanAlgebra.atomsBelow a).card : ℝ) / ((BooleanAlgebra.atomsBelow (⊤ : B)).card : ℝ)

lemma uniformBooleanProb_def (B : Type*) [BooleanAlgebra B] [Finite B] (a : B) :
    uniformBooleanProb B a =
      ((BooleanAlgebra.atomsBelow a).card : ℝ) /
        ((BooleanAlgebra.atomsBelow (⊤ : B)).card : ℝ) := by rfl

@[simp, grind =] theorem uniformBooleanProb_bot (B : Type*) [BooleanAlgebra B] [Finite B] :
    uniformBooleanProb B ⊥ = 0 := by simp [uniformBooleanProb_def]

/-- On a nontrivial finite Boolean algebra, `uniformBooleanProb B ⊤ = 1`. -/
@[simp, grind =] theorem uniformBooleanProb_top (B : Type*) [BooleanAlgebra B] [Finite B]
    [Nontrivial B] : uniformBooleanProb B ⊤ = 1 := by
  have hpos : (0 : ℝ) < ((BooleanAlgebra.atomsBelow (⊤ : B)).card : ℝ) :=
    Nat.cast_pos.mpr (card_atomsBelow_top_pos B)
  rw [uniformBooleanProb_def, div_self hpos.ne']

@[simp, grind =] theorem uniformBooleanProb_atom (B : Type*) [BooleanAlgebra B] [Finite B]
    (α : {α : B // IsAtom α}) :
    uniformBooleanProb B α.1 = 1 / ((BooleanAlgebra.atomsBelow (⊤ : B)).card : ℝ) := by
  rw [uniformBooleanProb_def, atomsBelow_coe_atom', Finset.card_singleton, Nat.cast_one]

/-- On any nontrivial finite Boolean algebra `A`, `uniformBooleanProb A` is a positive Boolean
probability. -/
theorem isPositiveBooleanProb_uniformBooleanProb [Nontrivial A] :
    IsPositiveBooleanProb (uniformBooleanProb A) := by
  have hpos : (0 : ℝ) < ((BooleanAlgebra.atomsBelow (⊤ : A)).card : ℝ) :=
    Nat.cast_pos.mpr (card_atomsBelow_top_pos A)
  have heq : uniformBooleanProb A =
      probOfAtomWeights (fun _ : {α : A // IsAtom α} ↦
        1 / ((BooleanAlgebra.atomsBelow (⊤ : A)).card : ℝ)) := by
    ext a
    rw [uniformBooleanProb_def, probOfAtomWeights_def, Finset.sum_const, nsmul_eq_mul,
      mul_one_div]
  rw [heq]
  refine isPositiveBooleanProb_probOfAtomWeights (fun _ ↦ one_div_pos.mpr hpos) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hpos.ne']

/-- On any nontrivial finite Boolean algebra `A`, `uniformBooleanProb A` is a Boolean probability
measure. -/
theorem isBooleanProbMeasure_uniformBooleanProb [Nontrivial A] :
    MeasureTheory.IsBooleanProbMeasure (uniformBooleanProb A) :=
  isPositiveBooleanProb_uniformBooleanProb.isBooleanProbMeasure

end FinitePositiveBooleanProb

/-! ### Dempster–Shafer mass distributions and belief functions -/

section MassDistribution

variable {A : Type*} [Finite A]

/-- A Dempster–Shafer mass distribution on a finite carrier `A`: a nonnegative function
`m : A → ℝ` whose values across all elements of `A` sum to `1`. -/
def IsMassDistribution (m : A → ℝ) : Prop :=
  (∀ a : A, 0 ≤ m a) ∧ ∑ a ∈ univFinset A, m a = 1

lemma isMassDistribution_def (m : A → ℝ) :
    IsMassDistribution m = ((∀ a : A, 0 ≤ m a) ∧ ∑ a ∈ univFinset A, m a = 1) := by rfl

@[grind =] theorem isMassDistribution_iff {m : A → ℝ} :
    IsMassDistribution m ↔ (∀ a : A, 0 ≤ m a) ∧ ∑ a ∈ univFinset A, m a = 1 := by rfl

/-- Constructor for `IsMassDistribution`. -/
theorem IsMassDistribution.mk {m : A → ℝ} (hnonneg : ∀ a : A, 0 ≤ m a)
    (hsum : ∑ a ∈ univFinset A, m a = 1) : IsMassDistribution m := ⟨hnonneg, hsum⟩

/-- Nonnegativity of a mass distribution at every element of `A`. -/
theorem IsMassDistribution.nonneg {m : A → ℝ} (hm : IsMassDistribution m) (a : A) : 0 ≤ m a :=
  hm.1 a

/-- Normalization `∑ a ∈ univFinset A, m a = 1` of a mass distribution. -/
theorem IsMassDistribution.sum_eq_one {m : A → ℝ} (hm : IsMassDistribution m) :
    ∑ a ∈ univFinset A, m a = 1 := hm.2

/-- Every value of a mass distribution is bounded above by `1`. -/
theorem IsMassDistribution.le_one {m : A → ℝ} (hm : IsMassDistribution m) (a : A) : m a ≤ 1 := by
  rw [← hm.sum_eq_one]
  exact Finset.single_le_sum (fun x _ ↦ hm.nonneg x) (mem_univFinset a)

/-- Every value of a mass distribution lies in `[0, 1]`. -/
theorem IsMassDistribution.mem_Icc {m : A → ℝ} (hm : IsMassDistribution m) (a : A) :
    m a ∈ Set.Icc 0 1 := ⟨hm.nonneg a, hm.le_one a⟩

/-- Equivalence between `IsMassDistribution` and `[0, 1]`-valued functions summing to `1`. -/
theorem isMassDistribution_iff_mem_Icc {m : A → ℝ} :
    IsMassDistribution m ↔ (∀ a : A, m a ∈ Set.Icc 0 1) ∧ ∑ a ∈ univFinset A, m a = 1 :=
  ⟨fun hm ↦ ⟨hm.mem_Icc, hm.sum_eq_one⟩, fun ⟨hIcc, hsum⟩ ↦ ⟨fun a ↦ (hIcc a).1, hsum⟩⟩

end MassDistribution

section BeliefOrder

variable {A : Type*} [PartialOrder A] [Finite A]

/-- The Dempster–Shafer belief function `Bel : A → ℝ` induced by a mass function `m : A → ℝ` on a
finite partially ordered carrier `A`, defined by `Bel(a) = ∑_{b ≤ a} m(b)`. -/
noncomputable def beliefOfMass (m : A → ℝ) (a : A) : ℝ :=
  ∑ b ∈ iicFinset a, m b

lemma beliefOfMass_def (m : A → ℝ) (a : A) : beliefOfMass m a = ∑ b ∈ iicFinset a, m b := by rfl

/-- Monotonicity of `beliefOfMass m` when `m` is nonnegative. -/
theorem beliefOfMass_mono {m : A → ℝ} (hm : ∀ x : A, 0 ≤ m x) : Monotone (beliefOfMass m) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (iicFinset_mono hab) fun x _ _ ↦ hm x

/-- Nonnegativity of `beliefOfMass m` when `m` is nonnegative. -/
theorem beliefOfMass_nonneg {m : A → ℝ} (hm : ∀ x : A, 0 ≤ m x) (a : A) : 0 ≤ beliefOfMass m a :=
  Finset.sum_nonneg fun x _ ↦ hm x

@[simp, grind =] theorem beliefOfMass_bot [OrderBot A] (m : A → ℝ) : beliefOfMass m ⊥ = m ⊥ := by
  simp [beliefOfMass_def]

/-- At `⊤`, `beliefOfMass m ⊤` equals the total mass sum over `univFinset A`. -/
theorem beliefOfMass_top_eq_sum [OrderTop A] (m : A → ℝ) :
    beliefOfMass m ⊤ = ∑ a ∈ univFinset A, m a := by simp [beliefOfMass_def]

/-- For a normalized mass distribution `m`, `beliefOfMass m ⊤ = 1`. -/
theorem beliefOfMass_top [OrderTop A] {m : A → ℝ} (hm : IsMassDistribution m) :
    beliefOfMass m ⊤ = 1 := by rw [beliefOfMass_top_eq_sum, hm.sum_eq_one]

/-- Upper bound `beliefOfMass m a ≤ 1` for any mass distribution `m`. -/
theorem beliefOfMass_le_one [OrderTop A] {m : A → ℝ} (hm : IsMassDistribution m) (a : A) :
    beliefOfMass m a ≤ 1 := by
  rw [← beliefOfMass_top hm]; exact beliefOfMass_mono hm.nonneg le_top

/-- For any mass distribution `m`, `beliefOfMass m a` lies in `[0, 1]`. -/
theorem beliefOfMass_mem_Icc [OrderTop A] {m : A → ℝ} (hm : IsMassDistribution m) (a : A) :
    beliefOfMass m a ∈ Set.Icc 0 1 :=
  ⟨beliefOfMass_nonneg hm.nonneg a, beliefOfMass_le_one hm a⟩

end BeliefOrder

section BeliefLattice

variable {A : Type*} [Lattice A] [Finite A]

/-- Exact join-additivity defect of `beliefOfMass m`: the excess of `Bel(a ⊔ b)` over
`Bel(a) + Bel(b) - Bel(a ⊓ b)` equals the sum of `m c` over elements `c ≤ a ⊔ b` lying neither
below `a` nor below `b`. -/
theorem beliefOfMass_sup_sub_add_inf (m : A → ℝ) (a b : A) :
    beliefOfMass m (a ⊔ b) - (beliefOfMass m a + beliefOfMass m b - beliefOfMass m (a ⊓ b)) =
      ∑ c ∈ strictJoinLowerFinset a b, m c := by
  classical
  have hunion_inter :
      ∑ c ∈ iicFinset a ∪ iicFinset b, m c + ∑ c ∈ iicFinset (a ⊓ b), m c =
        beliefOfMass m a + beliefOfMass m b := by
    rw [iicFinset_inf, Finset.sum_union_inter, ← beliefOfMass_def, ← beliefOfMass_def]
  have hsdiff_eq :
      iicFinset (a ⊔ b) \ (iicFinset a ∪ iicFinset b) = strictJoinLowerFinset a b := by
    ext c; simp [not_or]
  have hsdiff_sum :
      ∑ c ∈ strictJoinLowerFinset a b, m c + ∑ c ∈ iicFinset a ∪ iicFinset b, m c =
        beliefOfMass m (a ⊔ b) := by
    rw [← hsdiff_eq, beliefOfMass_def]; exact Finset.sum_sdiff (iicFinset_union_subset_sup a b)
  rw [← beliefOfMass_def m (a ⊓ b)] at hunion_inter
  linarith

/-- Binary superadditivity of Dempster–Shafer belief functions:
`Bel(a) + Bel(b) - Bel(a ⊓ b) ≤ Bel(a ⊔ b)` whenever `m` is nonnegative. -/
theorem beliefOfMass_superadditive {m : A → ℝ} (hm : ∀ x : A, 0 ≤ m x) (a b : A) :
    beliefOfMass m a + beliefOfMass m b - beliefOfMass m (a ⊓ b) ≤ beliefOfMass m (a ⊔ b) := by
  have hdefect := beliefOfMass_sup_sub_add_inf m a b
  have hnn : 0 ≤ ∑ c ∈ strictJoinLowerFinset a b, m c := Finset.sum_nonneg fun c _ ↦ hm c
  linarith

end BeliefLattice

section BeliefBooleanAlgebra

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- At an atom `α`, `beliefOfMass m α.1 = m ⊥ + m α.1`. -/
theorem beliefOfMass_atom (m : A → ℝ) (α : {α : A // IsAtom α}) :
    beliefOfMass m α.1 = m ⊥ + m α.1 := by
  classical
  have hiic : iicFinset α.1 = {⊥, α.1} := by ext b; simp [α.2.le_iff]
  rw [beliefOfMass_def, hiic, Finset.sum_pair α.2.ne_bot.symm]

/-- When a mass function `m` vanishes outside atoms, `beliefOfMass m` coincides with
`probOfAtomWeights` applied to the atomic restriction `α ↦ m α.1`. -/
theorem beliefOfMass_eq_probOfAtomWeights {m : A → ℝ}
    (hm_atom : ∀ c : A, m c ≠ 0 → IsAtom c) (a : A) :
    beliefOfMass m a = probOfAtomWeights (fun α : {α : A // IsAtom α} ↦ m α.1) a := by
  classical
  let s : Finset A := (BooleanAlgebra.atomsBelow a).image Subtype.val
  have hs_sub : s ⊆ iicFinset a := by
    intro c hc
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hc
    exact mem_iicFinset.mpr (BooleanAlgebra.mem_atomsBelow.mp hα)
  have hs_zero : ∀ c ∈ iicFinset a, c ∉ s → m c = 0 := by
    intro c hc hcs
    by_contra hmc
    have hc_atom : IsAtom c := hm_atom c hmc
    have hmem : (⟨c, hc_atom⟩ : {α : A // IsAtom α}) ∈ BooleanAlgebra.atomsBelow a :=
      BooleanAlgebra.mem_atomsBelow.mpr (mem_iicFinset.mp hc)
    exact hcs (Finset.mem_image.mpr ⟨⟨c, hc_atom⟩, hmem, rfl⟩)
  rw [beliefOfMass_def, ← Finset.sum_subset hs_sub hs_zero, probOfAtomWeights_def]
  exact Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h

private lemma sum_powerset_erase_empty_neg_one_pow_succ {ι : Type*} [DecidableEq ι]
    {S : Finset ι} (hS : S.Nonempty) :
    ∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) = 1 := by
  have hzero : ∑ J ∈ S.powerset, (-1 : ℝ) ^ J.card = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (Finset.sum_powerset_neg_one_pow_card_of_nonempty hS)
    simpa using h
  have hsplit := Finset.add_sum_erase S.powerset (fun J ↦ (-1 : ℝ) ^ J.card)
    (Finset.empty_mem_powerset S)
  simp only [Finset.card_empty, pow_zero] at hsplit
  have hcongr : ∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) =
      -(∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ J.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [pow_succ]
    ring
  linarith

/-- Total monotonicity (inclusion–exclusion superadditivity of every finite order `n`) for the
Dempster–Shafer belief function `beliefOfMass m` of a nonnegative mass function `m`. -/
theorem beliefOfMass_inclusionExclusion_le
    {m : A → ℝ} (hm : ∀ x : A, 0 ≤ m x) {n : ℕ} (B : Fin n → A) :
    ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      (-1 : ℝ) ^ (J.card + 1) * beliefOfMass m (J.inf B) ≤
      beliefOfMass m (Finset.univ.sup B) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset.erase ∅
  let U : A := Finset.univ.sup B
  have hJ_sub : ∀ J ∈ P, iicFinset (J.inf B) ⊆ iicFinset U := by
    intro J hJ
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
    exact iicFinset_mono ((Finset.inf_le hi₀).trans (Finset.le_sup (Finset.mem_univ i₀)))
  have hterm : ∀ J ∈ P,
      (-1 : ℝ) ^ (J.card + 1) * beliefOfMass m (J.inf B) =
        ∑ x ∈ iicFinset U, if x ≤ J.inf B then (-1 : ℝ) ^ (J.card + 1) * m x else 0 := by
    intro J hJ
    have hfilter : (iicFinset U).filter (fun x ↦ x ≤ J.inf B) = iicFinset (J.inf B) := by
      ext x
      simp only [Finset.mem_filter, mem_iicFinset, and_iff_right_iff_imp]
      intro hx
      exact mem_iicFinset.mp (hJ_sub J hJ (mem_iicFinset.mpr hx))
    rw [beliefOfMass_def, ← hfilter, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  calc
    ∑ J ∈ P, (-1 : ℝ) ^ (J.card + 1) * beliefOfMass m (J.inf B)
        = ∑ J ∈ P, ∑ x ∈ iicFinset U,
            if x ≤ J.inf B then (-1 : ℝ) ^ (J.card + 1) * m x else 0 :=
          Finset.sum_congr rfl hterm
    _ = ∑ x ∈ iicFinset U, ∑ J ∈ P,
          if x ≤ J.inf B then (-1 : ℝ) ^ (J.card + 1) * m x else 0 :=
        Finset.sum_comm
    _ ≤ ∑ x ∈ iicFinset U, m x := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x ≤ B i
        have hP_filter : P.filter (fun J ↦ x ≤ J.inf B) = S.powerset.erase ∅ := by
          ext J
          simp only [P, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
            Finset.le_inf_iff, Finset.subset_iff]
          exact ⟨fun ⟨⟨hne, _⟩, hle⟩ ↦ ⟨hne, fun i hi ↦ ⟨Finset.mem_univ i, hle i hi⟩⟩,
            fun ⟨hne, hsub⟩ ↦ ⟨⟨hne, fun i _ ↦ Finset.mem_univ i⟩, fun i hi ↦ (hsub hi).2⟩⟩
        rw [← Finset.sum_filter, hP_filter, ← Finset.sum_mul]
        rcases S.eq_empty_or_nonempty with hS | hS
        · rw [hS]
          simp only [Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty, zero_mul]
          exact hm x
        · rw [sum_powerset_erase_empty_neg_one_pow_succ hS, one_mul]
    _ = beliefOfMass m (Finset.univ.sup B) := by rw [← beliefOfMass_def]

/-- A normalized mass distribution `m` on a finite Boolean algebra induces a canonical
Dempster–Shafer belief function `MeasureTheory.IsBeliefFunction (beliefOfMass m)` if and only
if `m ⊥ = 0`. -/
theorem isBeliefFunction_beliefOfMass_iff
    {m : A → ℝ} (hm : IsMassDistribution m) :
    MeasureTheory.IsBeliefFunction (beliefOfMass m) ↔ m ⊥ = 0 := by
  rw [MeasureTheory.isBeliefFunction_iff]
  refine ⟨fun hBel ↦ ?_, fun hm0 ↦ ?_⟩
  · rw [← beliefOfMass_bot m]
    exact hBel.2.1
  · refine ⟨beliefOfMass_top hm, ?_, beliefOfMass_nonneg hm.nonneg,
      fun _ _ B ↦ beliefOfMass_inclusionExclusion_le hm.nonneg B⟩
    rw [beliefOfMass_bot, hm0]

/-- A mass distribution `m` on a finite Boolean algebra induces a Boolean probability measure
`beliefOfMass m` if and only if `m ⊥ = 0` and every element of nonzero mass is an atom. -/
theorem isBooleanProbMeasure_beliefOfMass_iff {m : A → ℝ} (hm : IsMassDistribution m) :
    MeasureTheory.IsBooleanProbMeasure (beliefOfMass m) ↔
      m ⊥ = 0 ∧ ∀ c : A, m c ≠ 0 → IsAtom c := by
  refine ⟨fun hBel ↦ ?_, fun ⟨_, hatom⟩ ↦ ?_⟩
  · have hm0 : m ⊥ = 0 := by rw [← beliefOfMass_bot m, hBel.map_bot]
    refine ⟨hm0, fun c hmc ↦ ?_⟩
    by_contra hc_not_atom
    obtain ⟨β, hβ⟩ := nonempty_atomsBelow_iff.mpr (fun h : c = ⊥ ↦ hmc (h ▸ hm0))
    have hβc : β.1 ≤ c := BooleanAlgebra.mem_atomsBelow.mp hβ
    have hnot_le_β : ¬ c ≤ β.1 := fun hcβ ↦ hc_not_atom (le_antisymm hcβ hβc ▸ β.2)
    have hnot_le_sdiff : ¬ c ≤ c \ β.1 := fun hcs ↦
      β.2.ne_bot (disjoint_sdiff_self_right.eq_bot_of_le (hβc.trans hcs))
    have hc_mem : c ∈ strictJoinLowerFinset β.1 (c \ β.1) :=
      mem_strictJoinLowerFinset.mpr ⟨(sup_sdiff_cancel_right hβc).ge, hnot_le_β, hnot_le_sdiff⟩
    have hdefect_zero : ∑ x ∈ strictJoinLowerFinset β.1 (c \ β.1), m x = 0 := by
      linarith [isBooleanProbMeasure_map_sup hBel β.1 (c \ β.1),
        beliefOfMass_sup_sub_add_inf m β.1 (c \ β.1)]
    have hmc_le : m c ≤ 0 :=
      hdefect_zero ▸ Finset.single_le_sum (fun x _ ↦ hm.nonneg x) hc_mem
    exact hmc (le_antisymm hmc_le (hm.nonneg c))
  · have heq : beliefOfMass m = probOfAtomWeights (fun α : {α : A // IsAtom α} ↦ m α.1) := by
      ext a; exact beliefOfMass_eq_probOfAtomWeights hatom a
    rw [heq]
    refine isBooleanProbMeasure_probOfAtomWeights (fun α ↦ hm.nonneg α.1) ?_
    rw [← probOfAtomWeights_top, ← beliefOfMass_eq_probOfAtomWeights hatom ⊤, beliefOfMass_top hm]

/-- Equivalent support characterization: for a mass distribution `m`, `beliefOfMass m` is a
Boolean probability measure iff `m` is supported exclusively on atoms (`m ⊥ = 0` follows
automatically since `⊥` is not an atom). -/
theorem isBooleanProbMeasure_beliefOfMass_iff_support_isAtom {m : A → ℝ}
    (hm : IsMassDistribution m) :
    MeasureTheory.IsBooleanProbMeasure (beliefOfMass m) ↔ ∀ c : A, m c ≠ 0 → IsAtom c := by
  rw [isBooleanProbMeasure_beliefOfMass_iff hm]
  exact ⟨fun h ↦ h.2, fun hatom ↦ ⟨by by_contra hm0; exact (hatom ⊥ hm0).ne_bot rfl, hatom⟩⟩

end BeliefBooleanAlgebra

/-! ### Concrete benchmarks and literal unindexed-sum counterexamples on `Set Bool` -/

section SetBoolBenchmarks

/-- The vacuous Dempster–Shafer mass distribution on `Set Bool`, assigning mass `1` to `Set.univ`
and `0` to all proper subsets. -/
noncomputable def vacuousMass (s : Set Bool) : ℝ :=
  by classical exact if s = Set.univ then 1 else 0

lemma vacuousMass_def (s : Set Bool) :
    vacuousMass s = (by classical exact if s = Set.univ then 1 else 0) := by rfl

/-- `vacuousMass` is a genuine normalized mass distribution on `Set Bool`. -/
theorem isMassDistribution_vacuousMass : IsMassDistribution vacuousMass := by
  classical
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [vacuousMass_def]; split_ifs <;> norm_num
  · rw [sum_univFinset_eq]; simp [vacuousMass_def]

/-- The belief function induced by `vacuousMass` on `Set Bool` is a canonical Dempster–Shafer
belief function (`MeasureTheory.IsBeliefFunction`). -/
theorem isBeliefFunction_beliefOfMass_vacuousMass :
    MeasureTheory.IsBeliefFunction (beliefOfMass vacuousMass) := by
  rw [isBeliefFunction_beliefOfMass_iff isMassDistribution_vacuousMass, vacuousMass_def]
  exact ite_eq_right fun h ↦ False.elim (Set.univ_nonempty.ne_empty h.symm)

/-- The belief function of `vacuousMass` on `Set Bool` is strictly superadditive and not a Boolean
probability measure, since `Set.univ` is not an atom of `Set Bool`. -/
theorem not_isBooleanProbMeasure_beliefOfMass_vacuousMass :
    ¬ MeasureTheory.IsBooleanProbMeasure (beliefOfMass vacuousMass) := by
  rw [isBooleanProbMeasure_beliefOfMass_iff_support_isAtom isMassDistribution_vacuousMass]
  push Not
  refine ⟨Set.univ, by rw [vacuousMass_def]; simp, fun huniv_atom ↦ ?_⟩
  have hsub : ({true} : Set Bool) < Set.univ := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩
    have hfalse : false ∈ ({true} : Set Bool) := h.symm ▸ Set.mem_univ false
    simp at hfalse
  exact Set.singleton_ne_empty true (huniv_atom.2 _ hsub)

/-- The point-mass distribution on `Set Bool` concentrated on the singleton atom `{true}`. -/
noncomputable def singletonTrueMass (s : Set Bool) : ℝ :=
  by classical exact if s = {true} then 1 else 0

lemma singletonTrueMass_def (s : Set Bool) :
    singletonTrueMass s = (by classical exact if s = {true} then 1 else 0) := by rfl

/-- `singletonTrueMass` is a genuine normalized mass distribution on `Set Bool`. -/
theorem isMassDistribution_singletonTrueMass : IsMassDistribution singletonTrueMass := by
  classical
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [singletonTrueMass_def]; split_ifs <;> norm_num
  · rw [sum_univFinset_eq]; simp [singletonTrueMass_def]

/-- The unindexed lower-ideal sum `a ↦ ∑_{b ≤ a} m(a)` (with constant summand `m(a)` rather than
`m(b)`), multiplying `m(a)` by the cardinality of `{b | b ≤ a}`. -/
noncomputable def unindexedLowerSum {A : Type*} [PartialOrder A] [Finite A]
    (m : A → ℝ) (a : A) : ℝ :=
  Finset.sum (iicFinset a) (fun _ ↦ m a)

lemma unindexedLowerSum_def {A : Type*} [PartialOrder A] [Finite A] (m : A → ℝ) (a : A) :
    unindexedLowerSum m a = Finset.sum (iicFinset a) (fun _ ↦ m a) := by rfl

/-- `unindexedLowerSum m a` evaluates to `|iicFinset a| * m a`. -/
theorem unindexedLowerSum_eq_card_mul {A : Type*} [PartialOrder A] [Finite A]
    (m : A → ℝ) (a : A) : unindexedLowerSum m a = ((iicFinset a).card : ℝ) * m a := by
  rw [unindexedLowerSum_def, Finset.sum_const, nsmul_eq_mul]

/-- Counterexample 1 for the unindexed summand `m(a)`: for `singletonTrueMass` on `Set Bool`,
`unindexedLowerSum singletonTrueMass Set.univ = 0 ≠ 1`, violating full-algebra normalization. -/
theorem unindexedLowerSum_singletonTrueMass_univ_ne_one :
    unindexedLowerSum singletonTrueMass (Set.univ : Set Bool) ≠ 1 := by
  have hval : singletonTrueMass Set.univ = 0 := by
    classical
    rw [singletonTrueMass_def, ite_eq_right_iff]
    intro h
    have hfalse : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at hfalse
  rw [unindexedLowerSum_eq_card_mul, hval, mul_zero]
  exact zero_ne_one

/-- Counterexample 2 for the unindexed summand `m(a)`: for `vacuousMass` on `Set Bool`,
`unindexedLowerSum vacuousMass Set.univ = 4 ≠ 1`, exceeding the `[0, 1]` belief range. -/
theorem unindexedLowerSum_vacuousMass_univ_ne_one :
    unindexedLowerSum vacuousMass (Set.univ : Set Bool) = 4 ∧
      unindexedLowerSum vacuousMass (Set.univ : Set Bool) ≠ 1 := by
  have hcard : (iicFinset (Set.univ : Set Bool)).card = 4 := by
    rw [show (Set.univ : Set Bool) = ⊤ from rfl, iicFinset_top, card_univFinset,
      Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_bool]
    norm_num
  have hval : vacuousMass Set.univ = 1 := by classical rw [vacuousMass_def]; simp
  rw [unindexedLowerSum_eq_card_mul, hcard, hval]
  norm_num

end SetBoolBenchmarks

end Papers.arxiv_2511_22377
