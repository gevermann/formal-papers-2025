module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCHMosaics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# ALCQ Mosaics, Witnessing Functions, and Joint Consistency (Lemma 9)

This module formalizes the model-theoretic mosaic machinery of Section 4 (`main.tex:495--545`):
* Subconcept closure `alcqSub`, maximum cardinality bound `maxCardBound` (`m•`), types,
  realizability, witnessing functions `IsWitnessingFunALCQ`, canonical model witnessing functions
  `modelWitnessingFun`, mosaic partitions `IsMosaicPartitionALCQ`, and bad mosaics
  `IsBadMosaicALCQ`.
* **Lemma 9 (`lem:alcq-joint-consistency`, `main.tex:537--542`)**:
  (i) small mosaic partition size bound `|S| ≤ m• * 2^(2|sub|)`, and
  (ii) characterization of joint `~_{ALC, Σ}`-consistency under ALCQ ontologies.

## Main definitions

* `Papers.arxiv_2507_15689.alcqSub`, `Papers.arxiv_2507_15689.maxCardBound`: ALCQ subconcept
  closure and maximum cardinality restriction bound `m•`.
* `Papers.arxiv_2507_15689.IsRealizableTypeALCQ`, `Papers.arxiv_2507_15689.IsMosaicALCQ`:
  realizable types and ALCQ mosaics.
* `Papers.arxiv_2507_15689.IsWitnessingFunALCQ`,
  `Papers.arxiv_2507_15689.modelWitnessingFun`: witnessing functions `w_{r,t} : Type → N•`.
* `Papers.arxiv_2507_15689.IsMosaicPartitionALCQ`,
  `Papers.arxiv_2507_15689.IsBadMosaicALCQ`: mosaic partitions and bad mosaics.

## Main results

* `Papers.arxiv_2507_15689.lemma_alcq_joint_consistency_small_partition`: Lemma 9(i).
* `Papers.arxiv_2507_15689.lemma_alcq_joint_consistency`: Lemma 9(ii).
-/

public section

namespace Papers.arxiv_2507_15689

universe u v uC uR

variable {NC : Type uC} {NR : Type uR}

/-! ### Private `ENat.card` and Cardinality-Capping Helpers -/

private theorem enatCard_subtype_eq_sum_fibers {α : Type u} {β : Type uC}
    (f : α → β) (P : α → Prop) (s : Finset β) (hs : ∀ a, P a → f a ∈ s) :
    ENat.card {a : α // P a} = ∑ b ∈ s, ENat.card {a : α // P a ∧ f a = b} := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    simp only [Finset.sum_empty]
    have hempty : IsEmpty {a : α // P a} := ⟨fun ⟨a, ha⟩ => by simpa using hs a ha⟩
    exact (ENat.card_eq_zero_iff_empty _).mpr hempty
  | @insert b s hbn ih =>
    rw [Finset.sum_insert hbn]
    have hsplit : {a : α // P a} ≃
        {a : α // P a ∧ f a = b} ⊕ {a : α // P a ∧ f a ≠ b} :=
      { toFun := fun ⟨a, ha⟩ =>
          if h : f a = b then Sum.inl ⟨a, ha, h⟩ else Sum.inr ⟨a, ha, h⟩
        invFun := fun x =>
          match x with
          | Sum.inl ⟨a, ha, _⟩ => ⟨a, ha⟩
          | Sum.inr ⟨a, ha, _⟩ => ⟨a, ha⟩
        left_inv := fun ⟨a, ha⟩ => by by_cases h : f a = b <;> simp [h]
        right_inv := fun x => by
          cases x with
          | inl y => simp [y.2.2]
          | inr y => simp [y.2.2] }
    rw [ENat.card_congr hsplit, ENat.card_sum]
    have hs' : ∀ a, (P a ∧ f a ≠ b) → f a ∈ s := by
      intro a ⟨ha, hne⟩
      rcases Finset.mem_insert.mp (hs a ha) with heq | hmem
      · exact False.elim (hne heq)
      · exact hmem
    rw [ih (fun a => P a ∧ f a ≠ b) hs']
    congr 1
    refine Finset.sum_congr rfl fun b' hb' => ?_
    have hne : b' ≠ b := fun heq => hbn (heq ▸ hb')
    refine ENat.card_congr
      { toFun := fun ⟨a, ⟨ha, _⟩, hfa⟩ => ⟨a, ha, hfa⟩
        invFun := fun ⟨a, ha, hfa⟩ => ⟨a, ⟨ha, hfa ▸ hne⟩, hfa⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

private theorem enat_le_sum_cap_iff {ι : Type*} (s : Finset ι) (c : ι → ℕ∞) (m n : ℕ)
    (hnm : n ≤ m) :
    (n : ℕ∞) ≤ ∑ i ∈ s, c i ↔
      (n : ℕ∞) ≤ ∑ i ∈ s, (if c i ≤ (m : ℕ∞) then c i else ⊤) := by
  classical
  constructor
  · intro h
    refine h.trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro h
    by_cases hbig : ∃ i ∈ s, ¬ c i ≤ (m : ℕ∞)
    · rcases hbig with ⟨i, hi, hlt⟩
      have hmi : (m : ℕ∞) < c i := lt_of_not_ge hlt
      have hni : (n : ℕ∞) ≤ c i := (Nat.cast_le.mpr hnm).trans (le_of_lt hmi)
      exact hni.trans (Finset.single_le_sum (f := c) (fun _ _ => bot_le) hi)
    · push Not at hbig
      have heq : (∑ i ∈ s, if c i ≤ (m : ℕ∞) then c i else ⊤) = ∑ i ∈ s, c i :=
        Finset.sum_congr rfl fun i hi => by simp [hbig i hi]
      exact heq ▸ h

private theorem enat_le_sum_min_iff {ι : Type*} (s : Finset ι) (w : ι → ℕ∞) (m n : ℕ)
    (hnm : n ≤ m) :
    (n : ℕ∞) ≤ ∑ i ∈ s, w i ↔
      (n : ℕ∞) ≤ ∑ i ∈ s, min (w i) ((m + 1 : ℕ) : ℕ∞) := by
  constructor
  · intro h
    by_cases hbig : ∃ i ∈ s, ((m + 1 : ℕ) : ℕ∞) ≤ w i
    · rcases hbig with ⟨i, hi, hwi⟩
      have hmin : min (w i) ((m + 1 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := min_eq_right hwi
      have hni : (n : ℕ∞) ≤ min (w i) ((m + 1 : ℕ) : ℕ∞) := by
        rw [hmin]
        exact Nat.cast_le.mpr (by omega)
      exact hni.trans (Finset.single_le_sum (f := fun j => min (w j) ((m + 1 : ℕ) : ℕ∞))
        (fun _ _ => bot_le) hi)
    · push Not at hbig
      have heq : (∑ i ∈ s, min (w i) ((m + 1 : ℕ) : ℕ∞)) = ∑ i ∈ s, w i :=
        Finset.sum_congr rfl fun i hi => min_eq_left (le_of_lt (hbig i hi))
      rw [heq]
      exact h
  · intro h
    exact h.trans (Finset.sum_le_sum fun i _ => min_le_left _ _)

/-! ### Subconcepts, `m•`, Realizable Types, and Mosaics for ALCQ -/

/-- Raw subconcepts of an ALCQ ontology `O` and concepts `C₀, D₀`. -/
def alcqRawSub [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset (Concept NC NR) :=
  C₀.rawSubconcepts ∪ D₀.rawSubconcepts ∪
    O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts)

theorem alcqRawSub_eq [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (C₀ D₀ : Concept NC NR) :
    alcqRawSub O C₀ D₀ = C₀.rawSubconcepts ∪ D₀.rawSubconcepts ∪
      O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts) := by
  simp [alcqRawSub]

/-- Subconcept closure `sub(O, C₀, D₀)` for ALCQ, closed under single negation. -/
def alcqSub [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset (Concept NC NR) :=
  Concept.negClosure (alcqRawSub O C₀ D₀)

theorem alcqSub_eq [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (C₀ D₀ : Concept NC NR) :
    alcqSub O C₀ D₀ = Concept.negClosure (alcqRawSub O C₀ D₀) := by
  simp [alcqSub]

theorem mem_alcqRawSub_left [DecidableEq NC] [DecidableEq NR]
    (O : ALCQOntology NC NR) (C₀ D₀ : Concept NC NR) :
    C₀ ∈ alcqRawSub O C₀ D₀ := by
  simp [alcqRawSub, Concept.self_mem_rawSubconcepts]

theorem mem_alcqRawSub_right [DecidableEq NC] [DecidableEq NR]
    (O : ALCQOntology NC NR) (C₀ D₀ : Concept NC NR) :
    D₀ ∈ alcqRawSub O C₀ D₀ := by
  simp [alcqRawSub, Concept.self_mem_rawSubconcepts]

theorem alcqRawSub_sub [DecidableEq NC] [DecidableEq NR] {O : ALCQOntology NC NR}
    {C₀ D₀ E F : Concept NC NR} (hE : E ∈ alcqRawSub O C₀ D₀) (hF : F ∈ E.rawSubconcepts) :
    F ∈ alcqRawSub O C₀ D₀ := by
  simp only [alcqRawSub, Finset.mem_union, Finset.mem_biUnion] at hE ⊢
  rcases hE with (h | h) | ⟨ci, hci, h | h⟩
  · exact Or.inl (Or.inl (Concept.rawSubconcepts_sub h hF))
  · exact Or.inl (Or.inr (Concept.rawSubconcepts_sub h hF))
  · exact Or.inr ⟨ci, hci, Or.inl (Concept.rawSubconcepts_sub h hF)⟩
  · exact Or.inr ⟨ci, hci, Or.inr (Concept.rawSubconcepts_sub h hF)⟩

theorem mem_alcqSub_left [DecidableEq NC] [DecidableEq NR]
    (O : ALCQOntology NC NR) (C₀ D₀ : Concept NC NR) :
    C₀ ∈ alcqSub O C₀ D₀ :=
  Concept.subset_negClosure _ (mem_alcqRawSub_left O C₀ D₀)

theorem mem_alcqSub_right [DecidableEq NC] [DecidableEq NR]
    (O : ALCQOntology NC NR) (C₀ D₀ : Concept NC NR) :
    D₀ ∈ alcqSub O C₀ D₀ :=
  Concept.subset_negClosure _ (mem_alcqRawSub_right O C₀ D₀)

theorem mem_alcqSub_ci_lhs [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {ci : ConceptInclusion NC NR}
    (hci : ci ∈ O.cis) : ci.lhs ∈ alcqSub O C₀ D₀ := by
  refine Concept.subset_negClosure _ ?_
  simp only [alcqRawSub, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨ci, hci, Or.inl (Concept.self_mem_rawSubconcepts _)⟩

theorem mem_alcqSub_ci_rhs [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {ci : ConceptInclusion NC NR}
    (hci : ci ∈ O.cis) : ci.rhs ∈ alcqSub O C₀ D₀ := by
  refine Concept.subset_negClosure _ ?_
  simp only [alcqRawSub, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨ci, hci, Or.inr (Concept.self_mem_rawSubconcepts _)⟩

theorem alcqSub_sub_of_mem [DecidableEq NC] [DecidableEq NR] {O : ALCQOntology NC NR}
    {C₀ D₀ E F : Concept NC NR} (hE : E ∈ alcqSub O C₀ D₀) (hF : F ∈ E.rawSubconcepts) :
    F ∈ alcqSub O C₀ D₀ := by
  rcases Concept.mem_negClosure_iff.mp hE with h | ⟨G, hG, hEq⟩
  · exact Concept.subset_negClosure _ (alcqRawSub_sub h hF)
  · cases G with
    | neg H =>
      simp only [Concept.dotNeg_neg] at hEq
      subst hEq
      have hH : H ∈ alcqRawSub O C₀ D₀ :=
        alcqRawSub_sub hG (by simp [Concept.rawSubconcepts_neg, Concept.self_mem_rawSubconcepts])
      exact Concept.subset_negClosure _ (alcqRawSub_sub hH hF)
    | top =>
      rw [Concept.dotNeg_top] at hEq; subst hEq
      simp only [Concept.rawSubconcepts_neg, Finset.mem_insert] at hF
      rcases hF with rfl | hF'
      · exact hE
      · exact Concept.subset_negClosure _ (alcqRawSub_sub hG hF')
    | atom A =>
      rw [Concept.dotNeg_atom] at hEq; subst hEq
      simp only [Concept.rawSubconcepts_neg, Finset.mem_insert] at hF
      rcases hF with rfl | hF'
      · exact hE
      · exact Concept.subset_negClosure _ (alcqRawSub_sub hG hF')
    | and A B =>
      rw [Concept.dotNeg_and] at hEq; subst hEq
      simp only [Concept.rawSubconcepts_neg, Finset.mem_insert] at hF
      rcases hF with rfl | hF'
      · exact hE
      · exact Concept.subset_negClosure _ (alcqRawSub_sub hG hF')
    | atLeast n r C =>
      rw [Concept.dotNeg_atLeast] at hEq; subst hEq
      simp only [Concept.rawSubconcepts_neg, Finset.mem_insert] at hF
      rcases hF with rfl | hF'
      · exact hE
      · exact Concept.subset_negClosure _ (alcqRawSub_sub hG hF')

theorem alcqSub_neg_sub [DecidableEq NC] [DecidableEq NR] {O : ALCQOntology NC NR}
    {C₀ D₀ E : Concept NC NR} (h : Concept.neg E ∈ alcqSub O C₀ D₀) :
    E ∈ alcqSub O C₀ D₀ :=
  alcqSub_sub_of_mem h (by simp [Concept.rawSubconcepts_neg, Concept.self_mem_rawSubconcepts])

theorem alcqSub_and_left [DecidableEq NC] [DecidableEq NR] {O : ALCQOntology NC NR}
    {C₀ D₀ C D : Concept NC NR} (h : Concept.and C D ∈ alcqSub O C₀ D₀) :
    C ∈ alcqSub O C₀ D₀ :=
  alcqSub_sub_of_mem h (by simp [Concept.rawSubconcepts_and, Concept.self_mem_rawSubconcepts])

theorem alcqSub_and_right [DecidableEq NC] [DecidableEq NR] {O : ALCQOntology NC NR}
    {C₀ D₀ C D : Concept NC NR} (h : Concept.and C D ∈ alcqSub O C₀ D₀) :
    D ∈ alcqSub O C₀ D₀ :=
  alcqSub_sub_of_mem h (by simp [Concept.rawSubconcepts_and, Concept.self_mem_rawSubconcepts])

theorem alcqSub_atLeast_sub [DecidableEq NC] [DecidableEq NR] {O : ALCQOntology NC NR}
    {C₀ D₀ C : Concept NC NR} {n : ℕ} {r : NR}
    (h : Concept.atLeast n r C ∈ alcqSub O C₀ D₀) :
    C ∈ alcqSub O C₀ D₀ :=
  alcqSub_sub_of_mem h (by simp [Concept.rawSubconcepts_atLeast, Concept.self_mem_rawSubconcepts])

/-- Maximum cardinality threshold `m•` appearing in a finite concept set `S` (`main.tex:512`),
defaulting to `0` if no qualified number restriction occurs in `S`. -/
def maxCardBound (S : Finset (Concept NC NR)) : ℕ :=
  S.sup fun E => match E with | .atLeast n _ _ => n | _ => 0

theorem le_maxCardBound {S : Finset (Concept NC NR)} {n : ℕ} {r : NR} {C : Concept NC NR}
    (h : Concept.atLeast n r C ∈ S) : n ≤ maxCardBound S :=
  Finset.le_sup (f := fun E => match E with | .atLeast k _ _ => k | _ => 0) h

theorem maxCardBound_le {S : Finset (Concept NC NR)} {b : ℕ}
    (h : ∀ n r C, Concept.atLeast n r C ∈ S → n ≤ b) : maxCardBound S ≤ b := by
  refine Finset.sup_le fun E hE => ?_
  cases E with
  | atLeast n r C => exact h n r C hE
  | _ => exact Nat.zero_le b

/-- A subset `t ⊆ S` is a realizable type for an ALCQ ontology `O` if `t = tp_I(d)` for some
model `I` of `O` and `d ∈ Δ^I`. -/
def IsRealizableTypeALCQ (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (t : Finset (Concept NC NR)) : Prop :=
  ∃ (I : Interpretation.{u} NC NR) (d : I.Domain), I.ModelsALCQ O ∧ t = typeOf S I d

theorem isRealizableTypeALCQ_iff {O : ALCQOntology NC NR}
    {S t : Finset (Concept NC NR)} :
    IsRealizableTypeALCQ.{u} O S t ↔
      ∃ (I : Interpretation.{u} NC NR) (d : I.Domain), I.ModelsALCQ O ∧ t = typeOf S I d :=
  Iff.rfl

theorem isRealizableTypeALCQ_subset {O : ALCQOntology NC NR}
    {S t : Finset (Concept NC NR)} (ht : IsRealizableTypeALCQ.{u} O S t) : t ⊆ S := by
  rcases ht with ⟨I, d, _, rfl⟩
  exact typeOf_subset S I d

/-- A mosaic for an ALCQ ontology `O` is a finite set of realizable types for `O`. -/
def IsMosaicALCQ (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (T : Finset (Finset (Concept NC NR))) : Prop :=
  ∀ t ∈ T, IsRealizableTypeALCQ.{u} O S t

theorem isMosaicALCQ_iff {O : ALCQOntology NC NR}
    {S : Finset (Concept NC NR)} {T : Finset (Finset (Concept NC NR))} :
    IsMosaicALCQ.{u} O S T ↔ ∀ t ∈ T, IsRealizableTypeALCQ.{u} O S t :=
  Iff.rfl

/-- All realizable types over `S` under an ALCQ ontology `O`. -/
noncomputable def allRealizableTypesALCQ
    (O : ALCQOntology NC NR) (S : Finset (Concept NC NR)) :
    Finset (Finset (Concept NC NR)) := by
  classical
  exact S.powerset.filter (IsRealizableTypeALCQ.{u} O S)

theorem mem_allRealizableTypesALCQ_iff
    {O : ALCQOntology NC NR} {S t : Finset (Concept NC NR)} :
    t ∈ allRealizableTypesALCQ.{u} O S ↔ IsRealizableTypeALCQ.{u} O S t := by
  classical
  simp only [allRealizableTypesALCQ, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨isRealizableTypeALCQ_subset h, h⟩⟩

theorem card_allRealizableTypesALCQ_le
    (O : ALCQOntology NC NR) (S : Finset (Concept NC NR)) :
    (allRealizableTypesALCQ.{u} O S).card ≤ 2 ^ S.card := by
  classical
  calc (allRealizableTypesALCQ.{u} O S).card
      ≤ S.powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ S.card := Finset.card_powerset S

/-- All mosaics over `S` under an ALCQ ontology `O`. -/
noncomputable def allMosaicsALCQ
    (O : ALCQOntology NC NR) (S : Finset (Concept NC NR)) :
    Finset (Finset (Finset (Concept NC NR))) :=
  (allRealizableTypesALCQ.{u} O S).powerset

theorem mem_allMosaicsALCQ_iff
    {O : ALCQOntology NC NR} {S : Finset (Concept NC NR)}
    {T : Finset (Finset (Concept NC NR))} :
    T ∈ allMosaicsALCQ.{u} O S ↔ IsMosaicALCQ.{u} O S T := by
  simp only [allMosaicsALCQ, Finset.mem_powerset, Finset.subset_iff,
    mem_allRealizableTypesALCQ_iff, IsMosaicALCQ]

/-- A mosaic `T` is a completion of a concept set `Cmc` under ALCQ if every `C ∈ Cmc` lies in
some realizable type `t ∈ T`. -/
def IsSetCompletionALCQ (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (Cmc : Finset (Concept NC NR))
    (T : Finset (Finset (Concept NC NR))) : Prop :=
  IsMosaicALCQ.{u} O S T ∧ ∀ C ∈ Cmc, ∃ t ∈ T, C ∈ t

theorem isSetCompletionALCQ_iff {O : ALCQOntology NC NR}
    {S Cmc : Finset (Concept NC NR)} {T : Finset (Finset (Concept NC NR))} :
    IsSetCompletionALCQ.{u} O S Cmc T ↔
      IsMosaicALCQ.{u} O S T ∧ ∀ C ∈ Cmc, ∃ t ∈ T, C ∈ t :=
  Iff.rfl

/-! ### Witnessing Functions, Mosaic Partitions, and Bad Mosaics (`main.tex:512--533`) -/

/-- A witnessing function `w_{r,t} : Type → N•` (`main.tex:513--514`), represented in `ℕ∞` with
values in `{0, ..., m•} ∪ {⊤}` supported on realizable types. -/
structure IsWitnessingFunALCQ [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (r : NR) (t : Finset (Concept NC NR))
    (w : Finset (Concept NC NR) → ℕ∞) : Prop where
  /-- Every value lies in `N• = {0, ..., m•} ∪ {∞}`. -/
  val_mem : ∀ t', w t' ≤ (maxCardBound S : ℕ∞) ∨ w t' = ⊤
  /-- Only realizable types receive positive multiplicity. -/
  support_realizable : ∀ t', 0 < w t' → IsRealizableTypeALCQ.{u} O S t'
  /-- Cardinality condition for every `(≥ n r.C) ∈ S`. -/
  card_iff : ∀ n C, Concept.atLeast n r C ∈ S →
    (Concept.atLeast n r C ∈ t ↔
      (n : ℕ∞) ≤ ∑ t' ∈ (allRealizableTypesALCQ.{u} O S).filter (fun t' => C ∈ t'), w t')

/-- Canonical witnessing function induced by a pointed model `(I, d)` (Equation `(eq:eqwit)`,
`main.tex:515--520`). -/
noncomputable def modelWitnessingFun
    (S : Finset (Concept NC NR)) (I : Interpretation.{u} NC NR) (r : NR) (d : I.Domain)
    (t' : Finset (Concept NC NR)) : ℕ∞ := by
  classical
  let c := ENat.card {e : I.Domain // I.interpR r d e ∧ typeOf S I e = t'}
  exact if c ≤ (maxCardBound S : ℕ∞) then c else ⊤

theorem modelWitnessingFun_pos_iff
    {S : Finset (Concept NC NR)} {I : Interpretation.{u} NC NR} {r : NR} {d : I.Domain}
    {t' : Finset (Concept NC NR)} :
    0 < modelWitnessingFun S I r d t' ↔
      ∃ e : I.Domain, I.interpR r d e ∧ typeOf S I e = t' := by
  classical
  simp only [modelWitnessingFun]
  constructor
  · intro hpos
    have hcardPos :
        0 < ENat.card {e : I.Domain // I.interpR r d e ∧ typeOf S I e = t'} := by
      split_ifs at hpos with h
      · exact hpos
      · exact lt_of_le_of_lt bot_le (lt_of_not_ge h)
    rw [ENat.card_pos_iff_nonempty _] at hcardPos
    obtain ⟨⟨e, hre, hte⟩⟩ := hcardPos
    exact ⟨e, hre, hte⟩
  · rintro ⟨e, hre, hte⟩
    have hcardPos :
        0 < ENat.card {x : I.Domain // I.interpR r d x ∧ typeOf S I x = t'} :=
      (ENat.card_pos_iff_nonempty _).mpr ⟨⟨e, hre, hte⟩⟩
    split_ifs
    · exact hcardPos
    · exact ENat.natCast_lt_top 0

theorem card_le_modelWitnessingFun
    (S : Finset (Concept NC NR)) (I : Interpretation.{u} NC NR) (r : NR) (d : I.Domain)
    (t' : Finset (Concept NC NR)) :
    ENat.card {e : I.Domain // I.interpR r d e ∧ typeOf S I e = t'} ≤
      modelWitnessingFun S I r d t' := by
  classical
  simp only [modelWitnessingFun]
  split_ifs
  · exact le_rfl
  · exact le_top

theorem modelWitnessingFun_isWitnessingFun [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR}
    {I : Interpretation.{u} NC NR} (hI : I.ModelsALCQ O) (r : NR) (d : I.Domain) :
    IsWitnessingFunALCQ.{u} O (alcqSub O C₀ D₀) r (typeOf (alcqSub O C₀ D₀) I d)
      (modelWitnessingFun (alcqSub O C₀ D₀) I r d) := by
  classical
  set S := alcqSub O C₀ D₀
  refine ⟨?_, ?_, ?_⟩
  · intro t'
    simp only [modelWitnessingFun]
    split_ifs with h
    · exact Or.inl h
    · exact Or.inr rfl
  · intro t' hpos
    simp only [modelWitnessingFun] at hpos
    have hcardPos :
        0 < ENat.card {e : I.Domain // I.interpR r d e ∧ typeOf S I e = t'} := by
      split_ifs at hpos with h
      · exact hpos
      · exact lt_of_le_of_lt bot_le (lt_of_not_ge h)
    rw [ENat.card_pos_iff_nonempty] at hcardPos
    obtain ⟨⟨e, _, he⟩⟩ := hcardPos
    exact ⟨I, e, hI, he.symm⟩
  · intro n C hmem
    have hCmem : C ∈ S := alcqSub_atLeast_sub hmem
    rw [mem_typeOf_iff, and_iff_right hmem, Concept.mem_eval_atLeast]
    have hfib : ENat.card {e : I.Domain // I.interpR r d e ∧ e ∈ C.eval I} =
        ∑ t' ∈ (allRealizableTypesALCQ.{u} O S).filter (fun t' => C ∈ t'),
          ENat.card {e : I.Domain // (I.interpR r d e ∧ e ∈ C.eval I) ∧ typeOf S I e = t'} := by
      refine enatCard_subtype_eq_sum_fibers (typeOf S I)
        (fun e => I.interpR r d e ∧ e ∈ C.eval I)
        ((allRealizableTypesALCQ.{u} O S).filter (fun t' => C ∈ t')) ?_
      intro e ⟨_, hCe⟩
      rw [Finset.mem_filter, mem_allRealizableTypesALCQ_iff]
      exact ⟨⟨I, e, hI, rfl⟩, mem_typeOf_iff.mpr ⟨hCmem, hCe⟩⟩
    have hfib' :
        (∑ t' ∈ (allRealizableTypesALCQ.{u} O S).filter (fun t' => C ∈ t'),
          ENat.card {e : I.Domain // (I.interpR r d e ∧ e ∈ C.eval I) ∧ typeOf S I e = t'}) =
        ∑ t' ∈ (allRealizableTypesALCQ.{u} O S).filter (fun t' => C ∈ t'),
          ENat.card {e : I.Domain // I.interpR r d e ∧ typeOf S I e = t'} := by
      refine Finset.sum_congr rfl fun t' ht' => ?_
      have hCt' : C ∈ t' := (Finset.mem_filter.mp ht').2
      refine ENat.card_congr
        { toFun := fun ⟨e, ⟨hr, _⟩, ht⟩ => ⟨e, hr, ht⟩
          invFun := fun ⟨e, hr, ht⟩ =>
            ⟨e, ⟨hr, (mem_typeOf_iff.mp (ht ▸ hCt')).2⟩, ht⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfib, hfib']
    exact enat_le_sum_cap_iff _ _ (maxCardBound S) n (le_maxCardBound hmem)

theorem exists_witnessingFun_of_realizable [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {t : Finset (Concept NC NR)}
    (ht : IsRealizableTypeALCQ.{u} O (alcqSub O C₀ D₀) t) (r : NR) :
    ∃ w, IsWitnessingFunALCQ.{u} O (alcqSub O C₀ D₀) r t w := by
  rcases ht with ⟨I, d, hI, rfl⟩
  exact ⟨modelWitnessingFun (alcqSub O C₀ D₀) I r d,
    modelWitnessingFun_isWitnessingFun hI r d⟩

/-- A set `Spart` of mosaics is a mosaic partition for `(w_{r,t})_{t ∈ T}` (`main.tex:522--526`). -/
def IsMosaicPartitionALCQ
    (T : Finset (Finset (Concept NC NR)))
    (w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞)
    (Spart : Finset (Finset (Finset (Concept NC NR)))) : Prop :=
  ∃ a : Finset (Concept NC NR) → Finset (Concept NC NR) →
      Finset (Finset (Finset (Concept NC NR))),
    (∀ t ∈ T, ∀ t', a t t' ⊆ Spart) ∧
    (∀ t ∈ T, ∀ t', 0 < w t t' → (a t t').Nonempty) ∧
    (∀ t ∈ T, ∀ t', ∀ T' ∈ a t t', t' ∈ T') ∧
    (∀ T' ∈ Spart, ∀ t ∈ T, ∃ t' ∈ T', 0 < w t t' ∧ T' ∈ a t t') ∧
    (∀ t ∈ T, ∀ t', ((a t t').card : ℕ∞) ≤ w t t')

theorem isMosaicPartitionALCQ_iff
    {T : Finset (Finset (Concept NC NR))}
    {w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞}
    {Spart : Finset (Finset (Finset (Concept NC NR)))} :
    IsMosaicPartitionALCQ T w Spart ↔
      ∃ a : Finset (Concept NC NR) → Finset (Concept NC NR) →
          Finset (Finset (Finset (Concept NC NR))),
        (∀ t ∈ T, ∀ t', a t t' ⊆ Spart) ∧
        (∀ t ∈ T, ∀ t', 0 < w t t' → (a t t').Nonempty) ∧
        (∀ t ∈ T, ∀ t', ∀ T' ∈ a t t', t' ∈ T') ∧
        (∀ T' ∈ Spart, ∀ t ∈ T, ∃ t' ∈ T', 0 < w t t' ∧ T' ∈ a t t') ∧
        (∀ t ∈ T, ∀ t', ((a t t').card : ℕ∞) ≤ w t t') :=
  Iff.rfl

/-- Atomic consistency for ALCQ mosaics (`main.tex:531`). -/
def SatisfiesAtomicConsistencyALCQ
    (sig : Signature NC NR) (T : Finset (Finset (Concept NC NR))) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, ∀ A ∈ sig.concepts, Concept.atom A ∈ t ↔ Concept.atom A ∈ t'

theorem satisfiesAtomicConsistencyALCQ_iff
    {sig : Signature NC NR} {T : Finset (Finset (Concept NC NR))} :
    SatisfiesAtomicConsistencyALCQ sig T ↔
      ∀ t ∈ T, ∀ t' ∈ T, ∀ A ∈ sig.concepts, Concept.atom A ∈ t ↔ Concept.atom A ∈ t' :=
  Iff.rfl

/-- Existential saturation for ALCQ mosaics (`main.tex:532`). -/
def SatisfiesExistentialSaturationALCQ [DecidableEq NC] [DecidableEq NR]
    (O : ALCQOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR)
    (M : Finset (Finset (Finset (Concept NC NR))))
    (T : Finset (Finset (Concept NC NR))) : Prop :=
  ∀ r ∈ sig.roles, ∃ w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞,
    (∀ t ∈ T, IsWitnessingFunALCQ.{u} O S r t (w t)) ∧
    ∃ Spart ⊆ M, IsMosaicPartitionALCQ T w Spart

theorem satisfiesExistentialSaturationALCQ_iff [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {M : Finset (Finset (Finset (Concept NC NR)))} {T : Finset (Finset (Concept NC NR))} :
    SatisfiesExistentialSaturationALCQ.{u} O S sig M T ↔
      ∀ r ∈ sig.roles, ∃ w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞,
        (∀ t ∈ T, IsWitnessingFunALCQ.{u} O S r t (w t)) ∧
        ∃ Spart ⊆ M, IsMosaicPartitionALCQ T w Spart :=
  Iff.rfl

/-- A mosaic `T` is bad in `M` if it violates atomic consistency or existential saturation
(`main.tex:527--533`). -/
def IsBadMosaicALCQ [DecidableEq NC] [DecidableEq NR]
    (O : ALCQOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR)
    (M : Finset (Finset (Finset (Concept NC NR))))
    (T : Finset (Finset (Concept NC NR))) : Prop :=
  ¬ SatisfiesAtomicConsistencyALCQ sig T ∨
    ¬ SatisfiesExistentialSaturationALCQ.{u} O S sig M T

theorem isBadMosaicALCQ_iff [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {M : Finset (Finset (Finset (Concept NC NR)))} {T : Finset (Finset (Concept NC NR))} :
    IsBadMosaicALCQ.{u} O S sig M T ↔
      ¬ SatisfiesAtomicConsistencyALCQ sig T ∨
        ¬ SatisfiesExistentialSaturationALCQ.{u} O S sig M T :=
  Iff.rfl

theorem satisfiesExistentialSaturationALCQ_mono [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {M₁ M₂ : Finset (Finset (Finset (Concept NC NR)))} {T : Finset (Finset (Concept NC NR))}
    (hsub : M₁ ⊆ M₂) (hsat : SatisfiesExistentialSaturationALCQ.{u} O S sig M₁ T) :
    SatisfiesExistentialSaturationALCQ.{u} O S sig M₂ T := by
  intro r hr
  obtain ⟨w, hw, Spart, hSM, hpart⟩ := hsat r hr
  exact ⟨w, hw, Spart, hSM.trans hsub, hpart⟩

theorem isBadMosaicALCQ_anti [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {M₁ M₂ : Finset (Finset (Finset (Concept NC NR)))} {T : Finset (Finset (Concept NC NR))}
    (hsub : M₁ ⊆ M₂) (hbad : IsBadMosaicALCQ.{u} O S sig M₂ T) :
    IsBadMosaicALCQ.{u} O S sig M₁ T := by
  rcases hbad with h | h
  · exact Or.inl h
  · exact Or.inr fun hsat => h (satisfiesExistentialSaturationALCQ_mono hsub hsat)

/-! ### Lemma 9 (`lem:alcq-joint-consistency`, `main.tex:537--542`) -/

/-- **Lemma 9(i) (`lem:alcq-joint-consistency`, `main.tex:538`)**: Whenever a mosaic `T ∈ M`
satisfies (Existential Saturation) in `M`, each role `r ∈ sig.roles` is witnessed by a mosaic
partition `Spart ⊆ M` of cardinality at most `m• * 2^(2 * |sub(O, C₀, D₀)|)`. -/
theorem lemma_alcq_joint_consistency_small_partition [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR}
    {M : Finset (Finset (Finset (Concept NC NR)))} {T : Finset (Finset (Concept NC NR))}
    (hMos : IsMosaicALCQ.{u} O (alcqSub O C₀ D₀) T)
    (hsat : SatisfiesExistentialSaturationALCQ.{u} O (alcqSub O C₀ D₀) sig M T) :
    ∀ r ∈ sig.roles, ∃ w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞,
      (∀ t ∈ T, IsWitnessingFunALCQ.{u} O (alcqSub O C₀ D₀) r t (w t)) ∧
      ∃ Spart ⊆ M, IsMosaicPartitionALCQ T w Spart ∧
        Spart.card ≤ maxCardBound (alcqSub O C₀ D₀) * 2 ^ (2 * (alcqSub O C₀ D₀).card) := by
  classical
  set S := alcqSub O C₀ D₀
  set m := maxCardBound S
  intro r hr
  by_cases hm : m = 0
  · refine ⟨fun _ _ => 0, ?_, ∅, Finset.empty_subset M, ?_, by simp⟩
    · intro t ht
      refine ⟨fun _ => Or.inl bot_le, fun _ h => False.elim (lt_irrefl 0 h), ?_⟩
      intro n C hmem
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (hm ▸ le_maxCardBound hmem)
      subst hn0
      simp only [Finset.sum_const_zero, Nat.cast_zero, le_refl, iff_true]
      rcases hMos t ht with ⟨I, d, _, rfl⟩
      rw [mem_typeOf_iff]
      refine ⟨hmem, ?_⟩
      rw [Concept.mem_eval_atLeast]
      exact bot_le
    · exact ⟨fun _ _ => ∅, fun _ _ _ => Finset.Subset.refl _,
        fun _ _ _ h => False.elim (lt_irrefl 0 h),
        fun _ _ _ _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h), fun _ _ _ => by simp⟩
  · have hmPos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    obtain ⟨w, hw, Spart, hSM, a, haSub, haNon, haMem, haCov, haCard⟩ := hsat r hr
    let RTypes := allRealizableTypesALCQ.{u} O S
    let b : Finset (Concept NC NR) → Finset (Concept NC NR) →
        Finset (Finset (Finset (Concept NC NR))) := fun t t' =>
      if hpos : 0 < w t t' then
        if w t t' ≤ (m : ℕ∞) then a t t'
        else if hne : (a t t').Nonempty then {hne.choose} else ∅
      else ∅
    let S0 : Finset (Finset (Finset (Concept NC NR))) :=
      T.biUnion fun t => RTypes.biUnion fun t' => b t t'
    have hbSub : ∀ t ∈ T, ∀ t', b t t' ⊆ a t t' := by
      intro t ht t'
      dsimp only [b]
      split_ifs with hpos hle hne
      · exact Finset.Subset.refl _
      · exact Finset.singleton_subset_iff.mpr hne.choose_spec
      · exact Finset.empty_subset _
      · exact Finset.empty_subset _
    have hS0Sub : S0 ⊆ Spart := by
      intro T' hT'
      rcases Finset.mem_biUnion.mp hT' with ⟨t, ht, hT'⟩
      rcases Finset.mem_biUnion.mp hT' with ⟨t', _, hT'⟩
      exact haSub t ht t' (hbSub t ht t' hT')
    have hbCard : ∀ t ∈ T, ∀ t', (b t t').card ≤ m := by
      intro t ht t'
      dsimp only [b]
      split_ifs with hpos hle hne
      · exact Nat.cast_le.mp ((haCard t ht t').trans hle)
      · simpa using hmPos
      · simp
      · simp
    have hTCard : T.card ≤ 2 ^ S.card := by
      have hTSub : T ⊆ RTypes := fun t ht => mem_allRealizableTypesALCQ_iff.mpr (hMos t ht)
      exact (Finset.card_le_card hTSub).trans (card_allRealizableTypesALCQ_le O S)
    have hRCard : RTypes.card ≤ 2 ^ S.card := card_allRealizableTypesALCQ_le O S
    have hS0Card : S0.card ≤ m * 2 ^ (2 * S.card) := by
      calc S0.card
          ≤ ∑ t ∈ T, (RTypes.biUnion fun t' => b t t').card := Finset.card_biUnion_le
        _ ≤ ∑ t ∈ T, ∑ t' ∈ RTypes, (b t t').card :=
            Finset.sum_le_sum fun t _ => Finset.card_biUnion_le
        _ ≤ ∑ t ∈ T, ∑ _t' ∈ RTypes, m :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' _ => hbCard t ht t'
        _ = T.card * (RTypes.card * m) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ S.card * (2 ^ S.card * m) :=
            Nat.mul_le_mul hTCard (Nat.mul_le_mul_right m hRCard)
        _ = m * 2 ^ (2 * S.card) := by
            rw [two_mul, pow_add]; ring
    refine ⟨w, hw, S0, hS0Sub.trans hSM, ?_, hS0Card⟩
    refine ⟨fun t t' => a t t' ∩ S0, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _ t'
      exact Finset.inter_subset_right
    · intro t ht t' hpos
      have ht'R : t' ∈ RTypes :=
        mem_allRealizableTypesALCQ_iff.mpr ((hw t ht).support_realizable t' hpos)
      have hneA : (a t t').Nonempty := haNon t ht t' hpos
      have hneB : (b t t').Nonempty := by
        dsimp only [b]
        split_ifs
        · exact hneA
        · exact Finset.singleton_nonempty _
      obtain ⟨T', hT'⟩ := hneB
      refine ⟨T', Finset.mem_inter.mpr ⟨hbSub t ht t' hT', ?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨t', ht'R, hT'⟩⟩
    · intro t ht t' T' hT'
      exact haMem t ht t' T' (Finset.mem_inter.mp hT').1
    · intro T' hT' t ht
      obtain ⟨t', ht'T', hpos, hT'a⟩ := haCov T' (hS0Sub hT') t ht
      exact ⟨t', ht'T', hpos, Finset.mem_inter.mpr ⟨hT'a, hT'⟩⟩
    · intro t ht t'
      exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans (haCard t ht t')

/-- Helper: transporting an interpretation along an equivalence of domains preserves concept
evaluation, ALCQ satisfaction, and bisimulations. -/
private abbrev Interpretation.retype {α : Type u}
    (I : Interpretation.{v} NC NR) (e : α ≃ I.Domain) : Interpretation.{u} NC NR where
  Domain := α
  nonempty := ⟨e.symm I.nonempty.some⟩
  interpC A := {x : α | e x ∈ I.interpC A}
  interpR r x y := I.interpR r (e x) (e y)

private theorem Interpretation.mem_eval_retype {α : Type u}
    (I : Interpretation.{v} NC NR) (e : α ≃ I.Domain) (C : Concept NC NR) (x : α) :
    x ∈ C.eval (Interpretation.retype I e) ↔ e x ∈ C.eval I := by
  induction C generalizing x with
  | top => simp
  | atom A => simp [Interpretation.retype]
  | neg C ih => simp [ih]
  | and C D ihC ihD => simp [ihC, ihD]
  | atLeast n r C ih =>
    rw [Concept.mem_eval_atLeast, Concept.mem_eval_atLeast]
    dsimp only [Interpretation.retype]
    have hcard : ENat.card {y : α // I.interpR r (e x) (e y) ∧ y ∈ C.eval (retype I e)} =
        ENat.card {z : I.Domain // I.interpR r (e x) z ∧ z ∈ C.eval I} := by
      refine ENat.card_congr
        { toFun := fun ⟨y, hr, hC⟩ => ⟨e y, hr, (ih y).mp hC⟩
          invFun := fun ⟨z, hr, hC⟩ =>
            ⟨e.symm z, by simpa using hr, (ih (e.symm z)).mpr (by simpa using hC)⟩
          left_inv := fun ⟨y, _⟩ => by ext; simp
          right_inv := fun ⟨z, _⟩ => by ext; simp }
    rw [hcard]

private theorem Interpretation.modelsALCQ_retype {α : Type u}
    {I : Interpretation.{v} NC NR} (e : α ≃ I.Domain) {O : ALCQOntology NC NR}
    (hI : I.ModelsALCQ O) : (Interpretation.retype I e).ModelsALCQ O := by
  refine ⟨fun ci hci => Interpretation.satisfiesCI_iff.mpr fun x hx => ?_⟩
  exact (mem_eval_retype I e ci.rhs x).mpr
    (Interpretation.satisfiesCI_iff.mp (hI.cis ci hci) (e x)
      ((mem_eval_retype I e ci.lhs x).mp hx))

private theorem Interpretation.bisimilar_retype {α : Type u}
    {I : Interpretation.{v} NC NR} (e : α ≃ I.Domain) {sig : Signature NC NR}
    {x y : α} (h : Bisimilar sig I (e x) I (e y)) :
    Bisimilar sig (Interpretation.retype I e) x (Interpretation.retype I e) y := by
  rcases bisimilar_iff.mp h with ⟨Z, hZ, hxy⟩
  refine bisimilar_iff.mpr ⟨fun a b => Z (e a) (e b), ⟨?_, ?_, ?_⟩, hxy⟩
  · intro a b hab A hA; exact hZ.atom hab A hA
  · intro a b hab r hr a' ha'
    obtain ⟨z', hz', hZ'⟩ := hZ.forth hab r hr (e a') ha'
    exact ⟨e.symm z', by simpa using hz', by simpa using hZ'⟩
  · intro a b hab r hr b' hb'
    obtain ⟨z', hz', hZ'⟩ := hZ.back hab r hr (e b') hb'
    exact ⟨e.symm z', by simpa using hz', by simpa using hZ'⟩

/-- **Lemma 9(ii) (`lem:alcq-joint-consistency`, `main.tex:540`)**: Two ALCQ concepts `C₀, D₀` are
jointly `~_{ALC, sig}`-consistent under an ALCQ ontology `O` iff there exists a set `Mstar` of
mosaics with no bad mosaic containing a mosaic `T ∈ Mstar` and types `t₁, t₂ ∈ T` with
`C₀ ∈ t₁` and `D₀ ∈ t₂`. -/
theorem lemma_alcq_joint_consistency [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR} :
    JointlyBisimConsistentALCQ.{u} O C₀ D₀ sig ↔
      ∃ Mstar : Finset (Finset (Finset (Concept NC NR))),
        (∀ T ∈ Mstar, IsMosaicALCQ.{u} O (alcqSub O C₀ D₀) T) ∧
        (∀ T ∈ Mstar, ¬ IsBadMosaicALCQ.{u} O (alcqSub O C₀ D₀) sig Mstar T) ∧
        ∃ T ∈ Mstar, ∃ t₁ ∈ T, ∃ t₂ ∈ T, C₀ ∈ t₁ ∧ D₀ ∈ t₂ := by
  classical
  set S := alcqSub O C₀ D₀
  set m := maxCardBound S
  set RTypes := allRealizableTypesALCQ.{u} O S
  constructor
  · intro hCons
    obtain ⟨I, d₁, d₂, hI, hC₀, hD₀, hBis⟩ := jointlyBisimConsistentALCQ_iff_single.mp hCons
    let mosOf : I.Domain → Finset (Finset (Concept NC NR)) := fun d =>
      RTypes.filter fun t => ∃ e : I.Domain, Bisimilar sig I d I e ∧ t = typeOf S I e
    have hmosOf_mem : ∀ d t,
        t ∈ mosOf d ↔ ∃ e : I.Domain, Bisimilar sig I d I e ∧ t = typeOf S I e := by
      intro d t
      simp only [mosOf, Finset.mem_filter, RTypes, mem_allRealizableTypesALCQ_iff]
      exact ⟨fun h => h.2, fun ⟨e, hb, ht⟩ => ⟨⟨I, e, hI, ht⟩, e, hb, ht⟩⟩
    have hmosOf_eq : ∀ {d e}, Bisimilar sig I d I e → mosOf d = mosOf e := by
      intro d e hde
      ext t
      rw [hmosOf_mem, hmosOf_mem]
      exact ⟨fun ⟨f, hdf, ht⟩ => ⟨f, hde.symm.trans hdf, ht⟩,
        fun ⟨f, hef, ht⟩ => ⟨f, hde.trans hef, ht⟩⟩
    let Mstar : Finset (Finset (Finset (Concept NC NR))) :=
      (allMosaicsALCQ.{u} O S).filter fun T => ∃ d : I.Domain, T = mosOf d
    have hMstar_mem : ∀ T, T ∈ Mstar ↔ ∃ d : I.Domain, T = mosOf d := by
      intro T
      simp only [Mstar, Finset.mem_filter, mem_allMosaicsALCQ_iff]
      constructor
      · exact fun h => h.2
      · rintro ⟨d, rfl⟩
        refine ⟨?_, d, rfl⟩
        intro t ht
        rcases (hmosOf_mem d t).mp ht with ⟨e, _, rfl⟩
        exact ⟨I, e, hI, rfl⟩
    refine ⟨Mstar, ?_, ?_, mosOf d₁, (hMstar_mem _).mpr ⟨d₁, rfl⟩,
      typeOf S I d₁, (hmosOf_mem d₁ _).mpr ⟨d₁, Bisimilar.refl I d₁, rfl⟩,
      typeOf S I d₂, (hmosOf_mem d₁ _).mpr ⟨d₂, hBis, rfl⟩,
      mem_typeOf_iff.mpr ⟨mem_alcqSub_left O C₀ D₀, hC₀⟩,
      mem_typeOf_iff.mpr ⟨mem_alcqSub_right O C₀ D₀, hD₀⟩⟩
    · intro T hT
      rcases (hMstar_mem T).mp hT with ⟨d, rfl⟩
      intro t ht
      rcases (hmosOf_mem d t).mp ht with ⟨e, _, rfl⟩
      exact ⟨I, e, hI, rfl⟩
    · intro T hT hBad
      rcases (hMstar_mem T).mp hT with ⟨d, rfl⟩
      rcases hBad with hAt | hEx
      · apply hAt
        intro t₁ ht₁ t₂ ht₂ A hA
        rcases (hmosOf_mem d t₁).mp ht₁ with ⟨e₁, hb₁, rfl⟩
        rcases (hmosOf_mem d t₂).mp ht₂ with ⟨e₂, hb₂, rfl⟩
        have hb12 : Bisimilar sig I e₁ I e₂ := hb₁.symm.trans hb₂
        rw [mem_typeOf_iff, mem_typeOf_iff]
        have hiff : e₁ ∈ (Concept.atom A).eval I ↔ e₂ ∈ (Concept.atom A).eval I :=
          hb12.eval_iff (by simp) (by simpa using hA)
        tauto
      · apply hEx
        intro r hr
        let wit : ∀ t : Finset (Concept NC NR), I.Domain := fun t =>
          if h : ∃ e : I.Domain, Bisimilar sig I d I e ∧ t = typeOf S I e then h.choose
          else I.nonempty.some
        have hwit : ∀ t ∈ mosOf d, Bisimilar sig I d I (wit t) ∧ t = typeOf S I (wit t) := by
          intro t ht
          have hex := (hmosOf_mem d t).mp ht
          simpa [wit, hex] using hex.choose_spec
        let w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞ :=
          fun t => modelWitnessingFun S I r (wit t)
        let Spart : Finset (Finset (Finset (Concept NC NR))) :=
          Mstar.filter fun T' => ∃ t ∈ mosOf d, ∃ e' : I.Domain,
            I.interpR r (wit t) e' ∧ T' = mosOf e'
        let a : Finset (Concept NC NR) → Finset (Concept NC NR) →
            Finset (Finset (Finset (Concept NC NR))) := fun t t' =>
          Spart.filter fun T' => ∃ e' : I.Domain,
            I.interpR r (wit t) e' ∧ typeOf S I e' = t' ∧ T' = mosOf e'
        refine ⟨w, ?_, Spart, Finset.filter_subset _ Mstar, a, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          have hwt := (hwit t ht).2
          have hwf := modelWitnessingFun_isWitnessingFun (C₀ := C₀) (D₀ := D₀) hI r (wit t)
          rwa [← hwt] at hwf
        · intro t _ t'
          exact Finset.filter_subset _ Spart
        · intro t ht t' hpos
          have hcardPos :
              0 < ENat.card {e' : I.Domain // I.interpR r (wit t) e' ∧ typeOf S I e' = t'} := by
            dsimp only [w, modelWitnessingFun] at hpos
            split_ifs at hpos with h
            · exact hpos
            · exact lt_of_le_of_lt bot_le (lt_of_not_ge h)
          rw [ENat.card_pos_iff_nonempty] at hcardPos
          obtain ⟨⟨e', hre', hte'⟩⟩ := hcardPos
          refine ⟨mosOf e', Finset.mem_filter.mpr ⟨?_, e', hre', hte', rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨(hMstar_mem _).mpr ⟨e', rfl⟩, t, ht, e', hre', rfl⟩
        · intro t _ t' T' hT'
          rcases (Finset.mem_filter.mp hT').2 with ⟨e', _, rfl, rfl⟩
          exact (hmosOf_mem e' _).mpr ⟨e', Bisimilar.refl I e', rfl⟩
        · intro T' hT' t ht
          rcases (Finset.mem_filter.mp hT').2 with ⟨t₀, ht₀, e'', hre'', rfl⟩
          have hb : Bisimilar sig I (wit t₀) I (wit t) :=
            (hwit t₀ ht₀).1.symm.trans (hwit t ht).1
          rcases bisimilar_iff.mp hb with ⟨Z, hZ, hZt⟩
          obtain ⟨e', hre', hZe'⟩ := hZ.forth hZt r hr e'' hre''
          have hbe' : Bisimilar sig I e'' I e' := bisimilar_iff.mpr ⟨Z, hZ, hZe'⟩
          have hmeq : mosOf e'' = mosOf e' := hmosOf_eq hbe'
          refine ⟨typeOf S I e', (hmosOf_mem e'' _).mpr ⟨e', hbe', rfl⟩, ?_, ?_⟩
          · dsimp only [w, modelWitnessingFun]
            have hcp : 0 < ENat.card {x : I.Domain //
                I.interpR r (wit t) x ∧ typeOf S I x = typeOf S I e'} :=
              (ENat.card_pos_iff_nonempty _).mpr ⟨⟨e', hre', rfl⟩⟩
            split_ifs
            · exact hcp
            · exact ENat.natCast_lt_top 0
          · exact Finset.mem_filter.mpr ⟨hT', e', hre', rfl, hmeq⟩
        · intro t _ t'
          dsimp only [w, modelWitnessingFun]
          set c := ENat.card {e' : I.Domain // I.interpR r (wit t) e' ∧ typeOf S I e' = t'}
          have hle_c : ((a t t').card : ℕ∞) ≤ c := by
            let pick : {T' // T' ∈ a t t'} →
                {e' : I.Domain // I.interpR r (wit t) e' ∧ typeOf S I e' = t'} := fun x =>
              let h := (Finset.mem_filter.mp x.2).2
              ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
            have hinj : Function.Injective pick := by
              intro x y hxy
              have hx := (Finset.mem_filter.mp x.2).2.choose_spec.2.2
              have hy := (Finset.mem_filter.mp y.2).2.choose_spec.2.2
              have hval : (pick x).1 = (pick y).1 := congrArg Subtype.val hxy
              dsimp only [pick] at hval
              exact Subtype.ext (by rw [hx, hy, hval])
            have h1 : ENat.card {T' // T' ∈ a t t'} ≤ c := ENat.card_le_card_of_injective hinj
            simpa [ENat.card_eq_coe_fintype_card, Fintype.card_coe] using h1
          split_ifs
          · exact hle_c
          · exact le_top
  · rintro ⟨Mstar, hMosM, hNoBad, T₀, hT₀M, t₁, ht₁T₀, t₂, ht₂T₀, hC₀, hD₀⟩
    -- Build finite canonical model on `(Σ T : Mstar, T) × Fin (m + 1) ⊕ RTypes × Fin (m + 1)`.
    let M := m + 1
    let LeftDom := (Σ T : {T // T ∈ Mstar}, {t // t ∈ T.1}) × Fin M
    let RightDom := {t // t ∈ RTypes} × Fin M
    let RawDom := LeftDom ⊕ RightDom
    have hLeftNon : Nonempty RawDom :=
      ⟨Sum.inl (⟨⟨T₀, hT₀M⟩, ⟨t₁, ht₁T₀⟩⟩, ⟨0, Nat.succ_pos m⟩)⟩
    -- Choose witnessing functions & mosaic partitions for each `T ∈ Mstar` and `r ∈ sig.roles`.
    have hexSat : ∀ (T : {T // T ∈ Mstar}) (r : NR), r ∈ sig.roles →
        ∃ w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞,
          (∀ t ∈ T.1, IsWitnessingFunALCQ.{u} O S r t (w t)) ∧
          ∃ Spart ⊆ Mstar, IsMosaicPartitionALCQ T.1 w Spart := fun T r hr => by
      have hnb := hNoBad T.1 T.2
      have hsat : SatisfiesExistentialSaturationALCQ.{u} O S sig Mstar T.1 :=
        by_contra fun h => hnb (Or.inr h)
      exact hsat r hr
    let wMos (T : {T // T ∈ Mstar}) (r : NR) (hr : r ∈ sig.roles) := (hexSat T r hr).choose
    have hwMos (T : {T // T ∈ Mstar}) (r : NR) (hr : r ∈ sig.roles) :
        ∀ t ∈ T.1, IsWitnessingFunALCQ.{u} O S r t (wMos T r hr t) :=
      (hexSat T r hr).choose_spec.1
    let sMos (T : {T // T ∈ Mstar}) (r : NR) (hr : r ∈ sig.roles) :=
      (hexSat T r hr).choose_spec.2.choose
    have hsMosSub (T : {T // T ∈ Mstar}) (r : NR) (hr : r ∈ sig.roles) :
        sMos T r hr ⊆ Mstar := (hexSat T r hr).choose_spec.2.choose_spec.1
    let aMos (T : {T // T ∈ Mstar}) (r : NR) (hr : r ∈ sig.roles) :=
      (hexSat T r hr).choose_spec.2.choose_spec.2.choose
    have haMosSpec (T : {T // T ∈ Mstar}) (r : NR) (hr : r ∈ sig.roles) :=
      (hexSat T r hr).choose_spec.2.choose_spec.2.choose_spec
    -- Choose local witnessing functions for each realizable type `t ∈ RTypes` and every role `r`.
    let wType (t : {t // t ∈ RTypes}) (r : NR) : Finset (Concept NC NR) → ℕ∞ :=
      (exists_witnessingFun_of_realizable (mem_allRealizableTypesALCQ_iff.mp t.2) r).choose
    have hwType (t : {t // t ∈ RTypes}) (r : NR) :
        IsWitnessingFunALCQ.{u} O S r t.1 (wType t r) :=
      (exists_witnessingFun_of_realizable (mem_allRealizableTypesALCQ_iff.mp t.2) r).choose_spec
    -- Helper predicate selecting exact multiplicity `min(w, m+1)` of `(T', k')` covering `aMos`.
    let leftEdge (T : {T // T ∈ Mstar}) (t : {t // t ∈ T.1}) (r : NR) (hr : r ∈ sig.roles)
        (T' : {T // T ∈ Mstar}) (t' : {t // t ∈ T'.1}) (k' : Fin M) : Prop :=
      let mult := wMos T r hr t.1 t'.1
      let aset := aMos T r hr t.1 t'.1
      if hpos : 0 < mult then
        if hfin : mult ≤ (m : ℕ∞) then
          (k'.val = 0 ∧ T'.1 ∈ aset) ∨
            (T'.1 = ((haMosSpec T r hr).2.1 t.1 t.2 t'.1 hpos).choose ∧
              1 ≤ k'.val ∧ (k'.val : ℕ∞) + (aset.card : ℕ∞) ≤ mult)
        else T'.1 ∈ aset
      else False
    let typeOfNode : RawDom → Finset (Concept NC NR)
      | .inl (⟨_, t⟩, _) => t.1
      | .inr (t, _) => t.1
    let Iraw : Interpretation.{max uC uR} NC NR :=
      { Domain := RawDom
        nonempty := hLeftNon
        interpC := fun A => {x : RawDom | Concept.atom A ∈ typeOfNode x}
        interpR := fun r x y =>
          match x, y with
          | .inl (⟨T, t⟩, _), .inl (⟨T', t'⟩, k') =>
            if hr : r ∈ sig.roles then leftEdge T t r hr T' t' k' else False
          | .inl (⟨T, t⟩, _), .inr (t', k') =>
            if r ∈ sig.roles then False
            else (k'.val : ℕ∞) < wType ⟨t.1, mem_allRealizableTypesALCQ_iff.mpr
              (hMosM T.1 T.2 t.1 t.2)⟩ r t'.1
          | .inr (t, _), .inr (t', k') => (k'.val : ℕ∞) < wType t r t'.1
          | .inr _, .inl _ => False }
    -- Count outgoing `r`-successors of any `x : RawDom` with a fixed target type `t' ∈ RTypes`,
    -- capped at `M = m + 1`.
    have hFiberCount : ∀ (x : RawDom) (r : NR) (t' : Finset (Concept NC NR)),
        t' ∈ RTypes →
        min (ENat.card {y : RawDom // Iraw.interpR r x y ∧ typeOfNode y = t'}) (M : ℕ∞) =
          match x with
          | .inl (⟨T, t⟩, _) =>
            if hr : r ∈ sig.roles then min (wMos T r hr t.1 t') (M : ℕ∞)
            else min (wType ⟨t.1, mem_allRealizableTypesALCQ_iff.mpr (hMosM T.1 T.2 t.1 t.2)⟩ r t')
              (M : ℕ∞)
          | .inr (t, _) => min (wType t r t') (M : ℕ∞) := by
      intro x r t' ht'R
      -- Helper for the right-domain counting case (`wType`).
      have hRightCount : ∀ (wt : Finset (Concept NC NR) → ℕ∞),
          (wt t' ≤ (m : ℕ∞) ∨ wt t' = ⊤) →
          ENat.card {k' : Fin M // (k'.val : ℕ∞) < wt t'} = min (wt t') (M : ℕ∞) := by
        intro wt hval
        rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
        rcases hval with hle | htop
        · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp
            (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle)
          have hcm : c ≤ m := by rw [← hc] at hle; exact Nat.cast_le.mp hle
          rw [← hc, min_eq_left (Nat.cast_le.mpr (by omega : c ≤ M))]
          have hfilt : (Finset.univ.filter fun k' : Fin M => (k'.val : ℕ∞) < (c : ℕ∞)) =
              (Finset.univ.filter fun k' : Fin M => k'.val < c) := by
            ext k'; simp
          rw [hfilt]
          have hbij : (Finset.univ.filter fun k' : Fin M => k'.val < c).card = c := by
            have heq : {k' : Fin M // k'.val < c} ≃ Fin c :=
              { toFun := fun ⟨k', hk'⟩ => ⟨k'.val, hk'⟩
                invFun := fun j => ⟨⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩, j.isLt⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            simpa [Fintype.card_subtype] using Fintype.card_congr heq
          rw [hbij]
        · rw [htop, min_eq_right le_top]
          have hfilt : (Finset.univ.filter fun k' : Fin M => (k'.val : ℕ∞) < ⊤) = Finset.univ := by
            ext k'; simp
          rw [hfilt, Finset.card_univ, Fintype.card_fin]
      cases x with
      | inr p =>
        rcases p with ⟨t, k⟩
        have heq : {y : RawDom // Iraw.interpR r (Sum.inr (t, k)) y ∧ typeOfNode y = t'} ≃
            {k' : Fin M // (k'.val : ℕ∞) < wType t r t'} :=
          { toFun := fun ⟨y, hr, hty⟩ =>
              match y, hr, hty with
              | .inr (u', k'), hr, hty => ⟨k', hty ▸ hr⟩
              | .inl _, hr, _ => False.elim hr
            invFun := fun ⟨k', hk'⟩ => ⟨Sum.inr (⟨t', ht'R⟩, k'), hk', rfl⟩
            left_inv := fun ⟨y, hr, hty⟩ => by
              cases y with
              | inl _ => exact False.elim hr
              | inr q =>
                rcases q with ⟨u', k'⟩
                have hu : u' = ⟨t', ht'R⟩ := Subtype.ext hty
                subst hu; rfl
            right_inv := fun ⟨k', _⟩ => rfl }
        rw [ENat.card_congr heq, hRightCount (wType t r) ((hwType t r).val_mem t'),
          min_eq_left (min_le_right _ _)]
      | inl p =>
        rcases p with ⟨⟨T, t⟩, k⟩
        by_cases hr : r ∈ sig.roles
        · simp only [hr, dite_true]
          set mult := wMos T r hr t.1 t'
          set aset := aMos T r hr t.1 t'
          have hSpec := haMosSpec T r hr
          by_cases hpos : 0 < mult
          · have hpos' : 0 < wMos T r hr t.1 t' := hpos
            have hneA : aset.Nonempty := hSpec.2.1 t.1 t.2 t' hpos
            have hAsubM : aset ⊆ Mstar := (hSpec.1 t.1 t.2 t').trans (hsMosSub T r hr)
            rcases (hwMos T r hr t.1 t.2).val_mem t' with hfin | htop
            · -- Finite multiplicity `1 ≤ c ≤ m`: exact count `c = |aset| + (c - |aset|)`.
              have hfin' : wMos T r hr t.1 t' ≤ (m : ℕ∞) := hfin
              obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp
                (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hfin')
              have hc' : (c : ℕ∞) = mult := hc
              have hcm : c ≤ m := by rw [← hc] at hfin'; exact Nat.cast_le.mp hfin'
              have hac : aset.card ≤ c := by
                have hle : (aset.card : ℕ∞) ≤ mult := hSpec.2.2.2.2 t.1 t.2 t'
                rw [← hc'] at hle; exact Nat.cast_le.mp hle
              let headT := hneA.choose
              have hHeadMem : headT ∈ aset := hneA.choose_spec
              have hHeadM : headT ∈ Mstar := hAsubM hHeadMem
              have ht'Head : t' ∈ headT := hSpec.2.2.1 t.1 t.2 t' headT hHeadMem
              have heq :
                  {y : RawDom // Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'} ≃
                    {T' // T' ∈ aset} ⊕ Fin (c - aset.card) :=
                { toFun := fun ⟨y, hry, hty⟩ =>
                    match y, hry, hty with
                    | .inr _, hry, _ => False.elim (by
                        dsimp only [Iraw] at hry; simp only [hr, ite_true] at hry; exact hry)
                    | .inl (⟨T', u'⟩, k'), hry, hty =>
                      have hu' : u'.1 = t' := hty
                      have hry' : (k'.val = 0 ∧ T'.1 ∈ aset) ∨
                          (T'.1 = headT ∧ 1 ≤ k'.val ∧
                            (k'.val : ℕ∞) + (aset.card : ℕ∞) ≤ mult) := by
                        dsimp only [Iraw] at hry; simp only [hr, dite_true] at hry
                        dsimp only [leftEdge] at hry
                        simp only [hu', hpos', hfin', dite_true] at hry
                        exact hry
                      if hk0 : k'.val = 0 then
                        Sum.inl ⟨T'.1, hry'.elim And.right fun h => False.elim (by omega)⟩
                      else
                        Sum.inr ⟨k'.val - 1, by
                          rcases hry' with ⟨h0, _⟩ | ⟨_, h1, hle⟩
                          · exact False.elim (hk0 h0)
                          · have hleN : k'.val + aset.card ≤ c := by
                              rw [← hc', ← Nat.cast_add] at hle; exact Nat.cast_le.mp hle
                            omega⟩
                  invFun := fun z =>
                    match z with
                    | Sum.inl ⟨T', hT'⟩ =>
                      ⟨Sum.inl (⟨⟨T', hAsubM hT'⟩, ⟨t', hSpec.2.2.1 t.1 t.2 t' T' hT'⟩⟩,
                        ⟨0, Nat.succ_pos m⟩), by
                        dsimp only [Iraw]; simp only [hr, dite_true]; dsimp only [leftEdge]
                        simp only [hpos', hfin', dite_true]
                        exact Or.inl ⟨trivial, hT'⟩, rfl⟩
                    | Sum.inr j =>
                      ⟨Sum.inl (⟨⟨headT, hHeadM⟩, ⟨t', ht'Head⟩⟩,
                        ⟨j.val + 1, by omega⟩), by
                        dsimp only [Iraw]; simp only [hr, dite_true]; dsimp only [leftEdge]
                        simp only [hpos', hfin', dite_true]
                        refine Or.inr ⟨rfl, by omega, ?_⟩
                        have hleN : j.val + 1 + aset.card ≤ c := by omega
                        have hleE : ((j.val + 1 + aset.card : ℕ) : ℕ∞) ≤ (c : ℕ∞) :=
                          Nat.cast_le.mpr hleN
                        simpa [hc, Nat.cast_add] using hleE, rfl⟩
                  left_inv := fun ⟨y, hry, hty⟩ => by
                    cases y with
                    | inr _ =>
                      dsimp only [Iraw] at hry; simp only [hr, ite_true] at hry
                      exact False.elim hry
                    | inl q =>
                      rcases q with ⟨⟨T', u'⟩, k'⟩
                      have hu' : u'.1 = t' := hty
                      have hry' : (k'.val = 0 ∧ T'.1 ∈ aset) ∨
                          (T'.1 = headT ∧ 1 ≤ k'.val ∧
                            (k'.val : ℕ∞) + (aset.card : ℕ∞) ≤ mult) := by
                        dsimp only [Iraw] at hry; simp only [hr, dite_true] at hry
                        dsimp only [leftEdge] at hry
                        simp only [hu', hpos', hfin', dite_true] at hry
                        exact hry
                      by_cases hk0 : k'.val = 0
                      · simp only [hk0, dite_true]
                        apply Subtype.ext; apply congrArg Sum.inl
                        apply Prod.ext
                        · apply Sigma.ext
                          · exact Subtype.ext rfl
                          · exact heq_of_eq (Subtype.ext hu'.symm)
                        · exact Fin.ext hk0.symm
                      · simp only [hk0, dite_false]
                        rcases hry' with ⟨h0, _⟩ | ⟨hT'eq, h1, _⟩
                        · exact False.elim (hk0 h0)
                        · rcases T' with ⟨T'val, hT'M⟩
                          dsimp only at hT'eq
                          subst hT'eq
                          apply Subtype.ext; apply congrArg Sum.inl
                          apply Prod.ext
                          · exact Sigma.ext rfl (heq_of_eq (Subtype.ext hu'.symm))
                          · exact Fin.ext (by dsimp only; omega)
                  right_inv := fun z => by
                    cases z with
                    | inl x => simp
                    | inr j => simp }
              have hcardEq : ENat.card {y : RawDom //
                  Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'} = (c : ℕ∞) := by
                rw [ENat.card_congr heq, ENat.card_sum, ENat.card_eq_coe_fintype_card,
                  ENat.card_eq_coe_fintype_card, Fintype.card_coe, Fintype.card_fin, ← Nat.cast_add]
                exact congrArg Nat.cast (by omega)
              change min _ _ = min mult (M : ℕ∞)
              rw [hcardEq, hc']
            · -- Infinite multiplicity `⊤`: all `k' : Fin M` for `headT ∈ aset` inject into fiber.
              have hnotfin : ¬ wMos T r hr t.1 t' ≤ (m : ℕ∞) := by
                rw [htop]; exact not_le.mpr (ENat.natCast_lt_top m)
              let headT := hneA.choose
              have hHeadMem : headT ∈ aset := hneA.choose_spec
              have hHeadM : headT ∈ Mstar := hAsubM hHeadMem
              have ht'Head : t' ∈ headT := hSpec.2.2.1 t.1 t.2 t' headT hHeadMem
              let emb : Fin M →
                  {y : RawDom // Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'} :=
                fun k' =>
                  ⟨Sum.inl (⟨⟨headT, hHeadM⟩, ⟨t', ht'Head⟩⟩, k'), by
                    dsimp only [Iraw]; simp only [hr, dite_true]; dsimp only [leftEdge]
                    simp only [hpos', hnotfin, dite_true, dite_false]
                    exact hHeadMem, rfl⟩
              have hinj : Function.Injective emb := by
                intro k₁ k₂ hEq
                have h1 : (emb k₁).1 = (emb k₂).1 := congrArg Subtype.val hEq
                exact congrArg Prod.snd (Sum.inl.inj h1)
              have hge : (M : ℕ∞) ≤ ENat.card
                  {y : RawDom // Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'} := by
                have h1 := ENat.card_le_card_of_injective hinj
                simpa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using h1
              change min _ _ = min mult (M : ℕ∞)
              have htop' : mult = ⊤ := htop
              rw [htop', min_eq_right le_top, min_eq_right hge]
          · -- Multiplicity `0`: empty fiber.
            have hnpos' : ¬ 0 < wMos T r hr t.1 t' := hpos
            have hm0 : mult = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
            have hemp : IsEmpty
                {y : RawDom // Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'} := by
              refine ⟨fun ⟨y, hry, hty⟩ => ?_⟩
              cases y with
              | inr _ =>
                dsimp only [Iraw] at hry; simp only [hr, ite_true] at hry; exact hry
              | inl q =>
                rcases q with ⟨⟨T', u'⟩, k'⟩
                have hu' : u'.1 = t' := hty
                dsimp only [Iraw] at hry; simp only [hr, dite_true] at hry
                dsimp only [leftEdge] at hry
                simp only [hu', hnpos', dite_false] at hry
            change min _ _ = min mult (M : ℕ∞)
            rw [(ENat.card_eq_zero_iff_empty _).mpr hemp, hm0]
        · -- `r ∉ sig.roles`: edges from `inl` go to `inr` using `wType`.
          simp only [hr, dite_false]
          let tR : {u // u ∈ RTypes} :=
            ⟨t.1, mem_allRealizableTypesALCQ_iff.mpr (hMosM T.1 T.2 t.1 t.2)⟩
          have heq : {y : RawDom // Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'} ≃
              {k' : Fin M // (k'.val : ℕ∞) < wType tR r t'} :=
            { toFun := fun ⟨y, hry, hty⟩ =>
                match y, hry, hty with
                | .inl _, hry, _ => False.elim (by
                    dsimp only [Iraw] at hry; simp only [hr, dite_false] at hry; exact hry)
                | .inr (u', k'), hry, hty => by
                  dsimp only [Iraw] at hry; simp only [hr, ite_false] at hry
                  exact ⟨k', hty ▸ hry⟩
              invFun := fun ⟨k', hk'⟩ =>
                ⟨Sum.inr (⟨t', ht'R⟩, k'), by
                  dsimp only [Iraw]; simp only [hr, ite_false]; exact hk', rfl⟩
              left_inv := fun ⟨y, hry, hty⟩ => by
                cases y with
                | inl _ =>
                  dsimp only [Iraw] at hry; simp only [hr, dite_false] at hry; exact False.elim hry
                | inr q =>
                  rcases q with ⟨u', k'⟩
                  have hu : u' = ⟨t', ht'R⟩ := Subtype.ext hty
                  subst hu; rfl
              right_inv := fun ⟨k', _⟩ => rfl }
          rw [ENat.card_congr heq, hRightCount (wType tR r) ((hwType tR r).val_mem t'),
            min_eq_left (min_le_right _ _)]
    -- Every `typeOfNode x` is a realizable type over `S`.
    have hNodeReal : ∀ x : RawDom, IsRealizableTypeALCQ.{u} O S (typeOfNode x) := by
      intro x
      cases x with
      | inl p => exact hMosM p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
      | inr p => exact mem_allRealizableTypesALCQ_iff.mp p.1.2
    -- Truth Lemma: `x ∈ E.eval Iraw ↔ E ∈ typeOfNode x` for all `E ∈ S`.
    have hTruth : ∀ E : Concept NC NR, E ∈ S →
        ∀ x : RawDom, x ∈ E.eval Iraw ↔ E ∈ typeOfNode x := by
      intro E
      induction E with
      | top =>
        intro hmem x
        rcases hNodeReal x with ⟨J, e, _, hte⟩
        simp only [Concept.eval_top, Set.mem_univ, hte, mem_typeOf_iff, hmem, true_and]
      | atom A =>
        intro _ x; simp [Iraw]
      | neg C ih =>
        intro hmem x
        have hCmem : C ∈ S := alcqSub_neg_sub hmem
        rw [Concept.eval_neg, Set.mem_compl_iff, ih hCmem x]
        rcases hNodeReal x with ⟨J, e, _, hte⟩
        rw [hte, mem_typeOf_iff, mem_typeOf_iff]
        simp [hmem, hCmem]
      | and C D ihC ihD =>
        intro hmem x
        have hCmem : C ∈ S := alcqSub_and_left hmem
        have hDmem : D ∈ S := alcqSub_and_right hmem
        rw [Concept.eval_and, Set.mem_inter_iff, ihC hCmem x, ihD hDmem x]
        rcases hNodeReal x with ⟨J, e, _, hte⟩
        rw [hte, mem_typeOf_iff, mem_typeOf_iff, mem_typeOf_iff]
        simp [hmem, hCmem, hDmem]
      | atLeast n r C ih =>
        intro hmem x
        have hCmem : C ∈ S := alcqSub_atLeast_sub hmem
        have hnm : n ≤ m := le_maxCardBound hmem
        rw [Concept.mem_eval_atLeast]
        have hfib : ENat.card {y : RawDom // Iraw.interpR r x y ∧ y ∈ C.eval Iraw} =
            ∑ t' ∈ RTypes.filter (fun t' => C ∈ t'),
              ENat.card {y : RawDom // Iraw.interpR r x y ∧ typeOfNode y = t'} := by
          have h1 := enatCard_subtype_eq_sum_fibers typeOfNode
            (fun y => Iraw.interpR r x y ∧ y ∈ C.eval Iraw)
            (RTypes.filter fun t' => C ∈ t') (fun y ⟨_, hCy⟩ => by
              rw [Finset.mem_filter, mem_allRealizableTypesALCQ_iff]
              exact ⟨hNodeReal y, (ih hCmem y).mp hCy⟩)
          rw [h1]
          refine Finset.sum_congr rfl fun t' ht' => ?_
          have hCt' : C ∈ t' := (Finset.mem_filter.mp ht').2
          refine ENat.card_congr
            { toFun := fun ⟨y, ⟨hr, _⟩, hty⟩ => ⟨y, hr, hty⟩
              invFun := fun ⟨y, hr, hty⟩ =>
                ⟨y, ⟨hr, (ih hCmem y).mpr (hty.symm ▸ hCt')⟩, hty⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hfib, enat_le_sum_min_iff _ _ m n hnm]
        cases x with
        | inr p =>
          rcases p with ⟨t, k⟩
          have hsum : (∑ t' ∈ RTypes.filter (fun t' => C ∈ t'),
              min (ENat.card {y : RawDom // Iraw.interpR r (Sum.inr (t, k)) y ∧ typeOfNode y = t'})
                (M : ℕ∞)) =
              ∑ t' ∈ RTypes.filter (fun t' => C ∈ t'), min (wType t r t') (M : ℕ∞) :=
            Finset.sum_congr rfl fun t' ht' =>
              hFiberCount (Sum.inr (t, k)) r t' (Finset.mem_filter.mp ht').1
          rw [hsum, ← enat_le_sum_min_iff _ _ m n hnm]
          exact ((hwType t r).card_iff n C hmem).symm
        | inl p =>
          rcases p with ⟨⟨T, t⟩, k⟩
          by_cases hr : r ∈ sig.roles
          · have hsum : (∑ t' ∈ RTypes.filter (fun t' => C ∈ t'),
                min (ENat.card {y : RawDom //
                    Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'}) (M : ℕ∞)) =
                ∑ t' ∈ RTypes.filter (fun t' => C ∈ t'), min (wMos T r hr t.1 t') (M : ℕ∞) := by
              refine Finset.sum_congr rfl fun t' ht' => ?_
              have hfc := hFiberCount (Sum.inl (⟨T, t⟩, k)) r t' (Finset.mem_filter.mp ht').1
              simpa [hr] using hfc
            rw [hsum, ← enat_le_sum_min_iff _ _ m n hnm]
            exact ((hwMos T r hr t.1 t.2).card_iff n C hmem).symm
          · let tR : {u // u ∈ RTypes} :=
              ⟨t.1, mem_allRealizableTypesALCQ_iff.mpr (hMosM T.1 T.2 t.1 t.2)⟩
            have hsum : (∑ t' ∈ RTypes.filter (fun t' => C ∈ t'),
                min (ENat.card {y : RawDom //
                    Iraw.interpR r (Sum.inl (⟨T, t⟩, k)) y ∧ typeOfNode y = t'}) (M : ℕ∞)) =
                ∑ t' ∈ RTypes.filter (fun t' => C ∈ t'), min (wType tR r t') (M : ℕ∞) := by
              refine Finset.sum_congr rfl fun t' ht' => ?_
              have hfc := hFiberCount (Sum.inl (⟨T, t⟩, k)) r t' (Finset.mem_filter.mp ht').1
              simpa [hr, tR] using hfc
            rw [hsum, ← enat_le_sum_min_iff _ _ m n hnm]
            exact ((hwType tR r).card_iff n C hmem).symm
    -- `Iraw` is a model of `O`.
    have hIrawMod : Iraw.ModelsALCQ O := by
      refine ⟨fun ci hci => Interpretation.satisfiesCI_iff.mpr fun x hx => ?_⟩
      have hlhs : ci.lhs ∈ S := mem_alcqSub_ci_lhs hci
      have hrhs : ci.rhs ∈ S := mem_alcqSub_ci_rhs hci
      have hmemL : ci.lhs ∈ typeOfNode x := (hTruth ci.lhs hlhs x).mp hx
      rcases hNodeReal x with ⟨J, e, hJ, hte⟩
      rw [hte, mem_typeOf_iff] at hmemL
      exact (hTruth ci.rhs hrhs x).mpr
        (by rw [hte, mem_typeOf_iff]
            exact ⟨hrhs, Interpretation.satisfiesCI_iff.mp (hJ.cis ci hci) e hmemL.2⟩)
    -- `sig`-bisimulation relating left nodes sharing the same mosaic `T ∈ Mstar`.
    let Z : RawDom → RawDom → Prop := fun x y =>
      match x, y with
      | .inl (⟨T, _⟩, _), .inl (⟨T', _⟩, _) => T = T'
      | _, _ => False
    have hZBis : IsBisimulation sig Iraw Iraw Z := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy A hA
        cases x with
        | inr _ => exact False.elim hxy
        | inl p =>
          cases y with
          | inr _ => exact False.elim hxy
          | inl q =>
            rcases p with ⟨⟨T, t⟩, k⟩
            rcases q with ⟨⟨T', t'⟩, k'⟩
            change T = T' at hxy
            subst hxy
            have hAtCons : SatisfiesAtomicConsistencyALCQ sig T.1 :=
              by_contra fun h => hNoBad T.1 T.2 (Or.inl h)
            exact hAtCons t.1 t.2 t'.1 t'.2 A hA
      · intro x y hxy r hr x' hrx'
        cases x with
        | inr _ => exact False.elim hxy
        | inl p =>
          cases y with
          | inr _ => exact False.elim hxy
          | inl q =>
            rcases p with ⟨⟨T, t⟩, k⟩
            rcases q with ⟨⟨T', s⟩, l⟩
            change T = T' at hxy
            subst hxy
            cases x' with
            | inr _ => exact False.elim (by simpa [Iraw, hr] using hrx')
            | inl p' =>
              rcases p' with ⟨⟨U, u⟩, k'⟩
              have hSpec := haMosSpec T r hr
              have hUinA : U.1 ∈ aMos T r hr t.1 u.1 := by
                dsimp only [Iraw] at hrx'; simp only [hr, dite_true] at hrx'
                dsimp only [leftEdge] at hrx'
                split_ifs at hrx' with hpos hfin
                · rcases hrx' with ⟨_, hmem⟩ | ⟨heq, _, _⟩
                  · exact hmem
                  · have hch := (hSpec.2.1 t.1 t.2 u.1 hpos).choose_spec
                    rw [← heq] at hch; exact hch
                · exact hrx'
              have hUinS : U.1 ∈ sMos T r hr := hSpec.1 t.1 t.2 u.1 hUinA
              obtain ⟨v, hvU, hposV, hUinAv⟩ := hSpec.2.2.2.1 U.1 hUinS s.1 s.2
              have hposV' : 0 < wMos T r hr s.1 v := hposV
              refine ⟨Sum.inl (⟨U, ⟨v, hvU⟩⟩, ⟨0, Nat.succ_pos m⟩), ?_, rfl⟩
              dsimp only [Iraw]; simp only [hr, dite_true]; dsimp only [leftEdge]
              simp only [hposV', dite_true]
              split_ifs
              · exact Or.inl ⟨trivial, hUinAv⟩
              · exact hUinAv
      · intro x y hxy r hr y' hry'
        cases x with
        | inr _ => exact False.elim hxy
        | inl p =>
          cases y with
          | inr _ => exact False.elim hxy
          | inl q =>
            rcases p with ⟨⟨T, t⟩, k⟩
            rcases q with ⟨⟨T', s⟩, l⟩
            change T = T' at hxy
            subst hxy
            cases y' with
            | inr _ => exact False.elim (by simpa [Iraw, hr] using hry')
            | inl q' =>
              rcases q' with ⟨⟨U, u⟩, l'⟩
              have hSpec := haMosSpec T r hr
              have hUinA : U.1 ∈ aMos T r hr s.1 u.1 := by
                dsimp only [Iraw] at hry'; simp only [hr, dite_true] at hry'
                dsimp only [leftEdge] at hry'
                split_ifs at hry' with hpos hfin
                · rcases hry' with ⟨_, hmem⟩ | ⟨heq, _, _⟩
                  · exact hmem
                  · have hch := (hSpec.2.1 s.1 s.2 u.1 hpos).choose_spec
                    rw [← heq] at hch; exact hch
                · exact hry'
              have hUinS : U.1 ∈ sMos T r hr := hSpec.1 s.1 s.2 u.1 hUinA
              obtain ⟨v, hvU, hposV, hUinAv⟩ := hSpec.2.2.2.1 U.1 hUinS t.1 t.2
              have hposV' : 0 < wMos T r hr t.1 v := hposV
              refine ⟨Sum.inl (⟨U, ⟨v, hvU⟩⟩, ⟨0, Nat.succ_pos m⟩), ?_, rfl⟩
              dsimp only [Iraw]; simp only [hr, dite_true]; dsimp only [leftEdge]
              simp only [hposV', dite_true]
              split_ifs
              · exact Or.inl ⟨trivial, hUinAv⟩
              · exact hUinAv
    -- Retype finite `RawDom` to `ULift.{u, 0} (Fin (Fintype.card RawDom))` in universe `u`.
    let eFin : ULift.{u, 0} (Fin (Fintype.card RawDom)) ≃ RawDom :=
      Equiv.ulift.trans (Fintype.equivFin RawDom).symm
    let Iu : Interpretation.{u} NC NR := Interpretation.retype Iraw eFin
    let x₁ : RawDom := Sum.inl (⟨⟨T₀, hT₀M⟩, ⟨t₁, ht₁T₀⟩⟩, ⟨0, Nat.succ_pos m⟩)
    let x₂ : RawDom := Sum.inl (⟨⟨T₀, hT₀M⟩, ⟨t₂, ht₂T₀⟩⟩, ⟨0, Nat.succ_pos m⟩)
    refine jointlyBisimConsistentALCQ_iff_single.mpr
      ⟨Iu, eFin.symm x₁, eFin.symm x₂, Interpretation.modelsALCQ_retype eFin hIrawMod, ?_, ?_, ?_⟩
    · exact (Interpretation.mem_eval_retype Iraw eFin C₀ _).mpr
        (by simpa using (hTruth C₀ (mem_alcqSub_left O C₀ D₀) x₁).mpr hC₀)
    · exact (Interpretation.mem_eval_retype Iraw eFin D₀ _).mpr
        (by simpa using (hTruth D₀ (mem_alcqSub_right O C₀ D₀) x₂).mpr hD₀)
    · refine Interpretation.bisimilar_retype (I := Iraw) eFin ?_
      simpa only [Equiv.apply_symm_apply] using
        (bisimilar_iff.mpr ⟨Z, hZBis, rfl⟩ : Bisimilar sig Iraw x₁ Iraw x₂)

end Papers.arxiv_2507_15689
