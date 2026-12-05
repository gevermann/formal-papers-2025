module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Aragão, "Propositional Measure
   Logic", arXiv:2505.14693, https://arxiv.org/abs/2505.14693. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14693.Soundness

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Propositional Measure Logic: Worked Examples and Non-Vacuity Witnesses

This module formalizes the three worked examples of Francisco Aragão, *Propositional Measure
Logic* (`arXiv:2505.14693`, `main.tex`), together with discrepancy witnesses documented in
`README.md` (`## Formalization Notes`) and unconditional non-degenerate joint-hypothesis
non-vacuity witnesses for the main theorems:

- Standard two-atom collection `C = {v₀, v₁, v₂, v₃}` (`main.tex:222-228`).
- **Example 5** (`Ex:justificationExemploUnico`, `main.tex:221-251`): justifying sequences for
  `A ∧ ¬B`, plus a witness showing why the printed tuples `⟨v₂, v₁⟩`, `⟨v₂, v₃⟩`, `⟨v₃, v₃⟩` do
  not satisfy the paper's own justification criterion `v_j(B) ≠ 1`.
- **Example 9** (`ex:ElementaryAleatoryEventOfaFormulaDISJUNCAO`, `main.tex:311-324`): exact
  sample space cardinality `|A_{A ∨ B}| = 16` and justifying set cardinality `|J_{A ∨ B}| = 12`.
- **Example 11** (`Ex:LogicalMeasure03`, `main.tex:394-419`): exact justifying set cardinality
  `|J_{A ∨ ¬B}| = 12` and closed-form logical measures for both `A ∨ ¬B` and `A ∧ ¬B`.
- **Non-vacuity witnesses**: `nonvacuity_probabilistic_soundness` (on a non-uniform 4-valuation
  BPD with weights `1/10, 2/10, 3/10, 4/10` and nontrivial tautologies `A ∨ ¬A` and
  `((A → B) ∧ A) → B`) and `nonvacuity_classicalConnection`.
-/

public section

namespace Papers.arxiv_2505_14693

/-! ### Standard Two-Atom Valuation Collection (`main.tex:222-228`) -/

/-- Propositional letter `A` in the two-atom example language (`Fin 2`). -/
def atomA : Formula (Fin 2) := .atom 0

/-- Propositional letter `B` in the two-atom example language (`Fin 2`). -/
def atomB : Formula (Fin 2) := .atom 1

/-- Valuation `v₀`: `v₀(A) = false`, `v₀(B) = false` (`main.tex:224`). -/
def val0 : Valuation (Fin 2) := ![false, false]

/-- Valuation `v₁`: `v₁(A) = false`, `v₁(B) = true` (`main.tex:225`). -/
def val1 : Valuation (Fin 2) := ![false, true]

/-- Valuation `v₂`: `v₂(A) = true`, `v₂(B) = false` (`main.tex:226`). -/
def val2 : Valuation (Fin 2) := ![true, false]

/-- Valuation `v₃`: `v₃(A) = true`, `v₃(B) = true` (`main.tex:227`). -/
def val3 : Valuation (Fin 2) := ![true, true]

/-- The standard collection `C = {v₀, v₁, v₂, v₃}` of all four two-atom truth valuations
(`main.tex:222-228`). -/
def twoAtomValuations : Finset (Valuation (Fin 2)) :=
  {val0, val1, val2, val3}

private theorem val0_ne_val1 : val0 ≠ val1 := by
  intro h; have := congrFun h 1; simp [val0, val1] at this

private theorem val0_ne_val2 : val0 ≠ val2 := by
  intro h; have := congrFun h 0; simp [val0, val2] at this

private theorem val0_ne_val3 : val0 ≠ val3 := by
  intro h; have := congrFun h 0; simp [val0, val3] at this

private theorem val1_ne_val2 : val1 ≠ val2 := by
  intro h; have := congrFun h 0; simp [val1, val2] at this

private theorem val1_ne_val3 : val1 ≠ val3 := by
  intro h; have := congrFun h 0; simp [val1, val3] at this

private theorem val2_ne_val3 : val2 ≠ val3 := by
  intro h; have := congrFun h 1; simp [val2, val3] at this

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))
  simpa using h

/-- The standard two-atom valuation collection has cardinality `4`. -/
theorem twoAtomValuations_card : twoAtomValuations.card = 4 := by
  rw [twoAtomValuations]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [val2_ne_val3]
  · simp [val1_ne_val2, val1_ne_val3]
  · simp [val0_ne_val1, val0_ne_val2, val0_ne_val3]

private theorem generatedFrom_pair_leaf_twoAtom {v₁ v₂ : Valuation (Fin 2)}
    (h₁ : v₁ ∈ twoAtomValuations) (h₂ : v₂ ∈ twoAtomValuations) :
    (WFS.pair (.leaf v₁) (.leaf v₂)).GeneratedFrom
      (twoAtomValuations : Set (Valuation (Fin 2))) := by
  rw [WFS.generatedFrom_pair_iff, WFS.generatedFrom_leaf_iff, WFS.generatedFrom_leaf_iff]
  exact ⟨h₁, h₂⟩

/-! ### Example 5 (`Ex:justificationExemploUnico`, `main.tex:221-251`) -/

/-- Exact justifying set for `φ = A ∧ ¬B` over `C = {v₀, v₁, v₂, v₃}` (Example 5,
`Ex:justificationExemploUnico`, `main.tex:221-251`): `J_{A ∧ ¬B}` consists of the four pairs
`⟨v₂, v₀⟩`, `⟨v₂, v₂⟩`, `⟨v₃, v₀⟩`, `⟨v₃, v₂⟩` where `v_i(A) = true` and `v_j(B) = false`. -/
theorem example5_justifyingFinset :
    justifyingFinset twoAtomValuations (atomA.and atomB.neg) =
      {WFS.pair (.leaf val2) (.leaf val0),
       WFS.pair (.leaf val2) (.leaf val2),
       WFS.pair (.leaf val3) (.leaf val0),
       WFS.pair (.leaf val3) (.leaf val2)} := by
  ext s
  rw [mem_justifyingFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hgen, hj⟩
    cases s with
    | leaf v =>
      exact False.elim (not_justifies_and_leaf v atomA atomB.neg hj)
    | pair s₁ s₂ =>
      rw [WFS.generatedFrom_pair_iff] at hgen
      rw [justifies_and_pair_iff] at hj
      rcases hj with ⟨hj₁, hj₂⟩
      cases s₁ with
      | pair _ _ => exact False.elim (not_justifies_atom_pair _ _ _ hj₁)
      | leaf v₁ =>
        cases s₂ with
        | pair _ _ =>
          have ha2 : Associated atomB (.pair _ _) := (associated_neg_iff _ _).mp hj₂.associated
          exact False.elim (not_associated_atom_pair _ _ _ ha2)
        | leaf v₂ =>
          have hv₁ : v₁ ∈ twoAtomValuations := (WFS.generatedFrom_leaf_iff).mp hgen.1
          have hv₂ : v₂ ∈ twoAtomValuations := (WFS.generatedFrom_leaf_iff).mp hgen.2
          have hA : v₁ 0 = true := (justifies_atom_leaf_iff v₁ 0).mp hj₁
          have hB : v₂ 1 ≠ true := by
            intro htrue
            have hnb := (justifies_neg_iff (associated_atom_leaf 1 v₂)).mp hj₂
            exact hnb ((justifies_atom_leaf_iff v₂ 1).mpr htrue)
          simp only [twoAtomValuations, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
          rcases hv₁ with rfl | rfl | rfl | rfl <;>
            rcases hv₂ with rfl | rfl | rfl | rfl <;>
            simp [val0, val1, val2, val3] at hA hB ⊢
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
        (by simp [twoAtomValuations]), ?_⟩
      rw [justifies_and_pair_iff]
      exact ⟨(justifies_atom_leaf_iff val2 0).mpr (by simp [val2]),
        (justifies_neg_iff (associated_atom_leaf 1 val0)).mpr (by simp [val0])⟩
    · refine ⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
        (by simp [twoAtomValuations]), ?_⟩
      rw [justifies_and_pair_iff]
      exact ⟨(justifies_atom_leaf_iff val2 0).mpr (by simp [val2]),
        (justifies_neg_iff (associated_atom_leaf 1 val2)).mpr (by simp [val2])⟩
    · refine ⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
        (by simp [twoAtomValuations]), ?_⟩
      rw [justifies_and_pair_iff]
      exact ⟨(justifies_atom_leaf_iff val3 0).mpr (by simp [val3]),
        (justifies_neg_iff (associated_atom_leaf 1 val0)).mpr (by simp [val0])⟩
    · refine ⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
        (by simp [twoAtomValuations]), ?_⟩
      rw [justifies_and_pair_iff]
      exact ⟨(justifies_atom_leaf_iff val3 0).mpr (by simp [val3]),
        (justifies_neg_iff (associated_atom_leaf 1 val2)).mpr (by simp [val2])⟩

/-- Cardinality of the justifying set in Example 5: `|J_{A ∧ ¬B}| = 4`. -/
theorem example5_justifyingFinset_card :
    (justifyingFinset twoAtomValuations (atomA.and atomB.neg)).card = 4 := by
  rw [example5_justifyingFinset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [val0_ne_val2]
  · simp [val2_ne_val3]
  · simp [val0_ne_val2, val2_ne_val3]

/-- Discrepancy witness for Example 5 (`main.tex:241-249`): the printed tuples `⟨v₂, v₁⟩`,
`⟨v₂, v₃⟩`, and `⟨v₃, v₃⟩` do not justify `A ∧ ¬B` because `v₁(B) = v₃(B) = true`. -/
theorem example5_printed_tuples_not_justifying :
    ¬ Justifies (WFS.pair (.leaf val2) (.leaf val1)) (atomA.and atomB.neg) ∧
    ¬ Justifies (WFS.pair (.leaf val2) (.leaf val3)) (atomA.and atomB.neg) ∧
    ¬ Justifies (WFS.pair (.leaf val3) (.leaf val3)) (atomA.and atomB.neg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := (justifies_and_pair_iff.mp h).2
    exact ((justifies_neg_iff (associated_atom_leaf 1 val1)).mp h2)
      ((justifies_atom_leaf_iff val1 1).mpr (by simp [val1]))
  · intro h
    have h2 := (justifies_and_pair_iff.mp h).2
    exact ((justifies_neg_iff (associated_atom_leaf 1 val3)).mp h2)
      ((justifies_atom_leaf_iff val3 1).mpr (by simp [val3]))
  · intro h
    have h2 := (justifies_and_pair_iff.mp h).2
    exact ((justifies_neg_iff (associated_atom_leaf 1 val3)).mp h2)
      ((justifies_atom_leaf_iff val3 1).mpr (by simp [val3]))

/-! ### Example 9 (`ex:ElementaryAleatoryEventOfaFormulaDISJUNCAO`, `main.tex:311-324`) -/

/-- Sample space size for `φ = A ∨ B` over `C = {v₀, v₁, v₂, v₃}` (Example 9,
`ex:ElementaryAleatoryEventOfaFormulaDISJUNCAO`, `main.tex:311-324`): `|A_{A ∨ B}| = 4² = 16`. -/
theorem example9_sampleSpace_card :
    (associatedFinset twoAtomValuations (atomA.or atomB)).card = 16 := by
  rw [card_associatedFinset, twoAtomValuations_card]
  simp [atomA, atomB]

/-- Justifying set size for `φ = A ∨ B` over `C = {v₀, v₁, v₂, v₃}`: `|J_{A ∨ B}| = 12`
(witnessing the discrepancy against the 4-element listing printed at `main.tex:315-322`). -/
theorem example9_justifyingFinset_card :
    (justifyingFinset twoAtomValuations (atomA.or atomB)).card = 12 := by
  have hcomp :
      ((associatedFinset twoAtomValuations (atomA.or atomB)).filter
          (fun s ↦ ¬ Justifies s (atomA.or atomB))).card = 4 := by
    have heq :
        (associatedFinset twoAtomValuations (atomA.or atomB)).filter
            (fun s ↦ ¬ Justifies s (atomA.or atomB)) =
          {WFS.pair (.leaf val0) (.leaf val0),
           WFS.pair (.leaf val0) (.leaf val2),
           WFS.pair (.leaf val1) (.leaf val0),
           WFS.pair (.leaf val1) (.leaf val2)} := by
      ext s
      rw [Finset.mem_filter, mem_associatedFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hgen, ha⟩, hnj⟩
        cases s with
        | leaf v => exact False.elim (not_associated_or_leaf _ _ _ ha)
        | pair s₁ s₂ =>
          rw [WFS.generatedFrom_pair_iff] at hgen
          rw [associated_or_pair_iff] at ha
          rw [justifies_or_pair_iff ha.1 ha.2] at hnj
          push Not at hnj
          cases s₁ with
          | pair _ _ => exact False.elim (not_associated_atom_pair _ _ _ ha.1)
          | leaf v₁ =>
            cases s₂ with
            | pair _ _ => exact False.elim (not_associated_atom_pair _ _ _ ha.2)
            | leaf v₂ =>
              have hv₁ : v₁ ∈ twoAtomValuations := (WFS.generatedFrom_leaf_iff).mp hgen.1
              have hv₂ : v₂ ∈ twoAtomValuations := (WFS.generatedFrom_leaf_iff).mp hgen.2
              have hA : v₁ 0 ≠ true := fun ht ↦ hnj.1 ((justifies_atom_leaf_iff v₁ 0).mpr ht)
              have hB : v₂ 1 ≠ true := fun ht ↦ hnj.2 ((justifies_atom_leaf_iff v₂ 1).mpr ht)
              simp only [twoAtomValuations, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
              rcases hv₁ with rfl | rfl | rfl | rfl <;>
                rcases hv₂ with rfl | rfl | rfl | rfl <;>
                simp [val0, val1, val2, val3] at hA hB ⊢
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val0,
              associated_atom_leaf 1 val0⟩⟩, ?_⟩
          rw [atomA, atomB,
            justifies_or_pair_iff (associated_atom_leaf 0 val0) (associated_atom_leaf 1 val0)]
          simp [val0]
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val0,
              associated_atom_leaf 1 val2⟩⟩, ?_⟩
          rw [atomA, atomB,
            justifies_or_pair_iff (associated_atom_leaf 0 val0) (associated_atom_leaf 1 val2)]
          simp [val0, val2]
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val1,
              associated_atom_leaf 1 val0⟩⟩, ?_⟩
          rw [atomA, atomB,
            justifies_or_pair_iff (associated_atom_leaf 0 val1) (associated_atom_leaf 1 val0)]
          simp [val1, val0]
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val1,
              associated_atom_leaf 1 val2⟩⟩, ?_⟩
          rw [atomA, atomB,
            justifies_or_pair_iff (associated_atom_leaf 0 val1) (associated_atom_leaf 1 val2)]
          simp [val1, val2]
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [val0_ne_val2]
    · simp [val0_ne_val1]
    · simp [val0_ne_val2, val0_ne_val1]
  have hsum := card_filter_add_not (associatedFinset twoAtomValuations (atomA.or atomB))
    (fun s ↦ Justifies s (atomA.or atomB))
  rw [example9_sampleSpace_card, hcomp, ← justifyingFinset_eq_filter] at hsum
  omega

/-! ### Example 11 (`Ex:LogicalMeasure03`, `main.tex:394-419`) -/

private theorem twoAtom_logicalMeasure_atomA (bpd : BasicWeightDist (Fin 2))
    (hC : bpd.valuations = twoAtomValuations) :
    logicalMeasure bpd atomA = bpd.weight val2 + bpd.weight val3 := by
  rw [atomA, logicalMeasure_atom, hC]
  have hfilt : twoAtomValuations.filter (fun v ↦ v 0 = true) = {val2, val3} := by
    ext v
    simp only [twoAtomValuations, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hv⟩ <;> simp [val0, val1, val2, val3] at hv ⊢
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [val2]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [val3]⟩
  rw [hfilt, Finset.sum_pair val2_ne_val3]

private theorem twoAtom_logicalMeasure_atomB (bpd : BasicWeightDist (Fin 2))
    (hC : bpd.valuations = twoAtomValuations) :
    logicalMeasure bpd atomB = bpd.weight val1 + bpd.weight val3 := by
  rw [atomB, logicalMeasure_atom, hC]
  have hfilt : twoAtomValuations.filter (fun v ↦ v 1 = true) = {val1, val3} := by
    ext v
    simp only [twoAtomValuations, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hv⟩ <;> simp [val0, val1, val2, val3] at hv ⊢
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by simp [val1]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [val3]⟩
  rw [hfilt, Finset.sum_pair val1_ne_val3]

private theorem twoAtom_sum_weights (bpd : BasicWeightDist (Fin 2))
    (hC : bpd.valuations = twoAtomValuations) :
    bpd.weight val0 + bpd.weight val1 + bpd.weight val2 + bpd.weight val3 = 1 := by
  have hsum := bpd.sum_weight_eq_one
  rw [hC, twoAtomValuations, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton] at hsum
  · linarith
  · simp [val2_ne_val3]
  · simp [val1_ne_val2, val1_ne_val3]
  · simp [val0_ne_val1, val0_ne_val2, val0_ne_val3]

/-- Exact logical measure of `φ = A ∨ ¬B` over `C = {v₀, v₁, v₂, v₃}` (Example 11,
`Ex:LogicalMeasure03`, `main.tex:394-419`):
`μ(A ∨ ¬B) = 1 - (p̄(v₀) + p̄(v₁))(p̄(v₁) + p̄(v₃))`. -/
theorem example11_logicalMeasure_or_neg (bpd : BasicWeightDist (Fin 2))
    (hC : bpd.valuations = twoAtomValuations) :
    logicalMeasure bpd (atomA.or atomB.neg) =
      1 - (bpd.weight val0 + bpd.weight val1) * (bpd.weight val1 + bpd.weight val3) := by
  rw [logicalMeasure_or_eq_one_sub, logicalMeasure_neg,
    twoAtom_logicalMeasure_atomA bpd hC, twoAtom_logicalMeasure_atomB bpd hC]
  have htot := twoAtom_sum_weights bpd hC
  have h1 : 1 - (bpd.weight val2 + bpd.weight val3) = bpd.weight val0 + bpd.weight val1 := by
    linarith
  have h2 : 1 - (1 - (bpd.weight val1 + bpd.weight val3)) = bpd.weight val1 + bpd.weight val3 := by
    linarith
  rw [h1, h2]

/-- Exact logical measure of `A ∧ ¬B` over `C = {v₀, v₁, v₂, v₃}`, matching the 4-element
justifying set `J = {⟨v₂, v₀⟩, ⟨v₂, v₂⟩, ⟨v₃, v₀⟩, ⟨v₃, v₂⟩}` printed at `main.tex:401-408`:
`μ(A ∧ ¬B) = (p̄(v₂) + p̄(v₃))(p̄(v₀) + p̄(v₂))`. -/
theorem example11_logicalMeasure_and_neg (bpd : BasicWeightDist (Fin 2))
    (hC : bpd.valuations = twoAtomValuations) :
    logicalMeasure bpd (atomA.and atomB.neg) =
      (bpd.weight val2 + bpd.weight val3) * (bpd.weight val0 + bpd.weight val2) := by
  rw [logicalMeasure_and, logicalMeasure_neg,
    twoAtom_logicalMeasure_atomA bpd hC, twoAtom_logicalMeasure_atomB bpd hC]
  have htot := twoAtom_sum_weights bpd hC
  have h1 : 1 - (bpd.weight val1 + bpd.weight val3) = bpd.weight val0 + bpd.weight val2 := by
    linarith
  rw [h1]

/-- Cardinality of the justifying set for `A ∨ ¬B` over `C = {v₀, v₁, v₂, v₃}`:
`|J_{A ∨ ¬B}| = 12` (witnessing the discrepancy against the 4-element set printed at
`main.tex:401-408`, which is `J_{A ∧ ¬B}`). -/
theorem example11_justifyingFinset_card :
    (justifyingFinset twoAtomValuations (atomA.or atomB.neg)).card = 12 := by
  have htot : (associatedFinset twoAtomValuations (atomA.or atomB.neg)).card = 16 := by
    rw [card_associatedFinset, twoAtomValuations_card]
    simp [atomA, atomB]
  have hcomp :
      ((associatedFinset twoAtomValuations (atomA.or atomB.neg)).filter
          (fun s ↦ ¬ Justifies s (atomA.or atomB.neg))).card = 4 := by
    have heq :
        (associatedFinset twoAtomValuations (atomA.or atomB.neg)).filter
            (fun s ↦ ¬ Justifies s (atomA.or atomB.neg)) =
          {WFS.pair (.leaf val0) (.leaf val1),
           WFS.pair (.leaf val0) (.leaf val3),
           WFS.pair (.leaf val1) (.leaf val1),
           WFS.pair (.leaf val1) (.leaf val3)} := by
      ext s
      rw [Finset.mem_filter, mem_associatedFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hgen, ha⟩, hnj⟩
        cases s with
        | leaf v => exact False.elim (not_associated_or_leaf _ _ _ ha)
        | pair s₁ s₂ =>
          rw [WFS.generatedFrom_pair_iff] at hgen
          rw [associated_or_pair_iff] at ha
          rw [justifies_or_pair_iff ha.1 ha.2] at hnj
          push Not at hnj
          cases s₁ with
          | pair _ _ => exact False.elim (not_associated_atom_pair _ _ _ ha.1)
          | leaf v₁ =>
            cases s₂ with
            | pair _ _ =>
              have ha2 := (associated_neg_iff _ _).mp ha.2
              exact False.elim (not_associated_atom_pair _ _ _ ha2)
            | leaf v₂ =>
              have hv₁ : v₁ ∈ twoAtomValuations := (WFS.generatedFrom_leaf_iff).mp hgen.1
              have hv₂ : v₂ ∈ twoAtomValuations := (WFS.generatedFrom_leaf_iff).mp hgen.2
              have hA : v₁ 0 ≠ true := fun ht ↦ hnj.1 ((justifies_atom_leaf_iff v₁ 0).mpr ht)
              have hB : v₂ 1 = true := by
                have hnb := hnj.2
                rw [atomB, justifies_neg_iff (associated_atom_leaf 1 v₂)] at hnb
                push Not at hnb
                exact (justifies_atom_leaf_iff v₂ 1).mp hnb
              simp only [twoAtomValuations, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
              rcases hv₁ with rfl | rfl | rfl | rfl <;>
                rcases hv₂ with rfl | rfl | rfl | rfl <;>
                simp [val0, val1, val2, val3] at hA hB ⊢
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val0,
              (associated_neg_iff _ _).mpr (associated_atom_leaf 1 val1)⟩⟩, ?_⟩
          rw [atomA, atomB, justifies_or_pair_iff (associated_atom_leaf 0 val0)
            ((associated_neg_iff _ _).mpr (associated_atom_leaf 1 val1)),
            justifies_neg_iff (associated_atom_leaf 1 val1)]
          simp [val0, val1]
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val0,
              (associated_neg_iff _ _).mpr (associated_atom_leaf 1 val3)⟩⟩, ?_⟩
          rw [atomA, atomB, justifies_or_pair_iff (associated_atom_leaf 0 val0)
            ((associated_neg_iff _ _).mpr (associated_atom_leaf 1 val3)),
            justifies_neg_iff (associated_atom_leaf 1 val3)]
          simp [val0, val3]
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val1,
              (associated_neg_iff _ _).mpr (associated_atom_leaf 1 val1)⟩⟩, ?_⟩
          rw [atomA, atomB, justifies_or_pair_iff (associated_atom_leaf 0 val1)
            ((associated_neg_iff _ _).mpr (associated_atom_leaf 1 val1)),
            justifies_neg_iff (associated_atom_leaf 1 val1)]
          simp [val1]
        · refine ⟨⟨generatedFrom_pair_leaf_twoAtom (by simp [twoAtomValuations])
              (by simp [twoAtomValuations]),
            (associated_or_pair_iff _ _ _ _).mpr ⟨associated_atom_leaf 0 val1,
              (associated_neg_iff _ _).mpr (associated_atom_leaf 1 val3)⟩⟩, ?_⟩
          rw [atomA, atomB, justifies_or_pair_iff (associated_atom_leaf 0 val1)
            ((associated_neg_iff _ _).mpr (associated_atom_leaf 1 val3)),
            justifies_neg_iff (associated_atom_leaf 1 val3)]
          simp [val1, val3]
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [val1_ne_val3]
    · simp [val0_ne_val1]
    · simp [val1_ne_val3, val0_ne_val1]
  have hsum := card_filter_add_not (associatedFinset twoAtomValuations (atomA.or atomB.neg))
    (fun s ↦ Justifies s (atomA.or atomB.neg))
  rw [htot, hcomp, ← justifyingFinset_eq_filter] at hsum
  omega

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- A concrete non-uniform, non-Dirac basic weight distribution over all four two-atom
valuations `C = {v₀, v₁, v₂, v₃}` assigning weights `1/10, 2/10, 3/10, 4/10`. -/
noncomputable def nonuniformTwoAtomBPD : BasicWeightDist (Fin 2) where
  valuations := twoAtomValuations
  weight v :=
    if v = val0 then 1 / 10
    else if v = val1 then 2 / 10
    else if v = val2 then 3 / 10
    else if v = val3 then 4 / 10
    else 0
  weight_nonneg v := by
    split_ifs <;> norm_num
  weight_eq_zero_of_notMem v hv := by
    simp only [twoAtomValuations, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  sum_weight_eq_one := by
    rw [twoAtomValuations, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · simp [val0_ne_val1.symm, val0_ne_val2.symm, val0_ne_val3.symm,
        val1_ne_val2.symm, val1_ne_val3.symm, val2_ne_val3.symm]
      norm_num
    · simp [val2_ne_val3]
    · simp [val1_ne_val2, val1_ne_val3]
    · simp [val0_ne_val1, val0_ne_val2, val0_ne_val3]

/-- Joint non-vacuity witness for `probabilistic_soundness` (`main.tex:460-462`): on the
non-uniform four-valuation BPD `nonuniformTwoAtomBPD` (with `μ(A) = 7/10`, `μ(B) = 6/10`),
both `A ∨ ¬A` and `((A → B) ∧ A) → B` are genuine classical tautologies with strictly positive
logical measures (`79/100` and `> 0` respectively). -/
theorem nonvacuity_probabilistic_soundness :
    IsClassicalTautology (atomA.or atomA.neg) ∧
    logicalMeasure nonuniformTwoAtomBPD (atomA.or atomA.neg) = 79 / 100 ∧
    IsClassicalTautology (((atomA.imp atomB).and atomA).imp atomB) ∧
    0 < logicalMeasure nonuniformTwoAtomBPD (((atomA.imp atomB).and atomA).imp atomB) := by
  have hlem : IsClassicalTautology (atomA.or atomA.neg) := by
    rw [isClassicalTautology_iff]
    intro v
    simp [atomA]
  have hmp : IsClassicalTautology (((atomA.imp atomB).and atomA).imp atomB) := by
    rw [isClassicalTautology_iff]
    intro v
    simp only [atomA, atomB, Formula.evalCL_imp, Formula.evalCL_and, Formula.evalCL_atom]
    cases v 0 <;> cases v 1 <;> rfl
  have hμA : logicalMeasure nonuniformTwoAtomBPD atomA = 7 / 10 := by
    rw [twoAtom_logicalMeasure_atomA nonuniformTwoAtomBPD rfl]
    change (if val2 = val0 then (1 / 10 : ℝ) else if val2 = val1 then 2 / 10
        else if val2 = val2 then 3 / 10 else if val2 = val3 then 4 / 10 else 0) +
      (if val3 = val0 then (1 / 10 : ℝ) else if val3 = val1 then 2 / 10
        else if val3 = val2 then 3 / 10 else if val3 = val3 then 4 / 10 else 0) = 7 / 10
    simp [val0_ne_val2.symm, val1_ne_val2.symm, val0_ne_val3.symm, val1_ne_val3.symm,
      val2_ne_val3.symm]
    norm_num
  refine ⟨hlem, ?_, hmp, probabilistic_soundness nonuniformTwoAtomBPD hmp⟩
  rw [logicalMeasure_or, logicalMeasure_neg, hμA]
  norm_num

/-- Joint non-vacuity witness for `classicalConnection_nilsson_iff` (`main.tex:487-496`):
classical semantic entailment `ClassicalEntails` on `Fin 2` is simultaneously probabilistically
correct and probabilistically complete at `k = 1` under Nilsson probability semantics, and
derives the nontrivial modus ponens inference `{A, A → B} ⊨_CL B`. -/
theorem nonvacuity_classicalConnection :
    IsProbabilisticallyCorrect nilssonProb 1 (@ClassicalEntails (Fin 2)) ∧
    IsProbabilisticallyComplete nilssonProb 1 (@ClassicalEntails (Fin 2)) ∧
    ClassicalEntails ({atomA, atomA.imp atomB} : Set (Formula (Fin 2))) atomB := by
  refine ⟨isProbabilisticallyCorrect_iff.mpr
      (fun Γ φ h ↦ (nilssonEntails_one_iff_classicalEntails Γ φ).mpr h),
    isProbabilisticallyComplete_iff.mpr
      (fun Γ φ h ↦ (nilssonEntails_one_iff_classicalEntails Γ φ).mp h), ?_⟩
  rw [classicalEntails_iff]
  intro v hv
  have hA : atomA.evalCL v = true := hv atomA (by simp)
  have hImp : (atomA.imp atomB).evalCL v = true := hv (atomA.imp atomB) (by simp)
  simp only [atomA, atomB, Formula.evalCL_imp, Formula.evalCL_atom] at hA hImp ⊢
  rw [hA] at hImp
  simpa using hImp

end Papers.arxiv_2505_14693
