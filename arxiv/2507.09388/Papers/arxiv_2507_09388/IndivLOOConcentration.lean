module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2507_09388.IndivLOOObjective

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Individual-DP Factored Measure and Conditional Leave-One-Out Concentration

Single-slot and dataset-level factorization isolating comparisons incident to a leave-one-out
item `item`, together with conditional scalar concentration on coordinate `item` for
`arXiv:2507.09388` under standard Lean axioms. Source discrepancies: none in this module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (E : Set α) : (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
private lemma measurableSet_singleton_pi {ι α : Type*} [Countable ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : ι → α) : MeasurableSet ({x} : Set (ι → α)) := by
  rw [show ({x} : Set (ι → α)) = ⋂ e : ι, (fun f : ι → α ↦ f e) ⁻¹' {x e} by
    ext f; simp [funext_iff]]
  exact MeasurableSet.iInter fun e ↦ (measurableSet_singleton _).preimage (measurable_pi_apply e)
private lemma measure_eq_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    (hms : ∀ x : α, MeasurableSet ({x} : Set α)) {μ ν : Measure α} (h : ∀ x, μ {x} = ν {x}) :
    μ = ν := by
  refine Measure.ext fun s _ ↦ ?_
  have hs : ∀ η : Measure α, η s = ∑ x ∈ s.toFinite.toFinset, η {x} := fun η ↦ by
    have hbi : s = ⋃ x ∈ s.toFinite.toFinset, ({x} : Set α) := by ext x; simp
    conv_lhs => rw [hbi]
    exact measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      fun x _ ↦ hms x
  rw [hs μ, hs ν]; exact Finset.sum_congr rfl fun x _ ↦ h x
private lemma isProbabilityMeasure_pairBoolSum {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) :
    IsProbabilityMeasure (∑ a : α,
      (ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * q a) • Measure.dirac (a, true) +
       ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * (1 - q a)) • Measure.dirac (a, false))) := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_⟩; rw [finset_sum_measure_apply]
  have hterm : ∀ a : α, (ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * q a) • Measure.dirac (a, true)
      + ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * (1 - q a)) • Measure.dirac (a, false)) Set.univ
      = ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ := fun a ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hcard.le) (hq0 a))
      (mul_nonneg (inv_nonneg.mpr hcard.le) (sub_nonneg.mpr (hq1 a)))]; congr 1; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_inv_cancel₀ hcard.ne', ENNReal.ofReal_one]
private lemma pairBoolSum_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {q : α → ℝ} (a : α) (b : Bool) :
    (∑ x : α, (ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * q x) • Measure.dirac (x, true) +
        ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * (1 - q x)) • Measure.dirac (x, false)))
        {(a, b)} =
      ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * (if b then q a else 1 - q a)) := by
  rw [finset_sum_measure_apply, Finset.sum_eq_single a]
  · cases b <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro x _ hne; simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-! ### 1. Single-slot and dataset-level factorization -/

/-- Unordered pairs incident to `item`. -/
abbrev InPair (n : ℕ) (item : Fin n) : Type :=
  { e : Pair n // e.fst = item ∨ e.snd = item }
/-- Unordered pairs not incident to `item`. -/
abbrev OutPair (n : ℕ) (item : Fin n) : Type :=
  { e : Pair n // ¬ (e.fst = item ∨ e.snd = item) }
lemma nonempty_inPair {n : ℕ} (hn : 2 ≤ n) (item : Fin n) : Nonempty (InPair n item) := by
  let j : Fin n := if item.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ item := fun h ↦ by dsimp [j] at h; split_ifs at h <;> simp_all [Fin.ext_iff]
  exact ⟨⟨mkPair hji, (mkPair_mem_both hji).2⟩⟩
lemma nonempty_outPair {n : ℕ} (hn3 : 3 ≤ n) (item : Fin n) : Nonempty (OutPair n item) := by
  let a : ℕ := if item.1 = 0 then 1 else 0; let b : ℕ := if item.1 ≤ 1 then 2 else 1
  have hab : a < b := by dsimp [a, b]; split_ifs <;> omega
  refine ⟨⟨⟨(⟨a, by dsimp [a]; split_ifs <;> omega⟩,
    ⟨b, by dsimp [b]; split_ifs <;> omega⟩), by simp [Fin.lt_def, hab]⟩, ?_⟩⟩
  simp only [Pair.fst_def, Pair.snd_def, Fin.ext_iff, not_or]; dsimp [a, b]; split_ifs <;> omega
private lemma card_inPair_real {n : ℕ} (hn : 1 ≤ n) (item : Fin n) :
    (Fintype.card (InPair n item) : ℝ) = (n : ℝ) - 1 := by
  rw [Fintype.card_subtype, ← sum_pair_incident_one hn item, Finset.card_filter, Nat.cast_sum]
  simp
private lemma card_outPair_real {n : ℕ} (hn3 : 3 ≤ n) (item : Fin n) :
    (Fintype.card (OutPair n item) : ℝ) = (Fintype.card (Pair n) : ℝ) - ((n : ℝ) - 1) := by
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _),
    show Fintype.card { e : Pair n // e.fst = item ∨ e.snd = item } = Fintype.card (InPair n item)
      from rfl, card_inPair_real (by omega) item]

/-- Indicator law for whether a single comparison slot draws a pair incident to `item`. -/
noncomputable def indivIncidentBoolLaw (n : ℕ) : Measure Bool :=
  ENNReal.ofReal (2 / (n : ℝ)) • Measure.dirac true +
  ENNReal.ofReal (1 - 2 / (n : ℝ)) • Measure.dirac false
lemma indivIncidentBoolLaw_def (n : ℕ) :
    indivIncidentBoolLaw n =
      ENNReal.ofReal (2 / (n : ℝ)) • Measure.dirac true +
      ENNReal.ofReal (1 - 2 / (n : ℝ)) • Measure.dirac false := by rfl
lemma isProbabilityMeasure_indivIncidentBoolLaw {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (indivIncidentBoolLaw n) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  refine ⟨?_⟩; rw [indivIncidentBoolLaw_def]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn2)),
    add_sub_cancel, ENNReal.ofReal_one]

/-- Conditional single-slot draw law on pairs incident to `item`. -/
noncomputable def indivInPairLaw {n : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    Measure (InPair n item × Bool) :=
  ∑ e : InPair n item,
    (ENNReal.ofReal ((Fintype.card (InPair n item) : ℝ)⁻¹ * ρ e.1.fst e.1.snd) •
        Measure.dirac (e, true) +
     ENNReal.ofReal ((Fintype.card (InPair n item) : ℝ)⁻¹ * (1 - ρ e.1.fst e.1.snd)) •
        Measure.dirac (e, false))
lemma indivInPairLaw_def {n : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    indivInPairLaw item ρ = ∑ e : InPair n item,
      (ENNReal.ofReal ((Fintype.card (InPair n item) : ℝ)⁻¹ * ρ e.1.fst e.1.snd) •
          Measure.dirac (e, true) +
       ENNReal.ofReal ((Fintype.card (InPair n item) : ℝ)⁻¹ * (1 - ρ e.1.fst e.1.snd)) •
          Measure.dirac (e, false)) := by rfl
lemma isProbabilityMeasure_indivInPairLaw {n : ℕ} (hn : 2 ≤ n) (item : Fin n)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) :
    IsProbabilityMeasure (indivInPairLaw item ρ) := by
  have _ := nonempty_inPair hn item; rw [indivInPairLaw_def]
  exact isProbabilityMeasure_pairBoolSum (α := InPair n item)
    (fun e ↦ hρ.nonneg _ _) (fun e ↦ hρ.le_one _ _)

/-- Conditional single-slot draw law on pairs not incident to `item`. -/
noncomputable def indivOutPairLaw {n : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    Measure (OutPair n item × Bool) :=
  ∑ e : OutPair n item,
    (ENNReal.ofReal ((Fintype.card (OutPair n item) : ℝ)⁻¹ * ρ e.1.fst e.1.snd) •
        Measure.dirac (e, true) +
     ENNReal.ofReal ((Fintype.card (OutPair n item) : ℝ)⁻¹ * (1 - ρ e.1.fst e.1.snd)) •
        Measure.dirac (e, false))
lemma indivOutPairLaw_def {n : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    indivOutPairLaw item ρ = ∑ e : OutPair n item,
      (ENNReal.ofReal ((Fintype.card (OutPair n item) : ℝ)⁻¹ * ρ e.1.fst e.1.snd) •
          Measure.dirac (e, true) +
       ENNReal.ofReal ((Fintype.card (OutPair n item) : ℝ)⁻¹ * (1 - ρ e.1.fst e.1.snd)) •
          Measure.dirac (e, false)) := by rfl
lemma isProbabilityMeasure_indivOutPairLaw {n : ℕ} (hn3 : 3 ≤ n) (item : Fin n)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) :
    IsProbabilityMeasure (indivOutPairLaw item ρ) := by
  have _ := nonempty_outPair hn3 item; rw [indivOutPairLaw_def]
  exact isProbabilityMeasure_pairBoolSum (α := OutPair n item)
    (fun e ↦ hρ.nonneg _ _) (fun e ↦ hρ.le_one _ _)

/-- Factored single-slot product law splitting `item`-incident and non-incident draws. -/
noncomputable def indivSlotFactoredLaw {n : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    Measure (Bool × (InPair n item × Bool) × (OutPair n item × Bool)) :=
  (indivIncidentBoolLaw n).prod ((indivInPairLaw item ρ).prod (indivOutPairLaw item ρ))
lemma indivSlotFactoredLaw_def {n : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    indivSlotFactoredLaw item ρ =
      (indivIncidentBoolLaw n).prod ((indivInPairLaw item ρ).prod (indivOutPairLaw item ρ)) :=
  by rfl

/-- Decode a factored slot sample `(z, a, b)` into a comparison pair and outcome `(e, win)`. -/
def slotDecode {n : ℕ} (item : Fin n)
    (c : Bool × (InPair n item × Bool) × (OutPair n item × Bool)) : Pair n × Bool :=
  if c.1 then (c.2.1.1.1, c.2.1.2) else (c.2.2.1.1, c.2.2.2)
lemma slotDecode_def {n : ℕ} (item : Fin n)
    (c : Bool × (InPair n item × Bool) × (OutPair n item × Bool)) :
    slotDecode item c = if c.1 then (c.2.1.1.1, c.2.1.2) else (c.2.2.1.1, c.2.2.2) := by rfl
private lemma slotDecode_preimage_pos {n : ℕ} (item : Fin n) {e : Pair n}
    (hinc : e.fst = item ∨ e.snd = item) (b : Bool) :
    slotDecode item ⁻¹' {(e, b)} =
      ({true} : Set Bool) ×ˢ (({(⟨e, hinc⟩, b)} : Set _) ×ˢ Set.univ) := by
  ext ⟨z, a, o⟩; cases z
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Bool.false_eq_true,
      false_and, iff_false, slotDecode_def, ↓reduceIte, Prod.ext_iff]
    rintro ⟨h1, _⟩; exact o.1.2 (h1 ▸ hinc)
  · simp [slotDecode_def, Prod.ext_iff, Subtype.ext_iff]
private lemma slotDecode_preimage_neg {n : ℕ} (item : Fin n) {e : Pair n}
    (hinc : ¬(e.fst = item ∨ e.snd = item)) (b : Bool) :
    slotDecode item ⁻¹' {(e, b)} =
      ({false} : Set Bool) ×ˢ (Set.univ ×ˢ ({(⟨e, hinc⟩, b)} : Set _)) := by
  ext ⟨z, a, o⟩; cases z
  · simp [slotDecode_def, Prod.ext_iff, Subtype.ext_iff]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Bool.true_eq_false,
      false_and, iff_false, slotDecode_def, ↓reduceIte, Prod.ext_iff]
    rintro ⟨h1, _⟩; exact hinc (h1 ▸ a.1.2)
private lemma measurableSet_singleton_indivDataset {n m L : ℕ} (D : IndivDataset n m L) :
    MeasurableSet ({D} : Set (IndivDataset n m L)) := by
  rw [show ({D} : Set (IndivDataset n m L)) =
    ⋂ k : Fin m, (fun f : IndivDataset n m L ↦ f k) ⁻¹' {D k} by ext f; simp [funext_iff]]
  exact MeasurableSet.iInter fun k ↦ (measurableSet_singleton_pi (D k)).preimage
    (measurable_pi_apply k)

/-- Pushing `indivSlotFactoredLaw item ρ` forward along `slotDecode item` recovers
`indivSingleLaw ρ`. -/
theorem map_slotDecode_indivSlotFactoredLaw {n : ℕ} (hn3 : 3 ≤ n) (item : Fin n)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) :
    (indivSlotFactoredLaw item ρ).map (slotDecode item) = indivSingleLaw ρ := by
  have _ := isProbabilityMeasure_indivIncidentBoolLaw (n := n) (by omega)
  have _ := isProbabilityMeasure_indivInPairLaw (by omega) item hρ
  have _ := isProbabilityMeasure_indivOutPairLaw hn3 item hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3r : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
  refine measure_eq_of_singleton (fun x ↦ measurableSet_singleton x) fun ⟨e, b⟩ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    indivSlotFactoredLaw_def, indivSingleLaw_def, pairBoolSum_singleton]
  have hwt_in : (2 / (n : ℝ)) * (Fintype.card (InPair n item) : ℝ)⁻¹ =
      (Fintype.card (Pair n) : ℝ)⁻¹ := by
    rw [card_inPair_real (by omega) item, card_pair_real]
    field_simp [hn_pos.ne', show (n : ℝ) - 1 ≠ 0 by linarith]
  have hwt_out : (1 - 2 / (n : ℝ)) * (Fintype.card (OutPair n item) : ℝ)⁻¹ =
      (Fintype.card (Pair n) : ℝ)⁻¹ := by
    rw [card_outPair_real hn3 item, card_pair_real]
    field_simp [hn_pos.ne', show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
  by_cases hinc : e.fst = item ∨ e.snd = item
  · rw [slotDecode_preimage_pos item hinc b, Measure.prod_prod, Measure.prod_prod, measure_univ,
      mul_one, indivIncidentBoolLaw_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), indivInPairLaw_def,
      pairBoolSum_singleton]
    simp only [Set.indicator_singleton, Pi.single_eq_same,
      Pi.single_eq_of_ne Bool.false_ne_true, Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, hwt_in]
  · rw [slotDecode_preimage_neg item hinc b, Measure.prod_prod, Measure.prod_prod, measure_univ,
      one_mul, indivIncidentBoolLaw_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), indivOutPairLaw_def,
      pairBoolSum_singleton]
    simp only [Set.indicator_singleton, Pi.single_eq_same,
      Pi.single_eq_of_ne Bool.false_ne_true.symm, Pi.one_apply, mul_zero, mul_one, zero_add]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ((div_le_one hn_pos).mpr (by linarith))),
      ← mul_assoc, hwt_out]

/-- Space of conditional `item`-incident draws across all `m * L` comparison slots. -/
abbrev IndivInSpace (n m L : ℕ) (item : Fin n) : Type := Fin m × Fin L → InPair n item × Bool
/-- Space of slot indicators `z_{kl}` and non-incident draws across all `m * L` slots. -/
abbrev IndivOutSpace (n m L : ℕ) (item : Fin n) : Type :=
  Fin m × Fin L → Bool × (OutPair n item × Bool)
/-- Factored dataset sample space separating `IndivInSpace` and `IndivOutSpace`. -/
abbrev IndivFactoredSpace (n m L : ℕ) (item : Fin n) : Type :=
  IndivInSpace n m L item × IndivOutSpace n m L item

/-- Product measure over `IndivInSpace`. -/
noncomputable def indivInMeasure {n m L : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    Measure (IndivInSpace n m L item) :=
  Measure.pi fun _ : Fin m × Fin L ↦ indivInPairLaw item ρ
lemma indivInMeasure_def {n m L : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    indivInMeasure (m := m) (L := L) item ρ =
      Measure.pi fun _ : Fin m × Fin L ↦ indivInPairLaw item ρ := by rfl

/-- Product measure over `IndivOutSpace`. -/
noncomputable def indivOutMeasure {n m L : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    Measure (IndivOutSpace n m L item) :=
  Measure.pi fun _ : Fin m × Fin L ↦ (indivIncidentBoolLaw n).prod (indivOutPairLaw item ρ)
lemma indivOutMeasure_def {n m L : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    indivOutMeasure (m := m) (L := L) item ρ =
      Measure.pi fun _ : Fin m × Fin L ↦ (indivIncidentBoolLaw n).prod (indivOutPairLaw item ρ) :=
  by rfl

/-- Joint factored measure `(indivInMeasure item ρ).prod (indivOutMeasure item ρ)`. -/
noncomputable def indivFactoredMeasure {n m L : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    Measure (IndivFactoredSpace n m L item) :=
  (indivInMeasure item ρ).prod (indivOutMeasure item ρ)
lemma indivFactoredMeasure_def {n m L : ℕ} (item : Fin n) (ρ : Fin n → Fin n → ℝ) :
    indivFactoredMeasure (m := m) (L := L) item ρ =
      (indivInMeasure (m := m) (L := L) item ρ).prod (indivOutMeasure (m := m) (L := L) item ρ) :=
  by rfl

/-- Decode a factored sample `(xIn, xOut)` into an `IndivDataset n m L`. -/
def decodeDataset {n m L : ℕ} (item : Fin n) (p : IndivFactoredSpace n m L item) :
    IndivDataset n m L :=
  fun k l ↦ slotDecode item ((p.2 (k, l)).1, p.1 (k, l), (p.2 (k, l)).2)
lemma decodeDataset_def {n m L : ℕ} (item : Fin n) (p : IndivFactoredSpace n m L item) :
    decodeDataset item p =
      fun k l ↦ slotDecode item ((p.2 (k, l)).1, p.1 (k, l), (p.2 (k, l)).2) := by rfl

/-- `decodeDataset item` is measure-preserving from `indivFactoredMeasure item ρ` to
`indivDataMeasure m L ρ`. -/
theorem measurePreserving_decodeDataset {n m L : ℕ} (hn3 : 3 ≤ n) (item : Fin n)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) :
    MeasurePreserving (decodeDataset item) (indivFactoredMeasure item ρ)
      (indivDataMeasure m L ρ) := by
  have _ := isProbabilityMeasure_indivIncidentBoolLaw (n := n) (by omega)
  have _ := isProbabilityMeasure_indivInPairLaw (by omega) item hρ
  have _ := isProbabilityMeasure_indivOutPairLaw hn3 item hρ
  have _ := isProbabilityMeasure_indivSingleLaw (by omega) hρ
  have _ : IsProbabilityMeasure (indivUserLaw L ρ) := by rw [indivUserLaw_def]; infer_instance
  have hmeas :
      Measurable (decodeDataset item : IndivFactoredSpace n m L item → IndivDataset n m L) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun l ↦ Measurable.of_discrete.comp <|
      (measurable_fst.comp ((measurable_pi_apply (k, l)).comp measurable_snd)).prodMk <|
        ((measurable_pi_apply (k, l)).comp measurable_fst).prodMk
          (measurable_snd.comp ((measurable_pi_apply (k, l)).comp measurable_snd))
  refine ⟨hmeas, measure_eq_of_singleton measurableSet_singleton_indivDataset fun D ↦ ?_⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton_indivDataset D), indivFactoredMeasure_def,
    indivInMeasure_def, indivOutMeasure_def, indivDataMeasure_def]
  let A_D : Fin m × Fin L → Set (InPair n item × Bool) := fun kl ↦
    if h : (D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item then
      {(⟨(D kl.1 kl.2).1, h⟩, (D kl.1 kl.2).2)} else Set.univ
  let B_D : Fin m × Fin L → Set (Bool × (OutPair n item × Bool)) := fun kl ↦
    if h : (D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item then {true} ×ˢ Set.univ
    else {false} ×ˢ {(⟨(D kl.1 kl.2).1, h⟩, (D kl.1 kl.2).2)}
  have hpre : decodeDataset item ⁻¹' {D} = (Set.univ.pi A_D) ×ˢ (Set.univ.pi B_D) := by
    ext ⟨xIn, xOut⟩; refine ⟨fun hD ↦ ?_, fun ⟨hA, hB⟩ ↦ ?_⟩
    · have hpt (kl : Fin m × Fin L) : xIn kl ∈ A_D kl ∧ xOut kl ∈ B_D kl := by
        have h1 : slotDecode item ((xOut kl).1, xIn kl, (xOut kl).2) = D kl.1 kl.2 :=
          congr_fun (congr_fun hD kl.1) kl.2
        cases hz : (xOut kl).1 <;> rw [hz, slotDecode_def] at h1
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1
          have hno : ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item) :=
            h1 ▸ (xOut kl).2.1.2
          dsimp [A_D, B_D]; split_ifs
          exact ⟨trivial, hz, Set.mem_singleton_iff.mpr (Prod.ext (Subtype.ext
            (Prod.ext_iff.mp h1).1) (Prod.ext_iff.mp h1).2)⟩
        · simp only [↓reduceIte] at h1
          have hyes : (D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item :=
            h1 ▸ (xIn kl).1.2
          dsimp [A_D, B_D]; split_ifs
          exact ⟨Set.mem_singleton_iff.mpr (Prod.ext (Subtype.ext
            (Prod.ext_iff.mp h1).1) (Prod.ext_iff.mp h1).2), hz, trivial⟩
      exact ⟨fun kl _ ↦ (hpt kl).1, fun kl _ ↦ (hpt kl).2⟩
    · ext k l : 2; have ha := hA (k, l) trivial; have hb := hB (k, l) trivial
      dsimp [A_D, B_D] at ha hb; split_ifs at ha hb
      · simp only [Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, and_true] at ha hb
        rw [decodeDataset_def]; dsimp only; rw [hb, slotDecode_def, ite_eq_left_iff.mpr (by simp),
          ha]
      · simp only [Set.mem_prod, Set.mem_singleton_iff] at hb
        rw [decodeDataset_def]; dsimp only; rw [hb.1, slotDecode_def, ite_eq_right_iff.mpr
          (by simp), hb.2]
  have hslot : ∀ kl : Fin m × Fin L, indivInPairLaw item ρ (A_D kl) *
      ((indivIncidentBoolLaw n).prod (indivOutPairLaw item ρ)) (B_D kl) =
      indivSingleLaw ρ {D kl.1 kl.2} := fun kl ↦ by
    have hmap := congr_arg (fun η : Measure (Pair n × Bool) ↦ η {D kl.1 kl.2})
      (map_slotDecode_indivSlotFactoredLaw hn3 item hρ)
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      indivSlotFactoredLaw_def] at hmap
    dsimp [A_D, B_D]; split_ifs with hinc
    · rw [slotDecode_preimage_pos item hinc _, Measure.prod_prod, Measure.prod_prod, measure_univ,
        mul_one] at hmap
      rw [Measure.prod_prod, measure_univ, mul_one, mul_comm, hmap]
    · rw [slotDecode_preimage_neg item hinc _, Measure.prod_prod, Measure.prod_prod, measure_univ,
        one_mul] at hmap
      rw [measure_univ, one_mul, Measure.prod_prod, hmap]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  have hRHS : (Measure.pi fun k : Fin m ↦ indivUserLaw L ρ) {D} =
      ∏ kl : Fin m × Fin L, indivSingleLaw ρ {D kl.1 kl.2} := by
    rw [show ({D} : Set (IndivDataset n m L)) = Set.univ.pi fun k ↦ {D k} by
        ext f; simp [funext_iff], Measure.pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [indivUserLaw_def, show ({D k} : Set _) =
      Set.univ.pi fun l ↦ {D k l} by ext f; simp [funext_iff], Measure.pi_pi]
  rw [hRHS]; exact Finset.prod_congr rfl fun kl _ ↦ hslot kl

/-- `indivLOONegLogLik F (decodeDataset item (xIn, xOut)) item θs` is independent of `xIn`. -/
theorem indivLOONegLogLik_decodeDataset {n m L : ℕ} (F : ℝ → ℝ) (item : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) (xIn₁ xIn₂ : IndivInSpace n m L item)
    (xOut : IndivOutSpace n m L item) :
    indivLOONegLogLik F (decodeDataset item (xIn₁, xOut)) item θs =
      indivLOONegLogLik F (decodeDataset item (xIn₂, xOut)) item θs := by
  ext v; simp only [indivLOONegLogLik_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  cases hz : (xOut (k, l)).1
  · simp [decodeDataset_def, slotDecode_def, hz]
  · have h1 := (xIn₁ (k, l)).1.2; have h2 := (xIn₂ (k, l)).1.2
    simp only [decodeDataset_def, slotDecode_def, hz, ↓reduceIte, h1, h2, not_true_eq_false]

/-- Projection of an `IndivDataset` retaining only comparisons not incident to `item`. -/
abbrev IndivOutView (n m L : ℕ) (item : Fin n) : Type :=
  Fin m × Fin L → Unit ⊕ (OutPair n item × Bool)
/-- Extract the non-`item`-incident view of an `IndivDataset`. -/
def indivOutView {n m L : ℕ} (item : Fin n) (D : IndivDataset n m L) : IndivOutView n m L item :=
  fun kl ↦ if h : (D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item then Sum.inl ()
    else Sum.inr (⟨(D kl.1 kl.2).1, h⟩, (D kl.1 kl.2).2)
lemma indivOutView_def {n m L : ℕ} (item : Fin n) (D : IndivDataset n m L) :
    indivOutView item D = fun kl ↦ if h : (D kl.1 kl.2).1.fst = item ∨
      (D kl.1 kl.2).1.snd = item then Sum.inl ()
    else Sum.inr (⟨(D kl.1 kl.2).1, h⟩, (D kl.1 kl.2).2) := by rfl
/-- `indivOutView` of `decodeDataset item (xIn, xOut)` depends only on `xOut`. -/
lemma indivOutView_decodeDataset {n m L : ℕ} (item : Fin n) (xIn : IndivInSpace n m L item)
    (xOut : IndivOutSpace n m L item) :
    indivOutView item (decodeDataset item (xIn, xOut)) =
      fun kl ↦ if (xOut kl).1 then Sum.inl () else Sum.inr (xOut kl).2 := by
  ext ⟨k, l⟩; rw [indivOutView_def]; by_cases hz : (xOut (k, l)).1 = true
  · have hyes := (xIn (k, l)).1.2; simp only [Pair.fst_def, Pair.snd_def] at hyes
    simp [decodeDataset_def, hz, slotDecode_def]; tauto
  · simp only [Bool.not_eq_true] at hz; have hno := (xOut (k, l)).2.1.2
    simp only [Pair.fst_def, Pair.snd_def] at hno; simp [decodeDataset_def, hz, slotDecode_def]
    tauto

/-! ### 2. Conditional `j = item` scalar concentration -/

private noncomputable def linkScore (F : ℝ → ℝ) (x : ℝ) : ℝ := deriv F x / (F x * (1 - F x))
private lemma abs_linkScore_le {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) :
    |linkScore F x| ≤ κ₁ := by
  rw [linkScore, abs_of_nonneg (div_nonneg (hF.deriv_nonneg x)
    (mul_nonneg (hF.range_open x).1.le (sub_nonneg.mpr (hF.range_open x).2.le)))]
  exact (hF.score_lt x).le
private noncomputable def incScore {n : ℕ} (F : ℝ → ℝ) (item : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) (a : InPair n item × Bool) : ℝ :=
  deriv (pairLoss F a.2) (v a.1.1.fst - v a.1.1.snd) * pairDiffVec a.1.1 item
private noncomputable def incMean {n : ℕ} (F : ℝ → ℝ) (item : Fin n)
    (θs v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ a, incScore F item v a ∂(indivInPairLaw item (parametricProbMatrix F θs))
private lemma abs_incScore_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (item : Fin n) (v : EuclideanSpace ℝ (Fin n)) (a : InPair n item × Bool) :
    |incScore F item v a| ≤ κ₁ := by
  rw [incScore, abs_mul]
  exact (mul_le_mul (abs_deriv_pairLoss_le hF a.2 _) (abs_pairDiffVec_le_one a.1.1 item)
    (abs_nonneg _) hF.κ₁_pos.le).trans_eq (mul_one _)
private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma incMean_eq {n : ℕ} (hn : 2 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (item : Fin n) (θs v : EuclideanSpace ℝ (Fin n)) :
    incMean F item θs v = ((n : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase item,
      (F (v item - v j) - F (θs item - θs j)) * linkScore F (v item - v j) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs
  rw [incMean, indivInPairLaw_def, integral_pairBoolSum (α := InPair n item)
    (fun e ↦ hρ.nonneg _ _) (fun e ↦ hρ.le_one _ _), card_inPair_real (by omega) item]
  congr 1
  have hsum : ∑ e : InPair n item, (parametricProbMatrix F θs e.1.fst e.1.snd *
        incScore F item v (e, true) + (1 - parametricProbMatrix F θs e.1.fst e.1.snd) *
        incScore F item v (e, false)) =
      ∑ e ∈ Finset.univ.filter (fun e : Pair n ↦ e.fst = item ∨ e.snd = item),
        (F (v e.fst - v e.snd) - F (θs e.fst - θs e.snd)) * linkScore F (v e.fst - v e.snd) *
          pairDiffVec e item := by
    refine Finset.sum_bij (fun (e : InPair n item) _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      fun e _ ↦ ?_
    simp only [incScore, parametricProbMatrix_def, deriv_pairLoss hF, linkScore, ↓reduceIte,
      Bool.false_eq_true]
    ring
  rw [hsum, sum_incident_eq_sum_erase]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≠ item := Finset.ne_of_mem_erase hj
  split_ifs with h'
  · exact absurd h' hjm
  · rw [pairDiffVec_apply]
    rcases lt_or_gt_of_ne hjm with hlt | hlt
    · have hm : mkPair h' = ⟨(j, item), hlt⟩ :=
        Subtype.ext (by rw [mkPair_def]; split_ifs with h <;> [rfl; exact absurd hlt h])
      have hFs := hF.symm (v item - v j); have hFss := hF.symm (θs item - θs j)
      have hFd := hF.deriv_neg (v item - v j); rw [neg_sub] at hFs hFss hFd
      rw [hm]
      simp only [Pair.fst_def, Pair.snd_def, hjm.symm, ↓reduceIte, linkScore, hFs, hFss, hFd]
      ring
    · have hm : mkPair h' = ⟨(item, j), hlt⟩ := Subtype.ext
        (by rw [mkPair_def]; split_ifs with h <;> [exact absurd h (not_lt.mpr hlt.le); rfl])
      rw [hm]; simp only [Pair.fst_def, Pair.snd_def, hjm.symm, ↓reduceIte, linkScore]; ring
private lemma abs_incMean_le_κ₁ {n : ℕ} (hn : 2 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (item : Fin n) (θs v : EuclideanSpace ℝ (Fin n)) :
    |incMean F item θs v| ≤ κ₁ := by
  have _ := isProbabilityMeasure_indivInPairLaw hn item (isPairwiseProbMatrix_parametric hF θs)
  calc |incMean F item θs v| ≤ ∫ a, |incScore F item v a| ∂(indivInPairLaw item
        (parametricProbMatrix F θs)) := abs_integral_le_integral_abs
    _ ≤ ∫ _a, κ₁ ∂(indivInPairLaw item (parametricProbMatrix F θs)) :=
        integral_mono Integrable.of_finite (integrable_const _) (abs_incScore_le hF item v)
    _ = κ₁ := by simp
private lemma abs_incMean_le_diff {n : ℕ} (hn : 2 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (item : Fin n) (θs v : EuclideanSpace ℝ (Fin n)) :
    |incMean F item θs v| ≤ (κ₁ ^ 2 / 2) * ‖WithLp.ofLp (v - θs)‖ := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [incMean_eq hn hF item θs v, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn1.le)]
  have hpt (k) : |v k - θs k| ≤ ‖WithLp.ofLp (v - θs)‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using norm_le_pi_norm (WithLp.ofLp (v - θs)) k
  have hterm : ∀ j ∈ Finset.univ.erase item,
      |(F (v item - v j) - F (θs item - θs j)) * linkScore F (v item - v j)| ≤
        (κ₁ ^ 2 / 2) * ‖WithLp.ofLp (v - θs)‖ := fun j _ ↦ by
    have h3 : |(v item - v j) - (θs item - θs j)| ≤ 2 * ‖WithLp.ofLp (v - θs)‖ :=
      (show (v item - v j) - (θs item - θs j) = (v item - θs item) - (v j - θs j) by ring) ▸
        (abs_sub _ _).trans (by linarith [hpt item, hpt j])
    have hd : |F (v item - v j) - F (θs item - θs j)| ≤ (κ₁ / 2) * ‖WithLp.ofLp (v - θs)‖ :=
      (hF.abs_sub_le _ _).trans
        ((mul_le_mul_of_nonneg_left h3 (by linarith [hF.κ₁_pos])).trans_eq (by ring))
    rw [abs_mul]; exact (mul_le_mul hd (abs_linkScore_le hF _) (abs_nonneg _)
      (mul_nonneg (by linarith [hF.κ₁_pos]) (norm_nonneg _))).trans_eq (by ring)
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq <| by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ item), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn1.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hn1.ne', one_mul])
private lemma indivDegree_decodeDataset {n m L : ℕ} (item : Fin n) (xIn : IndivInSpace n m L item)
    (xOut : IndivOutSpace n m L item) :
    indivDegree (decodeDataset item (xIn, xOut)) item =
      ∑ kl : Fin m × Fin L, if (xOut kl).1 then (1 : ℝ) else 0 := by
  rw [indivDegree_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hz : (xOut (k, l)).1 = true
  · have hyes := (xIn (k, l)).1.2
    simp only [decodeDataset_def, hz, slotDecode_def, ↓reduceIte, hyes]
  · simp only [Bool.not_eq_true] at hz; have hno := (xOut (k, l)).2.1.2
    simp only [decodeDataset_def, hz, slotDecode_def, Bool.false_eq_true, ↓reduceIte, hno]
private lemma grad_sub_loo_decodeDataset_item {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn : 2 ≤ n) (item : Fin n) (θs v : EuclideanSpace ℝ (Fin n))
    (xIn : IndivInSpace n m L item) (xOut : IndivOutSpace n m L item) :
    gradient (indivNegLogLik F (decodeDataset item (xIn, xOut))) v item -
      gradient (indivLOONegLogLik F (decodeDataset item (xIn, xOut)) item θs) v item =
      (∑ kl : Fin m × Fin L,
        if (xOut kl).1 then incScore F item v (xIn kl) - incMean F item θs v else 0) +
        (indivDegree (decodeDataset item (xIn, xOut)) item - 2 * (m * L : ℝ) / n) *
          incMean F item θs v := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hgrad1 : gradient (indivNegLogLik F (decodeDataset item (xIn, xOut))) v item =
      ∑ kl : Fin m × Fin L, if (xOut kl).1 then incScore F item v (xIn kl) else 0 := by
    rw [gradient_indivNegLogLik hF, Fintype.sum_prod_type]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [decodeDataset]; by_cases hz : (xOut (k, l)).1 = true
    · rw [hz, slotDecode_def]; simp [incScore]
    · simp only [Bool.not_eq_true] at hz; have hno := (xOut (k, l)).2.1.2
      rw [hz, slotDecode_def]; simp [pairDiffVec_eq_zero_of_not_mem hno]
  have hgrad2 : gradient (indivLOONegLogLik F (decodeDataset item (xIn, xOut)) item θs) v item =
      (2 * (m * L : ℝ) / n) * incMean F item θs v := by
    rw [gradient_indivLOONegLogLik_item hn hF, incMean_eq hn hF]
    simp only [linkScore]; field_simp [hn1]
  rw [hgrad1, hgrad2, indivDegree_decodeDataset, sub_mul, Finset.sum_mul, ← add_sub_assoc,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun kl _ ↦ ?_; split_ifs <;> ring
private lemma indivLOO_coord_fiber_bound {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn3 : 3 ≤ n)
    (hmL : 100 * (n : ℝ) * Real.log n ≤ (m * L : ℝ)) (θs : EuclideanSpace ℝ (Fin n))
    (item : Fin n) (xOut : IndivOutSpace n m L item)
    (hxOut : (∑ kl : Fin m × Fin L, if (xOut kl).1 then (1 : ℝ) else 0) ≤
      3 * (m * L : ℝ) / n) (v : EuclideanSpace ℝ (Fin n)) :
    (indivInMeasure item (parametricProbMatrix F θs)).real { xIn : IndivInSpace n m L item |
      9 * κ₁ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) ≤
        |∑ kl : Fin m × Fin L,
          if (xOut kl).1 then incScore F item v (xIn kl) - incMean F item θs v else 0| } ≤
      2 * (n : ℝ) ^ (-11 : ℤ) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_indivInPairLaw (by omega) item hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set S : ℝ := 2 * (m * L : ℝ) / n
  have hS_pos : 0 < S := by
    have : 200 * Real.log n ≤ S := (le_div_iff₀ hn_pos).mpr (by linarith)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 200) hlog]
  have hS_ge : 200 * Real.log n ≤ S := (le_div_iff₀ hn_pos).mpr (by linarith)
  set R : ℝ := Real.sqrt (S * Real.log n)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos hS_pos hlog)
  let μIn := indivInPairLaw item (parametricProbMatrix F θs)
  let f : Fin m × Fin L → InPair n item × Bool → ℝ :=
    fun kl a ↦ if (xOut kl).1 then incScore F item v a - incMean F item θs v else 0
  have hmean : ∀ kl, ∫ a, f kl a ∂μIn = 0 := fun kl ↦ by
    dsimp [f]; split_ifs
    · rw [integral_sub Integrable.of_finite (integrable_const _), integral_const]
      simp [incMean, μIn]
    · simp
  have hbd : ∀ kl a, |f kl a| ≤ 2 * κ₁ := fun kl a ↦ by
    dsimp [f]; split_ifs
    · exact (abs_sub _ _).trans
        (by linarith [abs_incScore_le hF item v a, (abs_incMean_le_κ₁ (by omega) hF item θs v)])
    · simpa using mul_nonneg zero_le_two hF.κ₁_pos.le
  have hvar : ∑ kl, ∫ a, f kl a ^ 2 ∂μIn ≤ (3 / 2) * S * κ₁ ^ 2 := by
    have hpt : ∀ kl, ∫ a, f kl a ^ 2 ∂μIn ≤ if (xOut kl).1 then κ₁ ^ 2 else 0 := fun kl ↦ by
      dsimp [f]; split_ifs
      · set c : ℝ := incMean F item θs v
        have hexp : ∀ a, (incScore F item v a - c) ^ 2 =
            incScore F item v a ^ 2 + (-2 * c * incScore F item v a + c ^ 2) := fun a ↦ by ring
        simp_rw [hexp]
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite (integrable_const _),
          integral_const_mul, integral_const]
        have hc : ∫ a, incScore F item v a ∂μIn = c := rfl
        have hsq : ∫ a, incScore F item v a ^ 2 ∂μIn ≤ κ₁ ^ 2 :=
          (integral_mono Integrable.of_finite (integrable_const _) fun a ↦
            (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
              (abs_incScore_le hF item v a) 2)).trans_eq (by simp)
        simp only [MeasureTheory.probReal_univ, one_smul, hc]
        nlinarith [sq_nonneg c]
      · simp
    refine (Finset.sum_le_sum fun kl _ ↦ hpt kl).trans ?_
    rw [show (∑ kl : Fin m × Fin L, if (xOut kl).1 then κ₁ ^ 2 else 0) =
        (∑ kl : Fin m × Fin L, if (xOut kl).1 then (1 : ℝ) else 0) * κ₁ ^ 2 by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
    exact (mul_le_mul_of_nonneg_right hxOut (sq_nonneg _)).trans_eq (by dsimp [S]; ring)
  have hexp : (11 : ℝ) * Real.log n *
      (2 * ((3 / 2) * S * κ₁ ^ 2 + (2 * κ₁) * (9 * κ₁ * R) / 3)) ≤ (9 * κ₁ * R) ^ 2 := by
    have hsqrt : R ≤ S / 14 := Real.sqrt_le_iff.mpr ⟨by positivity, by rw [div_pow]; nlinarith⟩
    have hbt : (2 * κ₁) * (9 * κ₁ * R) / 3 ≤ (3 / 7) * S * κ₁ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 6 * κ₁ ^ 2)
      linarith
    have hV : 2 * ((3 / 2) * S * κ₁ ^ 2 + (2 * κ₁) * (9 * κ₁ * R) / 3) ≤ 4 * S * κ₁ ^ 2 := by
      linarith [mul_nonneg hS_pos.le (sq_nonneg κ₁)]
    have hmul := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (11 : ℝ) * Real.log n)
    rw [mul_pow, mul_pow, show R ^ 2 = S * Real.log n from Real.sq_sqrt (by positivity)]
    nlinarith [mul_pos hS_pos hlog, sq_nonneg κ₁]
  rw [indivInMeasure_def]
  exact bernstein_pi_exp_tail (fun _ ↦ μIn) f n 11 (2 * κ₁) ((3 / 2) * S * κ₁ ^ 2) (9 * κ₁ * R)
    (by omega) (by linarith [hF.κ₁_pos]) (mul_pos (by linarith [hF.κ₁_pos]) hR_pos)
    hmean hbd hvar hexp
private lemma measurableSet_indivInBad {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (θs : EuclideanSpace ℝ (Fin n)) (item : Fin n) {Ω : Type*}
    [MeasurableSpace Ω] (vFun : IndivOutSpace n m L item × Ω → EuclideanSpace ℝ (Fin n))
    (hv : Measurable vFun) (S : ℝ) :
    MeasurableSet { q : IndivInSpace n m L item × (IndivOutSpace n m L item × Ω) |
      (∑ kl : Fin m × Fin L, if (q.2.1 kl).1 then (1 : ℝ) else 0) ≤ 3 * S / 2 ∧
        9 * κ₁ * Real.sqrt (S * Real.log n) ≤ |∑ kl : Fin m × Fin L,
          if (q.2.1 kl).1 then incScore F item (vFun q.2) (q.1 kl) -
            incMean F item θs (vFun q.2) else 0| } := by
  have hcontF := hF.contDiff.continuous
  have hcont_score : Continuous (linkScore F) :=
    (hF.contDiff.continuous_deriv (by norm_num)).div (hcontF.mul (continuous_const.sub hcontF))
      fun x ↦ mul_ne_zero (hF.range_open x).1.ne' (sub_pos.mpr (hF.range_open x).2).ne'
  have hcoord : ∀ i : Fin n, Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ v i :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hc_inc : ∀ a : InPair n item × Bool, Continuous (fun v ↦ incScore F item v a) := fun a ↦ by
    simp_rw [incScore, deriv_pairLoss hF]
    exact (((hcontF.comp ((hcoord a.1.1.fst).sub (hcoord a.1.1.snd))).sub continuous_const).mul
      (hcont_score.comp ((hcoord a.1.1.fst).sub (hcoord a.1.1.snd)))).mul continuous_const
  have hc_mean : Continuous (fun v ↦ incMean F item θs v) := by
    have hρ := isPairwiseProbMatrix_parametric hF θs
    simp_rw [incMean, indivInPairLaw_def, integral_pairBoolSum (α := InPair n item)
      (fun e ↦ hρ.nonneg _ _) (fun e ↦ hρ.le_one _ _)]
    exact continuous_const.mul (continuous_sum Finset.univ fun e _ ↦
      (continuous_const.mul (hc_inc (e, true))).add (continuous_const.mul (hc_inc (e, false))))
  let bad : IndivInSpace n m L item → IndivOutSpace n m L item → Set (EuclideanSpace ℝ (Fin n)) :=
    fun xIn xOut ↦ { v | 9 * κ₁ * Real.sqrt (S * Real.log n) ≤ |∑ kl : Fin m × Fin L,
      if (xOut kl).1 then incScore F item v (xIn kl) - incMean F item θs v else 0| }
  have hbad_meas : ∀ xIn xOut, MeasurableSet (bad xIn xOut) := fun xIn xOut ↦ by
    refine (isClosed_le continuous_const
      (Continuous.abs <| continuous_sum Finset.univ fun kl _ ↦ ?_)).measurableSet
    split_ifs
    · exact (hc_inc (xIn kl)).sub hc_mean
    · exact continuous_const
  let Tset : Set (IndivInSpace n m L item × (IndivOutSpace n m L item × Ω)) :=
    ⋃ (xIn : IndivInSpace n m L item) (xOut : IndivOutSpace n m L item),
      if (∑ kl : Fin m × Fin L, if (xOut kl).1 then (1 : ℝ) else 0) ≤ 3 * S / 2 then
        ({xIn} ×ˢ ({xOut} ×ˢ { w | vFun (xOut, w) ∈ bad xIn xOut })) else ∅
  have heq : { q : IndivInSpace n m L item × (IndivOutSpace n m L item × Ω) |
      (∑ kl : Fin m × Fin L, if (q.2.1 kl).1 then (1 : ℝ) else 0) ≤ 3 * S / 2 ∧
        9 * κ₁ * Real.sqrt (S * Real.log n) ≤ |∑ kl : Fin m × Fin L,
          if (q.2.1 kl).1 then incScore F item (vFun q.2) (q.1 kl) -
            incMean F item θs (vFun q.2) else 0| } = Tset := by
    ext ⟨xIn, xOut, w⟩; simp only [Tset, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨xIn, xOut, ?_⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]; simp [bad, h2]
    · rintro ⟨xIn', xOut', h⟩; split_ifs at h with h1
      · simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq] at h
        rcases h with ⟨rfl, rfl, h2⟩; exact ⟨h1, h2⟩
      · exact False.elim h
  rw [heq]; refine MeasurableSet.iUnion fun xIn ↦ MeasurableSet.iUnion fun xOut ↦ ?_
  split_ifs
  · exact (measurableSet_singleton_pi xIn).prod ((measurableSet_singleton_pi xOut).prod
      ((hbad_meas xIn xOut).preimage (hv.comp (measurable_const.prodMk measurable_id))))
  · exact MeasurableSet.empty

/-- **Conditional `j = item` LOO gradient-difference concentration (factored space)**:
for any probability measure `μ_w` and measurable `vFun : IndivOutSpace n m L item × Ω →
EuclideanSpace ℝ (Fin n)` independent of `IndivInSpace`, the bad event has probability at most
`2 * n ^ (-11 : ℤ)`. -/
theorem indivLOO_coord_gradDiff_concentration {Ω : Type*} [MeasurableSpace Ω] {μ_w : Measure Ω}
    [IsProbabilityMeasure μ_w] {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn3 : 3 ≤ n) (_hm : 1 ≤ m) (_hL : 1 ≤ L)
    (hmL : 100 * (n : ℝ) * Real.log n ≤ (m * L : ℝ))
    (θs : EuclideanSpace ℝ (Fin n)) (item : Fin n)
    (vFun : IndivOutSpace n m L item × Ω → EuclideanSpace ℝ (Fin n)) (hv_meas : Measurable vFun) :
    ((indivFactoredMeasure item (parametricProbMatrix F θs)).prod μ_w).real
      { q : IndivFactoredSpace n m L item × Ω |
        IndivPairRegEvent n m L F θs (decodeDataset item q.1) ∧
          (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (vFun (q.1.2, q.2) - θs)‖) *
            Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) <
            |gradient (indivNegLogLik F (decodeDataset item q.1)) (vFun (q.1.2, q.2)) item -
              gradient (indivLOONegLogLik F (decodeDataset item q.1) item θs)
                (vFun (q.1.2, q.2)) item| } ≤
      2 * (n : ℝ) ^ (-11 : ℤ) := by
  let ρ := parametricProbMatrix F θs; have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_indivIncidentBoolLaw (n := n) (by omega)
  have _ := isProbabilityMeasure_indivInPairLaw (by omega) item hρ
  have _ := isProbabilityMeasure_indivOutPairLaw hn3 item hρ
  let μIn := indivInMeasure (m := m) (L := L) item ρ
  let μOut := indivOutMeasure (m := m) (L := L) item ρ
  have _ : IsProbabilityMeasure μIn := by dsimp [μIn]; rw [indivInMeasure_def]; infer_instance
  have _ : IsProbabilityMeasure μOut := by dsimp [μOut]; rw [indivOutMeasure_def]; infer_instance
  have _ : IsProbabilityMeasure (indivFactoredMeasure (m := m) (L := L) item ρ) := by
    rw [indivFactoredMeasure_def]; exact inferInstance
  let ψ : IndivFactoredSpace n m L item × Ω →
      IndivInSpace n m L item × (IndivOutSpace n m L item × Ω) := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hmp : MeasurePreserving ψ ((indivFactoredMeasure item ρ).prod μ_w)
      (μIn.prod (μOut.prod μ_w)) := by
    rw [indivFactoredMeasure_def]; exact MeasureTheory.measurePreserving_prodAssoc μIn μOut μ_w
  set S : ℝ := 2 * (m * L : ℝ) / n
  let E : Set (IndivInSpace n m L item × (IndivOutSpace n m L item × Ω)) :=
    { q | (∑ kl : Fin m × Fin L, if (q.2.1 kl).1 then (1 : ℝ) else 0) ≤ 3 * S / 2 ∧
      9 * κ₁ * Real.sqrt (S * Real.log n) ≤ |∑ kl : Fin m × Fin L,
        if (q.2.1 kl).1 then incScore F item (vFun q.2) (q.1 kl) -
          incMean F item θs (vFun q.2) else 0| }
  have hE_meas : MeasurableSet E := measurableSet_indivInBad hF θs item vFun hv_meas S
  have hsub : { q : IndivFactoredSpace n m L item × Ω |
      IndivPairRegEvent n m L F θs (decodeDataset item q.1) ∧
        (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (vFun (q.1.2, q.2) - θs)‖) *
          Real.sqrt (S * Real.log n) <
          |gradient (indivNegLogLik F (decodeDataset item q.1)) (vFun (q.1.2, q.2)) item -
            gradient (indivLOONegLogLik F (decodeDataset item q.1) item θs)
              (vFun (q.1.2, q.2)) item| } ⊆ ψ ⁻¹' E := fun ⟨⟨xIn, xOut⟩, w⟩ ⟨hreg, hbad⟩ ↦ by
    set v := vFun (xOut, w); set R := Real.sqrt (S * Real.log n)
    have hreg' := (indivPairRegEvent_iff n m L F θs (decodeDataset item (xIn, xOut))).mp hreg
    have hdeg_up : (∑ kl : Fin m × Fin L, if (xOut kl).1 then (1 : ℝ) else 0) ≤ 3 * S / 2 := by
      rw [← indivDegree_decodeDataset item xIn xOut]
      simpa [S, show 3 * (m * L : ℝ) / n = 3 * (2 * (m * L : ℝ) / n) / 2 by ring]
        using (indivDegreeEvent_iff.mp hreg'.1 item).2
    refine ⟨hdeg_up, ?_⟩
    by_contra hlt; push Not at hlt; apply not_le.mpr hbad
    rw [grad_sub_loo_decodeDataset_item hF (by omega) item θs v xIn xOut]
    have hdiff : |indivDegree (decodeDataset item (xIn, xOut)) item - S| ≤ 12 * R :=
      hreg'.2.1 item
    have hmean := abs_incMean_le_diff (by omega) hF item θs v
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hprod : |indivDegree (decodeDataset item (xIn, xOut)) item - S| * |incMean F item θs v| ≤
        (12 * R) * ((κ₁ ^ 2 / 2) * ‖WithLp.ofLp (v - θs)‖) :=
      mul_le_mul hdiff hmean (abs_nonneg _) (mul_nonneg (by norm_num) hR0)
    exact (abs_add_le _ _).trans <| by rw [abs_mul]; linarith [hlt.le]
  refine (measureReal_mono hsub).trans ?_
  rw [hmp.measureReal_preimage hE_meas.nullMeasurableSet, measureReal_def,
    Measure.prod_apply_symm hE_meas]
  have hfiber : ∀ z : IndivOutSpace n m L item × Ω,
      μIn ((fun xIn ↦ (xIn, z)) ⁻¹' E) ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-11 : ℤ)) := fun z ↦ by
    by_cases hz : (∑ kl : Fin m × Fin L, if (z.1 kl).1 then (1 : ℝ) else 0) ≤ 3 * S / 2
    · refine (ofReal_measureReal (μ := μIn) (s := (fun xIn ↦ (xIn, z)) ⁻¹' E)
        (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
      simpa only [E, Set.preimage_ofPred_eq, hz, true_and] using
        indivLOO_coord_fiber_bound hF hn3 hmL θs item z.1
          (by simpa [S, show 3 * S / 2 = 3 * (m * L : ℝ) / n by dsimp [S]; ring] using hz)
          (vFun z)
    · rw [show (fun xIn ↦ (xIn, z)) ⁻¹' E = ∅ by
        ext xIn; exact iff_of_false (fun h ↦ hz h.1) id, measure_empty]
      exact zero_le
  refine (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne <|
    (lintegral_mono hfiber).trans_eq ?_).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [lintegral_const, measure_univ, mul_one]

/-- **Conditional `j = item` LOO gradient-difference concentration (on `IndivDataset`)**:
for any probability measure `μ_w` and measurable `vFun : IndivOutView n m L item × Ω →
EuclideanSpace ℝ (Fin n)` depending only on comparisons not incident to `item`. -/
theorem indivLOO_coord_gradDiff_concentration_data {Ω : Type*} [MeasurableSpace Ω]
    {μ_w : Measure Ω} [IsProbabilityMeasure μ_w] {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hmL : 100 * (n : ℝ) * Real.log n ≤ (m * L : ℝ))
    (θs : EuclideanSpace ℝ (Fin n)) (item : Fin n)
    (vFun : IndivOutView n m L item × Ω → EuclideanSpace ℝ (Fin n)) (hv_meas : Measurable vFun) :
    ((indivDataMeasure m L (parametricProbMatrix F θs)).prod μ_w).real
      { q : IndivDataset n m L × Ω |
        IndivPairRegEvent n m L F θs q.1 ∧
          (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (vFun (indivOutView item q.1, q.2) - θs)‖) *
            Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) <
            |gradient (indivNegLogLik F q.1) (vFun (indivOutView item q.1, q.2)) item -
              gradient (indivLOONegLogLik F q.1 item θs)
                (vFun (indivOutView item q.1, q.2)) item| } ≤
      2 * (n : ℝ) ^ (-11 : ℤ) := by
  let ρ := parametricProbMatrix F θs; have hρ := isPairwiseProbMatrix_parametric hF θs
  have hmp : MeasurePreserving (Prod.map (decodeDataset item) id)
      ((indivFactoredMeasure item ρ).prod μ_w) ((indivDataMeasure m L ρ).prod μ_w) :=
    (measurePreserving_decodeDataset hn3 item hρ).prod (MeasurePreserving.id μ_w)
  let projOut : IndivOutSpace n m L item → IndivOutView n m L item :=
    fun xOut kl ↦ if (xOut kl).1 then Sum.inl () else Sum.inr (xOut kl).2
  have hproj_meas : Measurable projOut := measurable_pi_iff.mpr fun kl ↦
    (Measurable.of_discrete (f := fun b : Bool × (OutPair n item × Bool) ↦
      if b.1 then Sum.inl () else Sum.inr b.2)).comp (measurable_pi_apply kl)
  let vFun' : IndivOutSpace n m L item × Ω → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ vFun (projOut q.1, q.2)
  have hv'_meas : Measurable vFun' :=
    hv_meas.comp ((hproj_meas.comp measurable_fst).prodMk measurable_snd)
  let E_data : Set (IndivDataset n m L × Ω) :=
    { q | IndivPairRegEvent n m L F θs q.1 ∧
      (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (vFun (indivOutView item q.1, q.2) - θs)‖) *
        Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) <
        |gradient (indivNegLogLik F q.1) (vFun (indivOutView item q.1, q.2)) item -
          gradient (indivLOONegLogLik F q.1 item θs)
            (vFun (indivOutView item q.1, q.2)) item| }
  let badD : IndivDataset n m L → Set Ω := fun D ↦ { w | (D, w) ∈ E_data }
  have hbad_meas : ∀ D, MeasurableSet (badD D) := fun D ↦ by
    have hcont_g1 : Continuous (fun v ↦ gradient (indivNegLogLik F D) v item) :=
      (EuclideanSpace.proj item).continuous.comp
        ((contDiff_indivNegLogLik hF D).continuous_gradient (by norm_num))
    have hcont_g2 : Continuous (fun v ↦ gradient (indivLOONegLogLik F D item θs) v item) :=
      (EuclideanSpace.proj item).continuous.comp
        ((contDiff_indivLOONegLogLik hF D item θs).continuous_gradient (by norm_num))
    have hcont_lhs : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
        (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (v - θs)‖) *
          Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) :=
      ((continuous_const.add (continuous_const.mul
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
          (continuous_id.sub continuous_const)).norm)).mul continuous_const)
    have hset : IsOpen { v : EuclideanSpace ℝ (Fin n) |
        (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (v - θs)‖) *
          Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) <
          |gradient (indivNegLogLik F D) v item -
            gradient (indivLOONegLogLik F D item θs) v item| } :=
      isOpen_lt hcont_lhs (Continuous.abs (hcont_g1.sub hcont_g2))
    by_cases hreg : IndivPairRegEvent n m L F θs D
    · simp only [badD, E_data, Set.mem_ofPred_eq, hreg, true_and]
      exact hset.measurableSet.preimage (hv_meas.comp (measurable_const.prodMk measurable_id))
    · simp only [badD, E_data, Set.mem_ofPred_eq, hreg, false_and, Set.ofPred_false,
        MeasurableSet.empty]
  have hS_meas : MeasurableSet E_data := by
    rw [show E_data = ⋃ D : IndivDataset n m L, {D} ×ˢ badD D by ext ⟨D, w⟩; simp [E_data, badD]]
    exact MeasurableSet.iUnion fun D ↦ (measurableSet_singleton_indivDataset D).prod (hbad_meas D)
  change ((indivDataMeasure m L ρ).prod μ_w).real E_data ≤ 2 * (n : ℝ) ^ (-11 : ℤ)
  rw [← hmp.measureReal_preimage hS_meas.nullMeasurableSet]
  have hpre : (Prod.map (decodeDataset item) id) ⁻¹' E_data =
      { q : IndivFactoredSpace n m L item × Ω |
        IndivPairRegEvent n m L F θs (decodeDataset item q.1) ∧
          (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (vFun' (q.1.2, q.2) - θs)‖) *
            Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) <
            |gradient (indivNegLogLik F (decodeDataset item q.1)) (vFun' (q.1.2, q.2)) item -
              gradient (indivLOONegLogLik F (decodeDataset item q.1) item θs)
                (vFun' (q.1.2, q.2)) item| } := by
    ext ⟨⟨xIn, xOut⟩, w⟩; simp only [E_data, Set.mem_preimage, Prod.map_apply, id_eq,
      Set.mem_ofPred_eq, vFun', projOut, indivOutView_decodeDataset]
  rw [hpre]
  exact indivLOO_coord_gradDiff_concentration hF hn3 hm hL hmL θs item vFun' hv'_meas

end Papers.arxiv_2507_09388
