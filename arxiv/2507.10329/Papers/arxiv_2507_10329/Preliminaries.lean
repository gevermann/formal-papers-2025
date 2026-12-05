/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the
   probability of intersection", arXiv:2507.10329, https://arxiv.org/abs/2507.10329, DOI:
   https://doi.org/10.1017/s0963548326100492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConeIntegral
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import PaperLib.Probability.Independence.ProductCoords

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Preliminaries for Computing the Probability of Intersection

Foundational probability, coordinate-lumping, Lovász Local Lemma comparison, geometric cone and
perturbation angle lemmas, product-space Markov erratum and repairs, and exact
numerical/trigonometric bounds supporting the zero-freeness induction and main approximation
theorem for Alexander Barvinok's *Computing the probability of intersection*
(`markov.tex`, `arXiv:2507.10329`).

## Main declarations

All declarations live in `Papers.arxiv_2507_10329`:

- **Section (1.1) probability algebra**:
  - `measureReal_iInter_compl_eq_one_sub`: complement-union identity `(1.1.1)`.
  - `measureReal_iInter_compl_eq_prod_of_iIndepSet`: independent factorization `(1.1.2)`.
- **Section (1.2) coordinate-lumping compression**:
  - `exists_coordLump_card_le_two_pow`: coordinate-lumping compression reducing the essential
    coordinates of a selected event to at most `2 ^ Δ` while preserving arbitrary intersection
    probabilities and the full coordinate conflict graph.
- **Section (1.4) Lovász Local Lemma comparison**:
  - `measureReal_iInter_compl_ge_of_shareCoord`: asymmetric Local Lemma lower bound `(1.4.2)` from
    the coordinate-sharing condition `(1.4.1)`.
  - `barvinok_condition_implies_lovasz`: proof that Barvinok's `Δ ≥ 5` bound `(1.2.1)` implies
    `(1.4.1)` with `s_i = Δ⁻¹` (handling both `r_i = 0` and `r_i ≥ 1`), hence strict positivity of
    `P(⋂ i, (A i)ᶜ)`.
- **Sections (2.4)–(2.5) geometric cone and perturbation angle bounds**:
  - `cone_integral_lower_bound`: conical integral lower bound (`Lemma 2.4`).
  - `perturbation_angle_le`: additive perturbation angle bound (`Lemma 2.5`).
- **Section (2.6) product-space Markov erratum and repaired bounds**:
  - `exists_not_barvinok_prodMarkov_ge`: counterexample on the uniform space `Bool × Bool` refuting
    the literal non-strict Section (2.6) inequality when `P(A) = 0`.
  - `prob_slice_ge_mul_le_inv_of_pos`: repaired non-strict product Markov bound requiring
    `0 < (μ₁.prod μ₂).real A`.
  - `prob_slice_gt_mul_le_inv`: repaired strict-threshold product Markov bound valid for all
    measurable events.
  - `prob_slice_ge_le_inv_of_lt`: fixed-threshold variant used in `(3.5.4)`.
- **Sections (3.3) and (3.5)–(3.7) exact numerical and trigonometric inequalities**:
  - `barvinok_base_sin_bound` (`(3.3.2)`), `barvinok_base_beta_bound` (`(3.3.5)`),
    `barvinok_step_sin_bound` (`(3.6.5)`), `barvinok_step_num_bound` (`(3.7.4)`),
    `barvinok_step_den_bound` (`(3.7.6)`), `barvinok_step_beta_ratio_lt` (`(3.7.7)`), and
    `barvinok_beta_pow_le_three` (`(3.5.10)`).

## Source correspondence

- `markov.tex`:
  - Section (1.1), equations `(1.1.1)`–`(1.1.2)`.
  - Section (1.2), coordinate-lumping remark (`lines 86–87`).
  - Section (1.4), Lovász Local Lemma comparison `(1.4.1)`–`(1.4.2)`.
  - Section (2.4)–(2.5), geometric bounds (`Lemma 2.4`, `Lemma 2.5`).
  - Section (2.6), product-space Markov inequality (`Lemma 2.6`).
  - Sections (3.3) and (3.5)–(3.7), inequalities `(3.3.2)`, `(3.3.5)`, `(3.5.10)`, `(3.6.5)`,
    `(3.7.4)`, `(3.7.6)`, and `(3.7.7)`.

## Formalization Notes

- Section (2.6) (`markov.tex` lines 222–235): the literal non-strict bound
  `P₁(ω₁ : P₂(A_{ω₁}) ≥ τ P(A)) ≤ τ⁻¹` fails when `P(A) = 0` and `τ > 1` (both sides of the
  predicate equal `0`, giving probability `1 > τ⁻¹`). Disproved in
  `exists_not_barvinok_prodMarkov_ge` and repaired in `prob_slice_ge_mul_le_inv_of_pos`,
  `prob_slice_gt_mul_le_inv`, and `prob_slice_ge_le_inv_of_lt` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2507_10329

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section Algebra

/-- Complement-union identity: on a probability space, the probability of avoiding every measurable
event in a finite family equals one minus the probability of their union. -/
theorem measureReal_iInter_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    P.real (⋂ i : Fin n, (A i)ᶜ) = 1 - P.real (⋃ i : Fin n, A i) := by
  rw [← Set.compl_iUnion, measureReal_compl (MeasurableSet.iUnion hA),
    probReal_univ]

/-- Independent avoidance factorization: for mutually independent measurable events
`A : Fin n → Set Ω` on a probability space, the probability of avoiding all events equals
`∏ i, (1 - P.real (A i))`. -/
theorem measureReal_iInter_compl_eq_prod_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) :
    P.real (⋂ i : Fin n, (A i)ᶜ) = ∏ i : Fin n, (1 - P.real (A i)) := by
  have hind' : iIndep (fun i ↦ MeasurableSpace.generateFrom {A i}) P :=
    (iIndepSet_iff_iIndep A P).mp hind
  have hmeas_compl : ∀ i : Fin n,
      MeasurableSet[MeasurableSpace.generateFrom {A i}] (A i)ᶜ :=
    fun i ↦ (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (A i))).compl
  rw [measureReal_def, hind'.meas_iInter hmeas_compl, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, measureReal_compl (hA i), probReal_univ]

end Algebra

section CoordLumping

universe u_ι u_Ω

/-- **Coordinate-lumping compression**: given a finite family of measurable events on a finite
product probability space such that `A i₀` shares a coordinate with at most `Δ` other events,
lumping the essential coordinates of `A i₀` by their conflict signature produces a finite product
probability space `(κ', Ω', μ')` and measurable events `A'` preserving all intersection
probabilities and the entire coordinate conflict graph while ensuring `A' i₀` depends on at most
`2 ^ Δ` coordinates. -/
theorem exists_coordLump_card_le_two_pow {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (A : Fin n → Set (Π j, Ω j)) (hA : ∀ i, MeasurableSet (A i))
    (i₀ : Fin n) {Δ : ℕ}
    (hΔ : ((Function.coordConflictGraph (fun i x ↦ x ∈ A i)).toDigraph.outNeighborFinsetIn
      Finset.univ i₀).card ≤ Δ) :
    ∃ (κ' : Type u_ι) (_ : Fintype κ') (Ω' : κ' → Type (max u_ι u_Ω))
      (_ : ∀ c, MeasurableSpace (Ω' c)) (μ' : ∀ c, Measure (Ω' c))
      (A' : Fin n → Set (Π c, Ω' c)),
      (∀ c, IsProbabilityMeasure (μ' c)) ∧
      (∀ i, MeasurableSet (A' i)) ∧
      (∀ S : Finset (Fin n),
        (Measure.pi μ').real (⋂ i ∈ S, A' i) = (Measure.pi μ).real (⋂ i ∈ S, A i)) ∧
      Function.coordConflictGraph (fun i y ↦ y ∈ A' i) =
        Function.coordConflictGraph (fun i x ↦ x ∈ A i) ∧
      (Function.essentialCoordFinset (fun y ↦ y ∈ A' i₀)).card ≤ 2 ^ Δ := by
  classical
  let F : Fin n → (Π j, Ω j) → Prop := fun i x ↦ x ∈ A i
  let I : Finset (Fin n) :=
    (Function.coordConflictGraph F).toDigraph.outNeighborFinsetIn Finset.univ i₀
  let p : ι → Prop := fun j ↦ j ∈ Function.essentialCoords (F i₀)
  let e := MeasureTheory.coordLumpMeasurableEquiv Ω F I p
  let μ' := MeasureTheory.coordLumpMeasure F I p μ
  let A' : Fin n → Set (Π c, Function.coordLumpFiber Ω F I p c) := fun i ↦ e.symm ⁻¹' A i
  have hmp : MeasurePreserving e (Measure.pi μ) (Measure.pi μ') :=
    MeasureTheory.measurePreserving_coordLumpMeasurableEquiv F I p μ
  refine ⟨↥I.powerset ⊕ {j : ι // ¬ p j}, inferInstance, Function.coordLumpFiber Ω F I p,
    inferInstance, μ', A',
    fun c ↦ MeasureTheory.instIsProbabilityMeasureCoordLumpMeasure F I p μ c,
    fun i ↦ (hA i).preimage e.symm.measurable, ?_, ?_, ?_⟩
  · intro S
    have hS : MeasurableSet (⋂ i ∈ S, A i) :=
      MeasurableSet.biInter S.countable_toSet fun i _ ↦ hA i
    have hpre : (⋂ i ∈ S, A' i) = e.symm ⁻¹' (⋂ i ∈ S, A i) := by
      ext y
      simp [A']
    have heq : (Measure.pi μ') (e.symm ⁻¹' (⋂ i ∈ S, A i)) = (Measure.pi μ) (⋂ i ∈ S, A i) := by
      have hsymm : MeasurePreserving e.symm (Measure.pi μ') (Measure.pi μ) :=
        MeasurePreserving.symm e hmp
      exact hsymm.measure_preimage hS.nullMeasurableSet
    rw [hpre, measureReal_def, measureReal_def, heq]
  · have hI : ∀ i : Fin n, i ≠ i₀ → Function.shareCoord (F i₀) (F i) → i ∈ I := by
      intro i hne hshare
      exact Digraph.mem_outNeighborFinsetIn.mpr
        ⟨Finset.mem_univ i, hne,
          (SimpleGraph.toDigraph_adj _ _ _).mpr
            ⟨hne.symm, hshare⟩⟩
    have hmem : ∀ i y, (y ∈ A' i) = F i ((Function.coordLumpEquiv Ω F I p).symm y) :=
      fun _ _ ↦ rfl
    simp_rw [hmem]
    exact Function.coordConflictGraph_coordLump F I p (fun _ ↦ Iff.rfl) hI
  · have hmem₀ : (fun y ↦ y ∈ A' i₀) =
        fun y ↦ F i₀ ((Function.coordLumpEquiv Ω F I p).symm y) := rfl
    rw [hmem₀]
    exact (Function.essentialCoordFinset_coordLump_card_le F I p (k := i₀)
      (Function.dependsOn_essentialCoords (F i₀))).trans
      (Nat.pow_le_pow_right (by norm_num) hΔ)

end CoordLumping

section LovaszComparison

/-- **Coordinate-sharing Lovász Local Lemma**: for measurable events `A : Fin n → Set (Π j, Ω j)`
on a finite product probability space and weights `s i ∈ [0, 1)` satisfying the local lemma
inequality over coordinate-conflict neighbors, `∏ i, (1 - s i) ≤ (Measure.pi μ).real (⋂ i, (A i)ᶜ)`
and the intersection of complements has strictly positive probability. -/
theorem measureReal_iInter_compl_ge_of_shareCoord {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} {A : Fin n → Set (Π j, Ω j)} (hA : ∀ i, MeasurableSet (A i))
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i < 1)
    (hlll : ∀ i, (Measure.pi μ).real (A i) ≤ s i *
      ∏ j ∈ (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
        Finset.univ i, (1 - s j)) :
    ∏ i : Fin n, (1 - s i) ≤ (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) ∧
      0 < (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) := by
  have hne : ∀ j, Nonempty (Ω j) :=
    fun j ↦ MeasureTheory.nonempty_of_isProbabilityMeasure (μ j)
  have hD : IsEventDependencyDigraph
      (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph A (Measure.pi μ) :=
    @isEventDependencyDigraph_coordConflictGraph ι (Fin n) Ω _ hne _ μ _ A hA
  have hinter : (⋂ i ∈ (Finset.univ : Finset (Fin n)), (A i)ᶜ) = ⋂ i : Fin n, (A i)ᶜ := by
    ext x
    simp
  refine ⟨?_, ?_⟩
  · simpa [hinter] using
      asymmetric_lovasz_local_lemma_le hD (J := Finset.univ) (fun i _ ↦ hs i) (fun i _ ↦ hlll i)
  · simpa [hinter] using
      asymmetric_lovasz_local_lemma_pos hD (J := Finset.univ) (fun i _ ↦ hs i) (fun i _ ↦ hlll i)

private lemma one_fourth_lt_one_sub_inv_pow {Δ : ℕ} (hΔ : 5 ≤ Δ) :
    (1 / 4 : ℝ) < (1 - (Δ : ℝ)⁻¹) ^ Δ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, Δ = k + 1 := ⟨Δ - 1, by omega⟩
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsub : 1 - ((k + 1 : ℕ) : ℝ)⁻¹ = (1 + (k : ℝ)⁻¹)⁻¹ := by
    push_cast
    field_simp
    ring
  have hexp_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpow_le : (1 + (k : ℝ)⁻¹) ^ k ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp
  have hterm_le : 1 + (k : ℝ)⁻¹ ≤ 5 / 4 := by
    have hinv : (k : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hk4
    linarith
  have hpow_succ : (1 + (k : ℝ)⁻¹) ^ (k + 1) < 4 := by
    rw [pow_succ]
    have hlt1 : (1 + (k : ℝ)⁻¹) ^ k < 2.72 := hpow_le.trans_lt hexp_lt
    calc
      (1 + (k : ℝ)⁻¹) ^ k * (1 + (k : ℝ)⁻¹) < 2.72 * (5 / 4) :=
        mul_lt_mul_of_nonneg_of_pos hlt1 hterm_le (by positivity) (by positivity)
      _ < 4 := by norm_num
  rw [hsub, inv_pow, one_div]
  exact inv_strictAnti₀ (by positivity) hpow_succ

/-- **Barvinok threshold implies the Lovász Local Lemma**: for `Δ ≥ 5`, coordinate bounds
`r i`, conflict-degree bounds `Δi i ≤ Δ`, and `μᵢ = min (r i) (Δi i + 1)`, the strict threshold
`(Measure.pi μ).real (A i) < (3 * Δ) ^ (-3 * μᵢ)` implies the asymmetric Local Lemma condition
with uniform weights `s i = Δ⁻¹` (treating `r i = 0` via constancy of `A i`), and hence yields
`0 < (Measure.pi μ).real (⋂ i, (A i)ᶜ)`. -/
theorem barvinok_condition_implies_lovasz {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} {A : Fin n → Set (Π j, Ω j)} (hA : ∀ i, MeasurableSet (A i))
    {Δ : ℕ} (hΔ : 5 ≤ Δ) {r Δi : Fin n → ℕ}
    (hr : ∀ i, (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card ≤ r i)
    (hΔi_deg : ∀ i, ((Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
      Finset.univ i).card ≤ Δi i)
    (hΔi_le : ∀ i, Δi i ≤ Δ)
    (hprob : ∀ i, (Measure.pi μ).real (A i) <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ))) :
    (∀ i : Fin n, (Measure.pi μ).real (A i) ≤ (Δ : ℝ)⁻¹ *
      ∏ _j ∈ (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
        Finset.univ i, (1 - (Δ : ℝ)⁻¹)) ∧
      0 < (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) := by
  have hΔ_real : (5 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hs_range : ∀ _ : Fin n, 0 ≤ (Δ : ℝ)⁻¹ ∧ (Δ : ℝ)⁻¹ < 1 := fun _ ↦
    ⟨inv_nonneg.mpr hΔ_pos.le, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hlll : ∀ i : Fin n, (Measure.pi μ).real (A i) ≤ (Δ : ℝ)⁻¹ *
      ∏ _j ∈ (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
        Finset.univ i, (1 - (Δ : ℝ)⁻¹) := by
    intro i
    let Γi := (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
      Finset.univ i
    have hnonneg : 0 ≤ 1 - (Δ : ℝ)⁻¹ := sub_nonneg.mpr (hs_range i).2.le
    have hle_one : 1 - (Δ : ℝ)⁻¹ ≤ 1 := sub_le_self 1 (hs_range i).1
    have hrhs_ge : (4 * (Δ : ℝ))⁻¹ ≤ (Δ : ℝ)⁻¹ * ∏ j ∈ Γi, (1 - (Δ : ℝ)⁻¹) := by
      rw [Finset.prod_const]
      have hpow_mono : (1 - (Δ : ℝ)⁻¹) ^ Δ ≤ (1 - (Δ : ℝ)⁻¹) ^ Γi.card :=
        pow_le_pow_of_le_one hnonneg hle_one ((hΔi_deg i).trans (hΔi_le i))
      have hquarter : (1 / 4 : ℝ) ≤ (1 - (Δ : ℝ)⁻¹) ^ Γi.card :=
        (one_fourth_lt_one_sub_inv_pow hΔ).le.trans hpow_mono
      calc
        (4 * (Δ : ℝ))⁻¹ = (Δ : ℝ)⁻¹ * (1 / 4 : ℝ) := by ring
        _ ≤ (Δ : ℝ)⁻¹ * (1 - (Δ : ℝ)⁻¹) ^ Γi.card :=
          mul_le_mul_of_nonneg_left hquarter (hs_range i).1
    rcases Nat.eq_zero_or_pos (r i) with hri0 | hri_pos
    · have hmin0 : min (r i) (Δi i + 1) = 0 := by simp [hri0]
      have hlt1 : (Measure.pi μ).real (A i) < 1 := by
        have hprob_i := hprob i
        rw [hmin0] at hprob_i
        simpa using hprob_i
      have hcard0 : (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card = 0 :=
        Nat.eq_zero_of_le_zero (hri0 ▸ hr i)
      have hess_empty : Function.essentialCoords (fun x ↦ x ∈ A i) = ∅ := by
        rw [← Function.coe_essentialCoordFinset, Finset.card_eq_zero.mp hcard0, Finset.coe_empty]
      have hne_prod : Nonempty (Π j, Ω j) :=
        ⟨fun j ↦ (MeasureTheory.nonempty_of_isProbabilityMeasure (μ j)).some⟩
      obtain ⟨c, hc⟩ := @Function.essentialCoords_empty_iff_const ι (fun j ↦ Ω j) Prop _ hne_prod
        (fun x ↦ x ∈ A i) |>.mp hess_empty
      by_cases hc_true : c
      · have hA_univ : A i = Set.univ := by
          ext x
          simp [hc x, hc_true]
        rw [hA_univ, probReal_univ] at hlt1
        exact absurd hlt1 (lt_irrefl 1)
      · have hA_empty : A i = ∅ := by
          ext x
          simp [hc x, hc_true]
        rw [hA_empty, measureReal_empty]
        exact (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * (Δ : ℝ))).trans hrhs_ge
    · have hmin_ge : 1 ≤ min (r i) (Δi i + 1) := le_min hri_pos (Nat.succ_pos _)
      have hexp_le : (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)) ≤ (-3 : ℤ) := by omega
      have hbase_ge : 1 ≤ 3 * (Δ : ℝ) := by linarith
      have hzpow_le : (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)) ≤
          (3 * (Δ : ℝ)) ^ (-3 : ℤ) := zpow_le_zpow_right₀ hbase_ge hexp_le
      have hcubic : (3 * (Δ : ℝ)) ^ (-3 : ℤ) ≤ (4 * (Δ : ℝ))⁻¹ := by
        rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        have hsq : (25 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
        nlinarith
      exact (hprob i).le.trans (hzpow_le.trans (hcubic.trans hrhs_ge))
  exact ⟨hlll, (measureReal_iInter_compl_ge_of_shareCoord hA hs_range hlll).2⟩

end LovaszComparison

section GeometricBounds

/-- **Conical integral lower bound**: if `f : Ω → ℂ` is integrable with respect to `P`, never
vanishes, and satisfies `angle (f ω₁) (f ω₂) ≤ θ` for some `0 ≤ θ < 2π / 3`, then
`Real.cos (θ / 2) * ∫ ω, ‖f ω‖ ∂P ≤ ‖∫ ω, f ω ∂P‖`. -/
theorem cone_integral_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) (hne : ∀ ω, f ω ≠ 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 2 * Real.pi / 3)
    (hangle : ∀ ω₁ ω₂, InnerProductGeometry.angle (f ω₁) (f ω₂) ≤ θ) :
    Real.cos (θ / 2) * ∫ ω, ‖f ω‖ ∂P ≤ ‖∫ ω, f ω ∂P‖ :=
  Complex.mul_integral_norm_le_norm_integral_univ_of_angle_le hf hne hθ₀ hθ₁ hangle

/-- **Perturbation angle bound**: for `v ∈ ℂ \ {0}`, `u : ℂ`, and `0 ≤ θ < π / 2` with
`‖u‖ ≤ Real.sin θ * ‖v‖`, one has `v + u ≠ 0` and `angle v (v + u) ≤ θ`. -/
theorem perturbation_angle_le {v u : ℂ} (hv : v ≠ 0) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < Real.pi / 2) (hu : ‖u‖ ≤ Real.sin θ * ‖v‖) :
    v + u ≠ 0 ∧ InnerProductGeometry.angle v (v + u) ≤ θ :=
  ⟨InnerProductGeometry.add_ne_zero_of_norm_le_sin_mul hv hθ₀ hθ₁ hu,
    InnerProductGeometry.angle_add_le_of_norm_le hv hθ₀ hθ₁ hu⟩

end GeometricBounds

section ProdMarkov

/-- **Product-space Markov erratum disproof**: on the non-degenerate uniform product probability
space `Bool × Bool`, the literal non-strict inequality
`μ₁.real {ω₁ | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹` fails for `τ ≥ 1`
when `(μ₁.prod μ₂).real A = 0`. -/
theorem exists_not_barvinok_prodMarkov_ge :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (_ : Nontrivial Ω₁) (_ : Nontrivial Ω₂)
      (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (A : Set (Ω₁ × Ω₂)) (τ : ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ MeasurableSet A ∧ 1 ≤ τ ∧
      τ⁻¹ < μ₁.real {ω₁ : Ω₁ | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} := by
  let μb : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμb : IsProbabilityMeasure μb := ⟨by simp [μb, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    μb, μb, ∅, 2, hμb, hμb, MeasurableSet.empty, by norm_num, ?_⟩
  have hset : {ω₁ : Bool |
      (2 : ℝ) * (μb.prod μb).real ∅ ≤ μb.real (Prod.mk ω₁ ⁻¹' ∅)} = Set.univ := by
    ext ω₁; simp
  rw [hset, probReal_univ]
  norm_num

/-- **Repaired product-space Markov inequality (positive product measure)**: if
`0 < (μ₁.prod μ₂).real A` and `1 ≤ τ`, then
`μ₁.real {ω₁ | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹`. -/
theorem prob_slice_ge_mul_le_inv_of_pos {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {A : Set (Ω₁ × Ω₂)}
    (hA : MeasurableSet A) (hpos : 0 < (μ₁.prod μ₂).real A) {τ : ℝ} (hτ : 1 ≤ τ) :
    μ₁.real {ω₁ : Ω₁ | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹ :=
  prodMarkov_ge_of_pos hA hpos (zero_lt_one.trans_le hτ)

/-- **Repaired product-space Markov inequality (strict threshold)**: for every measurable
event `A` (including zero-measure events) and `1 ≤ τ`,
`μ₁.real {ω₁ | τ * (μ₁.prod μ₂).real A < μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹`. -/
theorem prob_slice_gt_mul_le_inv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {A : Set (Ω₁ × Ω₂)}
    (hA : MeasurableSet A) {τ : ℝ} (hτ : 1 ≤ τ) :
    μ₁.real {ω₁ : Ω₁ | τ * (μ₁.prod μ₂).real A < μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹ :=
  prodMarkov_lt hA (zero_lt_one.trans_le hτ)

/-- **Fixed-threshold product Markov bound**: if `(μ₁.prod μ₂).real A < c / τ` with `0 < c` and
`0 < τ`, then `μ₁.real {ω₁ | c ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹`. -/
theorem prob_slice_ge_le_inv_of_lt {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {A : Set (Ω₁ × Ω₂)}
    (hA : MeasurableSet A) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hbound : (μ₁.prod μ₂).real A < c / τ) :
    μ₁.real {ω₁ : Ω₁ | c ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹ :=
  prodMarkov_threshold hA hc hτ hbound.le

end ProdMarkov

section NumericalBounds

private lemma cos_one_div_bounds {Δ : ℝ} (hΔ : 3 ≤ Δ) :
    1 - 1 / (2 * Δ ^ 2) ≤ Real.cos (1 / Δ) ∧ 0 < 1 - 1 / (2 * Δ ^ 2) := by
  have hcos : 1 - (1 / Δ) ^ 2 / 2 ≤ Real.cos (1 / Δ) := Real.one_sub_sq_div_two_le_cos
  have heq : (1 / Δ) ^ 2 / 2 = 1 / (2 * Δ ^ 2) := by ring
  have hpos : 0 < 1 - 1 / (2 * Δ ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  rw [heq] at hcos
  exact ⟨hcos, hpos⟩

private lemma one_div_two_mul_le_sin {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 2 ≤ Real.sin x := by
  have hpi : x ≤ Real.pi / 2 := hx₁.trans (by linarith [Real.pi_gt_three])
  have hsin : (2 / Real.pi) * x ≤ Real.sin x := Real.mul_le_sin hx₀ hpi
  have hhalf : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  calc
    x / 2 = (1 / 2) * x := by ring
    _ ≤ (2 / Real.pi) * x := mul_le_mul_of_nonneg_right hhalf hx₀
    _ ≤ Real.sin x := hsin

/-- Base-case angular perturbation bound `(2 + 1 / (6 * Δ)) * (3 * Δ) ^ (-3) ≤ sin (1 / Δ ^ 2)`
for `Δ ≥ 3`. -/
theorem barvinok_base_sin_bound {Δ : ℝ} (hΔ : 3 ≤ Δ) :
    (2 + 1 / (6 * Δ)) * (3 * Δ) ^ (-3 : ℤ) ≤ Real.sin (1 / Δ ^ 2) := by
  have hsin : (1 / Δ ^ 2) / 2 ≤ Real.sin (1 / Δ ^ 2) := by
    refine one_div_two_mul_le_sin (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hleft : (2 + 1 / (6 * Δ)) * (3 * Δ) ^ (-3 : ℤ) ≤ (1 / Δ ^ 2) / 2 := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast,
      show (3 * Δ) ^ 3 = 27 * Δ ^ 3 by ring,
      show (2 + 1 / (6 * Δ)) * (27 * Δ ^ 3)⁻¹ = (12 * Δ + 1) / (162 * Δ ^ 4) by
        field_simp; ring,
      show (1 / Δ ^ 2) / 2 = 1 / (2 * Δ ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 9 ≤ Δ ^ 2 := by nlinarith
    have h1 : 24 * Δ + 2 ≤ 162 * Δ ^ 2 := by nlinarith
    nlinarith
  exact hleft.trans hsin

/-- Base-case factor bound
`1 + 1 / (6 * Δ) ≤ (1 + 1 / Δ) * (1 - (2 + 1 / (6 * Δ)) * (3 * Δ) ^ (-3))` for `Δ ≥ 3`. -/
theorem barvinok_base_beta_bound {Δ : ℝ} (hΔ : 3 ≤ Δ) :
    1 + 1 / (6 * Δ) ≤ (1 + 1 / Δ) * (1 - (2 + 1 / (6 * Δ)) * (3 * Δ) ^ (-3 : ℤ)) := by
  rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast,
    show (3 * Δ) ^ 3 = 27 * Δ ^ 3 by ring]
  have hpos : (0 : ℝ) < 162 * Δ ^ 5 := by positivity
  rw [← mul_le_mul_iff_left₀ hpos]
  have hL : (1 + 1 / (6 * Δ)) * (162 * Δ ^ 5) = 27 * Δ ^ 4 * (6 * Δ + 1) := by
    field_simp; ring
  have hR : ((1 + 1 / Δ) * (1 - (2 + 1 / (6 * Δ)) * (27 * Δ ^ 3)⁻¹)) * (162 * Δ ^ 5) =
      (Δ + 1) * (162 * Δ ^ 4 - 12 * Δ - 1) := by
    field_simp; ring
  rw [hL, hR]
  have hsq : 9 ≤ Δ ^ 2 := by nlinarith
  have hcube : 27 ≤ Δ ^ 3 := by nlinarith
  have h4 : 81 ≤ Δ ^ 4 := by nlinarith
  nlinarith

/-- Induction-step angular perturbation bound for `Δ ≥ 5`. -/
theorem barvinok_step_sin_bound {Δ : ℝ} (hΔ : 5 ≤ Δ) :
    (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / Real.cos (1 / Δ)) ≤
      Real.sin (1 / (2 * Δ ^ 2)) := by
  obtain ⟨hcos_ge, hcos_num_pos⟩ := cos_one_div_bounds (by linarith)
  have hden_pos : 0 < 27 * Δ ^ 2 - 2 := by nlinarith
  have hsin : (1 / (2 * Δ ^ 2)) / 2 ≤ Real.sin (1 / (2 * Δ ^ 2)) := by
    refine one_div_two_mul_le_sin (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hstep1 : (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / Real.cos (1 / Δ)) ≤
      (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) := by
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hcos_num_pos hcos_ge) ?_
    positivity
  have hstep2 : (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) ≤
      (1 / (2 * Δ ^ 2)) / 2 := by
    have hne1 : 27 * Δ ^ 2 - 2 ≠ 0 := hden_pos.ne'
    have hne2 : 2 * Δ ^ 2 - 1 ≠ 0 := by nlinarith
    have h1 : (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) =
        (2 * Δ * (6 * Δ + 1)) / ((27 * Δ ^ 2 - 2) * (2 * Δ ^ 2 - 1)) := by
      field_simp
    have h2 : (1 / (2 * Δ ^ 2)) / 2 = 1 / (4 * Δ ^ 2) := by ring
    rw [h1, h2, div_le_div_iff₀ (mul_pos hden_pos (by nlinarith)) (by positivity)]
    have haux : 0 ≤ 27 * Δ ^ 2 - 135 * Δ := by nlinarith
    have haux2 : 0 ≤ 2 * Δ ^ 2 - 1 := by nlinarith
    nlinarith
  exact hstep1.trans (hstep2.trans hsin)

/-- Induction-step numerator bound for `Δ ≥ 5`. -/
theorem barvinok_step_num_bound {Δ : ℝ} (hΔ : 5 ≤ Δ) :
    (1 + 1 / (6 * Δ)) * (1 + 6 / (27 * Δ ^ 2 - 2)) * (1 / Real.cos (1 / Δ)) ≤
      1 + 1 / (3 * Δ) := by
  obtain ⟨hcos_ge, hcos_num_pos⟩ := cos_one_div_bounds (by linarith)
  have hden_pos : 0 < 27 * Δ ^ 2 - 2 := by nlinarith
  have hstep1 : (1 + 1 / (6 * Δ)) * (1 + 6 / (27 * Δ ^ 2 - 2)) * (1 / Real.cos (1 / Δ)) ≤
      (1 + 1 / (6 * Δ)) * (1 + 6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) := by
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hcos_num_pos hcos_ge) ?_
    positivity
  have hstep2 : (1 + 1 / (6 * Δ)) * (1 + 6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) ≤
      1 + 1 / (3 * Δ) := by
    have hL1 : 1 + 6 / (27 * Δ ^ 2 - 2) = (27 * Δ ^ 2 + 4) / (27 * Δ ^ 2 - 2) := by
      field_simp; ring
    have hL2 : 1 / (1 - 1 / (2 * Δ ^ 2)) = (2 * Δ ^ 2) / (2 * Δ ^ 2 - 1) := by
      field_simp
    have h1 : (1 + 1 / (6 * Δ)) * (1 + 6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) =
        (Δ * (6 * Δ + 1) * (27 * Δ ^ 2 + 4)) / (3 * (27 * Δ ^ 2 - 2) * (2 * Δ ^ 2 - 1)) := by
      rw [hL1, hL2]
      field_simp
      ring
    have h2 : 1 + 1 / (3 * Δ) = (3 * Δ + 1) / (3 * Δ) := by field_simp
    rw [h1, h2, div_le_div_iff₀ (mul_pos (by positivity) (by nlinarith)) (by positivity)]
    have hpoly : 0 ≤ 27 * Δ ^ 2 - 117 * Δ - 35 := by nlinarith
    have hsq : 25 ≤ Δ ^ 2 := by nlinarith
    nlinarith
  exact hstep1.trans hstep2

/-- Induction-step denominator loss bound for `Δ ≥ 5`. -/
theorem barvinok_step_den_bound {Δ : ℝ} (hΔ : 5 ≤ Δ) :
    (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / Real.cos (1 / Δ)) ≤
      1 / (15 * Δ) := by
  obtain ⟨hcos_ge, hcos_num_pos⟩ := cos_one_div_bounds (by linarith)
  have hden_pos : 0 < 27 * Δ ^ 2 - 2 := by nlinarith
  have hstep1 : (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / Real.cos (1 / Δ)) ≤
      (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) := by
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hcos_num_pos hcos_ge) ?_
    positivity
  have hstep2 : (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) ≤
      1 / (15 * Δ) := by
    have hne1 : 27 * Δ ^ 2 - 2 ≠ 0 := hden_pos.ne'
    have hne2 : 2 * Δ ^ 2 - 1 ≠ 0 := by nlinarith
    have h1 : (1 + 1 / (6 * Δ)) * (6 / (27 * Δ ^ 2 - 2)) * (1 / (1 - 1 / (2 * Δ ^ 2))) =
        (2 * Δ * (6 * Δ + 1)) / ((27 * Δ ^ 2 - 2) * (2 * Δ ^ 2 - 1)) := by
      field_simp
    rw [h1, div_le_div_iff₀ (mul_pos hden_pos (by nlinarith)) (by positivity)]
    have hpoly : 0 ≤ 54 * Δ ^ 2 - 180 * Δ - 61 := by nlinarith
    have hsq : 25 ≤ Δ ^ 2 := by nlinarith
    nlinarith
  exact hstep1.trans hstep2

/-- Induction-step `β`-ratio bound: `(1 + 1 / (3 * Δ)) * (1 - 1 / (15 * Δ))⁻¹ < 1 + 1 / Δ`
for `Δ ≥ 5`. -/
theorem barvinok_step_beta_ratio_lt {Δ : ℝ} (hΔ : 5 ≤ Δ) :
    (1 + 1 / (3 * Δ)) * (1 - 1 / (15 * Δ))⁻¹ < 1 + 1 / Δ := by
  have hden : 0 < 1 - 1 / (15 * Δ) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  rw [← div_eq_mul_inv, div_lt_iff₀ hden]
  have hpos : (0 : ℝ) < 15 * Δ ^ 2 := by positivity
  rw [← mul_lt_mul_iff_left₀ hpos]
  have hL : (1 + 1 / (3 * Δ)) * (15 * Δ ^ 2) = 15 * Δ ^ 2 + 5 * Δ := by field_simp; ring
  have hR : ((1 + 1 / Δ) * (1 - 1 / (15 * Δ))) * (15 * Δ ^ 2) =
      15 * Δ ^ 2 + 14 * Δ - 1 := by field_simp; ring
  rw [hL, hR]
  linarith

/-- Exponential cap `(1 + 1 / (Δ : ℝ)) ^ Δ ≤ 3` for every `Δ : ℕ`. -/
theorem barvinok_beta_pow_le_three (Δ : ℕ) :
    (1 + 1 / (Δ : ℝ)) ^ Δ ≤ 3 := by
  rw [one_div]
  exact Real.one_add_inv_pow_le_exp.trans (by linarith [Real.exp_one_lt_d9])

end NumericalBounds

end Papers.arxiv_2507_10329
