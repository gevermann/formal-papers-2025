module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2502_06765.Defs
public import Papers.arxiv_2502_06765.Occupancy
public import Papers.arxiv_2502_06765.Regression
public import Papers.arxiv_2502_06765.TighterBounds

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.RatLemmas

/-!
# Piecewise Constant Regression: Capacity and Distribution-Free Lower Bounds

Formalization of Section 4.1 (`sec:piecewise_constant`) and Appendix B.1–B.2 of
`main.tex` and `supp.tex` (`arXiv:2502.06765`):

- **Model class (`sec:piecewise_constant`, `main.tex:379-382`)**: `piecewiseConstClass X m`,
  consisting of measurable functions `f : X → ℝ` whose range has `encard ≤ m`, together with its
  monotonicity, nonemptiness, and measurable-partition characterization.
- **Exact measurability of empirical class risks**:
  `measurable_empiricalClassRisk_piecewiseConstClass` and
  `measurable_truncEmpiricalClassRisk_piecewiseConstClass`, proved without external measurability
  hypotheses by factoring over finite sample colorings and countable rational values.
- **Interpolation capacity (`main.tex:385-387`)**: `interpolationCapacity_piecewiseConstClass_ge`
  and `posInterpolationCapacity_piecewiseConstClass_ge` under a nonatomic covariate marginal `P_X`.
- **Piecewise constant lower bound**:
  `pwcLowerBound`, `dfLowerBound_pwcLowerBound`, and almost-sure positivity
  `ae_pos_pwcLowerBound_of_noAtoms` (`main.tex:405-406`) under a nonatomic response marginal `P_Y`.
- **Occupancy-extension lower bound**:
  `pwcExtLowerBound` and `dfLowerBound_pwcExtLowerBound`.
- **Truncated-loss occupancy-extension lower bound**:
  `pwcExtTruncLowerBound` and `dfLowerBound_pwcExtTruncLowerBound`.

## Main declarations

- `Papers.arxiv_2502_06765.piecewiseConstClass`
- `Papers.arxiv_2502_06765.mem_piecewiseConstClass_iff_partition`
- `Papers.arxiv_2502_06765.measurable_empiricalClassRisk_piecewiseConstClass`
- `Papers.arxiv_2502_06765.measurable_truncEmpiricalClassRisk_piecewiseConstClass`
- `Papers.arxiv_2502_06765.interpolationCapacity_piecewiseConstClass_ge`
- `Papers.arxiv_2502_06765.posInterpolationCapacity_piecewiseConstClass_ge`
- `Papers.arxiv_2502_06765.pwcLowerBound`,
  `Papers.arxiv_2502_06765.dfLowerBound_pwcLowerBound`,
  `Papers.arxiv_2502_06765.ae_pos_pwcLowerBound_of_noAtoms`
- `Papers.arxiv_2502_06765.pwcExtLowerBound`,
  `Papers.arxiv_2502_06765.dfLowerBound_pwcExtLowerBound`
- `Papers.arxiv_2502_06765.pwcExtTruncLowerBound`,
  `Papers.arxiv_2502_06765.dfLowerBound_pwcExtTruncLowerBound`

## Source correspondence

Formalizes `main.tex` (Section `sec:piecewise_constant`,
lines 377–407) and `supp.tex` (Section 2, lines 132–286).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06765

/-! ### 1. Model Class of Piecewise Constant Functions (`main.tex:379-382`) -/

section ModelClass

/-- The model class `\mathcal{F}_{\mathrm{pwc}}^{(m)}` of measurable piecewise constant functions
`f : X → ℝ` taking at most `m` distinct values (`(Set.range f).encard ≤ m`). -/
def piecewiseConstClass (X : Type*) [MeasurableSpace X] (m : ℕ) : Set (X → ℝ) :=
  {f : X → ℝ | Measurable f ∧ (Set.range f).encard ≤ m}

/-- Definitional unfolding of `piecewiseConstClass`. -/
theorem piecewiseConstClass_def (X : Type*) [MeasurableSpace X] (m : ℕ) :
    piecewiseConstClass X m = {f : X → ℝ | Measurable f ∧ (Set.range f).encard ≤ m} := by rfl

/-- Membership characterization for `piecewiseConstClass`. -/
@[simp]
theorem mem_piecewiseConstClass_iff {X : Type*} [MeasurableSpace X] {m : ℕ} {f : X → ℝ} :
    f ∈ piecewiseConstClass X m ↔ Measurable f ∧ (Set.range f).encard ≤ m := by rfl

/-- Monotonicity of `piecewiseConstClass` in the number of pieces `m`. -/
theorem piecewiseConstClass_mono (X : Type*) [MeasurableSpace X] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    piecewiseConstClass X m₁ ⊆ piecewiseConstClass X m₂ := by
  intro f hf
  refine ⟨hf.1, hf.2.trans ?_⟩
  exact_mod_cast h

/-- For `1 ≤ m`, `piecewiseConstClass X m` is nonempty (it contains constant functions). -/
theorem piecewiseConstClass_nonempty (X : Type*) [MeasurableSpace X] {m : ℕ} (hm : 1 ≤ m) :
    (piecewiseConstClass X m).Nonempty := by
  refine ⟨fun _ ↦ 0, measurable_const, ?_⟩
  have hsub : Set.range (fun _ : X ↦ (0 : ℝ)) ⊆ {0} := by
    rintro _ ⟨_, rfl⟩; exact Set.mem_singleton 0
  calc
    (Set.range (fun _ : X ↦ (0 : ℝ))).encard ≤ ({0} : Set ℝ).encard := Set.encard_le_encard hsub
    _ = 1 := Set.encard_singleton 0
    _ ≤ (m : ℕ∞) := by exact_mod_cast hm

private lemma measurable_of_finite_support_override {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {S : Set X} (hS : S.Finite) {f : X → ℝ} {c : ℝ}
    (hconst : ∀ x, x ∉ S → f x = c) : Measurable f := by
  intro A _
  have hsplit : f ⁻¹' A = (S ∩ f ⁻¹' A) ∪ (Sᶜ ∩ f ⁻¹' A) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hsplit]
  refine MeasurableSet.union (hS.inter_of_left _).measurableSet ?_
  by_cases hc : c ∈ A
  · have hcompl : Sᶜ ∩ f ⁻¹' A = Sᶜ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, and_iff_left_iff_imp]
      intro hx
      rw [hconst x hx]
      exact hc
    rw [hcompl]
    exact hS.measurableSet.compl
  · have hemp : Sᶜ ∩ f ⁻¹' A = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hx hfx
      rw [hconst x hx] at hfx
      exact hc hfx
    rw [hemp]
    exact MeasurableSet.empty

/-- Measurable-partition characterization: for `1 ≤ m`, a function `f : X → ℝ` belongs to
`piecewiseConstClass X m` iff it factors as `f x = y (idx x)` for some values `y : Fin m → ℝ`
and measurable partition index `idx : X → Fin m`. -/
theorem mem_piecewiseConstClass_iff_partition {X : Type*} [MeasurableSpace X] {m : ℕ}
    (hm : 1 ≤ m) {f : X → ℝ} :
    f ∈ piecewiseConstClass X m ↔
      ∃ (y : Fin m → ℝ) (idx : X → Fin m), Measurable idx ∧ ∀ x, f x = y (idx x) := by
  classical
  constructor
  · rintro ⟨hf_meas, hcard⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · refine ⟨fun _ ↦ 0, fun x ↦ isEmptyElim x, ?_, fun x ↦ isEmptyElim x⟩
      intro s _
      have hemp : (fun x : X ↦ (isEmptyElim x : Fin m)) ⁻¹' s = ∅ := Set.eq_empty_of_isEmpty _
      rw [hemp]
      exact MeasurableSet.empty
    · obtain ⟨x₀⟩ := hX
      have hfin : (Set.range f).Finite := Set.finite_of_encard_le_coe hcard
      let s : Finset ℝ := hfin.toFinset
      have hs_card : s.card ≤ m := by
        have h1 : (s.card : ℕ∞) = (Set.range f).encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard]
          simp [s]
        exact_mod_cast h1.le.trans hcard
      let e : s ≃ Fin s.card := s.equivFin
      let y : Fin m → ℝ := fun j ↦
        if hj : j.1 < s.card then (e.symm ⟨j.1, hj⟩).1 else f x₀
      let g : ℝ → Fin m := fun r ↦
        if hr : r ∈ s then ⟨(e ⟨r, hr⟩).1, lt_of_lt_of_le (e ⟨r, hr⟩).2 hs_card⟩ else ⟨0, hm⟩
      have hg_meas : Measurable g := by
        intro A _
        rw [← Set.biUnion_of_singleton A, Set.preimage_iUnion₂]
        refine MeasurableSet.biUnion (Set.toFinite A).countable fun j _ ↦ ?_
        have hsplit : g ⁻¹' {j} = ((s : Set ℝ) ∩ g ⁻¹' {j}) ∪ ((s : Set ℝ)ᶜ ∩ g ⁻¹' {j}) := by
          ext r
          by_cases hr : r ∈ s <;> simp [hr]
        rw [hsplit]
        refine MeasurableSet.union ((Set.toFinite (s : Set ℝ)).inter_of_left _).measurableSet ?_
        by_cases hj0 : j = ⟨0, hm⟩
        · have hc : (s : Set ℝ)ᶜ ∩ g ⁻¹' {j} = (s : Set ℝ)ᶜ := by
            ext r
            simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Set.mem_preimage,
              Set.mem_singleton_iff, and_iff_left_iff_imp]
            intro hr
            dsimp only [g]
            rw [dite_eq_right hr, hj0]
          rw [hc]
          exact s.measurableSet.compl
        · have he : (s : Set ℝ)ᶜ ∩ g ⁻¹' {j} = ∅ := by
            ext r
            simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hr
            dsimp only [g]
            rw [dite_eq_right hr]
            exact Ne.symm hj0
          rw [he]
          exact MeasurableSet.empty
      refine ⟨y, g ∘ f, hg_meas.comp hf_meas, fun x ↦ ?_⟩
      have hfx : f x ∈ s := hfin.mem_toFinset.mpr ⟨x, rfl⟩
      dsimp only [Function.comp_apply, g, y]
      rw [dite_eq_left hfx]
      have hlt : (e ⟨f x, hfx⟩).1 < s.card := (e ⟨f x, hfx⟩).2
      rw [dite_eq_left hlt]
      simp
  · rintro ⟨y, idx, hidx, hfx⟩
    have hf_eq : f = y ∘ idx := funext hfx
    refine ⟨by rw [hf_eq]; exact Measurable.of_discrete.comp hidx, ?_⟩
    have hsub : Set.range f ⊆ Set.range y := by
      rintro _ ⟨x, rfl⟩
      exact ⟨idx x, (hfx x).symm⟩
    calc
      (Set.range f).encard ≤ (Set.range y).encard := Set.encard_le_encard hsub
      _ = (y '' Set.univ).encard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin m)).encard := Set.encard_image_le y Set.univ
      _ = (m : ℕ∞) := by simp

end ModelClass

/-! ### 2. Exact Measurability of Empirical Class Risks on `piecewiseConstClass` -/

section MeasurableClassRisk

private def SampleCompat {X : Type*} {m n : ℕ} (D : Fin n → X × ℝ) (c : Fin n → Fin m) : Prop :=
  ∀ i j : Fin n, (D i).1 = (D j).1 → c i = c j

private lemma measurableSet_sampleCompat {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {m n : ℕ}
    (c : Fin n → Fin m) :
    MeasurableSet {D : Fin n → X × ℝ | SampleCompat D c} := by
  have hset : {D : Fin n → X × ℝ | SampleCompat D c} =
      ⋂ i : Fin n, ⋂ j : Fin n, {D : Fin n → X × ℝ | (D i).1 = (D j).1 → c i = c j} := by
    ext D
    simp [SampleCompat]
  rw [hset]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hcij : c i = c j
  · have huniv : {D : Fin n → X × ℝ | (D i).1 = (D j).1 → c i = c j} = Set.univ := by
      ext D; simp [hcij]
    rw [huniv]
    exact MeasurableSet.univ
  · have hcompl : {D : Fin n → X × ℝ | (D i).1 = (D j).1 → c i = c j} =
        ((fun D : Fin n → X × ℝ ↦ ((D i).1, (D j).1)) ⁻¹' Set.diagonal X)ᶜ := by
      ext D
      simp [Set.mem_diagonal_iff, hcij]
    rw [hcompl]
    have hpair : Measurable (fun D : Fin n → X × ℝ ↦ ((D i).1, (D j).1)) :=
      (measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_fst.comp (measurable_pi_apply j))
    exact (hpair isClosed_diagonal.measurableSet).compl

private lemma iInf_continuous_eq_rat {m : ℕ} {g : (Fin m → ℝ) → ℝ≥0∞} (hg : Continuous g) :
    (⨅ v : Fin m → ℝ, g v) = ⨅ q : Fin m → ℚ, g (fun j ↦ (q j : ℝ)) := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun q ↦ iInf_le g (fun j ↦ (q j : ℝ))
  · refine le_iInf fun v ↦ ?_
    let a : ℝ≥0∞ := ⨅ q : Fin m → ℚ, g (fun j ↦ (q j : ℝ))
    have hclosed : IsClosed {w : Fin m → ℝ | a ≤ g w} := isClosed_Ici.preimage hg
    have hrat : DenseRange (fun q : ℚ ↦ (q : ℝ)) := Rat.denseRange_cast
    have hdense : Dense (Set.range (fun q : Fin m → ℚ ↦ fun j : Fin m ↦ (q j : ℝ))) :=
      DenseRange.piMap (ι := Fin m) (fun _ ↦ hrat)
    have hsub : Set.range (fun q : Fin m → ℚ ↦ fun j : Fin m ↦ (q j : ℝ)) ⊆
        {w : Fin m → ℝ | a ≤ g w} := by
      rintro _ ⟨q, rfl⟩
      exact iInf_le (fun q' : Fin m → ℚ ↦ g (fun j ↦ (q' j : ℝ))) q
    have huniv : (Set.univ : Set (Fin m → ℝ)) ⊆ {w : Fin m → ℝ | a ≤ g w} := by
      rw [← hdense.closure_eq]
      exact hclosed.closure_subset_iff.mpr hsub
    exact huniv (Set.mem_univ v)

private lemma iInf_piecewiseConstClass_eq_coloring {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {n m : ℕ} (hm : 1 ≤ m) (φ : ℝ → ℝ → ℝ≥0∞)
    (D : Fin n → X × ℝ) :
    (⨅ f ∈ piecewiseConstClass X m, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (f (D i).1) (D i).2) =
      ⨅ c : Fin n → Fin m, ⨅ (_ : SampleCompat D c),
        ⨅ v : Fin m → ℝ, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (v (c i)) (D i).2 := by
  classical
  let evalF : (X → ℝ) → ℝ≥0∞ := fun g ↦ (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (g (D i).1) (D i).2
  let evalC : (Fin n → Fin m) → ℝ≥0∞ := fun c ↦
    ⨅ (_ : SampleCompat D c),
      ⨅ v : Fin m → ℝ, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (v (c i)) (D i).2
  change (⨅ f ∈ piecewiseConstClass X m, evalF f) = ⨅ c : Fin n → Fin m, evalC c
  refine le_antisymm ?_ ?_
  · refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun v ↦ ?_
    let f : X → ℝ := fun x ↦
      if h : ∃ i : Fin n, (D i).1 = x then v (c (Classical.choose h)) else v ⟨0, hm⟩
    have hf_eval : ∀ i : Fin n, f (D i).1 = v (c i) := fun i ↦ by
      have hex : ∃ j : Fin n, (D j).1 = (D i).1 := ⟨i, rfl⟩
      dsimp only [f]
      rw [dite_eq_left hex]
      exact congrArg v (hc (Classical.choose hex) i (Classical.choose_spec hex))
    have hf_meas : Measurable f :=
      measurable_of_finite_support_override (Set.finite_range fun i : Fin n ↦ (D i).1)
        fun x hx ↦ by
          have hno : ¬ ∃ i : Fin n, (D i).1 = x := hx
          dsimp only [f]
          rw [dite_eq_right hno]
    have hf_card : (Set.range f).encard ≤ m := by
      have hsub : Set.range f ⊆ Set.range v := by
        rintro _ ⟨x, rfl⟩
        dsimp only [f]
        split_ifs with hx
        · exact ⟨c (Classical.choose hx), rfl⟩
        · exact ⟨⟨0, hm⟩, rfl⟩
      calc
        (Set.range f).encard ≤ (Set.range v).encard := Set.encard_le_encard hsub
        _ = (v '' Set.univ).encard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin m)).encard := Set.encard_image_le v Set.univ
        _ = (m : ℕ∞) := by simp
    have hf_mem : f ∈ piecewiseConstClass X m := mem_piecewiseConstClass_iff.mpr ⟨hf_meas, hf_card⟩
    refine (biInf_le evalF hf_mem).trans_eq ?_
    dsimp only [evalF]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hf_eval i]
  · refine le_iInf₂ fun f hf ↦ ?_
    obtain ⟨y, idx, _, hfy⟩ := (mem_piecewiseConstClass_iff_partition hm).mp hf
    let c : Fin n → Fin m := fun i ↦ idx (D i).1
    have hc : SampleCompat D c := fun i j hij ↦ by simp [c, hij]
    refine (iInf_le evalC c).trans ?_
    dsimp only [evalC]
    refine (iInf_le _ hc).trans ?_
    refine (iInf_le (fun v : Fin m → ℝ ↦ (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (v (c i)) (D i).2)
      y).trans_eq ?_
    dsimp only [evalF]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hfy (D i).1]

private lemma measurable_iInf_piecewiseConstClass_aux {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {n m : ℕ}
    {φ : ℝ → ℝ → ℝ≥0∞} (hφ : Continuous (Function.uncurry φ)) :
    Measurable fun D : Fin n → X × ℝ ↦
      ⨅ f ∈ piecewiseConstClass X m, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (f (D i).1) (D i).2 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases isEmpty_or_nonempty X with hX | hX
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · intro s _
        exact Subsingleton.measurableSet
      · have : IsEmpty (Fin n → X × ℝ) := ⟨fun D ↦ hX.false (D ⟨0, hn⟩).1⟩
        intro s _
        exact Subsingleton.measurableSet
    · obtain ⟨x₀⟩ := hX
      have hemp : piecewiseConstClass X 0 = ∅ := by
        ext f
        simp only [mem_piecewiseConstClass_iff, Nat.cast_zero, nonpos_iff_eq_zero,
          Set.encard_eq_zero, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h0
        have hmem : f x₀ ∈ Set.range f := ⟨x₀, rfl⟩
        rw [h0] at hmem
        exact hmem
      have hconst : (fun D : Fin n → X × ℝ ↦
          ⨅ f ∈ piecewiseConstClass X 0, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (f (D i).1) (D i).2) =
          fun _ ↦ ⊤ := by
        ext D; simp [hemp]
      rw [hconst]
      exact measurable_const
  · have hrewrite : ∀ D : Fin n → X × ℝ,
        (⨅ f ∈ piecewiseConstClass X m, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (f (D i).1) (D i).2) =
        ⨅ c : Fin n → Fin m,
          if SampleCompat D c then
            ⨅ q : Fin m → ℚ, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (q (c i) : ℝ) (D i).2
          else ⊤ := by
      intro D
      rw [iInf_piecewiseConstClass_eq_coloring hm φ D]
      refine iInf_congr fun c ↦ ?_
      by_cases hc : SampleCompat D c
      · rw [iInf_pos hc, ite_eq_left hc]
        refine iInf_continuous_eq_rat ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using continuous_const
        · have hsum_cont : ∀ s : Finset (Fin n),
              Continuous fun v : Fin m → ℝ ↦ ∑ i ∈ s, φ (v (c i)) (D i).2 := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih =>
                simp_rw [Finset.sum_insert ha]
                exact (hφ.comp ((continuous_apply (c a)).prodMk continuous_const)).add ih
          exact (ENNReal.continuous_const_mul
            (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne'))).comp (hsum_cont Finset.univ)
      · rw [iInf_neg hc, ite_eq_right hc]
    simp_rw [hrewrite]
    refine Measurable.iInf fun c ↦ Measurable.ite (measurableSet_sampleCompat c) ?_ measurable_const
    refine Measurable.iInf fun q ↦ Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact hφ.measurable.comp
      (measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply i)))

/-- Exact measurability of `empiricalClassRisk (piecewiseConstClass X m) sqLoss` on any
second-countable Hausdorff Borel space `X` (in particular `EuclideanSpace ℝ (Fin d)`). -/
theorem measurable_empiricalClassRisk_piecewiseConstClass {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {n m : ℕ} :
    Measurable (empiricalClassRisk (n := n) (piecewiseConstClass X m) sqLoss) := by
  let φ : ℝ → ℝ → ℝ≥0∞ := fun u y ↦ ENNReal.ofReal ((u - y) ^ 2)
  have hφ : Continuous (Function.uncurry φ) :=
    ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).pow 2)
  have heq : empiricalClassRisk (n := n) (piecewiseConstClass X m) sqLoss =
      fun D ↦ ⨅ f ∈ piecewiseConstClass X m, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (f (D i).1) (D i).2 := by
    ext D
    simp only [empiricalClassRisk_def, empiricalRisk_def, sqLoss_def, φ]
  rw [heq]
  exact measurable_iInf_piecewiseConstClass_aux (X := X) (n := n) (m := m) (φ := φ) hφ

/-- Exact measurability of `truncEmpiricalClassRisk (piecewiseConstClass X m) sqLoss · B` on any
second-countable Hausdorff Borel space `X` (in particular `EuclideanSpace ℝ (Fin d)`). -/
theorem measurable_truncEmpiricalClassRisk_piecewiseConstClass {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {n m : ℕ} (B : ℝ) :
    Measurable (fun D : Fin n → X × ℝ ↦
      truncEmpiricalClassRisk (piecewiseConstClass X m) sqLoss D B) := by
  let φ : ℝ → ℝ → ℝ≥0∞ := fun u y ↦ ENNReal.ofReal (min ((u - y) ^ 2) B)
  have hφ : Continuous (Function.uncurry φ) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_fst.sub continuous_snd).pow 2).min continuous_const)
  have heq : (fun D : Fin n → X × ℝ ↦
        truncEmpiricalClassRisk (piecewiseConstClass X m) sqLoss D B) =
      fun D ↦ ⨅ f ∈ piecewiseConstClass X m, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, φ (f (D i).1) (D i).2 := by
    ext D
    simp only [truncEmpiricalClassRisk_def, truncEmpiricalRisk_def, sqLoss_def, φ]
  rw [heq]
  exact measurable_iInf_piecewiseConstClass_aux (X := X) (n := n) (m := m) (φ := φ) hφ

end MeasurableClassRisk

/-! ### 3. Interpolation Capacity of `piecewiseConstClass` (`main.tex:385-387`) -/

section Capacity

private lemma ae_injective_comp_of_noAtoms {Z α : Type*} [MeasurableSpace Z]
    [TopologicalSpace α] [SecondCountableTopology α] [T2Space α] [MeasurableSpace α]
    [BorelSpace α] {P : ProbabilityMeasure Z} {π : Z → α} (hπ : Measurable π)
    (hno : NullSingletonClass ((P : Measure Z).map π)) (n : ℕ) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)),
      Function.Injective (fun i : Fin n ↦ π (D i)) := by
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  let ν : Measure α := (P : Measure Z).map π
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  rw [ae_iff]
  have hbad : {D : Fin n → Z | ¬ Function.Injective (fun i : Fin n ↦ π (D i))} =
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {D : Fin n → Z | π (D i) = π (D j)} := by
    ext D
    simp [Function.Injective, and_comm]
  rw [hbad]
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_
  have hindep : iIndepFun (fun k (D : Fin n → Z) ↦ π (D k)) μ :=
    iIndepFun_pi fun _ ↦ hπ.aemeasurable
  have hind_ij : IndepFun (fun D : Fin n → Z ↦ π (D i)) (fun D : Fin n → Z ↦ π (D j)) μ :=
    hindep.indepFun hij
  have hmap_pair : μ.map (fun D : Fin n → Z ↦ (π (D i), π (D j))) = ν.prod ν := by
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map
      (hπ.comp (measurable_pi_apply i)).aemeasurable
      (hπ.comp (measurable_pi_apply j)).aemeasurable).mp hind_ij
    have hm : ∀ k : Fin n, Measure.map (π ∘ fun D : Fin n → Z ↦ D k) μ = ν := fun k ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ (P : Measure Z)) k
      dsimp only [ν]
      rw [← hmp.map_eq, Measure.map_map hπ (measurable_pi_apply k)]
    rw [hm i, hm j] at hprod
    exact hprod
  have hpair_meas : Measurable (fun D : Fin n → Z ↦ (π (D i), π (D j))) :=
    (hπ.comp (measurable_pi_apply i)).prodMk (hπ.comp (measurable_pi_apply j))
  have hdiag : MeasurableSet (Set.diagonal α) := isClosed_diagonal.measurableSet
  have hpre : {D : Fin n → Z | π (D i) = π (D j)} =
      (fun D : Fin n → Z ↦ (π (D i), π (D j))) ⁻¹' Set.diagonal α := by
    ext D; simp [Set.mem_diagonal_iff]
  rw [hpre, ← Measure.map_apply hpair_meas hdiag, hmap_pair, Measure.prod_apply hdiag]
  have hslice : ∀ a : α, ν (Prod.mk a ⁻¹' Set.diagonal α) = 0 := fun a ↦ by
    have hsing : Prod.mk a ⁻¹' Set.diagonal α = {a} := by
      ext b; simp [Set.mem_diagonal_iff, eq_comm]
    rw [hsing]
    exact hno.measure_singleton a
  simp_rw [hslice, lintegral_zero]

/-- **Interpolation capacity lower bound**: on any second-countable Hausdorff Borel space `X`,
when the covariate marginal `P_X` is nonatomic (`NullSingletonClass`),
`m ≤ interpolationCapacity (piecewiseConstClass X m) P sqLoss`. -/
theorem interpolationCapacity_piecewiseConstClass_ge {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (m : ℕ)
    (P : ProbabilityMeasure (X × ℝ))
    (hno : NullSingletonClass ((P : Measure (X × ℝ)).map Prod.fst)) :
    (m : ℕ∞) ≤ interpolationCapacity (piecewiseConstClass X m) P sqLoss := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact bot_le
  · rw [interpolationCapacity_def]
    refine le_iSup₂ (f := fun (n : ℕ)
      (_ : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ))),
        empiricalClassRisk (piecewiseConstClass X m) sqLoss D = 0) ↦ (n : ℕ∞)) m ?_
    filter_upwards [ae_injective_comp_of_noAtoms measurable_fst hno m] with D hD
    let f : X → ℝ := fun x ↦
      if h : ∃ i : Fin m, (D i).1 = x then (D (Classical.choose h)).2 else (D ⟨0, hm⟩).2
    have hf_eval : ∀ i : Fin m, f (D i).1 = (D i).2 := fun i ↦ by
      have hex : ∃ j : Fin m, (D j).1 = (D i).1 := ⟨i, rfl⟩
      dsimp only [f]
      rw [dite_eq_left hex]
      exact congrArg (fun j ↦ (D j).2) (hD (Classical.choose_spec hex))
    have hf_meas : Measurable f :=
      measurable_of_finite_support_override (Set.finite_range fun i : Fin m ↦ (D i).1)
        fun x hx ↦ by
          have hno' : ¬ ∃ i : Fin m, (D i).1 = x := hx
          dsimp only [f]
          rw [dite_eq_right hno']
    have hf_card : (Set.range f).encard ≤ m := by
      have hsub : Set.range f ⊆ Set.range fun i : Fin m ↦ (D i).2 := by
        rintro _ ⟨x, rfl⟩
        dsimp only [f]
        split_ifs with hx
        · exact ⟨Classical.choose hx, rfl⟩
        · exact ⟨⟨0, hm⟩, rfl⟩
      calc
        (Set.range f).encard ≤ (Set.range fun i : Fin m ↦ (D i).2).encard :=
          Set.encard_le_encard hsub
        _ = ((fun i : Fin m ↦ (D i).2) '' Set.univ).encard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin m)).encard := Set.encard_image_le _ Set.univ
        _ = (m : ℕ∞) := by simp
    have hf_mem : f ∈ piecewiseConstClass X m := mem_piecewiseConstClass_iff.mpr ⟨hf_meas, hf_card⟩
    have hrisk0 : empiricalRisk sqLoss D f = 0 := by
      rw [empiricalRisk_def]
      have hsum0 : ∑ i : Fin m, ENNReal.ofReal (sqLoss f (D i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [sqLoss_def, hf_eval i]
      rw [hsum0, mul_zero]
    exact le_antisymm ((empiricalClassRisk_le hf_mem).trans_eq hrisk0) bot_le

/-- **Positive-probability interpolation capacity lower bound**: on any second-countable Hausdorff
Borel space `X`, when `P_X` is nonatomic (`NullSingletonClass`),
`m ≤ posInterpolationCapacity (piecewiseConstClass X m) P sqLoss`. -/
theorem posInterpolationCapacity_piecewiseConstClass_ge {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (m : ℕ)
    (P : ProbabilityMeasure (X × ℝ))
    (hno : NullSingletonClass ((P : Measure (X × ℝ)).map Prod.fst)) :
    (m : ℕ∞) ≤ posInterpolationCapacity (piecewiseConstClass X m) P sqLoss :=
  (interpolationCapacity_piecewiseConstClass_ge m P hno).trans
    (interpolationCapacity_le_posInterpolationCapacity _ _ _)

end Capacity

/-! ### 4. Piecewise Constant Lower Bounds (`thm:piecewise_constant_example`,
`thm:piecewise_constant_example_extension`,
`thm:piecewise_constant_example_extension_trunc_loss`) -/

section LowerBounds

private lemma observed_restriction_mem_piecewiseConstClass {X : Type*} [MeasurableSpace X]
    {m n k : ℕ} (hn : 1 ≤ n) (y : Fin m → ℝ) {idx : X → Fin m} (hidx : Measurable idx)
    (D : Fin n → X × ℝ) (hcard : uniqueCount (fun i : Fin n ↦ idx (D i).1) ≤ k) :
    ∃ fHat ∈ piecewiseConstClass X k, ∀ i : Fin n, fHat (D i).1 = y (idx (D i).1) := by
  classical
  let J : Fin n → Fin m := fun i ↦ idx (D i).1
  let I : Finset (Fin m) := Finset.univ.image J
  let j₀ : Fin m := J ⟨0, hn⟩
  have hj₀ : j₀ ∈ I := Finset.mem_image_of_mem J (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  let fHat : X → ℝ := fun x ↦ if idx x ∈ I then y (idx x) else y j₀
  refine ⟨fHat, mem_piecewiseConstClass_iff.mpr ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · exact (Measurable.of_discrete (f := fun j : Fin m ↦ if j ∈ I then y j else y j₀)).comp hidx
  · have hsub : Set.range fHat ⊆ ((I.image y : Finset ℝ) : Set ℝ) := by
      rintro _ ⟨x, rfl⟩
      dsimp only [fHat]
      split_ifs with hx
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem y hx)
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem y hj₀)
    calc
      (Set.range fHat).encard ≤ ((I.image y : Finset ℝ) : Set ℝ).encard :=
        Set.encard_le_encard hsub
      _ = ((I.image y).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard (I.image y)
      _ ≤ (I.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
      _ = (uniqueCount J : ℕ∞) := by rw [uniqueCount_def]
      _ ≤ (k : ℕ∞) := by exact_mod_cast hcard
  · have hi : idx (D i).1 ∈ I := Finset.mem_image_of_mem J (Finset.mem_univ i)
    dsimp only [fHat]
    rw [ite_eq_left hi]

private lemma measure_le_of_forall_add_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ℝ≥0∞} (hL : Measurable L) {r c : ℝ≥0∞}
    (hadd : ∀ ε : ℝ, 0 < ε → c ≤ μ {ω | L ω ≤ r + ENNReal.ofReal ε}) :
    c ≤ μ {ω | L ω ≤ r} := by
  let S : ℕ → Set Ω := fun k ↦ {ω | L ω ≤ r + ENNReal.ofReal (1 / ((k : ℝ) + 1))}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ hL measurableSet_Iic
  have hS_anti : Antitone S := by
    intro k₁ k₂ hk ω hω
    dsimp only [S, Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  have hS_inter : (⋂ k : ℕ, S k) = {ω | L ω ≤ r} := by
    ext ω
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hall
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hδ : (0 : ℝ) < δ)
      refine (hall k).trans (add_le_add le_rfl ?_)
      simpa [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hk.le
    · intro hω k
      exact hω.trans le_self_add
  have htend := tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti
    ⟨0, measure_ne_top μ (S 0)⟩
  rw [hS_inter] at htend
  exact ge_of_tendsto' htend fun k ↦
    hadd (1 / ((k : ℝ) + 1)) (div_pos zero_lt_one (by exact_mod_cast Nat.succ_pos k))

private lemma measure_ge_ofReal_one_sub_of_compl_subset_union {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A E₁ E₂ : Set Ω} (hA : MeasurableSet A)
    {α α₀ α₁ : ℝ} (hα : 0 ≤ α) (hα0 : 0 ≤ α₀) (hα1 : 0 ≤ α₁) (hsum : α₀ + α₁ = α)
    (hE₁ : μ E₁ ≤ ENNReal.ofReal α₁) (hE₂ : μ E₂ ≤ ENNReal.ofReal α₀) (hsub : Aᶜ ⊆ E₁ ∪ E₂) :
    ENNReal.ofReal (1 - α) ≤ μ A := by
  have hcompl_le : μ Aᶜ ≤ ENNReal.ofReal α := by
    calc
      μ Aᶜ ≤ μ (E₁ ∪ E₂) := measure_mono hsub
      _ ≤ μ E₁ + μ E₂ := measure_union_le E₁ E₂
      _ ≤ ENNReal.ofReal α₁ + ENNReal.ofReal α₀ := add_le_add hE₁ hE₂
      _ = ENNReal.ofReal (α₁ + α₀) := (ENNReal.ofReal_add hα1 hα0).symm
      _ = ENNReal.ofReal α := by rw [add_comm, hsum]
  have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal α = ENNReal.ofReal (1 - α) := by
    rw [ENNReal.ofReal_sub 1 hα, ENNReal.ofReal_one]
  calc
    ENNReal.ofReal (1 - α) = 1 - ENNReal.ofReal α := h1sub.symm
    _ ≤ 1 - μ Aᶜ := tsub_le_tsub_left hcompl_le 1
    _ = μ A := by
        rw [prob_compl_eq_one_sub hA, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

private lemma measure_prob_uniqueCount_compl_le {X : Type*} [MeasurableSpace X] {m n k : ℕ}
    (P : ProbabilityMeasure (X × ℝ)) {idx : X → Fin m} (hidx : Measurable idx) {α₀ : ℝ}
    (hocc : ∀ P_idx : ProbabilityMeasure (Fin m),
      1 - α₀ ≤ (Measure.pi fun _ : Fin n ↦ (P_idx : Measure (Fin m))).real
        {J | uniqueCount J ≤ k}) :
    (Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ)))
      {D | uniqueCount (fun i : Fin n ↦ idx (D i).1) ≤ k}ᶜ ≤ ENNReal.ofReal α₀ := by
  let μ : Measure (Fin n → X × ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ))
  let π : X × ℝ → Fin m := fun z ↦ idx z.1
  have hπ : Measurable π := hidx.comp measurable_fst
  let P_idx : ProbabilityMeasure (Fin m) :=
    ⟨(P : Measure (X × ℝ)).map π,
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance⟩
  have hpi : Measure.pi (fun _ : Fin n ↦ (P_idx : Measure (Fin m))) =
      μ.map (fun D i ↦ idx (D i).1) := by
    symm
    exact Measure.pi_map_pi fun _ ↦ hπ.aemeasurable
  have hmap_meas : Measurable (fun D : Fin n → X × ℝ ↦ fun i : Fin n ↦ idx (D i).1) :=
    measurable_pi_iff.mpr fun i ↦ hπ.comp (measurable_pi_apply i)
  have hbound := hocc P_idx
  rw [hpi, map_measureReal_apply hmap_meas MeasurableSet.of_discrete] at hbound
  change 1 - α₀ ≤ μ.real {D : Fin n → X × ℝ | uniqueCount (fun i ↦ idx (D i).1) ≤ k} at hbound
  have hmeas_good : MeasurableSet {D : Fin n → X × ℝ | uniqueCount (fun i ↦ idx (D i).1) ≤ k} :=
    hmap_meas (t := {J : Fin n → Fin m | uniqueCount J ≤ k}) MeasurableSet.of_discrete
  have hcompl_real : μ.real {D : Fin n → X × ℝ | uniqueCount (fun i ↦ idx (D i).1) ≤ k}ᶜ ≤ α₀ := by
    rw [measureReal_compl hmeas_good, probReal_univ]
    linarith
  calc
    μ {D : Fin n → X × ℝ | uniqueCount (fun i ↦ idx (D i).1) ≤ k}ᶜ
        = ENNReal.ofReal
            (μ.real {D : Fin n → X × ℝ | uniqueCount (fun i ↦ idx (D i).1) ≤ k}ᶜ) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal α₀ := ENNReal.ofReal_le_ofReal hcompl_real

private lemma measure_markov_empiricalRisk_le {X : Type*} [MeasurableSpace X] {n : ℕ}
    (hn : 1 ≤ n) (P : ProbabilityMeasure (X × ℝ)) {f : X → ℝ} (hf : Measurable f)
    (hfin : modelRisk P sqLoss f ≠ ⊤) {α₁ : ℝ} (hα1 : 0 < α₁) :
    (Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ)))
      {D | modelRisk P sqLoss f < ENNReal.ofReal α₁ * empiricalRisk sqLoss D f} ≤
      ENNReal.ofReal α₁ := by
  let μ : Measure (Fin n → X × ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ))
  have hf_emp_meas : Measurable (fun D : Fin n → X × ℝ ↦ empiricalRisk sqLoss D f) :=
    measurable_empiricalRisk (measurable_sqLoss hf)
  rcases eq_or_ne (modelRisk P sqLoss f) 0 with h0 | hpos
  · have hint0 : ∫⁻ D, empiricalRisk sqLoss D f ∂μ = 0 := by
      rw [lintegral_empiricalRisk hn P (measurable_sqLoss hf), h0]
    have hae0 : ∀ᵐ D ∂μ, empiricalRisk sqLoss D f = 0 :=
      (lintegral_eq_zero_iff hf_emp_meas).mp hint0
    have hae_not : ∀ᵐ D ∂μ, ¬ modelRisk P sqLoss f <
        ENNReal.ofReal α₁ * empiricalRisk sqLoss D f := by
      filter_upwards [hae0] with D hD
      simp [hD, h0]
    have hnull : μ {D | modelRisk P sqLoss f < ENNReal.ofReal α₁ * empiricalRisk sqLoss D f} = 0 :=
      by simpa [not_not] using ae_iff.mp hae_not
    rw [hnull]; exact bot_le
  · have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hf_emp_meas.aemeasurable
      (modelRisk P sqLoss f / ENNReal.ofReal α₁)
    have hsub : {D : Fin n → X × ℝ | modelRisk P sqLoss f <
        ENNReal.ofReal α₁ * empiricalRisk sqLoss D f} ⊆
        {D : Fin n → X × ℝ |
          modelRisk P sqLoss f / ENNReal.ofReal α₁ ≤ empiricalRisk sqLoss D f} := by
      intro D hD
      simp only [Set.mem_ofPred_eq] at hD ⊢
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hα1).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hD.le
    have hmul_le : (modelRisk P sqLoss f / ENNReal.ofReal α₁) *
        μ {D | modelRisk P sqLoss f < ENNReal.ofReal α₁ * empiricalRisk sqLoss D f} ≤
        modelRisk P sqLoss f := by
      calc
        (modelRisk P sqLoss f / ENNReal.ofReal α₁) *
            μ {D | modelRisk P sqLoss f < ENNReal.ofReal α₁ * empiricalRisk sqLoss D f}
            ≤ (modelRisk P sqLoss f / ENNReal.ofReal α₁) *
                μ {D | modelRisk P sqLoss f / ENNReal.ofReal α₁ ≤
                  empiricalRisk sqLoss D f} := by gcongr
        _ ≤ ∫⁻ D, empiricalRisk sqLoss D f ∂μ := hmarkov
        _ = modelRisk P sqLoss f := lintegral_empiricalRisk hn P (measurable_sqLoss hf)
    have hdiv_pos : modelRisk P sqLoss f / ENNReal.ofReal α₁ ≠ 0 := by
      rw [ENNReal.div_eq_inv_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hpos
    have hdiv_top : modelRisk P sqLoss f / ENNReal.ofReal α₁ ≠ ⊤ :=
      ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.mpr hα1).ne'
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hdiv_pos) (Or.inl hdiv_top)] at hmul_le
    have hsimp : modelRisk P sqLoss f / (modelRisk P sqLoss f / ENNReal.ofReal α₁) =
        ENNReal.ofReal α₁ := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
          (Or.inl (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hα1).ne')),
        inv_inv, mul_assoc, ENNReal.inv_mul_cancel hpos hfin, mul_one]
    rwa [hsimp] at hmul_le

private lemma dfLowerBound_pwc_of_prob_uniqueCount {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {n m k : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {α α₀ α₁ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα0 : 0 < α₀)
    (hα1 : 0 < α₁) (hsum : α₀ + α₁ = α)
    (hocc : ∀ P_idx : ProbabilityMeasure (Fin m),
      1 - α₀ ≤ (Measure.pi fun _ : Fin n ↦ (P_idx : Measure (Fin m))).real
        {J | uniqueCount J ≤ k}) :
    DFLowerBound (piecewiseConstClass X m) sqLoss α n
      (fun D ↦ ENNReal.ofReal α₁ * empiricalClassRisk (piecewiseConstClass X k) sqLoss D) := by
  let L : (Fin n → X × ℝ) → ℝ≥0∞ :=
    fun D ↦ ENNReal.ofReal α₁ * empiricalClassRisk (piecewiseConstClass X k) sqLoss D
  have hL_meas : Measurable L :=
    (measurable_empiricalClassRisk_piecewiseConstClass (X := X) (n := n) (m := k)).const_mul _
  refine ⟨hL_meas, fun P ↦ ?_⟩
  let μ : Measure (Fin n → X × ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ))
  rcases eq_or_ne (modelClassRisk (piecewiseConstClass X m) P sqLoss) ⊤ with htop | hne_top
  · have huniv : {D : Fin n → X × ℝ | L D ≤ modelClassRisk (piecewiseConstClass X m) P sqLoss} =
        Set.univ := by ext D; simp [htop]
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith [hα.1])
  · refine measure_le_of_forall_add_ofReal hL_meas fun ε hε ↦ ?_
    have hlt : modelClassRisk (piecewiseConstClass X m) P sqLoss <
        modelClassRisk (piecewiseConstClass X m) P sqLoss + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hne_top (ENNReal.ofReal_pos.mpr hε).ne'
    rw [modelClassRisk_def, iInf_lt_iff] at hlt
    obtain ⟨f, hf⟩ := hlt
    rw [iInf_lt_iff] at hf
    obtain ⟨hfF, hf_lt⟩ := hf
    have hfin_f : modelRisk P sqLoss f ≠ ⊤ := ne_top_of_lt hf_lt
    obtain ⟨y, idx, hidx, hfy⟩ := (mem_piecewiseConstClass_iff_partition hm).mp hfF
    let E₁ : Set (Fin n → X × ℝ) :=
      {D | modelRisk P sqLoss f < ENNReal.ofReal α₁ * empiricalRisk sqLoss D f}
    let E₂ : Set (Fin n → X × ℝ) :=
      {D | uniqueCount (fun i : Fin n ↦ idx (D i).1) ≤ k}ᶜ
    refine measure_ge_ofReal_one_sub_of_compl_subset_union (hL_meas measurableSet_Iic)
      hα.1.le hα0.le hα1.le hsum
      (measure_markov_empiricalRisk_le hn P hfF.1 hfin_f hα1)
      (measure_prob_uniqueCount_compl_le P hidx hocc) ?_
    intro D hD
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : ENNReal.ofReal α₁ * empiricalRisk sqLoss D f ≤ modelRisk P sqLoss f :=
      not_lt.mp hnot.1
    have h2 : uniqueCount (fun i : Fin n ↦ idx (D i).1) ≤ k := by simpa [E₂] using hnot.2
    obtain ⟨fHat, hfHat_mem, hfHat_eq⟩ :=
      observed_restriction_mem_piecewiseConstClass hn y hidx D h2
    have hrisk_eq : empiricalRisk sqLoss D fHat = empiricalRisk sqLoss D f := by
      rw [empiricalRisk_def, empiricalRisk_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sqLoss_def, sqLoss_def, hfHat_eq i, hfy (D i).1]
    have hL_le : L D ≤ modelRisk P sqLoss f := by
      calc
        L D = ENNReal.ofReal α₁ * empiricalClassRisk (piecewiseConstClass X k) sqLoss D := rfl
        _ ≤ ENNReal.ofReal α₁ * empiricalRisk sqLoss D fHat := by
              gcongr; exact empiricalClassRisk_le hfHat_mem
        _ = ENNReal.ofReal α₁ * empiricalRisk sqLoss D f := by rw [hrisk_eq]
        _ ≤ modelRisk P sqLoss f := h1
    exact hD (hL_le.trans hf_lt.le)

/-- The piecewise constant lower bound
`ENNReal.ofReal α₁ * empiricalClassRisk (piecewiseConstClass X (n - 1)) sqLoss D`. -/
def pwcLowerBound {X : Type*} [MeasurableSpace X] {n : ℕ} (α₁ : ℝ) (D : Fin n → X × ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal α₁ * empiricalClassRisk (piecewiseConstClass X (n - 1)) sqLoss D

/-- Definitional unfolding of `pwcLowerBound`. -/
theorem pwcLowerBound_def {X : Type*} [MeasurableSpace X] {n : ℕ} (α₁ : ℝ)
    (D : Fin n → X × ℝ) :
    pwcLowerBound α₁ D =
      ENNReal.ofReal α₁ * empiricalClassRisk (piecewiseConstClass X (n - 1)) sqLoss D := by rfl

/-- **Piecewise constant lower bound**: for any second-countable Hausdorff Borel space `X`,
`α ∈ (0, 1)`, `α₀, α₁ > 0` with `α₀ + α₁ = α`, `n ≥ 1`, `m ≥ 1`, and
`m ≤ n(n - 1) / (2 log(1 / α₀))`, `pwcLowerBound α₁` is a valid distribution-free `1 - α` lower
bound on `modelClassRisk (piecewiseConstClass X m) P sqLoss`. -/
theorem dfLowerBound_pwcLowerBound {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {α α₀ α₁ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα0 : 0 < α₀) (hα1 : 0 < α₁) (hsum : α₀ + α₁ = α) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hm_le : (m : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * Real.log (1 / α₀))) :
    DFLowerBound (piecewiseConstClass X m) sqLoss α n (pwcLowerBound α₁) := by
  have hα0_lt1 : α₀ < 1 := by linarith [hα.2]
  have hlog_pos : 0 < Real.log (1 / α₀) := Real.log_pos ((one_lt_div hα0).mpr hα0_lt1)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp_le : Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) ≤ α₀ := by
    have hmul : (m : ℝ) * (2 * Real.log (1 / α₀)) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
      (le_div_iff₀ (by positivity)).mp hm_le
    have hdiv : Real.log (1 / α₀) ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hneg : -((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ))) ≤ Real.log α₀ := by
      rw [one_div, Real.log_inv] at hdiv
      linarith
    calc
      Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) ≤ Real.exp (Real.log α₀) :=
        Real.exp_le_exp.mpr hneg
      _ = α₀ := Real.exp_log hα0
  exact dfLowerBound_pwc_of_prob_uniqueCount (k := n - 1) hn hm hα hα0 hα1 hsum fun P_idx ↦
    (by linarith : 1 - α₀ ≤ 1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ))))).trans
      (prob_uniqueCount_le_sub_one P_idx)

private lemma empiricalClassRisk_piecewiseConstClass_pos_of_injective_snd {X : Type*}
    [MeasurableSpace X] {n k : ℕ} (hn : 2 ≤ n) (hkn : k < n) {D : Fin n → X × ℝ}
    (hinj : Function.Injective (fun i : Fin n ↦ (D i).2)) :
    0 < empiricalClassRisk (piecewiseConstClass X k) sqLoss D := by
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro heq
    have hval := congrArg Fin.val heq
    simp at hval
  let δ : ℝ := pairs.inf' hpairs_ne fun p ↦ ((D p.1).2 - (D p.2).2) ^ 2
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne (hinj h))
  have hlb_pos : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (δ / 2) :=
    ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
      (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)).ne'
  refine hlb_pos.trans_le (le_empiricalClassRisk_iff.mpr fun f hf ↦ ?_)
  have hcoll : ∃ i j : Fin n, i ≠ j ∧ f (D i).1 = f (D j).1 := by
    by_contra hno
    push Not at hno
    have hginj : Function.Injective (fun i : Fin n ↦ f (D i).1) := fun i j hij ↦ by
      by_contra hne
      exact hno i j hne hij
    have hsub : Set.range (fun i : Fin n ↦ f (D i).1) ⊆ Set.range f := by
      rintro _ ⟨i, rfl⟩; exact ⟨(D i).1, rfl⟩
    have hcard_n : (Set.range (fun i : Fin n ↦ f (D i).1)).encard = (n : ℕ∞) := by
      rw [← Set.image_univ, hginj.injOn.encard_image]
      simp
    have hle : (n : ℕ∞) ≤ (k : ℕ∞) := by
      calc
        (n : ℕ∞) = (Set.range (fun i : Fin n ↦ f (D i).1)).encard := hcard_n.symm
        _ ≤ (Set.range f).encard := Set.encard_le_encard hsub
        _ ≤ (k : ℕ∞) := hf.2
    have : n ≤ k := by exact_mod_cast hle
    omega
  obtain ⟨i, j, hij, hfeq⟩ := hcoll
  have hpair_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hδ_le : δ ≤ ((D i).2 - (D j).2) ^ 2 := Finset.inf'_le _ hpair_mem
  have hquad : δ / 2 ≤ (f (D i).1 - (D i).2) ^ 2 + (f (D j).1 - (D j).2) ^ 2 := by
    have hcs : ((D i).2 - (D j).2) ^ 2 ≤
        2 * (f (D i).1 - (D i).2) ^ 2 + 2 * (f (D j).1 - (D j).2) ^ 2 := by
      rw [← hfeq]
      nlinarith [sq_nonneg ((f (D i).1 - (D i).2) + (f (D i).1 - (D j).2))]
    linarith
  rw [empiricalRisk_def]
  gcongr
  calc
    ENNReal.ofReal (δ / 2)
        ≤ ENNReal.ofReal ((f (D i).1 - (D i).2) ^ 2 + (f (D j).1 - (D j).2) ^ 2) :=
          ENNReal.ofReal_le_ofReal hquad
    _ = ENNReal.ofReal (sqLoss f (D i)) + ENNReal.ofReal (sqLoss f (D j)) := by
          rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), sqLoss_def, sqLoss_def]
    _ = ∑ t ∈ ({i, j} : Finset (Fin n)), ENNReal.ofReal (sqLoss f (D t)) := by
          rw [Finset.sum_pair hij]
    _ ≤ ∑ t : Fin n, ENNReal.ofReal (sqLoss f (D t)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le

/-- **Almost-sure nontriviality of `pwcLowerBound`**: if `0 < α₁`, `2 ≤ n`, and the response
marginal `P_Y` is nonatomic (`NullSingletonClass`), then `pwcLowerBound α₁ D > 0` almost surely
under `P^n`. -/
theorem ae_pos_pwcLowerBound_of_noAtoms {X : Type*} [MeasurableSpace X] {n : ℕ} (hn : 2 ≤ n)
    {α₁ : ℝ} (hα1 : 0 < α₁) (P : ProbabilityMeasure (X × ℝ))
    (hno : NullSingletonClass ((P : Measure (X × ℝ)).map Prod.snd)) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ))), 0 < pwcLowerBound α₁ D := by
  filter_upwards [ae_injective_comp_of_noAtoms measurable_snd hno n] with D hD
  rw [pwcLowerBound_def]
  have hpos := empiricalClassRisk_piecewiseConstClass_pos_of_injective_snd hn
    (Nat.sub_lt (by omega) zero_lt_one) hD
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hα1).ne' hpos.ne'

/-- The occupancy-extension piecewise constant lower bound
`ENNReal.ofReal α₁ * empiricalClassRisk (piecewiseConstClass X (n - r)) sqLoss D` where
`r = occupancyExtensionRadius n m α₀`. -/
def pwcExtLowerBound {X : Type*} [MeasurableSpace X] {n : ℕ} (m : ℕ) (α₀ α₁ : ℝ)
    (D : Fin n → X × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal α₁ *
    empiricalClassRisk (piecewiseConstClass X (n - occupancyExtensionRadius n m α₀)) sqLoss D

/-- Definitional unfolding of `pwcExtLowerBound`. -/
theorem pwcExtLowerBound_def {X : Type*} [MeasurableSpace X] {n : ℕ} (m : ℕ) (α₀ α₁ : ℝ)
    (D : Fin n → X × ℝ) :
    pwcExtLowerBound m α₀ α₁ D =
      ENNReal.ofReal α₁ *
        empiricalClassRisk (piecewiseConstClass X (n - occupancyExtensionRadius n m α₀)) sqLoss
          D := by rfl

/-- **Occupancy-extension piecewise constant lower bound**: for any second-countable Hausdorff
Borel space `X`, `α ∈ (0, 1)`, `α₀, α₁ > 0` with `α₀ + α₁ = α`, `n ≥ 1`, and `m ≥ 1`,
`pwcExtLowerBound m α₀ α₁` is a valid distribution-free `1 - α` lower bound on
`modelClassRisk (piecewiseConstClass X m) P sqLoss`. -/
theorem dfLowerBound_pwcExtLowerBound {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {α α₀ α₁ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα0 : 0 < α₀) (hα1 : 0 < α₁) (hsum : α₀ + α₁ = α) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    DFLowerBound (piecewiseConstClass X m) sqLoss α n (pwcExtLowerBound m α₀ α₁) := by
  have hα0_mem : α₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, by linarith [hα.2]⟩
  exact dfLowerBound_pwc_of_prob_uniqueCount (k := n - occupancyExtensionRadius n m α₀)
    hn hm hα hα0 hα1 hsum fun P_idx ↦ prob_uniqueCount_le_sub_radius P_idx hα0_mem

/-- The truncated-loss occupancy-extension piecewise constant lower bound
`ermTruncLowerBound (piecewiseConstClass X (n - occupancyExtensionRadius n m α₀)) sqLoss α₁ B`. -/
def pwcExtTruncLowerBound {X : Type*} [MeasurableSpace X] {n : ℕ} (m : ℕ) (α₀ α₁ B : ℝ)
    (D : Fin n → X × ℝ) : ℝ≥0∞ :=
  ermTruncLowerBound (piecewiseConstClass X (n - occupancyExtensionRadius n m α₀)) sqLoss α₁ B D

/-- Definitional unfolding of `pwcExtTruncLowerBound`. -/
theorem pwcExtTruncLowerBound_def {X : Type*} [MeasurableSpace X] {n : ℕ} (m : ℕ) (α₀ α₁ B : ℝ)
    (D : Fin n → X × ℝ) :
    pwcExtTruncLowerBound m α₀ α₁ B D =
      ermTruncLowerBound (piecewiseConstClass X (n - occupancyExtensionRadius n m α₀)) sqLoss
        α₁ B D := by rfl

private lemma trunc_sqLoss_chernoff_compl_le {X : Type*} [MeasurableSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : ProbabilityMeasure (X × ℝ)) {f : X → ℝ} (hf : Measurable f)
    (hfin : modelRisk P sqLoss f ≠ ⊤) {α₁ B : ℝ} (hα1 : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B) :
    (Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ)))
      {D | (1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) *
          (truncEmpiricalRisk sqLoss D B f).toReal ≤ (modelRisk P sqLoss f).toReal}ᶜ ≤
      ENNReal.ofReal α₁ := by
  let μ : Measure (Fin n → X × ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure (X × ℝ))
  have hf_sq_meas : Measurable (sqLoss f) := measurable_sqLoss hf
  let Y : Fin n → (Fin n → X × ℝ) → ℝ := fun i D ↦ min (sqLoss f (D i)) B / B
  have hindep : iIndepFun Y μ :=
    iIndepFun_pi fun _ ↦ ((hf_sq_meas.min measurable_const).div_const B).aemeasurable
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦
    (((hf_sq_meas.min measurable_const).div_const B).comp (measurable_pi_apply i)).aemeasurable
  have hY_01 : ∀ i, ∀ᵐ D ∂μ, Y i D ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Filter.Eventually.of_forall fun D ↦ ⟨div_nonneg
      (le_min (sqLoss_nonneg f (D i)) hB.le) hB.le,
      (div_le_one hB).mpr (min_le_right _ _)⟩
  have hchernoff := empirical_multiplicative_chernoff hindep hY_meas hY_01 hα1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum_eval : ∀ D : Fin n → X × ℝ,
      ∑ i : Fin n, Y i D = (n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B := by
    intro D
    rw [truncEmpiricalRisk_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    have hterm : ∀ i : Fin n,
        (ENNReal.ofReal (min (sqLoss f (D i)) B)).toReal = min (sqLoss f (D i)) B := fun i ↦
      ENNReal.toReal_ofReal (le_min (sqLoss_nonneg f (D i)) hB.le)
    simp_rw [hterm, Y, ← Finset.sum_div]
    field_simp [hn_pos.ne', hB.ne']
  have hmean_eval : (∑ i : Fin n, ∫ D, Y i D ∂μ) ≤
      (modelRisk P sqLoss f).toReal * (n : ℝ) / B := by
    have hi_le : ∀ i : Fin n, ∫ D, Y i D ∂μ ≤ (modelRisk P sqLoss f).toReal / B := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ (P : Measure (X × ℝ))) i
      have hmap : ∫ D, Y i D ∂μ = ∫ z, min (sqLoss f z) B / B ∂(P : Measure (X × ℝ)) := by
        rw [← hmp.map_eq]
        exact (integral_map (μ := μ) (φ := fun D : Fin n → X × ℝ ↦ D i)
          (f := fun z : X × ℝ ↦ min (sqLoss f z) B / B)
          (measurable_pi_apply i).aemeasurable
          ((hf_sq_meas.min measurable_const).div_const B).aestronglyMeasurable).symm
      rw [hmap, integral_div]
      have hle_loss : ∫ z, min (sqLoss f z) B ∂(P : Measure (X × ℝ)) ≤
          (modelRisk P sqLoss f).toReal := by
        have hint_loss : Integrable (fun z ↦ sqLoss f z) (P : Measure (X × ℝ)) := by
          refine ⟨hf_sq_meas.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_eNorm]
          simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sqLoss_nonneg f _)]
          exact hfin.lt_top
        have hint_min : Integrable (fun z ↦ min (sqLoss f z) B) (P : Measure (X × ℝ)) :=
          Integrable.of_mem_Icc 0 B (hf_sq_meas.min measurable_const).aemeasurable
            (Filter.Eventually.of_forall fun z ↦
              ⟨le_min (sqLoss_nonneg f z) hB.le, min_le_right _ _⟩)
        have h1 := integral_mono hint_min hint_loss (fun z ↦ min_le_left _ _)
        have h2 : ENNReal.ofReal (∫ z, sqLoss f z ∂(P : Measure (X × ℝ))) =
            modelRisk P sqLoss f := by
          rw [modelRisk_def, ofReal_integral_eq_lintegral_ofReal hint_loss
            (Filter.Eventually.of_forall fun z ↦ sqLoss_nonneg f z)]
        have h3 : ∫ z, sqLoss f z ∂(P : Measure (X × ℝ)) = (modelRisk P sqLoss f).toReal := by
          rw [← h2, ENNReal.toReal_ofReal (integral_nonneg (sqLoss_nonneg f))]
        exact h1.trans_eq h3
      exact div_le_div_of_nonneg_right hle_loss hB.le
    calc
      ∑ i : Fin n, ∫ D, Y i D ∂μ ≤ ∑ _i : Fin n, ((modelRisk P sqLoss f).toReal / B) :=
        Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = (modelRisk P sqLoss f).toReal * (n : ℝ) / B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let A₁ : Set (Fin n → X × ℝ) :=
    {D | (1 - chernoffDelta α₁ (∑ i : Fin n, Y i D)) * (∑ i : Fin n, Y i D) ≤
      ∑ i : Fin n, ∫ D', Y i D' ∂μ}
  have hA₁_meas : MeasurableSet A₁ := by
    have hS_meas : Measurable (fun D : Fin n → X × ℝ ↦ ∑ i : Fin n, Y i D) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((hf_sq_meas.min measurable_const).div_const B).comp (measurable_pi_apply i)
    exact ((measurable_const.sub ((measurable_chernoffDelta α₁).comp hS_meas)).mul hS_meas)
      measurableSet_Iic
  have hsub : A₁ ⊆ {D | (1 - chernoffDelta α₁
      ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) *
      (truncEmpiricalRisk sqLoss D B f).toReal ≤ (modelRisk P sqLoss f).toReal} := by
    intro D hD
    dsimp only [A₁, Set.mem_ofPred_eq] at hD ⊢
    rw [hsum_eval D] at hD
    have h1' := hD.trans hmean_eval
    have hmul := mul_le_mul_of_nonneg_left h1' (div_nonneg hB.le hn_pos.le)
    have hl : B / (n : ℝ) * ((1 - chernoffDelta α₁
        ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) *
        ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) =
        (1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) *
          (truncEmpiricalRisk sqLoss D B f).toReal := by
      field_simp [hn_pos.ne', hB.ne']
    have hr : B / (n : ℝ) * ((modelRisk P sqLoss f).toReal * (n : ℝ) / B) =
        (modelRisk P sqLoss f).toReal := by
      field_simp [hn_pos.ne', hB.ne']
    linarith
  have hcompl_A₁ : μ A₁ᶜ ≤ ENNReal.ofReal α₁ := by
    have hreal : μ.real A₁ᶜ ≤ α₁ := by
      rw [measureReal_compl hA₁_meas, probReal_univ]
      linarith
    calc
      μ A₁ᶜ = ENNReal.ofReal (μ.real A₁ᶜ) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal α₁ := ENNReal.ofReal_le_ofReal hreal
  exact (measure_mono (Set.compl_subset_compl.mpr hsub)).trans hcompl_A₁

/-- **Truncated-loss occupancy-extension piecewise constant lower bound**: for any second-countable
Hausdorff Borel space `X`, `α ∈ (0, 1)`, `α₀, α₁ > 0` with `α₀ + α₁ = α`, `n ≥ 1`, `m ≥ 1`, and
`B > 0`, `pwcExtTruncLowerBound m α₀ α₁ B` is a valid distribution-free `1 - α` lower bound on
`modelClassRisk (piecewiseConstClass X m) P sqLoss`. -/
theorem dfLowerBound_pwcExtTruncLowerBound {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {α α₀ α₁ B : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα0 : 0 < α₀) (hα1 : 0 < α₁) (hsum : α₀ + α₁ = α)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 0 < B) :
    DFLowerBound (piecewiseConstClass X m) sqLoss α n (pwcExtTruncLowerBound m α₀ α₁ B) := by
  let k : ℕ := n - occupancyExtensionRadius n m α₀
  let Fk : Set (X → ℝ) := piecewiseConstClass X k
  let Fm : Set (X → ℝ) := piecewiseConstClass X m
  have hα0_mem : α₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, by linarith [hα.2]⟩
  have hα1_mem : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα1, by linarith [hα.2]⟩
  have hL_meas : Measurable (pwcExtTruncLowerBound (X := X) (n := n) m α₀ α₁ B) := by
    have hmeas_R : Measurable (fun D : Fin n → X × ℝ ↦ truncEmpiricalClassRisk Fk sqLoss D B) :=
      measurable_truncEmpiricalClassRisk_piecewiseConstClass (X := X) (n := n) (m := k) B
    have htoReal : Measurable (fun D : Fin n → X × ℝ ↦
        (truncEmpiricalClassRisk Fk sqLoss D B).toReal) :=
      ENNReal.measurable_toReal.comp hmeas_R
    have hfn : pwcExtTruncLowerBound (X := X) (n := n) m α₀ α₁ B = fun D ↦
        ENNReal.ofReal
          ((1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalClassRisk Fk sqLoss D B).toReal / B)) *
            (truncEmpiricalClassRisk Fk sqLoss D B).toReal) := by
      ext D; rw [pwcExtTruncLowerBound_def, ermTruncLowerBound_def]
    rw [hfn]
    refine Measurable.ennreal_ofReal ?_
    refine (Measurable.const_sub ?_ 1).mul htoReal
    exact (measurable_chernoffDelta α₁).comp ((htoReal.const_mul (n : ℝ)).div_const B)
  refine ⟨hL_meas, fun P ↦ ?_⟩
  rcases eq_or_ne (modelClassRisk Fm P sqLoss) ⊤ with htop | hne_top
  · have huniv : {D : Fin n → X × ℝ |
        pwcExtTruncLowerBound m α₀ α₁ B D ≤ modelClassRisk Fm P sqLoss} = Set.univ := by
      ext D; simp [htop]
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith [hα.1])
  · refine measure_le_of_forall_add_ofReal hL_meas fun ε hε ↦ ?_
    have hlt : modelClassRisk Fm P sqLoss < modelClassRisk Fm P sqLoss + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hne_top (ENNReal.ofReal_pos.mpr hε).ne'
    rw [modelClassRisk_def, iInf_lt_iff] at hlt
    obtain ⟨f, hf⟩ := hlt
    rw [iInf_lt_iff] at hf
    obtain ⟨hfF, hf_lt⟩ := hf
    have hfin_f : modelRisk P sqLoss f ≠ ⊤ := ne_top_of_lt hf_lt
    obtain ⟨y, idx, hidx, hfy⟩ := (mem_piecewiseConstClass_iff_partition hm).mp hfF
    let E₁ : Set (Fin n → X × ℝ) :=
      {D | (1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) *
        (truncEmpiricalRisk sqLoss D B f).toReal ≤ (modelRisk P sqLoss f).toReal}ᶜ
    let E₂ : Set (Fin n → X × ℝ) :=
      {D | uniqueCount (fun i : Fin n ↦ idx (D i).1) ≤ k}ᶜ
    refine measure_ge_ofReal_one_sub_of_compl_subset_union (hL_meas measurableSet_Iic)
      hα.1.le hα0.le hα1.le hsum
      (trunc_sqLoss_chernoff_compl_le hn P hfF.1 hfin_f hα1_mem hB)
      (measure_prob_uniqueCount_compl_le P hidx fun P_idx ↦
        prob_uniqueCount_le_sub_radius P_idx hα0_mem) ?_
    intro D hD
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : (1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) *
        (truncEmpiricalRisk sqLoss D B f).toReal ≤ (modelRisk P sqLoss f).toReal := by
      simpa [E₁] using hnot.1
    have h2 : uniqueCount (fun i : Fin n ↦ idx (D i).1) ≤ k := by simpa [E₂] using hnot.2
    obtain ⟨fHat, hfHat_mem, hfHat_eq⟩ :=
      observed_restriction_mem_piecewiseConstClass hn y hidx D h2
    have htrunc_eq : truncEmpiricalRisk sqLoss D B fHat = truncEmpiricalRisk sqLoss D B f := by
      rw [truncEmpiricalRisk_def, truncEmpiricalRisk_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sqLoss_def, sqLoss_def, hfHat_eq i, hfy (D i).1]
    have hR_le : (truncEmpiricalClassRisk Fk sqLoss D B).toReal ≤
        (truncEmpiricalRisk sqLoss D B f).toReal := by
      refine ENNReal.toReal_mono (truncEmpiricalRisk_ne_top hn sqLoss D B f) ?_
      rw [← htrunc_eq]
      exact truncEmpiricalClassRisk_le hfHat_mem
    have hS_le : (n : ℝ) * (truncEmpiricalClassRisk Fk sqLoss D B).toReal / B ≤
        (n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B := by gcongr
    have hS_Fk_nn : 0 ≤ (n : ℝ) * (truncEmpiricalClassRisk Fk sqLoss D B).toReal / B :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hB.le
    have hS_f_nn : 0 ≤ (n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hB.le
    have hΔ_le := chernoffDelta_antitoneOn hα1_mem hS_Fk_nn hS_f_nn hS_le
    have h1Δ_le :
        1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalClassRisk Fk sqLoss D B).toReal / B) ≤
          1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B) :=
      sub_le_sub_left hΔ_le 1
    have hd_mem := chernoffDelta_mem_Ioc
      (S := (n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B) hα1_mem
    have hmul_Fk_le :
        (1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalClassRisk Fk sqLoss D B).toReal / B)) *
            (truncEmpiricalClassRisk Fk sqLoss D B).toReal ≤
          (1 - chernoffDelta α₁ ((n : ℝ) * (truncEmpiricalRisk sqLoss D B f).toReal / B)) *
            (truncEmpiricalRisk sqLoss D B f).toReal :=
      mul_le_mul h1Δ_le hR_le ENNReal.toReal_nonneg (by linarith [hd_mem.2])
    apply hD
    change pwcExtTruncLowerBound m α₀ α₁ B D ≤ _
    rw [pwcExtTruncLowerBound_def, ermTruncLowerBound_def]
    exact (ENNReal.ofReal_le_ofReal (hmul_Fk_le.trans h1)).trans
      (ENNReal.ofReal_toReal_le.trans hf_lt.le)

end LowerBounds

end Papers.arxiv_2502_06765
